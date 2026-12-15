"""Verify the saved interval estimates and optionally recompute every entry."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
COMPACT = SHAPE.parent / "compact"
AGE = "fastAge.tsv"
SINGLE = "m8192.txt"
WEIGHT = "wm7680.txt"
PAIR = "pairs4096.bin"
HIST = "Cspec5376.bin"
DIGESTS = {
    "census.tsv": "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167",
    "charge.tsv": "ef4f634fa5c91494ab7e7d7fbfa21150ee9d208a3413659458d72314e47b2a10",
    AGE: "e2cbebe0718cdd20720da7d03d6b119815111e23555d7b15a8b0b9961baaeb30",
    SINGLE: "9c72872c0f73abbe75eb9aba46aab4ce6d2de32d42938aa2ca50e4a105ea9ad2",
    WEIGHT: "5961e7411e7250abe8fb219c4619488c56f7baa5ddf10509b3f3c1d3abcab9ee",
    PAIR: "3fa4377a0120957c298b9a4b3767000e1073ab7eeea07e5bb5ce8ea448847a5a",
    HIST: "cd8666516be4fd49f6683db4a16edd3fafbbc7f0ee3dda960940feb19f679d98",
    "kernels.txt": "538b7eaffd44e1707af85ad17b0e2c1228262e790d24a2e3582aeb8f2b68c72c",
    "multiple.txt": "1a5ee5b7ab7fabc75c97f51bf274ce17f4dd7874d2201940be656fdad489a5f9",
    "ordered.txt": "e20e18545861edc708b779f083cb828a1200e3a1ded98b14a9e91928e41b8519",
    "shift.txt": "b3903480bd1e7748e88b93b8ccf6d66dbc57ac3d681927080d3ad4e862398938",
    "signs.txt": "4cdccab465691926dd5115040d24141bf3ecc7b840dae30e06dc262a049bd172",
    "step32.txt": "198596cb9122f72d7d985de214cf35b13ce8f01a70f79ed16dcf7006e1b6198d",
}


def check(path):
    with path.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == DIGESTS[path.name], path


def same(a, b):
    assert a.read_bytes() == b.read_bytes(), (a, b)


def bounds(folder):
    with (folder / "charges.tsv").open() as f:
        assert next(f).split() == [
            "left_exclusive",
            "right_inclusive",
            "plus_floor_1e6",
            "minus_floor_1e6",
        ]
        rows = []
        left = 7680
        for j in range(13, 22):
            a, b, c, d = map(int, next(f).split())
            assert a == left and b == 1 << j and 0 < c <= d <= 10_000_000 // 3
            rows.append((a, b, c, d))
            left = b
        assert not f.read()
    margins = []
    with (folder / "costs.tsv").open() as f:
        assert (
            next(f).split()
            == "power parity odd full proper shift d3 d4 d5 d6 d7 d8 other d16 d32up total left".split()
        )
        for e in range(18, 24):
            lo, hi = 1 << e, 2 << e
            x, y = (lo - 14) // 8, (hi - 6) // 8
            assert rows[0][0] < x <= y <= rows[-1][1]
            for j in (0, 1):
                p, q, *data, total, where = map(int, next(f).split())
                assert (p, q) == (e, j) and len(data) == 13
                assert (data[0] == 0) == (j == 0) and min(data[1:]) > 0
                assert max(data) <= total <= sum(data)
                assert lo <= where < hi and where % (lo // 256) == 0
                lower = min(r[j + 2] for r in rows if r[0] < y and x <= r[1])
                gap = 3 * lower - total
                assert gap > 0, (p, q, lower, total, gap)
                margins.append((gap, e, j))
        assert not f.read()
    print(
        "All parity comparisons passed. Least spare millionths, power and parity",
        min(margins),
        flush=True,
    )


def generate(folder):
    check(SHAPE / "census.tsv")
    check(COMPACT / "charge.tsv")
    subprocess.run([sys.executable, "-B", HERE / "generate.py"], cwd=folder, check=True)
    for file in DIGESTS:
        if file in (
            "kernels.txt",
            "multiple.txt",
            "ordered.txt",
            "shift.txt",
            "signs.txt",
            "step32.txt",
        ):
            check(folder / file)


class Build:
    def __init__(self, folder, args):
        self.folder = folder.resolve()
        self.cache = args.cache.resolve() if args.cache else self.folder
        self.cache.mkdir(exist_ok=True, parents=True)
        self.jobs = args.jobs
        self.flags = [
            "-std=c++20",
            "-O3",
            "-march=native",
            "-fopenmp",
            "-fno-fast-math",
            "-frounding-math",
            "-ffp-contract=off",
            "-fno-associative-math",
            "-Wall",
            "-Wextra",
        ]
        if args.sanitize:
            self.flags += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]

    def run(self, file, *args, step=0, output=None):
        src = file if isinstance(file, Path) else HERE / (file + ".cpp")
        key = src.stem + (str(step) if step else "")
        path = self.folder / key
        cout = self.folder / (output or key + ".log")
        cerr = self.folder / (key + ".err")
        more = ["-DSTEP=" + str(step)] if step else []
        print("Starting", key, flush=True)
        subprocess.run(
            ["g++", *self.flags, *more, src, "-o", path], cwd=self.folder, check=True
        )
        start = time.monotonic()
        with cout.open("wb") as out, cerr.open("wb") as err:
            result = subprocess.run(
                [path, *map(str, args)],
                env=dict(os.environ, OMP_NUM_THREADS=str(self.jobs)),
                cwd=self.folder,
                stdout=out,
                stderr=err,
            )
        if result.returncode:
            print(cerr.read_text()[-2000:], file=sys.stderr)
            result.check_returncode()
        print(key, "passed in", round(time.monotonic() - start, 1), "s", flush=True)

    def inputs(self):
        c = self.cache
        for name in (AGE, SINGLE, WEIGHT, PAIR, HIST):
            file = c / name
            if not file.exists():
                if name == AGE:
                    self.run(SHAPE / "spectrum" / "Starts.cpp", 1024, output=file)
                elif name == SINGLE:
                    self.run(
                        COMPACT / "compact.cpp",
                        8192,
                        "--borders",
                        file,
                        "--shape",
                        "starts.tsv",
                        output="results.tsv",
                    )
                    for out in ("results.tsv", "starts.tsv"):
                        same(self.folder / out, COMPACT / out)
                elif name == WEIGHT:
                    self.run(
                        COMPACT / "weighted.cpp",
                        7680,
                        "--borders",
                        file,
                        output="charge.tsv",
                    )
                    same(self.folder / "charge.tsv", COMPACT / "charge.tsv")
                elif name == PAIR:
                    self.run("Pairs", 4096, file)
                else:
                    self.run("Histogram", 5376, file)
            check(file)
            print("SHA-256 passed", file, flush=True)

    def all(self):
        self.inputs()
        c = self.cache
        census = SHAPE / "census.tsv"
        self.run("Census", census, c / AGE)
        self.run("Cap")
        self.run("Ranks")
        self.run("Samples", c / SINGLE, c / WEIGHT, c / PAIR)
        self.run(
            "Charges",
            census,
            COMPACT / "charge.tsv",
            c / WEIGHT,
            "signs.txt",
            output="charges.tsv",
        )
        same(self.folder / "charges.tsv", HERE / "charges.tsv")
        self.run("Shift", c / SINGLE, "shift.txt")
        self.run("Kernels", c / SINGLE, "kernels.txt")
        self.run("Multiple", c / SINGLE, c / HIST, "multiple.txt")
        for d in (32, 16, 7, 8):
            self.run("Base", step=d)
            self.run("Envelope", step=d)
        self.run("Compare", output="costs.tsv")
        bounds(self.folder)
        same(self.folder / "costs.tsv", HERE / "costs.tsv")
        subprocess.run(
            [
                sys.executable,
                "-B",
                HERE / "audit.py",
                "--cache",
                self.cache,
                "--base",
                self.folder,
            ],
            cwd=self.folder,
            check=True,
        )


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true", help="recompute the bounds")
    parser.add_argument(
        "--sanitize",
        action="store_true",
        help="also enable undefined behavior checks, implies --run",
    )
    parser.add_argument("--jobs", default=4, type=int)
    parser.add_argument(
        "--cache", type=Path, help="reuse or create five large inputs here"
    )
    parser.add_argument(
        "--save", type=Path, help="keep the build files in this new directory"
    )
    parser.add_argument(
        "--inputs-only",
        action="store_true",
        help="regenerate missing cached inputs and verify their digests",
    )
    args = parser.parse_args()
    assert args.jobs >= 1 and (args.cache or not args.inputs_only)
    bounds(HERE)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if args.save:
            folder = args.save.resolve()
            folder.mkdir()
        generate(folder)
        if args.inputs_only:
            Build(folder, args).inputs()
        elif args.run or args.sanitize:
            Build(folder, args).all()
        else:
            subprocess.run(
                [sys.executable, "-B", HERE / "audit.py"], cwd=folder, check=True
            )


if __name__ == "__main__":
    main()
