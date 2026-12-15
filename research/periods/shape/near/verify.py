"""Run the comparison, including its common inputs from the bridge calculation."""

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parent / "bridge"


def sibling(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


base = sibling("larger", BRIDGE / "verify.py")
hashes = {
    "axes.bin": "727307d1c582c2bae1ab9a1c36530da1dbe4e38bb44a6980cfbe29e84ba4751a",
    "layers.txt": "c7435acdf878d1d6ee10a5e3fd68445bceeb6ed8c7bc9d536d5870e972ad2b45",
    "compute.txt": "bf408774fe55806d3f420895eb6ed3bea87e0e46839457e642351f07e647ca91",
    "signed-weights.txt": "3fc59c6587ab151303f35829751fe014b5917bda189d20983cd429f60e0d6da9",
    "total-weights.txt": "e49e405c75648bf2c7ad3e1dbb4e0ea77f9ed4422caeb56eddf78c0939f9e356",
}


def check(file):
    with file.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == hashes[file.name], file


def bounds(folder):
    with (BRIDGE / "charges.tsv").open() as f:
        next(f)
        rows = [list(map(int, s.split())) for s in f]
    assert rows[0][0] == 7680 and rows[2][1] == 32768
    for i, (a, b, c, d) in enumerate(rows[:3]):
        if i:
            assert a == rows[i - 1][1]
        assert b == 8192 << i and 2250000 <= c <= d <= 10000000 // 3
    with (folder / "costs.tsv").open() as f:
        assert (
            next(f).split()
            == "power parity odd full proper shift d3 d4 d5 d6 d7 d8 other d16 d32up total left".split()
        )
        for j in range(2):
            p, q, *data, total, where = map(int, next(f).split())
            assert (p, q) == (17, j) and len(data) == 13
            assert (data[0] == 0) == (j == 0) and min(data[1:]) > 0
            assert max(data) <= total <= sum(data)
            assert 131072 <= where < 262144 and where % 512 == 0
            x, y = (131072 - 14) // 8, (262144 - 6) // 8
            lower = min(r[j + 2] for r in rows if r[0] < y and x <= r[1])
            gap = 3 * lower - total
            assert gap > 0
            print("Odd" if j else "Even", "margin in millionths", gap, flush=True)
        assert not f.read()


def inputs(folder):
    subprocess.run([sys.executable, "-B", HERE / "plans.py"], cwd=folder, check=True)
    for name in hashes:
        if name != "axes.bin":
            check(folder / name)


def audit(folder, full):
    subprocess.run(
        [sys.executable, "-B", HERE / "audit.py", *(["--full"] if full else [])],
        cwd=folder,
        check=True,
    )


class Build(base.Build):
    def __init__(self, folder, args):
        super().__init__(folder, args)
        self.args = args

    def common(self):
        old = self.args.bridge
        if old:
            old = old.resolve()
            if self.args.cache is None:
                self.cache = old
            for key in (base.SINGLE, base.PAIR, base.HIST):
                base.check(self.cache / key)
            for key in ("charges.tsv", "costs.tsv"):
                base.same(old / key, BRIDGE / key)
            for key in ("ordered.txt", "shift.txt", "kernels.txt"):
                base.check(old / key)
        else:
            old = self.folder / "bridge"
            old.mkdir()
            base.generate(old)
            build = base.Build(old, self.args)
            build.all()
            self.cache = build.cache
        files = "moments.bin tight.bin movement.bin fifth.bin kernels.bin multiple.bin seven.bin eight.bin t129.bin ordered.txt shift.txt kernels.txt".split()
        for d in (7, 8, 16, 32):
            files.extend([f"base{d}.pre", f"base{d}.val", f"subset{d}.bin"])
        for file in files:
            assert (old / file).exists(), file
            (self.folder / file).symlink_to(old / file)

    def envelopes(self):
        for d in [7, 8, 16, 32]:
            self.run(HERE / "Extras.cpp", step=d)
        for flag, name in [(False, "Variable"), (True, "High")]:
            subprocess.run(
                [
                    "g++",
                    *self.flags,
                    *(["-DHIGH_STEPS"] if flag else []),
                    HERE / "Variable.cpp",
                    "-o",
                    name,
                ],
                cwd=self.folder,
                check=True,
            )

        def run(row):
            d, *w = row
            key = "A" + "_".join(map(str, row))
            program = self.folder / ("High" if abs(d) > 32 else "Variable")
            started = time.monotonic()
            with (
                (self.folder / (key + ".log")).open("wb") as out,
                (self.folder / (key + ".err")).open("wb") as err,
            ):
                result = subprocess.run(
                    [program, str(d), "4", *map(str, w)],
                    env=dict(os.environ, OMP_NUM_THREADS="1"),
                    stdout=out,
                    stderr=err,
                    cwd=self.folder,
                )
            if result.returncode:
                print(
                    (self.folder / (key + ".err")).read_text()[-2000:], file=sys.stderr
                )
                result.check_returncode()
            print(
                key, "passed in", round(time.monotonic() - started, 1), "s", flush=True
            )

        rows = []
        for line in (self.folder / "compute.txt").read_text().splitlines():
            row = list(map(int, line.split()))
            if row[0] in (7, 8) or (row[0], len(row) - 1) in ((16, 4), (32, 5)):
                continue
            rows.append(row)
        assert len(rows) == 241
        # Bound memory independently of the number of OpenMP threads.
        rows.sort(key=lambda r: -len(r))
        with ThreadPoolExecutor(max_workers=min(self.jobs, 2)) as pool:
            for _ in pool.map(run, rows):
                pass

    def all(self):
        self.common()
        c = self.cache
        # axes.bin is an optional extra cache with an independent digest.
        path = c / "axes.bin"
        if not path.exists():
            self.run(HERE / "Axis.cpp", 4096, 768, path)
        check(path)
        if path != self.folder / "axes.bin":
            (self.folder / "axes.bin").symlink_to(path)
        self.run(HERE / "Direct.cpp")
        self.run(HERE / "Cells.cpp", c / base.SINGLE, "kernels.txt", c / base.PAIR)
        self.run(HERE / "Motion.cpp", c / base.SINGLE)
        self.run(HERE / "Layers.cpp", c / base.SINGLE, c / base.HIST, 0, 4)
        self.envelopes()
        self.run(HERE / "Tuned.cpp")
        self.run(HERE / "Compare.cpp", output="costs.tsv")
        bounds(self.folder)
        base.same(self.folder / "costs.tsv", HERE / "costs.tsv")
        audit(self.folder, True)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true", help="recompute all estimates")
    parser.add_argument(
        "--sanitize", action="store_true", help="run with C++ undefined behavior checks"
    )
    parser.add_argument(
        "--bridge",
        type=Path,
        help="reuse the full output directory of bridge/verify.py --run",
    )
    parser.add_argument(
        "--cache", type=Path, help="cached single, pair and histogram inputs"
    )
    parser.add_argument("--save", type=Path, help="new directory to keep")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    assert args.jobs >= 1
    bounds(HERE)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        if args.save:
            folder = args.save.resolve()
            folder.mkdir()
        inputs(folder)
        if args.run or args.sanitize:
            Build(folder, args).all()
        else:
            audit(folder, False)


if __name__ == "__main__":
    main()
