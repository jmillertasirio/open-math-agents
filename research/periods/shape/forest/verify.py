"""Generate and check a finite comparison using exact marked series and grouped errors."""

import argparse
from pathlib import Path
import os
import subprocess
import tempfile
import time
from audit import compare, fixture, check_losses
from plan import RANGES, write
from terms import emit

HERE = Path(__file__).resolve().parent
MARKS = HERE.parent / "marks"
FLAGS = "-std=c++20 -fopenmp -O3 -march=native -Wall -Wextra -Werror -frounding-math -fno-associative-math -fno-fast-math -ffp-contract=off".split()


class Build:
    def __init__(self, folder, jobs, sanitize):
        self.dst = folder.resolve()
        self.env = dict(os.environ, OMP_NUM_THREADS=str(jobs))
        self.flags = FLAGS.copy()
        if sanitize:
            self.flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])

    def run(self, name, *args, step=None, out=None):
        dst = self.dst
        src = MARKS if name in ("Hist", "Export") else HERE
        stem = name if step is None else f"{name}{step}"
        exe = dst / stem
        opt = [] if step is None else [f"-DSTEP={step}"]
        t = time.monotonic()
        subprocess.run(
            ["g++", *self.flags, *opt, src / f"{name}.cpp", "-o", exe],
            check=True,
            cwd=dst,
        )
        with (
            (dst / (out or stem + ".log")).open("wb") as f,
            (dst / (stem + ".err")).open("wb") as g,
        ):
            subprocess.run(
                [exe, *map(str, args)],
                env=self.env,
                check=True,
                cwd=dst,
                stdout=f,
                stderr=g,
            )
        print(f"{stem} passed in {time.monotonic() - t:.1f} seconds.", flush=True)

    def sample(self, bridge=None):
        self.run("Export", 512, "sample", "m512.txt", out="results.tsv")
        jobs = fixture(self.dst, 512, 4096)
        self.run("Hist", 512, "sample", "hist.txt")
        self.run("Exact", ".", 4096)
        compare(self.dst, 4096, jobs)
        if bridge:
            for name in ("moments.bin", "tight.bin"):
                (self.dst / name).symlink_to((bridge / name).resolve(strict=True))
            self.run("Cost", 4096)
            check_losses(self.dst, 4096)


def link(dst, bridge, near):
    for name in (
        "profiles.bin",
        "cap.bin",
        "basic.bin",
        "moments.bin",
        "tight.bin",
        "seven.bin",
        "eight.bin",
        "multiple.bin",
        "base7.val",
        "base7.pre",
        "base8.val",
        "base8.pre",
        "base16.val",
        "base16.pre",
        "base32.val",
        "base32.pre",
    ):
        origin = (bridge / name).resolve(strict=True)
        (dst / name).symlink_to(origin)
    for name in (
        "tuned.bin",
        "layer4.bin",
        "ordered.txt",
        "total-weights.txt",
        "signed-weights.txt",
        "compute.txt",
        "A7_2_4.peak",
        "A8_1_2_4.peak",
    ):
        (dst / name).symlink_to((near / name).resolve(strict=True))
    for p in (*near.glob("A*.bin"), *near.glob("subset*.bin")):
        (dst / p.name).symlink_to(p.resolve(strict=True))
    (dst / "steps16").write_text(emit())


def calculate(build, archive, bridge, near):
    dir = build.dst
    link(dir, bridge, near)
    write(dir)
    keys = [k for _, k in RANGES]
    build.run("Split", step=7)
    build.run("Split", step=8)
    build.run("Cost", *keys)
    build.run("Hist", 8192, archive.resolve() / "full", "hist.txt")
    build.run("Exact", ".", *keys)
    build.run("Compare", *keys, out="margins.tsv")
    assert (dir / "margins.tsv").read_bytes() == (HERE / "margins.tsv").read_bytes()


def check(source=HERE / "margins.tsv"):
    previous = RANGES[0][0]
    lines = source.read_text().splitlines()
    assert (
        lines.pop(0).split()
        == "first last parity argmin gain residual d7 d8 other d16 d32up total slack".split()
    )
    score = {}
    assert len(lines) % 2 == 0
    for j, row in enumerate(lines):
        first, last, p, k, gain, *parts, loss, diff = map(int, row.split())
        assert (
            p == j % 2 and first == previous + 1 and first <= k <= last and k % 2 == p
        )
        assert last == previous + (1 << (previous.bit_length() - 9))
        assert (
            len(parts) == 6 and min(parts) >= 0 and sum(parts) - 5 <= loss <= sum(parts)
        )
        assert diff == gain - loss
        assert diff > 0, (first, last, p, diff)
        score[p] = min(score.get(p, (diff, first)), (diff, first))
        if p:
            previous = last
    assert previous == 131072 and len(score) == 2
    print(
        f"{len(lines)} comparisons. Least even and odd margins in millionths and the first length in each cell are {score[0]} and {score[1]}.",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--bridge", type=Path)
    parser.add_argument("--near", type=Path)
    parser.add_argument("--sanitize", action="store_true")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--sample", action="store_true")
    choices.add_argument("--run", action="store_true")
    args = parser.parse_args()
    assert __debug__ and 1 <= args.jobs <= 64
    check()
    if args.run:
        if not all((args.save, args.archive, args.bridge, args.near)):
            parser.error("--run takes --save, --archive, --bridge and --near")
        import sys

        sys.path.insert(0, str(MARKS))
        import importlib.util

        spec = importlib.util.spec_from_file_location(
            "marked_archive", MARKS / "verify.py"
        )
        archive = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(archive)
        archive.verify_archive(args.archive)
        args.save.mkdir(parents=True)
        calculate(
            Build(args.save, args.jobs, args.sanitize),
            args.archive,
            args.bridge,
            args.near,
        )
    elif args.sample or args.sanitize:
        with tempfile.TemporaryDirectory() as tmp:
            Build(Path(tmp), args.jobs, args.sanitize).sample(args.bridge)


if __name__ == "__main__":
    main()
