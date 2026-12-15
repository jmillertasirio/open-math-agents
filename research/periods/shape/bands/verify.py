"""Regenerate and audit the signed comparisons for lengths 8,193 through 53,248."""

from __future__ import annotations
import argparse
import importlib.util
import hashlib
from pathlib import Path
import os
import subprocess
import tempfile
import time
from diagram import HERE, FREE_LIMIT, RANGES, configure, full, save, read
import collect
import test_plans

SHAPE = HERE.parent
MARKS = SHAPE / "marks"
FOREST = SHAPE / "forest"
SPECTRUM = SHAPE / "spectrum"

FLAGS = "-std=c++20 -Wall -Wextra -Werror -march=native -O3 -fopenmp -frounding-math -fno-associative-math -fno-fast-math -ffp-contract=off".split()

# Optional exact contributions replacing bounds at short lengths.
DIRECT = ((16384, 16, 27), (18432, 28, 31), (18432, 33, 47), (12288, 49, 63))
PARTS = ("plans", "hist", "loss", "direct", "exact", "combine")


def archive(folder):
    spec = importlib.util.spec_from_file_location("marked", MARKS / "verify.py")
    marked = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(marked)
    marked.verify_archive(folder)
    marked.check_outputs()


def plans(folder, forest=None):
    prev = read()
    h = full()
    new = save(folder, prev, h)
    print(
        f"{len(h):,} requested histograms, of which {len(new):,} need a new computation.",
        flush=True,
    )
    test_plans.replay(folder)
    if forest is None:
        return
    for key, n in h.items():
        if key in new:
            continue
        assert n <= prev[key]
        name = "h_" + "_".join(map(str, key))
        (folder / name).symlink_to((forest / name).resolve(strict=True))
    for name in ("moments.bin", "tight.bin"):
        (folder / name).symlink_to((forest / name).resolve(strict=True))


class Run:
    def __init__(self, folder, args):
        self.folder = folder
        self.env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
        self.flags = FLAGS.copy()
        if args.sanitize:
            self.flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]

    def compile(self, src, *opts):
        exe = self.folder / src.stem
        subprocess.run(
            ["g++", *self.flags, *opts, src, "-o", exe], cwd=self.folder, check=True
        )
        return exe

    def call(self, exe, *args, cwd=None, out=None):
        target = cwd or self.folder
        dest = target / (out or exe.name + ".log")
        t = time.monotonic()
        with dest.open("wb") as log, (target / (dest.name + ".err")).open("wb") as err:
            subprocess.run(
                [exe, *map(str, args)],
                stdout=log,
                stderr=err,
                check=True,
                env=self.env,
                cwd=target,
            )
        print(f"{exe.name} passed in {time.monotonic() - t:.1f} seconds.", flush=True)

    def reference(self):
        folder = self.folder
        path = folder / "triangle"
        self.call(self.compile(SPECTRUM / "Starts.cpp"), 1024, path)
        with path.open("rb") as f:
            assert (
                hashlib.file_digest(f, "sha256").hexdigest()
                == "72a108e97a1fa05ca418856325623436a6554c3020ecf8fbf928de873611b4e7"
            )
        # The triangular file starts at length two, with T2 in column one.
        small = [(0,), (1,), *collect.rows(path)]
        assert len(small) == 1025
        for k, row in enumerate(small[1:], 1):
            assert len(row) == k and row[0] == k
        with (SPECTRUM / "steps.tsv").open() as f:
            next(f)
            ref = [(0,), *(tuple(map(int, x.split())) for x in f)]
        expected = {}
        for n, lo, hi in DIRECT:
            for d in range(lo, hi + 1):
                assert d not in expected and n >= 8192
                expected[d] = n
                v = [0, *map(int, (folder / f"t{d}.txt").read_text().split())]
                assert len(v) == n + 1 and min(v) >= 0
                for k, row in enumerate(small[1:], 1):
                    assert v[k] == (row[d - 1] if k >= d else 0), (k, d)
                if d <= 31:
                    assert v[1:8193] == [r[d] for r in ref[1:]]
        assert set(collect.direct(folder)) == set(expected)
        print(
            f"{len(expected)} exact step columns checked against the triangle and all overlaps.",
            flush=True,
        )


def calculate(args):
    dest = args.save.resolve()
    selected = set(args.only or PARTS)
    src = args.forest.resolve(strict=True)
    if "plans" in selected:
        dest.mkdir(parents=True)
        plans(dest, src)
    if {"hist", "direct"} & selected:
        archive(args.archive)
        code = args.archive.resolve() / "full"
    run = Run(dest, args)
    values = [k for _, k in RANGES]
    if "loss" in selected:
        run.call(run.compile(HERE / "Loss.cpp"), *values, out="losses.tsv")
    if "hist" in selected:
        run.call(run.compile(MARKS / "Hist.cpp"), 8192, code, "hist.txt")
    if "exact" in selected:
        exe = run.compile(FOREST / "Exact.cpp", "-DBANDS")
        run.call(exe, ".", *values)
        run.call(exe, "..", FREE_LIMIT, cwd=dest / "free")
    if "direct" in selected:
        exe = run.compile(MARKS / "Divide.cpp")
        for n, lo, hi in DIRECT:
            run.call(
                exe,
                8192,
                code,
                src / "signed-weights.txt",
                n,
                lo,
                hi,
                out=f"divide{lo}.log",
            )
    if "combine" in selected:
        run.reference()
        result = collect.Family(dest, args.blocks, src, args.ceiling)
        path = dest / "bounds.tsv"
        path.write_text("\n".join(collect.table(result)) + "\n")
        collect.check(path)
        assert path.read_bytes() == (HERE / "bounds.tsv").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--save", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--forest", type=Path)
    parser.add_argument("--blocks", type=Path)
    parser.add_argument("--ceiling", type=Path)
    parser.add_argument("--only", choices=PARTS, nargs="+")
    args = parser.parse_args()
    assert __debug__ and 1 <= args.jobs <= 64
    configure()
    collect.check(HERE / "bounds.tsv")
    if args.save:
        if not args.forest:
            parser.error("specify --forest")
        if (not args.only or set(args.only) & {"hist", "direct"}) and not args.archive:
            parser.error("specify --archive")
        if (not args.only or "combine" in args.only) and not (
            args.blocks and args.ceiling
        ):
            parser.error("specify --blocks and --ceiling")
        calculate(args)
    else:
        if args.only:
            parser.error("--only requires --save")
        with tempfile.TemporaryDirectory() as tmp:
            plans(Path(tmp))


if __name__ == "__main__":
    main()
