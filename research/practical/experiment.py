"""Reproduce the finite descent and split checks for A198472."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = "-std=c++20 -O3 -Wall -Wextra -Werror -fopenmp".split()


def run(args, directory):
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    directory = directory.resolve()

    def build(name):
        dest = directory / name
        checks = ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        cmd = [args.compiler, *FLAGS, *(checks if args.sanitize else [])]
        subprocess.run([*cmd, HERE / (name + ".cpp"), "-o", dest], check=True)
        return dest

    orbit = build("Orbit")
    if args.published:
        table = args.published.resolve(strict=True)
    else:
        table = "-"
    flags, gaps = directory / "flags", directory / "gaps"
    plan = [(10**8, "audit.tsv")]
    if args.full:
        plan.append((10**10, "results.tsv"))
    audit = build("Audit")
    subprocess.run([audit, str(plan[0][0]), flags, gaps], env=env, check=True)
    for k, name in plan:
        dest = directory / name
        extra = [flags, gaps] if k == 10**8 else []
        with dest.open("wb") as out:
            subprocess.run(
                [orbit, str(k), table, *extra], env=env, stdout=out, check=True
            )
        if dest.read_bytes() != (HERE / name).read_bytes():
            raise ValueError(f"The results differ from {name}")
        print(f"All starts through {k:,} agreed with {name}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--published", type=Path, help="Local copy of b198472.txt")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 128:
        parser.error("--jobs needs a positive count up to 128")
    with tempfile.TemporaryDirectory(prefix="split-audit-") as tmp:
        run(args, Path(tmp))
