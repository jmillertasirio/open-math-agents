"""Regenerate the Lean data modules in a temporary directory and compare every byte."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import sectors

HERE = Path(__file__).resolve().parent
TABLES = HERE / "tables"


def regenerate(out, sanitize=False, affine_only=False):
    def run(*args, source=None, output=None):
        with (out / "generator.log").open("ab") as log:
            subprocess.run(
                args, cwd=out, check=True, stdin=source, stdout=output or log, stderr=log
            )

    def compile_one(name):
        flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror"]
        if sanitize:
            flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        run(os.environ.get("CXX", "c++"), *flags, HERE / f"{name}.cpp", "-o", name)

    def compare(expected):
        for filename in expected:
            if (TABLES / filename).read_bytes() != (out / filename).read_bytes():
                raise ValueError(f"Different contents in {filename}")
        print(f"Reproduced {len(expected)} modules.", flush=True)

    print("Reproducing the sphere certificates.", flush=True)
    sectors.reproduce()
    print("Generating the affine intervals.", flush=True)
    compile_one("search")
    with (out / "small.txt").open("w") as f:
        run("./search", "4095", "3", output=f)
    with (out / "large.txt").open("w") as f:
        run("./search", "29999", "334", output=f)
    for k in range(4):
        run(
            sys.executable,
            HERE / "pack.py",
            "small.txt",
            f"From{k}",
            "3",
            str(1024 * k),
            str(1024 * k + 1023),
            "64",
        )
    run(sys.executable, HERE / "pack.py", "large.txt", "Higher", "334", "4096", "29999", "200")
    affine = {f"From{k}.lean" for k in range(4)} | {"Higher.lean"}
    compare(affine)
    if affine_only:
        return

    print("Searching for the rounding scales and masks.", flush=True)
    compile_one("bits")
    compile_one("split")
    with (out / "masks.txt").open("w") as f:
        run("./bits", "1000000000", "2", "33333", output=f)
    print("Partitioning the longer sweeps.", flush=True)
    with (out / "masks.txt").open("r") as f, (out / "splits.txt").open("w") as g:
        run("./split", "2", "33333", source=f, output=g)
    run(sys.executable, HERE / "bands.py", "splits.txt")
    expected = {p.name for p in TABLES.glob("*.lean")}
    actual = {p.name for p in out.glob("*.lean")}
    if actual != expected:
        raise ValueError(f"Different set of modules: {actual ^ expected}")
    compare(expected - affine)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--sanitize", action="store_true", help="Enable C++ undefined-behavior checks."
    )
    parser.add_argument(
        "--affine-only",
        action="store_true",
        help="Stop after the sphere certificates and the five affine tables.",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="sums-") as tmp:
        out = Path(tmp)
        try:
            regenerate(out, args.sanitize, args.affine_only)
        except subprocess.CalledProcessError:
            print((out / "generator.log").read_text()[-2500:], file=sys.stderr)
            raise


if __name__ == "__main__":
    main()
