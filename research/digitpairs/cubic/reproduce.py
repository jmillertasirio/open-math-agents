"""Build and run the arithmetic checks for the cubic construction."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "verify": "39816c02c96dba980da5a7f9f3aed9b6fa436195590ab57b85f1a30150bb279e",
    "enumerate": "2a8d4b08f05956f85858f908da1ef19902deb2c977367b3c4eb3580857246c43",
}


def run(program, build_dir, threads, parallel):
    exe = build_dir / program
    options = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Wshadow", "-Wpedantic"]
    if parallel and program != "probe":
        options.append("-fopenmp")
    start = time.monotonic()
    print(f"Building {program}.cpp", flush=True)
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            *options,
            HERE / f"{program}.cpp",
            "-o",
            exe,
            "-lgmpxx",
            "-lgmp",
        ],
        check=True,
    )
    digest = hashlib.sha256()
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    with subprocess.Popen([exe], env=env, stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            digest.update(line)
            first = line.split()[0]
            if not first.isdigit() or int(first) % 50 == 0 or int(first) >= 617:
                print(line.decode("ascii").rstrip(), flush=True)
        code = p.wait()
    if code:
        raise SystemExit(f"{program} exited with status {code}")
    if program in EXPECTED:
        print(f"SHA-256 {digest.hexdigest()}")
        if digest.hexdigest() != EXPECTED[program]:
            raise SystemExit(f"Unexpected transcript for {program}")
    print(f"{program} passed in {time.monotonic() - start:.1f} s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument(
        "--no-openmp", action="store_true", help="compile for serial execution"
    )
    menu = parser.add_mutually_exclusive_group()
    menu.add_argument("--both", action="store_true", help="also run the slower search")
    menu.add_argument(
        "--test-only", action="store_true", help="skip the exhaustive runs"
    )
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    with tempfile.TemporaryDirectory(prefix="cubic-") as tmp:

        def execute(name):
            run(name, Path(tmp), args.threads, not args.no_openmp)

        execute("probe")
        if not args.test_only:
            execute("verify")
        if args.both:
            execute("enumerate")
