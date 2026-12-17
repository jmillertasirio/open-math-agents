"""Build and run the two digit searches for the four-rotation obstruction."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "forward": "82857b5f30416a09a405a9b2c7f04bfe25dac535ec1400737d6e432410cc95e7",
    "backward": "865bd88fe22584a1b11a9efaa3c854d2217f03bb51037faf17fef8eff5699331",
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
        ],
        check=True,
    )
    digest = hashlib.sha256()
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    with subprocess.Popen([exe], env=env, stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            digest.update(line)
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
    with tempfile.TemporaryDirectory(prefix="rotation-") as tmp:

        def execute(name):
            run(name, Path(tmp), args.threads, not args.no_openmp)

        execute("probe")
        if not args.test_only:
            execute("forward")
        if args.both:
            execute("backward")
