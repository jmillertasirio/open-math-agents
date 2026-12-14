"""Recompute the finite sign bounds or inspect saved results using Python 3.11+."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run, PIPE
from sys import executable
from tempfile import TemporaryDirectory

from step2 import build, render

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
COMPACT = SHAPE.parent / "compact"
CENSUS = SHAPE / "census.tsv"
CHARGE = COMPACT / "charge.tsv"
STARTS = COMPACT / "starts.tsv"
TWO = HERE / "step2.tsv"
RESULTS = HERE / "bounds.tsv"
FILES = {
    CENSUS: "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167",
    STARTS: "557c964dacf4115eb535d7456d1a63c59c64f9328d9b2771b5725f040131c004",
    CHARGE: "ef4f634fa5c91494ab7e7d7fbfa21150ee9d208a3413659458d72314e47b2a10",
    TWO: "e08c02f1aac69eaf964dc18526160f598489079dbbbf30f3be640f9814c40b56",
    RESULTS: "d4c3a838e39385fe07af1ba833ba51662bc9db1bd376c25a5c3fd1a5f0971f6b",
}


def require(ok, *where):
    if not ok:
        raise ValueError(where)


def check_files(borders):
    for path, digest in FILES.items():
        require(sha256(path.read_bytes()).hexdigest() == digest, path.name, "checksum")
    run([executable, "-B", HERE / "constants.py"], check=True)
    prices = run([executable, "-B", HERE / "prices.py"], check=True, stdout=PIPE)
    require(prices.stdout == (HERE / "prices.tsv").read_bytes(), "error budget")
    w = CHARGE.read_bytes().splitlines()[1:]
    require(len(w) == 7681, "charge table")
    plus = minus = 0
    for n, row in enumerate(w):
        m, a, s, h = map(int, row.split()[:4])
        require(m == n and a > 0 and s - h == (-1) ** n * a, "signs", n)
        if n >= 2:
            require(0 < h < a, "proper", n)
        plus += s
        minus += a - s
        require(plus >= 0 and minus >= 0, "cumulative", n)
    two = TWO.read_bytes().splitlines()[1:]
    require(len(two) == 11521, "step-two length")
    counts = [0, 0]
    for n, row in enumerate(two):
        m, a, h = map(int, row.split())
        require(m == n and 0 <= a <= 10**18 and abs(h) <= n * a, "step-two range", n)
        require(a >= counts[n % 2], "progression", n)
        counts[n % 2] = a
    ref = STARTS.read_bytes().splitlines()[1:]
    for n, row in enumerate(ref):
        starts = int(row.split()[1])
        count = int(two[n].split()[1])
        prev = int(two[n - 2].split()[1]) if n > 1 else 0
        require(count == prev + starts, "step-two starts", n)
    if borders:
        regenerated = "".join(render(build(borders, CHARGE, STARTS))).encode()
        require(regenerated == TWO.read_bytes(), "single-mark recurrence")
        print("Rebuilt all 11,521 step-two rows.")
    data = RESULTS.read_bytes().splitlines()[1:]
    require(len(data) == 50, "octaves")
    for j, row in enumerate(data, 11):
        n, p, q, a, h, g = map(int, row.split())
        require(n == 1 << j and min(p, q, h, g) > 0 and p + q <= a, "bound", j)
        if j >= 32:
            require(min(p, q) >= 938_000, "intermediate input", j)
        if j >= 59:
            require(min(p, q) >= 1_000_000, "tail input", j)
    print(
        "All saved inputs, proper signs through 7,680 and 50 octave summaries passed.",
        flush=True,
    )


def verify(work, sanitize):
    for name in ("Audit", "Finite"):
        target = work / name
        options = [
            "g++",
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Wshadow",
            "-Wconversion",
            "-D_GLIBCXX_ASSERTIONS",
            "-frounding-math",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-fno-associative-math",
        ]
        if sanitize:
            options += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        run([*options, HERE / (name + ".cpp"), "-o", target], check=True)
        if name == "Audit":
            run([target, CHARGE, TWO], check=True)
        else:
            print("Checking the induction through 2^60.", flush=True)
            output = run([target, CENSUS, CHARGE, TWO], stdout=PIPE, check=True).stdout
            require(output == RESULTS.read_bytes(), "octave outputs differ")
            print("Regenerated all bounds through 2^60.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--only-files", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument(
        "--borders", type=Path, help="compare a weighted --borders file at 7680"
    )
    args = parser.parse_args()
    check_files(args.borders)
    if not args.only_files:
        with TemporaryDirectory(prefix="period-discrete-") as temp:
            verify(Path(temp), args.sanitize)
