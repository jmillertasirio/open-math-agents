"""Check the compact border-set implementation, including its intermediate values."""

from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(PARENT / "shape"))

import audit as shape  # noqa: E402
from crosscheck import direct, test_counts  # noqa: E402
from generate import Spectrum  # noqa: E402

LIMIT = 8192
HASH = "5ce65795b93e8f0ff0c7a8afd27a0971377b7b86e5bddb0c3c0e840ba68c84fa"
STARTS = "557c964dacf4115eb535d7456d1a63c59c64f9328d9b2771b5725f040131c004"
PREFIX = "87f3a1b5e2f8e27520abbd1c7300c70e996584d0d177d5e95a3218f833eeb61a"
CENSUS = "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167"


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def read(path, expected=None):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if expected is not None:
        require(sha256(data).hexdigest() == expected, path, "digest")
    return data


def table(path, start_file, size, recorded):
    data = read(path, HASH if recorded else None)
    ref = read(PARENT / "results.tsv", PREFIX)
    require(
        data.startswith(ref) if size >= 2048 else ref.startswith(data),
        "previous results",
    )
    test_counts(path, Spectrum(269), 269, None)
    a = [1] + [int(line.split()[1]) for line in data.splitlines()[1:]]
    require(len(a) == size + 1, "wrong length")
    steps = [[0] * (size + 1) for _ in range(4)]
    rows = read(start_file, STARTS if recorded else None).decode().splitlines()
    earlier = read(PARENT / "shape" / "starts.tsv").decode().splitlines()
    require(len(rows) == size + 2 and rows[0] == earlier[0], "starts layout")
    moments = []
    for n, line in enumerate(rows[1:]):
        cells = line.split()
        i, two, three, c, s, h = cells
        require(int(i) == n, "index", n)
        if n <= 2048:
            old = earlier[n + 1].split()
            used = 6 if 3 * n + 2 <= 2048 and 2 * n <= size else 3
            require(cells[:used] == old[:used], "first starts", n)
        steps[1][n] = a[n // 2] if n % 2 else 0
        steps[2][n], steps[3][n] = int(two), int(three)
        require(0 <= int(two) <= a[n] and 0 <= int(three) <= a[n], "birth counts", n)
        if 2 * n <= size:
            require(int(c) == a[n] and abs(int(s)) <= int(h) <= n * a[n], "moments", n)
            moments.append((int(c), int(s), int(h)))
        else:
            require(c == s == h == "-", "moments range", n)
    lines = shape.compare(a, steps)
    reference = PARENT / "shape" / "census.tsv"
    read(reference, CENSUS)
    if size >= 1024:
        shape.census(reference, a, moments, lines)


def expected_states(size):
    # Enumerate by growing a strictly smaller suffix budget.
    def visit(bound, marks):
        b, c = (marks + (0, 0))[:2]
        for m in range(2 * b + 1, bound + 1):
            yield (m, marks)
        for x in range(b + c + 1, (bound - 2) // 3 + 1):
            yield from visit((bound + x) // 2, (x,) + marks)

    return set(visit(size, ()))


def audit_states(exe, size, jobs):
    def states(mode, threads):
        env = dict(os.environ, OMP_NUM_THREADS=str(threads))
        return run(
            [exe, str(size), "--states", *mode],
            env=env,
            check=True,
            stdout=PIPE,
            stderr=PIPE,
        ).stdout

    example = states([], jobs)
    require(example == states(["--dense"], 1), "blocked and dense states differ")
    expected = expected_states(size)
    total = len(expected)
    masks = {m: direct(m) for m in range(1, 19)}
    naive = Spectrum(size)
    brute = 0
    for line in example.splitlines():
        m, x, *b = map(int, line.split())
        expected.remove((m, tuple(b)))
        price = m
        for mark in b:
            price = 2 * price - mark
        require(price <= size and m > 2 * (b[0] if b else 0), "budget", m, b)
        mask = sum(1 << i for i in b)
        require(x == naive.get(m, mask), "reference recurrence", m, b)
        if m in masks:
            require(x == sum(v & mask == mask for v in masks[m]), "direct words", m, b)
            brute += 1
    require(not expected, "missing states", len(expected))
    print(
        f"All {total:,} intermediate counts at N={size} agree with the independent recurrence."
    )
    print(
        f"{brute:,} of these also agree with exhaustive binary words through length 18."
    )


def execute(work, args):
    program = work / "compact"
    options = [
        "-std=c++20",
        "-O3",
        "-fopenmp",
        "-Wall",
        "-Wextra",
        "-Wconversion",
        "-Wshadow",
    ]
    if args.sanitize:
        options += [
            "-D_GLIBCXX_ASSERTIONS",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
        ]
    run(["g++", *options, HERE / "compact.cpp", "-o", program], check=True)
    audit_states(program, 269, args.jobs)
    lengths = list(range(1, 63)) + [89, 127, 128, 129, 269, 387, 512, args.limit]
    for n in lengths:
        a = work / "counts.tsv"
        b = work / "starts.tsv"
        c = work / "marks.txt"
        env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
        with a.open("wb") as f:
            run(
                [program, str(n), "--shape", b, "--borders", c],
                stdout=f,
                stderr=PIPE,
                env=env,
                check=True,
            )
        if n <= 2048:
            ref = read(PARENT / "results.tsv", PREFIX)
        else:
            ref = read(HERE / "results.tsv", HASH)
        require(a.read_bytes().splitlines() == ref.splitlines()[: n + 1], "prefix", n)
        if n == args.limit:
            table(a, b, n, n == LIMIT)
        if n == 269:
            ref = Spectrum(n)
            count = 0
            for m, line in enumerate(c.read_text().splitlines()):
                i, *values = map(int, line.split())
                require(
                    i == m and values == [ref.get(m, 1 << j) for j in range(m + 1)],
                    "marks",
                    m,
                )
                count += len(values)
            require(count == 9180, "number of marks")
            print(f"All {count:,} one-mark counts through length 134 agree.")
    print(f"All {len(lengths)} tested sizes passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--limit", type=int, default=2048)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--only-files", action="store_true")
    args = parser.parse_args()
    if not 512 <= args.limit <= LIMIT or args.jobs < 1:
        parser.error("use at least one job and a limit from 512 to 8192")
    table(HERE / "results.tsv", HERE / "starts.tsv", LIMIT, True)
    if not args.only_files:
        with TemporaryDirectory(prefix="border-states-") as temp:
            execute(Path(temp), args)
