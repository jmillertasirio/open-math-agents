"""Independent tests of the signed border recurrence. Use Python 3.11 or later."""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
import os

from verify import (
    CENSUS,
    HASH,
    HERE,
    PARENT,
    STARTS,
    Spectrum,
    direct,
    expected_states,
    read,
    require,
)

LIMIT = 7680
DIGEST = "ef4f634fa5c91494ab7e7d7fbfa21150ee9d208a3413659458d72314e47b2a10"


def check_rows(path, size, canonical=False):
    data = read(path, DIGEST if canonical else None).decode().splitlines()
    require(
        len(data) == size + 2
        and data[0].split() == "n a full proper height h_full square".split(),
        "shape",
    )
    rows = [line.split() for line in data[1:]]
    counts = [1] + [
        int(row.split()[1]) for row in read(HERE / "results.tsv", HASH).splitlines()[1:]
    ]
    initial = read(HERE / "starts.tsv", STARTS).decode().splitlines()[1:]
    ref = read(HERE / "charge.tsv", DIGEST).decode().splitlines()[1:]
    for m, row in enumerate(rows):
        i, c, s, h = map(int, row[:4])
        require(i == m and c == counts[m] and s == h + (-1) ** m * c, "full", m)
        require(abs(s) <= (m + 1) * c and abs(h) <= m * c, "range", m)
        k = 7 if 2 * m <= size else 4
        require(row[:k] == ref[m].split()[:k], "reference", m)
        if 2 * m <= size:
            r, t, q = map(int, row[4:])
            require(
                0 <= r <= m * c
                and abs(t) <= (m + 1) * r
                and s * s <= q * c
                and q <= (m + 1) * (r + c),
                "moments",
                m,
            )
            require(r == int(initial[m].split()[5]), "height", m)
        else:
            require(row[4:] == ["-"] * 3, "moment cutoff", m)
        if 2 * m < len(initial):
            require(h == int(initial[m].split()[4]), "proper by unweighted marks", m)
    end = min(1024, size // 2)
    sums = [[0] * 6 for _ in range(end + 1)]
    for line in read(PARENT / "shape" / "census.tsv", CENSUS).splitlines()[1:]:
        i, h, c, s, q, _ = map(int, line.split())
        if i > end:
            continue
        e = (-1) ** i
        z = s + c * e
        delta = [c, z, s, h * c, h * z, q + 2 * e * s + c]
        for j, x in enumerate(delta):
            sums[i][j] += x
    for m, row in enumerate(sums):
        require(row == list(map(int, rows[m][1:])), "gap-list census", m)
    print(
        f"Counts match through {size:,}, proper signs through {min(size, (len(initial) - 1) // 2):,}, census moments through {end:,}."
    )


def marked_sum(ref, m, mask):
    return sum((-1) ** j * ref.get(m, mask | (1 << j)) for j in range(m + 1))


def test_states(exe, jobs, size):
    def run_table(threads, extra):
        env = dict(os.environ, OMP_NUM_THREADS=str(threads))
        return run(
            [exe, str(size), "--states", *extra],
            env=env,
            check=True,
            stdout=PIPE,
            stderr=PIPE,
        ).stdout

    data = run_table(jobs, [])
    require(data == run_table(1, ["--dense"]), "dense and blocked")
    expected = expected_states(size)
    total = len(expected)
    brute = {m: direct(m) for m in range(1, 19)}
    ref = Spectrum(size)
    count = 0
    for line in data.splitlines():
        m, c, s, *marks = map(int, line.split())
        expected.remove((m, tuple(marks)))
        mask = sum(1 << j for j in marks)
        require(
            c == ref.get(m, mask) and s == marked_sum(ref, m, mask),
            "sum over marks",
            m,
            marks,
        )
        if m in brute:
            words = [a for a in brute[m] if a & mask == mask]
            subtotal = sum(
                sum((-1) ** j for j in range(m + 1) if a & (1 << j)) for a in words
            )
            require(len(words) == c and subtotal == s, "binary words", m, marks)
            count += 1
    require(not expected, "missing states", len(expected))
    print(
        f"All {total:,} count and sign pairs for N={size} match the Python recurrence with one extra mark."
    )
    print(f"{count:,} of these also match exhaustive enumeration through length 18.")


def test_borders(path, size):
    ref = Spectrum(size)
    data = path.read_text().splitlines()
    require(len(data) == size // 2 + 1, "number of rows")
    total = 0
    for m, line in enumerate(data):
        i, *v = map(int, line.split())
        require(i == m and len(v) == 2 * (m + 1), "one-mark layout")
        for j in range(m + 1):
            mask = 1 << j
            require(
                v[2 * j] == ref.get(m, mask)
                and v[2 * j + 1] == marked_sum(ref, m, mask),
                "single mark",
                m,
                j,
            )
            total += 1
    print(f"All {total:,} one-mark pairs through length {size // 2} agree.")


def compare_marks(ordinary, weighted):
    """Check every shared single-mark count and the corresponding sign moments."""
    ref = read(HERE / "charge.tsv", DIGEST).splitlines()[1:]
    total = 0
    with ordinary.open("rb") as a, weighted.open("rb") as b:
        for m in range(LIMIT // 2 + 1):
            row = a.readline().split()
            values = b.readline().split()
            require(
                len(row) == m + 2 and len(values) == 2 * m + 3,
                "layout",
                m,
            )
            require(
                int(values[0]) == m and values[0] == row[0] and values[1::2] == row[1:],
                "single-mark counts",
                m,
            )
            counts = list(map(int, values[1::2]))
            signs = list(map(int, values[2::2]))
            _, count, charge, proper, height, first, square = map(int, ref[m].split())
            require(
                counts[0] == counts[-1] == count
                and signs[0] == signs[-1] == charge
                and sum(counts) == count + height
                and sum(signs) == charge + first
                and sum(counts[::2]) - sum(counts[1::2]) == proper + (-1) ** m * count
                and sum(signs[::2]) - sum(signs[1::2]) == square,
                "single-mark moments",
                m,
            )
            total += m + 1
        require(not b.readline(), "extra rows")
    print(f"All {total:,} shared one-mark counts and the corresponding moments agree.")


def execute(work, args):
    exe = work / "weighted"
    options = [
        "-std=c++20",
        "-O3",
        "-fopenmp",
        "-Wall",
        "-Wshadow",
        "-Wextra",
        "-Wconversion",
    ]
    if args.sanitize:
        options += [
            "-D_GLIBCXX_ASSERTIONS",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
        ]
    run(["g++", *options, HERE / "weighted.cpp", "-o", exe], check=True)
    size = 201
    test_states(exe, args.jobs, size)
    levels = list(range(1, 63)) + [89, 113, 128, 129, size, 269, 390, 512, args.limit]
    ref = read(HERE / "charge.tsv", DIGEST).splitlines()[1:]
    profile, marked = work / "charge.tsv", work / "single.txt"
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    for n in levels:
        with profile.open("wb") as out:
            run(
                [exe, str(n), "--borders", marked],
                env=env,
                check=True,
                stdout=out,
                stderr=PIPE,
            )
        data = profile.read_bytes().splitlines()[1:]
        require(len(data) == n + 1, "size", n)
        for j, row in enumerate(data):
            k = 7 if 2 * j <= n else 4
            require(row.split()[:k] == ref[j].split()[:k], "prefix", n, j)
        if n == size:
            test_borders(marked, n)
        if n == args.limit:
            check_rows(profile, n, n == LIMIT)
    print(f"All {len(levels)} tested sizes passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--limit", type=int, default=1024)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--only-files", action="store_true")
    parser.add_argument(
        "--compare-marks",
        nargs=2,
        type=Path,
        metavar=("ORDINARY", "WEIGHTED"),
        help="compare --borders files from compact 8192 and weighted 7680",
    )
    args = parser.parse_args()
    if not 512 <= args.limit <= LIMIT or args.jobs < 1:
        parser.error("use at least one job and a limit from 512 to 7680")
    check_rows(HERE / "charge.tsv", LIMIT, True)
    if args.compare_marks:
        compare_marks(*args.compare_marks)
    if not args.only_files:
        with TemporaryDirectory(prefix="signed-states-") as temp:
            execute(Path(temp), args)
