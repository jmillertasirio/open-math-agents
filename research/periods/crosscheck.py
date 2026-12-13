"""Test the experimental program against direct enumeration and the generator."""

import argparse
import csv
from pathlib import Path
import subprocess
import tempfile

from generate import Spectrum, table

HERE = Path(__file__).resolve().parent


def ensure(condition, where):
    if not condition:
        raise ValueError(f"check failed at {where}")


def direct(n):
    """Enumerate words independently. A border matches the low and high bits."""
    words = set()
    masks = [(1 << i) - 1 for i in range(n + 1)]
    for word in range(1 << n):
        borders = sum(1 << i for i, mask in enumerate(masks)
                      if word & mask == word >> (n - i))
        words.add(borders)
    return words


def test_marks(program, limit, spectrum):
    data = subprocess.check_output([program, str(limit), "--marks"], text=True)
    got = {}
    for line in data.splitlines():
        n, i, j, count = map(int, line.split())
        got[n, i, j] = count
    checks = 0
    for n in range(limit + 1):
        words = direct(n)
        ensure(len(words) == spectrum.get(n), (n, "base"))
        for j in range(n + 1):
            for i in range(j + 1):
                b = (1 << i) | (1 << j)
                count = sum(w & b == b for w in words)
                ensure(count == spectrum.get(n, b) == got[n, i, j], (n, i, j))
                checks += 1
    ensure(len(got) == checks, "mark count")
    print(f"Direct enumeration through length {limit} agrees for all {checks} pairs of marks.")


def test_counts(file, spectrum, limit, reference):
    A, D, R = [1], [0], [0]
    minimum = [None] * 3
    last = [0] * 3
    with file.open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            k = int(row["k"])
            ensure(k == len(A), (k, "index"))
            for seq, name in zip((A, D, R), ("a", "D", "R")):
                seq.append(int(row[name]))
            ensure(A[k] > 0 and D[k] + R[k] == A[k], (k, "bands"))
            ensure(A[k] - A[k-1] == int(row["delta"]), (k, "delta"))
            if k <= limit:
                ensure(A[k] == spectrum.get(k), (k, "Python count"))
                small = sum(spectrum.weights[k // 2 // d] * spectrum.get(d + k % d, 1 << (k % d))
                            for d in range(1, k // 6 + 1))
                ensure(R[k] == small, (k, "Python small band"))
            if k < 14:
                continue

            def gap(values):
                return values[k] - values[k-1] - values[k-12] + values[k-13]

            unit = A[(k-1) // 4]
            last = [gap(A), 2 * gap(D) - unit, 2 * gap(R) + unit]
            ensure(last == [int(row[t]) for t in ("gap", "H1_slack", "H2_slack")], (k, "gaps"))
            ensure(last[0] > 0 and last[1] > 0 and last[2] >= 0, (k, last))
            for i, x in enumerate(last):
                value = (x, k-13)
                minimum[i] = value if minimum[i] is None else min(value, minimum[i])
    ensure(len(A) > limit, "missing rows")
    slot, offsets = table(spectrum.rows)
    for b in spectrum.rows:
        d = len(offsets)
        ensure(slot[(b // d + offsets[b % d]) % len(slot)] == b, (b, "index"))
    print(f"Integer recurrence agrees through {limit}. Last count a({len(A)-1}) = {A[-1]}.")
    print(f"Checked n from 1 to {len(A)-14}. Minimum (value, n) for gap, H1 and H2 = {minimum}.")
    print(f"Last differences (gap, H1, H2) = {last}.")
    if reference:
        points = [tuple(map(int, x.split())) for x in reference.read_text().splitlines()
                  if x.strip() and not x.lstrip().startswith("#")]
        n = min(len(A) - 1, 654)
        ensure([(i, v) for i, v in points if 1 <= i <= n] == list(enumerate(A[1:n+1], 1)),
               "OEIS reference table")
        print(f"OEIS comparison passed for all {n} initial counts.")


def run(args):
    with tempfile.TemporaryDirectory(prefix="period-tests-") as tmp:
        exe = Path(tmp) / "count"
        command = ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Wshadow", "-Wconversion"]
        subprocess.run(command + [str(HERE / "count.cpp"), "-o", exe], check=True)
        spectrum = Spectrum(args.limit)
        test_marks(exe, args.direct, spectrum)
        data = Path(tmp) / "counts.tsv"
        with data.open("wb") as stream:
            subprocess.run([exe, str(args.limit)], stdout=stream, check=True)
        if args.results:
            ensure(args.results.read_bytes().startswith(data.read_bytes()), "C++ prefix")
        test_counts(args.results or data, spectrum, args.limit, args.oeis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=269, help="Compare Python and C++ to this length")
    parser.add_argument("--direct", type=int, default=17, help="Exhaustive binary word length")
    parser.add_argument("--results", type=Path, help="Also check a longer C++ output file")
    parser.add_argument("--oeis", type=Path, help="Optional local copy of b005434.txt")
    args = parser.parse_args()
    if args.limit < 14 or not 1 <= args.direct <= min(24, args.limit):
        parser.error("need limit ≥ 14 and direct between 1 and min(24, limit)")
    run(args)
