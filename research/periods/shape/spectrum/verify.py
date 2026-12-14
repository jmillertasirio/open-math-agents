"""Check the two step calculations and measure the four-term differences."""

import argparse
import hashlib
import os
import subprocess
import tempfile
from fractions import Fraction
from itertools import accumulate, islice
from pathlib import Path

from weights import SHAPE, check

HERE = Path(__file__).resolve().parent
COMPACT = SHAPE.parent / "compact"
D = 31
N = 8192
SHORT = 1024
AGES = "e2cbebe0718cdd20720da7d03d6b119815111e23555d7b15a8b0b9961baaeb30"
ALL = "72a108e97a1fa05ca418856325623436a6554c3020ecf8fbf928de873611b4e7"
SPECTRUM = "bcfca24b6c0398e5e275c1b5e307e4e64fde4b25f8d594fb30c82f30057dc9c5"


def checksum(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inputs():
    ordered, separate = check()
    lines = [
        " ".join(map(str, (d, len(w), n, *w)))
        for d, row in enumerate(separate)
        for w, n in sorted(row.items())
    ]
    assert (HERE / "independent.txt").read_text().splitlines() == lines
    size = sum(map(len, ordered))
    assert (size, len(lines)) == (2453, 214)
    print(f"{len(lines)} independent profiles agree with {size} ordered profiles.")
    return "".join(
        " ".join(map(str, (d, len(w), n, *w))) + "\n"
        for d, row in enumerate(ordered)
        for w, n in sorted(row.items())
    )


def read_table(path, n):
    table = [[0] * (D + 1)]
    with path.open() as f:
        assert next(f).split() == ["k", *(f"T{i}" for i in range(1, D + 1))]
        for k, line in enumerate(f, 1):
            m, *v = map(int, line.split())
            assert m == k and len(v) == D and min(v) >= 0
            table.append([0, *v])
    assert len(table) == n + 1
    return table


def differences(table, a):
    def gap(x, k):
        return x[k] - x[k - 1] - x[k - 12] + x[k - 13]

    b = [a[max(0, (k - 1) // 4)] for k in range(N + 1)]
    ratios = [(Fraction(gap(a, k), b[k]), k) for k in range(14, N + 1)]
    assert min(ratios) == (Fraction(7890, 7729), 280)
    assert max(ratios) == (Fraction(548, 155), 89)
    assert all(r < Fraction(548, 155) for r, k in ratios if k != 89)
    assert min(gap(a, k) * 48 - 49 * b[k] for k in range(14, N + 1)) == -1
    assert all(48 * gap(a, k) > 49 * b[k] for k in range(14, N + 1) if k != 280)
    print("Minimum and maximum ratios", min(ratios), max(ratios))
    groups = [
        ("1+2", [1, 2]),
        ("3", [3]),
        ("4", [4]),
        ("5", [5]),
        ("4+5", [4, 5]),
        ("6+", [*range(6, D + 1), 0]),
        ("9+", [*range(9, D + 1), 0]),
        ("32+", [0]),
        ("all", range(D + 1)),
    ]
    rows = ["steps\tlower_millionths\targmin\tupper_millionths\targmax"]
    for name, cols in groups:
        x = [sum(row[j] for j in cols) for row in table]
        y = [(Fraction(gap(x, i), b[i]), i) for i in range(4096, N + 1)]
        lo, u = min(y)
        hi, v = max(y)
        floor = (lo * 10**6) // 1
        ceil = -((-hi * 10**6) // 1)
        rows.append(f"{name}\t{floor}\t{u}\t{ceil}\t{v}")
    return "\n".join(rows) + "\n"


def full(path):
    assert checksum(path) == SPECTRUM
    table = read_table(path, N)
    a = [1]
    with (COMPACT / "results.tsv").open() as f:
        next(f)
        for k, line in enumerate(f, 1):
            m, v = map(int, line.split()[:2])
            assert m == k
            a.append(v)
    assert len(a) == N + 1
    prefix = list(accumulate(a))
    with (COMPACT / "starts.tsv").open() as f:
        next(f)
        next(f)
        for k, line in enumerate(f, 1):
            m, two, three = map(int, line.split()[:3])
            assert m == k
            row = table[k]
            row[0] = a[k] - sum(row[1:])
            assert row[0] >= 0 and row[1] == prefix[(k - 1) // 2]
            for d in range(1, D + 1):
                count = row[d] - (table[k - d][d] if k >= d else 0)
                assert count >= 0
                if k < d:
                    assert count == 0
                if d in (2, 3):
                    assert count == (two if d == 2 else three)
    assert k == N
    assert differences(table, a) == (HERE / "extrema.tsv").read_text()
    print("Checked all 8192 rows, steps 1 to 3 and the extrema.")
    return table


def direct(path):
    # Walk actual lists without first restricting to progression starts.
    from check import lists

    limit = 96
    values = [[0] * (m + 1) for m in range(limit + 1)]
    for m, _, d, _ in lists(limit):
        values[m][d] += 1
    with path.open() as f:
        for m in range(2, limit + 1):
            k, *row = map(int, next(f).split())
            assert k == m and row == values[m][2:]
    print("All step counts agree with direct enumeration through 96.")


def short(table, ages, steps):
    assert checksum(ages) == AGES and checksum(steps) == ALL
    direct(steps)
    total = 0
    cells = 0
    with steps.open() as f:
        for m, line in enumerate(f, 2):
            k, *values = map(int, line.split())
            assert m == k and len(values) == m - 1 and min(values) >= 0
            row = table[k]
            assert (values + [0] * D)[: D - 1] == row[2:]
            assert sum(values[D - 1 :]) == row[0]
            total += sum(values)
            cells += len(values)
    assert (m, total, cells) == (SHORT, 189308663117, 523776)
    print(
        f"Checked all {cells} forced step counts against the grouped rows and the age file against its digest."
    )


def rebuild(table, profiles, sanitize, large):
    opts = ["-std=c++20", "-O2" if sanitize else "-O3", "-fopenmp"]
    if sanitize:
        opts += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    env = os.environ.copy()
    env.setdefault("OMP_NUM_THREADS", "4")
    run = subprocess.run
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for src in ("Spectrum", "Starts"):
            run(["g++", *opts, HERE / (src + ".cpp"), "-o", root / src], check=True)
        with (root / "ages").open("w") as out:
            run([root / "Starts", str(SHORT), root / "steps"], check=True, stdout=out)
        short(table, root / "ages", root / "steps")
        for k in [32, 128, SHORT] + ([N] if large else []):
            with (root / "trial").open("w") as out:
                run(
                    [root / "Spectrum", str(k)],
                    check=True,
                    input=profiles,
                    text=True,
                    stdout=out,
                    env=env,
                )
            with (HERE / "steps.tsv").open() as f:
                assert (root / "trial").read_text() == "".join(islice(f, k + 1))
            print("Regenerated the first", k, "rows.")


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ages", type=Path)
    parser.add_argument("--steps", type=Path)
    parser.add_argument("--rebuild", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--large", action="store_true", help="rebuild through 8192")
    args = parser.parse_args()
    profiles = inputs()
    table = full(HERE / "steps.tsv")
    if args.ages or args.steps:
        if not (args.ages and args.steps):
            parser.error("Provide both --ages and --steps")
        short(table, args.ages, args.steps)
    if args.rebuild or args.sanitize or args.large:
        rebuild(table, profiles, args.sanitize, args.large)


if __name__ == "__main__":
    main()
