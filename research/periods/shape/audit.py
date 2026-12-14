"""Audit the leading steps and the optional direct census of gap lists."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
HASH = "87f3a1b5e2f8e27520abbd1c7300c70e996584d0d177d5e95a3218f833eeb61a"


def check(value, detail):
    if not value:
        raise ValueError(detail)


def counts():
    data = (PARENT / "results.tsv").read_bytes().replace(b"\r\n", b"\n")
    check(sha256(data).hexdigest() == HASH, "Unexpected results.tsv")
    return [1] + [int(line.split()[1]) for line in data.decode().splitlines()[1:]]


def starts(a):
    new = [[0] * len(a) for _ in range(4)]
    checks = []
    rows = (HERE / "starts.tsv").read_text().splitlines()
    check(len(rows) == len(a) + 1, "Wrong number of rows")
    for n, row in enumerate(rows[1:]):
        k, two, three, c, h, z = row.split()
        check(int(k) == n, f"Invalid index {n}")
        if n % 2:
            new[1][n] = a[n // 2]
        new[2][n] = int(two)
        new[3][n] = int(three)
        if 3 * n + 2 < len(a):
            check(int(c) == a[n], f"Bad count at {n}")
            checks.append((int(c), int(h), int(z)))
        else:
            check((c, h, z) == ("-", "-", "-"), f"Unspecified columns at {n}")
        check(
            0 <= int(two) <= a[n] and 0 <= int(three) <= a[n],
            f"Bad start counts at {n}",
        )
    return new, checks


def direct(a, new, checks, limit):
    # Generate each list by its tail. The first free gap has slope one.
    # Copying j gaps copies the sum of their slopes.
    total = [0] * (limit + 1)
    birth = [[0] * (limit + 1) for _ in range(4)]
    moments = [[0] * 3 for _ in range(limit + 1)]

    def visit(m, gaps, slopes, first, s):
        total[m] += 1
        moments[m][0] += 1
        moments[m][1] += s
        moments[m][2] += len(gaps)
        slope = sum(slopes)
        if 1 <= slope <= 3 and first:
            birth[slope][m] += 1
        s += (-1) ** m
        for p in range(m + 1, limit - m + 1):
            visit(m + p, (p,) + gaps, (1,) + (0,) * len(gaps), p == m + 1, s)
        p = q = 0
        for v, w in zip(gaps, slopes):
            p += v
            q += w
            if m + p > limit:
                break
            if p == gaps[0] or p % gaps[0]:
                visit(m + p, (p,) + gaps, (q,) + slopes, first, s)

    visit(0, (), (), False, 0)
    check(total == a[: limit + 1], "Direct counts disagree")
    check([tuple(t) for t in moments] == checks[: limit + 1], "Direct moments disagree")
    for d in range(1, 4):
        check(new[d][: limit + 1] == birth[d], f"Direct starts disagree for step {d}")
    print(f"All {sum(total):,} lists through length {limit} passed.")


def gap(v, k):
    return v[k] - v[k - 1] - v[k - 12] + v[k - 13]


def compare(a, new):
    lines = [v[:] for v in new]
    for d in range(1, 4):
        for n in range(d, len(a)):
            lines[d][n] += lines[d][n - d]
    lead = []
    tail = []
    for k in range(1, len(a)):
        check(sum(v[k] for v in lines) <= a[k], f"Too many lines at {k}")
        if k < 14:
            continue
        n = k - 13
        w = a[(k - 1) // 4]
        x = a[n // 2 + 6] - a[n // 2] if n % 2 == 0 else 0
        y = sum((-1) ** i * new[2][k - i] for i in range(12))
        z = sum(new[3][k - i] - new[3][k - 1 - i] for i in range(0, 12, 3))
        check([x, y, z] == [gap(v, k) for v in lines[1:]], f"Bad telescope at {k}")
        r = gap(a, k) - x - y
        lead.append((Fraction(x + y, w), n))
        if n >= 4:
            tail.append((Fraction(r, w), n))
        check(
            4 * w < 5 * (x + y) and (n < 4 or -4 * w <= 5 * r), f"Bad estimate at {n}"
        )
        check(gap(a, k) > 0, f"Bad gap at {n}")
    for name, results in (("leading", lead), ("tail", tail)):
        v, n = min(results)
        print(
            f"Checked {len(results):,} {name} ratios. The minimum {v} occurs first at n={n}."
        )
    return lines


def census(path, a, checks, lines):
    seen = (-1, -1)
    totals = defaultdict(lambda: [0] * 3)
    with path.open() as f:
        check(
            next(f).split() == "n h count charge square absolute".split(),
            "Bad census header",
        )
        for row in f:
            n, h, c, b, q, d = map(int, row.split())
            check(
                (n, h) > seen and 0 <= h <= n < len(a) and c > 0,
                f"Invalid census entry at {n, h}",
            )
            check(
                abs(b) <= d <= h * c
                and d <= q <= d * h
                and b * b <= d * d <= c * q
                and (b - d) % 2 == (d - q) % 2 == (q - c * h) % 2 == 0,
                f"Impossible moments at {n, h}",
            )
            seen = (n, h)
            totals[n][0] += c
            totals[n][1] += b
            totals[n][2] += c * h
    end = seen[0]
    check(0 <= end <= 1024, "Unexpected last census length")
    for n in range(end + 1):
        c, b, h = totals[n]
        check(c == a[n], f"Census count failed at {n}")
        if n < len(checks):
            check((c, b, h) == checks[n], f"Census sums failed at {n}")
    print(
        f"Checked the census through length {end}, including {min(len(checks), end + 1)} rows of moments."
    )
    if end >= 32:
        for n in (2**j for j in range(5, end.bit_length())):
            h = totals[n][1]
            print(f"n={n} proper charge {h}, count {a[n]}, forced {a[n] - lines[1][n]}")


def regenerate():
    with TemporaryDirectory(prefix="marked-steps-") as d:
        prog = Path(d) / "starts"
        run(
            [
                "c++",
                "-std=c++20",
                "-O3",
                "-fsanitize=signed-integer-overflow",
                "-fno-sanitize-recover=all",
                HERE / "starts.cpp",
                "-o",
                prog,
            ],
            check=True,
        )
        data = run([prog, "2048"], capture_output=True, check=True, text=True).stdout
        check(data == (HERE / "starts.tsv").read_text(), "Regeneration disagrees")
        print("Rebuilt starts.tsv from the marked recurrence.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--census", type=Path)
    parser.add_argument("--direct", type=int, default=72)
    args = parser.parse_args()
    if args.regenerate:
        regenerate()
    a = counts()
    new, checks = starts(a)
    if not 0 <= args.direct < len(checks):
        raise SystemExit("Direct limit must be from 0 through 682.")
    direct(a, new, checks, args.direct)
    lines = compare(a, new)
    if args.census:
        census(args.census, a, checks, lines)
