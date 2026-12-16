"""Audit the infinite pattern using individual cycles modulo 1 through 10000."""

import re
from functools import cache
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
E0 = 23220858987642605439239390 * 179 * 109 * 3952512471860852939026064197
R = 10000


def cycle(start, size, update):
    seen = {}
    values = []
    x = start % size
    while x not in seen:
        seen[x] = len(values)
        values.append(x)
        x = update(x) % size
    if len(values) > size:
        raise ValueError("Failed finite-state bound")
    return values, seen[x], len(values) - seen[x]


def at_least_start(values, start, period, n):
    return values[start + (n - start) % period]


@cache
def exponent(period):
    # For n = R + b R!, the same cycle position occurs for every b.
    values, start, length = cycle(E0, period, lambda x: x * (1 + 180 * (x - 1)))
    if not 0 < length <= period <= R:
        raise ValueError("Index period too long")
    return at_least_start(values, start, length, R)


def representative(i):
    values, start, period = cycle(1, i, lambda x: 3 * x)
    return at_least_start(values, start, period, exponent(period))


def initial_checks():
    def divisors(n):
        return [i for i in range(1, n + 1) if n % i == 0]

    for a, b in ((16, 104), (4, 6), (12, 42)):
        sums = 1
        for x in divisors(b):
            sums |= sums << x
        if sums & ((1 << (b + 1)) - 1) != (1 << (b + 1)) - 1:
            raise ValueError(f"Replacement {b} fails")
        if sum(divisors(a)) > sum(divisors(b)):
            raise ValueError("Divisor sum decreased")


def sample():
    s = (HERE / "ExampleResidue.lean").read_text()
    return int(re.search(r"def sample : ℕ :=\s*(0x[0-9a-f]+)", s)[1], 16)


def stored(name):
    s = (HERE / "PatternChecks.lean").read_text()
    body = re.search(r"def " + name + r" : List ℕ :=\s*\[([0-9,\s]+)\]", s)[1]
    return [int(i) for i in body.split(",")]


def verify():
    initial_checks()
    m = sample()
    for offset, a, b, factor in ((-1, 16, 104, 8), (1, 4, 6, 2), (-3, 12, 42, 6)):
        if (m + offset) % factor or gcd((m + offset) // factor, a * b) != 1:
            raise ValueError("A product exchange would fail")
    q = (m - 1) * (5 * m - 2)
    if (
        q % 24 != 8
        or q - 2 != m * (5 * m - 7)
        or q - 14 != (m + 1) * (5 * m - 12)
        or q - 26 != (m - 3) * (5 * m + 8)
    ):
        raise ValueError("Unexpected target")
    if (5 * m - 2) % 13 or (5 * m - 7) % 2 or (5 * m - 12) % 3 or (5 * m + 8) % 7:
        raise ValueError("A multiplier is not integral")
    divisors = {x: [] for x in range(-264, 215)}
    for i in range(1, R + 1):
        y = representative(i)
        if m % i != y:
            raise ValueError(f"Residue differs modulo {i}")
        rem = (y - 1) * (5 * y - 2) % i
        for x in range((264 - rem) % i - 264, 215, i):
            divisors[x].append(i)

    def missing(d):
        # Find the first threshold t where the sum of all divisors <= t is too small.
        s = 0
        for j in divisors[d]:
            if j > s + 1:
                return s + 1
            s += j
        return 0 if s >= R else s + 1

    holes = [missing(d) for d in range(-26, 24)]
    if holes != stored("holes") or [j - 26 for j, t in enumerate(holes) if not t] != [
        -26,
        -14,
        -2,
        0,
    ]:
        raise ValueError("Local pattern does not match")
    print(f"All {R} moduli and the 50 local positions agree.")
    for name, d, gap in (("before", -26, 240), ("merge", -14, 14), ("beyond", 0, 196)):
        row = []
        for delta in range(1, gap):
            u, v = missing(d + delta), missing(d + 2 - delta)
            if not (u or v):
                raise ValueError(f"No obstruction at {name} step {delta}")
            row.append(2 * u if u and (not v or u <= v) else 2 * v + 1)
        if row != stored(name):
            raise ValueError(f"Wrong codes in {name}")
        print(f"At Q{d:+}, rejected every distance from 1 through {gap - 1}.")


if __name__ == "__main__":
    verify()
