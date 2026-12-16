"""Independently check Seven.lean and extract a practical summand for a requested input."""

import argparse
import ast
from functools import cache
from math import isqrt
from pathlib import Path
import random
import re

SOURCE = Path(__file__).with_name("Seven.lean").read_text()
LIMIT = 2520000
FIRST = 2672
EXCEPTIONS = [10, 15, 22, 27, 103, 114, 186, 244, 494, 619, 1154, 1854, 2671]


def read_table(name):
    rhs = (
        SOURCE.split(f"private def {name} :", 1)[1]
        .split(":=", 1)[1]
        .split("\n\n", 1)[0]
    )
    values = rhs[rhs.index("[") :].strip().replace("⟨", "(").replace("⟩", ")")
    return ast.literal_eval(values)


CORES = read_table("cores")
INDICES = list(range(int(re.search(r"List\.range (\d+)", SOURCE)[1]))) + read_table(
    "indices"
)
WINDOWS = read_table("windows")
SEEDS = read_table("seeds")
CHAINS = {
    int(r): ast.literal_eval(chain)
    for r, chain in re.findall(r"apply start n (\d+) hn hr\s+(\[[\d,()\s]+\])", SOURCE)
}


def pent(k):
    return k * (3 * k - 1) // 2


@cache
def practical_weight(p):
    """Zero for a gap among the subset sums, otherwise the full divisor sum."""
    total = 0
    if p < 1:
        return 0
    small = [k for k in range(1, isqrt(p) + 1) if p % k == 0]
    for k in small + [p // d for d in reversed(small) if d * d != p]:
        if k > total + 1:
            return 0
        total += k
    return total


def stripes():
    for a, b, c in CORES:
        m = 2**a * 3**b
        assert a >= 1 and b >= 0 and 1 <= c <= practical_weight(m) + 1
        M = m * c
        bound = c * practical_weight(m) + 1
        assert bound <= practical_weight(M) + 1
        count = min(bound, LIMIT // M + 1)
        assert 1 <= count <= 2**13
        yield M, count


def base_audit():
    """Enumerate each practical multiple directly, then mark its translates as bytes."""
    P = bytearray(LIMIT)
    for m, count in stripes():
        for p in range(m, min(LIMIT, m * count + 1), m):
            P[p] = 1
    practicals = [x for x, y in enumerate(P) if y]
    assert len(set(INDICES)) == 360 and len(CORES) == 193
    assert all(practical_weight(x) > 0 for x in practicals)
    # Each distinct sum fits one byte. Index zero must be allowed.
    sums = bytearray(LIMIT)
    for k in INDICES:
        assert k >= 0
        f = pent(k)
        for p in practicals:
            if p + f >= LIMIT:
                break
            sums[p + f] = 1
    assert sums.count(1, FIRST) == LIMIT - FIRST
    exact = {
        pent(k) + p
        for k in range(isqrt(2 * FIRST // 3) + 2)
        for p in range(1, FIRST)
        if practical_weight(p)
    }
    assert sorted(set(range(1, FIRST)) - exact) == EXCEPTIONS
    print(
        "Checked",
        len(practicals),
        "practical summands and",
        LIMIT - FIRST,
        "consecutive targets.",
    )
    print("The only positive exceptions below", LIMIT, "are", EXCEPTIONS)


def scales():
    for r, ss in CHAINS.items():
        top = LIMIT
        for i, a, b in ss:
            z = 2**a * 3**b
            d, lo, hi = WINDOWS[i]
            assert 0 < lo * z * z <= top <= hi * z * z
            top = hi * z * z
            roots = [j for j in range(7) if pent(2 * j) % 7 == r]
            assert len(roots) == 2 and (roots[1] - roots[0]) % 7 in (
                d * 288 * z % 7,
                -d * 288 * z % 7,
            )
            yield r, a, b, lo * z * z, hi * z * z
        assert top >= LIMIT * 64


def windows_audit():
    assert set(CHAINS) == {0, 1, 5}
    for m, w in SEEDS:
        assert m >= 2 and 2016 % m == 0 and w == practical_weight(m) > 0
    for d, lower, h in WINDOWS:
        # For each seed work out its successful quotient classes and mark both lifts.
        ok = set()
        for m, w in SEEDS:
            for j in range(m):
                if pent(2 * j) + m * w >= h and 6 * (j + 1) ** 2 <= lower:
                    for x in range(j, 2016, m):
                        ok.add(x)
                        ok.add((x - 288 * d) % 2016)
        assert ok == set(range(2016))
    rows = list(scales())
    assert len(rows) == 51
    print(
        "Checked",
        len(WINDOWS) * 2016,
        "window cases and",
        len(rows),
        "links in three chains.",
    )
    return rows


def lift(n, a, b):
    """Construct the unique smooth root by successive lifting modulo 2 and 3."""
    u = 0
    m = 1
    for p, e in ((2, a), (3, b)):
        for _ in range(e):
            (u,) = [
                u + i * m
                for i in range(p)
                if (pent(2 * (u + i * m)) - n) % (p * m) == 0
            ]
            m *= p
    return u


def witness(n):
    """Return (practical summand, pentagonal index, practical divisor, multiplier bound)."""
    if n < FIRST or (n >= LIMIT and n % 7 not in CHAINS):
        raise ValueError("Outside the range of the modulo seven certificate.")
    if n < LIMIT:
        for k in INDICES:
            p = n - pent(k)
            if p <= 0:
                continue
            for m, q in stripes():
                if p % m == 0 and p // m <= q:
                    return p, k, m, q
        raise AssertionError(n)
    h = 0
    while n >= LIMIT * 64 ** (h + 1):
        h += 1
    for r, a, b, lower, u in scales():
        if n % 7 == r and lower * 64**h <= n <= u * 64**h:
            z = 2 ** (a + 3 * h) * 3**b
            v = lift(n, a + 3 * h + 5, b + 2)
            for i in range(7):
                root = v + 288 * z * i
                if pent(2 * root) % 7 != r:
                    continue
                for m, w in SEEDS:
                    k = 2 * (root % (z * m))
                    p = n - pent(k)
                    if 0 < p <= z * m * z * w and p % (z * m) == 0:
                        return p, k, z * m, z * w
    raise AssertionError(n)


def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    base_audit()
    rows = windows_audit()
    rng = random.Random(373421)
    cases = {FIRST, LIMIT - 1}
    for r, a, b, lower, u in rows:
        for h in (0, 1, 37, 163):
            for y in (lower, u, rng.randint(lower, u)):
                n = y * 64**h
                cases.update((n + (r - n) % 7, n + (r - n) % 7 - 7))
    for n in cases:
        p, k, m, w = witness(n)
        assert p + pent(k) == n and k >= 0 and p % m == 0 and 1 <= p // m <= w
        if n < 10**8:
            assert practical_weight(p) > 0
        else:
            assert any(
                m % s == 0 and (m // s) * base == w and smooth(m // s)
                for s, base in SEEDS
            )
    print(
        "Recovered",
        len(cases),
        "witnesses, including boundary cases up to",
        len(str(max(cases))),
        "digits.",
    )


def smooth(x):
    for p in (2, 3):
        while x > 0 and x % p == 0:
            x //= p
    return x == 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, nargs="?")
    args = ap.parse_args()
    if args.n is None:
        audit()
    else:
        try:
            p, k, m, w = witness(args.n)
        except ValueError as err:
            ap.error(str(err))
        print(f"{args.n} = {p} + P({k}), with P({k}) = {pent(k)}")
        print(f"{p} = {m} * {p // m}, with {p // m} <= {w} <= sigma({m}) + 1")
