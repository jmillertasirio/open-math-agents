"""Verify the large-input part of the A373421 argument by integer arithmetic.

The stable remainders d < e satisfy 78*e < K. The two ends of the list
of powers of three are measured in different units. All intervals here
are closed and may include extra values. No floating-point tests are used.
"""

from collections import Counter
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from argparse import ArgumentParser

Q = 2**200
C = 3**67
LAST = 3**126
SUBDIVISIONS = 32
DEPTH = 4
PRIMES = (23, 139, 193)


def bounds():
    """Check all input-independent numerical inequalities in the proof."""
    assert 2**84 < 3**53 and 320 * 3**53 <= 321 * 2**84
    assert 3**253 < 2**401 and 320 * 2**401 <= 321 * 3**253
    assert 50 * 78 * 4 <= 49 * 320
    assert 78 * 2**285 * 3**320 <= 2**800
    assert 2**690 * C <= 2**800 and 3**370 * Q <= 2**800
    assert Q * 3**67 <= 2**800
    for p in PRIMES:
        assert all(p % q for q in range(2, isqrt(p) + 1))
        assert p >= 5 and p * p * 2**202 <= 2**800


def capacity(a, b, dyadic):
    """Lower bound on (2/3)*m*sigma(m) divided by the square of the unit."""
    q = 2**a * 3**b
    two, three = (2**32, 3 ** (b + 1)) if dyadic else (2**a, 2**32)
    return q * q * (two - 1) * (three - 1) // (2 * two * three)


def periods(low, high, dyadic):
    """Each item gives the period and normalized distances for its first halvings."""
    powers = range(66, -1, -1) if dyadic else range(1, 127)
    minimum = 0 if dyadic else 2
    for b in powers:
        a = minimum
        while capacity(a, b, dyadic) < high**2:
            a += 1
        p = 2**a * 3**b
        assert high < p <= 8 * low
        constraints = []
        for j in range(1, 1 + min(DEPTH, a - minimum)):
            q = p // (1 << j)
            c = capacity(a - j, b, dyadic)
            # D is the largest integer in [0,low] with 2 H D - D^2 <= c.
            z = high * high - c
            D = low if z <= 0 else min(low, high - 1 - isqrt(z - 1))
            assert 0 <= D <= low and D * (2 * high - D) <= c
            if D:
                constraints.append((q, D))
        yield p, constraints


def paths(low, high, dyadic):
    """For each path retain lo <= initial <= hi and final = initial + shift."""
    last = C if dyadic else (Q if low < 2 * Q else 2 * Q)
    assert last <= low and high // 78 < last
    paths = [(0, high // 78, 0)]
    for p, constraints in periods(low, high, dyadic):
        g = gcd(last, p)
        rows = []
        for lo, hi, shift in paths:
            # A new shift s must be congruent to shift modulo g.
            # At least one value in [lo,hi] must meet [0,p-low] after shifting.
            first = -hi + (shift + hi) % g
            for s in range(first, p - low - lo + 1, g):
                u = max(lo, -s)
                v = min(hi, p - low - s)
                if u <= v:
                    rows.append((u, v, s))
        for q, D in constraints:
            trimmed = []
            for lo, hi, s in rows:
                for m in range((lo + s) // q, (hi + s) // q + 1):
                    u = max(lo, m * q - s)
                    v = min(hi, (m + 1) * q - s - D)
                    if u <= v:
                        trimmed.append((u, v, s))
            rows = trimmed
        paths = rows
        last = p
    return paths, last


def scales(dyadic):
    size, end = (C, 2) if dyadic else (Q, 3)
    w = SUBDIVISIONS
    for i in range(w, w * end):
        yield i * size // w, ((i + 1) * size + w - 1) // w


def dyadic_end():
    """At b=0 the sum of the two absolute indices is fixed modulo pU."""
    possible = set()
    for low, high in scales(True):
        rows, p = paths(low, high, True)
        assert p & (p - 1) == 0 and p <= 2**690
        shifts = {s for _, _, s in rows}
        for x, y, j in product(shifts, shifts, (1, 2, 4, 5)):
            f = p * j - 3 * (x + y)
            if 6 * low <= f and 78 * f <= 6 * 79 * high:
                possible.add((f, x, p))
    return possible


def ternary_end():
    """At b=B+126 the difference is an odd multiple of T times LAST."""
    possible = {}
    for low, high in scales(False):
        rows, p = paths(low, high, False)
        assert p % LAST == 0 and (p // LAST) % 2 == 0
        for (a, b, x), (c, d, y) in product(rows, repeat=2):
            for j in range(1 - p // LAST, p // LAST, 2):
                v = x - y + j * LAST
                if v > 0 and v % 2 and c - b <= v <= d - a:
                    # floor(d_small / T) + v = floor(e / T) <= high / 78
                    cap = high // 78 - v + 1
                    assert cap > 0
                    possible[v, x] = max(cap, possible.get((v, x), 0))
    return possible


def enumerate_triples():
    left = dyadic_end()
    right = ternary_end()
    inv = {p: pow(p, -1, LAST) for f, x, p in left}
    print("Dyadic records", len(left))
    print("Ternary records", len(right))
    possible = set()
    for f, x, p in left:
        for (v, y), cap in right.items():
            r = 3 * v * x % p
            r += p * ((-f * y - r) * inv[p] % LAST)
            assert (
                0 <= r < p * LAST
                and (r - 3 * v * x) % p == 0
                and (r + f * y) % LAST == 0
            )
            for R in range(r, f * cap, p * LAST):
                possible.add((f, v, R))
    return possible


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    bounds()
    rows = []
    for f, v, r in sorted(enumerate_triples()):
        for p in PRIMES:
            if f % p != 0 and r % p == v % p == 0:
                rows.append((f, v, r, p))
                break
        else:
            raise ValueError(f"No splitting prime for {(f, v, r)}")
    print("All triples covered", len(rows))
    print("Splitting primes", sorted(Counter(q[-1] for q in rows).items()))
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--save", type=Path, help="save F, V, R and one prime for each triple"
    )
    args = parser.parse_args()
    rows = verify()
    if args.save:
        with args.save.open("x", encoding="ascii", newline="\n") as f:
            for row in rows:
                print(*row, file=f, sep="\t")
