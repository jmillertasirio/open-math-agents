"""Reproduce the arithmetic behind the bound without reading the Lean tables."""

from collections import Counter
from math import gcd, prod

P = 487
Q = 3**6 * P**2
LAST = 56598313


def require(ok):
    if not ok:
        raise ValueError("Unexpected result in decimal audit")


def difference(a):
    return abs(a // 10 - a % 10)


def first_conflict(x, rotations):
    # Keep each numerator separate and do decimal long division.
    a, b, c, d = (x * r % Q for r in rotations)
    for i in range(15):
        lhs = difference(100 * a // Q) + difference(100 * b // Q)
        rhs = difference(100 * c // Q) + difference(100 * d // Q)
        if (lhs - rhs) % 10 not in (0, 1, 9):
            return i
        a, b, c, d = (10 * r % Q for r in (a, b, c, d))
    raise ValueError(f"No witness for {x}/{Q}")


def main():
    require([n for n in range(2, P + 1) if pow(10, n - 1, n**2) == 1] == [3, P])
    require({pow(10, j, P) for j in range(P - 1)} == set(range(1, P)))
    require(gcd(10**486 - 1, 3**8 * P**3) == 3**7 * P**2)
    shifts = (0, 243, 81, 324)
    a, b, c, d = rotations = tuple(pow(10, t, Q) for t in shifts)
    require((a + b - c - d) % Q == 0)
    print("Period modulus", Q, "and rotations", rotations)
    counts = []
    for start, step in ((1, P), (P, P**2)):
        rows = Counter(first_conflict(x, rotations) for x in range(start, Q, step))
        counts.append(rows.total())
        print("Start", start, "step", step, "first conflicts", sorted(rows.items()))
    require(counts == [355023, 729])
    factors = (2, 2, 2, 3, 31, 127, 599)
    require(prod(factors) == LAST - 1)
    require(pow(10, LAST - 1, LAST**2) == 1)
    require(all(pow(10, (LAST - 1) // p, LAST) != 1 for p in factors))
    print(sum(counts), "representatives all excluded. Order at", LAST, "is", LAST - 1)


if __name__ == "__main__":
    main()
