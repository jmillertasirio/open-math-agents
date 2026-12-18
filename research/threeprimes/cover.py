"""Exact test for a proposed pair D,N in Rigidity.md, Section 6."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import floor


def divisors_power(base, n):
    """Generate the positive divisors of base**n by factoring only base."""
    factors = [1]
    p = 2
    while base > 1:
        if p * p > base:
            p = base
        exponent = 0
        while base % p == 0:
            base //= p
            exponent += 1
        if exponent:
            factors = [d * p**e for d in factors for e in range(exponent * n + 1)]
        p += 1
    return factors


def scales(base, n):
    return {F(b, base**a) for b in divisors_power(base, n) for a in range(n + 1)}


def first_gap(stop, d, radius, windows):
    """Advance to the farthest right endpoint of an interval containing t."""
    t = F(0)
    while t <= stop:
        edge = t
        j = round(d * t)
        if abs(d * t - j) < radius:
            edge = (j + radius) / d
        for u, delta in windows:
            x = u * t
            k = floor(x) + 1
            if k - x < delta:
                edge = max(edge, k / u)
        if edge == t:
            return t
        t = edge
    return None


def check(base, c, d, n):
    if base < 2 or min(c, d) < 1 or n < 0:
        raise ValueError("Require R ≥ 2, C,D ≥ 1 and N ≥ 0")
    c0 = c * base
    windows = [(u, min(u, 1 / u) / c0) for u in scales(base, n)]
    return first_gap(base**n, d, F(1, 2 * base**2), windows)


def reference(base, c, d, n):
    """Independently list all intervals and merge in increasing left endpoint order."""
    stop = base**n
    radius = F(1, 2 * base**2)
    arcs = [((j - radius) / d, (j + radius) / d) for j in range(d * stop + 1)]
    for b in range(1, stop + 1):
        if stop % b:
            continue
        for a in range(n + 1):
            u = F(b, base**a)
            delta = min(u / (c * base), 1 / (c * base * u))
            for k in range(1, int(u * stop) + 1):
                arcs.append(((k - delta) / u, k / u))
    edge = F(0)
    for left, right in sorted(arcs):
        if left >= edge:
            break
        edge = max(edge, right)
    return None if edge > stop else edge


def self_test():
    # The arc about zero and a window just touch, leaving an uncovered endpoint.
    if first_gap(1, 1, F(1, 4), [(F(1), F(3, 4))]) != F(1, 4):
        raise AssertionError("Incorrect strict inequality")
    if first_gap(1, 1, F(1, 4), [(F(1), F(4, 5))]) is not None:
        raise AssertionError("Missed a full cover")
    cases = 0
    for base, c, d, n in product((2, 3, 4, 6, 10, 12, 30), (1, 2), (1, 2, 5), range(3)):
        stop = base**n
        if sorted(divisors_power(base, n)) != [
            x for x in range(1, stop + 1) if stop % x == 0
        ]:
            raise AssertionError((base, n))
        if stop > 40:
            continue
        if check(base, c, d, n) != reference(base, c, d, n):
            raise AssertionError((base, c, d, n))
        cases += 1
    print(f"Passed {cases} comparisons and the two endpoint tests.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("numbers", type=int, nargs="*", metavar="INT")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif len(args.numbers) != 4:
        parser.error("Supply R C D N in this order, or use --self-test")
    else:
        gap = check(*args.numbers)
        if gap is None:
            print("Full cover. These D,N suffice for the given R,C.")
        else:
            print(f"First uncovered point t = {gap}. The sufficient test fails.")
            raise SystemExit(1)
