"""Construct the two exact A198472 branches proved in Prescribed.lean."""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt, lcm

from construct import Product, power_three


def parameters(k, distance):
    """Return the common step U, auxiliary modulus C and sufficient threshold."""
    if k < 2 or distance < 0:
        raise ValueError("require k >= 2 and a nonnegative distance")
    step = 2 * 3**k
    radius = step + distance
    cutoff = radius.bit_length() * radius + 1
    modulus = 1
    for d in range(2, cutoff + 1):
        modulus = lcm(modulus, d)
    bound = (step * modulus**2) ** 2 + 2 * (cutoff + radius + 2)
    while modulus % 3 == 0:
        modulus //= 3
    return step, modulus, bound


def check_band(center, h, radius):
    """Certify that every practical in the band must be a multiple of 2h.

    Use exact divisor sums at the offsets, independently of the analytic
    cutoff in the construction. Each needed small divisor must divide center.
    """
    sums = [0] * (radius + 1)
    for d in range(1, radius + 1):
        for multiple in range(d, radius + 1, d):
            sums[multiple] += d
    target = max(sums) + 1
    if h % 2 == 0 or center % h or center - radius < max(2, target):
        raise ValueError("invalid center")
    for j in range(1, target + 1):
        if j % h and center % j:
            raise ValueError("missing divisor in exclusion certificate")


@dataclass(frozen=True)
class Example:
    center: Product
    other: Product

    def check(self, k, distance, bound):
        if k < 2 or distance < 0 or bound < 4:
            raise ValueError("invalid parameters")
        x, y = self.center.checked_value(), self.other.checked_value()
        h = 3**k
        if x % 4 or y % 4 != 2 or abs(x - y) != 2 * h:
            raise ValueError("wrong endpoints")
        n = (x + y) // 2 - 1
        if not (bound < n <= 2 * bound and n % 2 == 0):
            raise ValueError("wrong starting interval")
        # Every practical strictly between x and y would have to be
        # another multiple of 2h, which cannot fit in the open interval.
        radius = 2 * h + distance
        check_band(x, h, radius)
        if x % (2 * h) or y % (2 * h):
            raise ValueError("missing common factor")
        q = max(x, y)
        landed = q if q % 4 else q // 2
        origin = x if q % 4 else x // 2
        if landed % 3 or abs(landed - origin) > 2 * h:
            raise ValueError("next midpoint does not have the expected residue")
        if origin != x:
            check_band(origin, h, radius)
        # A split at the next value with gap <= distance would need two
        # multiples of 3 in this band summing to 2 mod 3.
        return n, q, landed


def examples(k, distance, bound=None):
    step, c, minimum = parameters(k, distance)
    if bound is None:
        bound = minimum
    if bound < minimum:
        raise ValueError("N below the sufficient threshold")
    e = (isqrt(bound) // (step * c)).bit_length()
    r = c << e
    a, b = power_three(isqrt(bound) // step + 1)
    start = (bound + step) // (step * r) + 1
    inverse = pow(r, -1, a)
    result = []
    for sign in (1, -1):
        t = start + (-sign * inverse - start) % a
        v = (r * t + sign) // a
        ex = Example(Product(e + 1, k, (c, t)), Product(1, k + b, (v,)))
        n, q, x = ex.check(k, distance, bound)
        if q - n != step // 2 + 1 or (x == q) != (sign == 1):
            raise ValueError("unexpected branch")
        result.append(ex)
    return bound, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument(
        "distance", type=int, help="force the next q(x)-x above this value"
    )
    parser.add_argument("--bound", type=lambda s: int(s, 0), help="optional larger N")
    parser.add_argument(
        "--show", action="store_true", help="print N and both starts in hexadecimal"
    )
    args = parser.parse_args()
    n0, pairs = examples(args.k, args.distance, args.bound)
    print(f"N has {n0.bit_length()} bits")
    if args.show:
        print(f"N = {n0:#x}")
    for ex in pairs:
        n, q, x = ex.check(args.k, args.distance, n0)
        branch = "rise" if x == q else "halve"
        print(f"{branch} with q(n)-n = {q - n} and q(a(n))-a(n) > {args.distance}")
        if args.show:
            print(f"n = {n:#x}")
