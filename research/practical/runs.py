"""Construct and verify an even start giving the jumps +6, +12 in A198472."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from construct import Product

MINUS = (2, 2, 2, 11, 11, 61, 71, 547, 1093, 2664097031, 374857981681)
PLUS = (2, 3, 5, 5, 29, 1181, 16493, 28596961, 32839661, 94373861)


def missing(x: int) -> bool:
    """Search for a missing subset sum among 1,...,8 by explicit bit sets."""
    attainable = 1
    for divisor in range(1, 9):
        if x % divisor == 0:
            attainable |= attainable << divisor
    mask = (1 << (min(x, 8) + 1)) - 1
    return attainable & mask != mask


def check_minimum(n: int, high: int, low: int) -> None:
    """The caller has already verified practicality of both endpoints."""
    if not 0 < low <= high or low + high != 2 * (n + 1):
        raise ValueError("invalid pair")
    for i in range(n + 1, high):
        if not (missing(i) or missing(2 * (n + 1) - i)):
            raise ValueError("failed to exclude a closer pair")


@dataclass(frozen=True)
class Run:
    low: Product
    first: Product
    second: Product

    def verify(self) -> tuple[int, int, int]:
        """Check only the three products and the skipped pairs."""
        low = self.low.checked_value()
        p = self.first.checked_value()
        q = self.second.checked_value()
        n = p - 6
        if n < 4 or n % 24 != 12 or q != n + 18 or not p % 4 or not q % 4:
            raise ValueError("unexpected offsets or branches")
        check_minimum(n, p, low)
        check_minimum(p, q, low)
        return n, p, q


def exact_div(a: int, b: int) -> int:
    quotient, remainder = divmod(a, b)
    if remainder:
        raise ArithmeticError("factor identity failed")
    return quotient


def tri(x: int) -> int:
    return x * x + x + 1


def extend(y: int) -> tuple[int, int]:
    # The ratio gives the degree-22 factor without polynomial expansion.
    r = exact_div(tri(y**7) * tri(y**5), tri(y))
    return r, exact_div(tri(y**35), r)


def build(k: int) -> Run:
    """Generate the kth certificate. Its bit length is of order 3**k."""
    if k < 0:
        raise ValueError("index must be nonnegative")
    x = 9
    minus, plus = list(MINUS), list(PLUS)
    for _ in range(k):
        minus.extend(extend(x))
        plus.extend(extend(-x))
        x = x**3
    t = x**35
    return Run(
        Product(0, 0, (*minus, 5, exact_div(17 * t + 22, 5))),
        Product(0, 0, (*plus, exact_div(17 * t - 12, 3))),
        Product(1, 70 * 3**k, (11, exact_div(17 * t + 5, 22))),
    )


def state_residue(k: int, modulus: int) -> int:
    """Reduce the state p+12 modulo one divisor, finding the cycle directly."""
    t = pow(9, 35, modulus)
    seen = {}
    index = 0
    while index < k and t not in seen:
        seen[t] = index
        t = t * t * t % modulus
        index += 1
    if index < k:
        period = index - seen[t]
        for _ in range((k - index) % period):
            t = t * t * t % modulus
    return t * (17 * t + 5) % modulus


def exclude_next(k: int, cutoff: int, count: int) -> list[int]:
    """Return signed missing sums for the next split, or zero when inconclusive.

    Positive entries exclude the larger summand, negative the smaller.
    Index k must be at least cutoff for the uniform periodicity argument.
    """
    if not 0 < count <= cutoff <= k:
        raise ValueError("need 0 < count <= cutoff <= k")

    @lru_cache(maxsize=None)
    def residue(d):
        return state_residue(k, d)

    def obstruction(gap):
        upper = lower = 0
        for d in range(1, cutoff + 1):
            t = residue(d)
            if (t + gap) % d == 0:
                upper += d
            if (t + 2 - gap) % d == 0:
                lower += d
            if upper < d:
                return d
            if lower < d:
                return -d
        return 0

    return [obstruction(gap) for gap in range(1, count + 1)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "k", type=int, help="nonnegative index, output size triples at each step"
    )
    parser.add_argument(
        "--show", action="store_true", help="display all three values in hexadecimal"
    )
    parser.add_argument(
        "--gap",
        action="store_true",
        help="also check the 1,585 exclusions at index 24,970 using residues",
    )
    args = parser.parse_args()
    n, first, second = build(args.k).verify()
    print(f"Verified n -> n+6 -> n+18 for a {n.bit_length()}-bit start.")
    if args.show:
        for y in (n, first, second):
            print(hex(y))
    if args.gap:
        witnesses = exclude_next(24970, 12961, 1585)
        if not all(witnesses):
            raise ArithmeticError("missing obstruction")
        print(
            f"Excluded {len(witnesses):,} candidates at index 24,970. "
            f"Largest missing sum used = {max(map(abs, witnesses)):,}."
        )
