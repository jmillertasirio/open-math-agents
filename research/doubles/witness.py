"""Find and certify primitive polygonal representations for the mixed (6,7) row."""

from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, prod

PRIMES = (7, 11, 13, 17, 19, 23, 31)


def hit(p, n):
    """For the odd primes in PRIMES, test for a nonzero square."""
    return pow(-5 * (40 * n + 23), (p - 1) // 2, p) == 1


def case(residue, signs):
    if residue % 3 == 2 and any(signs):
        return "split"
    if residue in (4, 7) and (sum(signs[:5]) >= 2 or (signs[0] and signs[5])):
        return "ramified"
    return None


def condition(n):
    return case(n % 9, [hit(p, n) for p in PRIMES])


def class_counts():
    """Evaluate the CRT product by counting 9 * 128 patterns."""
    counts = {key: 0 for key in ("split", "ramified", None)}
    # Count the images of a -> -5*(40*a+23) by enumeration, independently of hit().
    weights = []
    for p in PRIMES:
        good = {x * x % p for x in range(1, p)}
        count = sum(-5 * (40 * a + 23) % p in good for a in range(p))
        weights.append((p - count, count))
    for bits in product((0, 1), repeat=len(PRIMES)):
        size = prod(w[b] for w, b in zip(weights, bits))
        for r in range(9):
            counts[case(r, bits)] += size
    return counts


def seven(t):
    return t * (5 * t - 3) // 2


def valid(n, x, y, z):
    return (
        y >= 0
        and z >= 0
        and seven(x) + y * (2 * y - 1) + seven(z) == n
        and gcd(10 * x - 3, 4 * y - 1, 10 * z - 3) == 1
    )


def orient(t):
    """Restore the required class 3 mod 10 if one sign works."""
    if t % 10 == 3:
        return t
    if t % 10 == 7:
        return -t
    return None


def convert(n, y, u, v):
    a, b = orient(u), orient(v)
    if a is None or b is None:
        return None
    if b > 3:
        a, b = b, a
    xyz = ((3 - a) // 10, y, (3 - b) // 10)
    if valid(n, *xyz):
        return xyz
    return None


def two_squares(p):
    """Try Cornacchia's algorithm without assuming that p is prime."""
    if p < 1 or p % 4 != 1:
        return None
    for r in (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if p % r == 0 and p != r:
            return None
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        t = pow(a, p // 4, p)
        if t in (1, p - 1):
            continue
        if (t * t + 1) % p:
            return None
        x, y = p, min(t, p - t)
        while y * y > p:
            x, y = y, x % y
        z = isqrt(p - y * y)
        if y * y + z * z == p:
            return y, z
        return None
    return None


def search(n, exhaustive=False):
    if n < 0:
        raise ValueError("n must be nonnegative")
    m = 40 * n + 23
    for y in range(max(512, 40 * n.bit_length())):
        rest = m - 5 * (4 * y - 1) ** 2
        if rest < 18:
            break
        pair = two_squares(rest // 2)
        if pair:
            a, b = pair
            answer = convert(n, y, a + b, a - b)
            if answer:
                return answer
    if n > 100_000 and not exhaustive:
        return None
    # Try each possible ordinary heptagonal index, then solve a single square.
    for y in range((isqrt((m - 18) // 5) + 1) // 4 + 1):
        rest = m - 5 * (4 * y - 1) ** 2
        for z in range((isqrt(rest - 9) + 3) // 10 + 1):
            v = 3 - 10 * z
            w = rest - v * v
            u = isqrt(w)
            if u * u == w:
                answer = convert(n, y, u, v)
                if answer:
                    return answer
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*")
    parser.add_argument("--exhaustive", action="store_true", help="Allow a long search")
    parser.add_argument("--count", action="store_true", help="Reproduce the class count")
    args = parser.parse_args()
    if not args.n and not args.count:
        parser.error("give at least one input or use --count")
    if any(n < 0 for n in args.n):
        parser.error("inputs must be nonnegative")
    if args.count:
        counts = class_counts()
        total = sum(counts.values())
        covered = total - counts[None]
        print(f"Split {counts['split']:,}, ramified {counts['ramified']:,}")
        print(f"Combined {covered:,} / {total:,} ({100 * covered / total:.9f}%)")
    for n in args.n:
        print(f"n = {n}, {condition(n) or 'outside the stated sufficient conditions'}")
        found = search(n, args.exhaustive)
        if found:
            x, y, z = found
            print(f"  P7({x}) + P6({y}) + P7({z}), primitive")
        elif args.exhaustive or n <= 100_000:
            raise SystemExit("No primitive representation after exhaustive search.")
        else:
            raise SystemExit("Fast search inconclusive. For small n try --exhaustive.")
