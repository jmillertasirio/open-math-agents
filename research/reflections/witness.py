"""Find a natural-index triangular, square, pentagonal representation.

Use a cube root of unity and Euclidean descent to find promising
representations of 6(n-j^2)+1 by x^2+3y^2. The shortcut is a search,
and every returned triple is checked in the original equation.
"""

from argparse import ArgumentParser
from math import isqrt


def value(i, j, k):
    return i * (i + 1) // 2 + j * j + k * (3 * k - 1) // 2


def decompose(m):
    # For prime m = 1 mod 6, a nontrivial cube root u gives a square
    # root 2u+1 of -3. Correctness does not require a primality test.
    for a in (2, 3, 5, 7, 11):
        u = pow(a, (m - 1) // 3, m)
        if u == 1:
            continue
        r = (2 * u + 1) % m
        if (r * r + 3) % m:
            break
        x, y = m, min(r, m - r)
        while y * y > m:
            x, y = y, x % y
        z = isqrt((m - y * y) // 3)
        if y * y + 3 * z * z == m:
            return y, z
        break
    return None


def fast(n, trials=8192):
    for j in range(min(isqrt(n) + 1, trials)):
        r = n - j * j
        if r == 0:
            return (0, j, 0)
        m = 6 * r + 1
        if any(
            m % p == 0 and m != p
            for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
        ):
            continue
        pair = decompose(m)
        if not pair:
            continue
        a, b = pair
        x = a if a % 3 == 2 else -a
        # (x+3b)^2 + 3(x-b)^2 = 4m.
        if x + 3 * b >= -1:
            i, k = (abs(x - b) - 1) // 2, (x + 3 * b + 1) // 6
            if min(i, k) >= 0 and value(i, j, k) == n:
                return (i, j, k)
    return None


def enumerate_all(n):
    for j in range(isqrt(n), -1, -1):
        r = n - j * j
        for k in range((isqrt(24 * r + 1) + 1) // 6 + 1):
            t = r - k * (3 * k - 1) // 2
            s = isqrt(8 * t + 1)
            if s * s == 8 * t + 1:
                yield (s - 1) // 2, j, k


def solve(n, *, exhaustive=False):
    if n < 0:
        raise ValueError("Expected a nonnegative integer")
    v = fast(n)
    if v is None and (exhaustive or n <= 10**10):
        v = next(enumerate_all(n), None)
    if v is not None and (min(v) < 0 or value(*v) != n):
        raise ArithmeticError("Invalid triple")
    return v


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument(
        "--exhaustive",
        action="store_true",
        help="Enable the direct fallback above 10^10. This can be very expensive.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Enumerate all solutions. Only for small inputs.",
    )
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    if args.all:
        count = 0
        for v in enumerate_all(args.n):
            print(v)
            count += 1
        print(f"{count} representations")
    else:
        ans = solve(args.n, exhaustive=args.exhaustive)
        if ans is None:
            raise SystemExit("Fast search inconclusive.")
        i, j, k = ans
        print(f"(i, j, k) = {ans}")
        print(f"{args.n} = {i * (i + 1) // 2} + {j * j} + {k * (3 * k - 1) // 2}")
