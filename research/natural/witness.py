"""Find an ordinary square + pentagonal + hexagonal representation.

Every returned triple is checked with exact integers. The fast branch tries
a modular root of -3 and Euclidean descent on 6(n-x^2)+1. Failure there is
inconclusive. The optional exhaustive branch checks every possible x and z.
"""
import argparse
from math import gcd, isqrt


def value(x, y, z):
    return x*x + y*(3*y-1)//2 + z*(2*z-1)


def direct(n):
    """Exhaustively check a small input."""
    for z in range((1+isqrt(1+8*n))//4 + 1):
        remaining = n-z*(2*z-1)
        for x in range(isqrt(remaining)+1):
            root = isqrt(24*(remaining-x*x)+1)
            y = (root+1)//6
            if value(x, y, z) == n:
                return x, y, z
    return None


def euclid(m):
    """Try both roots arising from a nontrivial cube root of unity."""
    if m == 1:
        yield 1, 0
        return
    for base in (2, 3, 5, 7, 11, 13, 17, 19):
        w = pow(base, (m-1)//3, m)
        if w == 1:
            continue
        root = (2*w+1) % m
        if (root*root+3) % m:
            return
        for r in (root, m-root):
            u, v = m, r
            while v*v > m:
                u, v = v, u % v
            b = isqrt((m-v*v)//3)
            if v*v+3*b*b == m:
                yield v, b
        return


def convert(a, b):
    """Undo the sector test. Each successful pair gives ordinary indices."""
    if a % 3 == 1:
        a = -a
    if a % 3 != 2:
        return
    for signed in (b, -b):
        u = a+3*signed
        d = abs(a-signed)
        if u >= -1 and (d == 1 or d % 4 == 3):
            yield (u+1)//6, (d+1)//4


def find(n, trials=5000, exhaustive=False):
    if n < 0:
        raise ValueError("A nonnegative integer is required")
    if n <= 100000:
        return direct(n)
    # Small factors make a modular root search less promising.
    sieve = 5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71
    for x in range(min(trials, isqrt(n)+1)):
        m = 6*(n-x*x)+1
        if m > 71 and gcd(m, sieve) > 1:
            continue
        for a, b in euclid(m):
            for y, z in convert(a, b):
                if min(y, z) >= 0 and value(x, y, z) == n:
                    return x, y, z
    if exhaustive:
        return direct(n)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="+", help="decimal integers")
    parser.add_argument("--trials", type=int, default=5000)
    parser.add_argument("--exhaustive", action="store_true",
                        help="also run the slow exact search if the fast branch fails")
    args = parser.parse_args()
    if args.trials < 0 or any(n < 0 for n in args.numbers):
        parser.error("The numbers and trial count must be nonnegative.")
    found = True
    for n in args.numbers:
        triple = find(n, args.trials, args.exhaustive)
        if triple is None:
            found = False
            if args.exhaustive or n <= 100000:
                print(f"{n} has no representation in the exhaustive search.")
            else:
                print(f"{n} unresolved by the fast search.")
            continue
        x, y, z = triple
        if min(triple) < 0 or value(*triple) != n:
            raise ArithmeticError("Invalid representation")
        print(f"{n} = {x}^2 + P5({y}) + P6({z})")
    return 0 if found else 1


if __name__ == "__main__":
    raise SystemExit(main())
