"""Exact densities of the square-divisibility criteria for d at most 1000."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt, prod

D = 1000


def isprime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def density(base, shift, start, extra=()):
    assert gcd(base, shift) == 1
    primes = [p for p in range(2, D+1) if isprime(p) and base % p]
    # q records floor(v_p/2) at all eligible primes up to D.
    # As we multiply its factors, the first product reaching 'start'
    # is at most D. A prime already >= start works by itself.
    assert (start-1)**2 <= D
    small = [a for a in range(1, start) if gcd(a, base) == 1 and all(a % e for e in extra)]
    # With fixed exponents, CRT gives a product of probabilities,
    # since base is a unit at every prime in the list.
    squarefree = prod(1 - Fraction(1, p*p) for p in primes)
    miss = squarefree * sum(Fraction(1, a*a) for a in small)
    return small, 1 - miss


def pct(v):
    with localcontext() as ctx:
        ctx.prec = 30
        return f"{Decimal(v.numerator)*100 / v.denominator:.10f}%"


if __name__ == "__main__":
    for row, base, shift, start, extra in (
        ("5,6", 120, 47, 2, ()), ("5,9", 840, 599, 2, ()),
        ("6,7", 40, 23, 17, (11,)), ("8,9", 210, 211, 29, ()),
    ):
        rest, hit = density(base, shift, start, extra)
        print(f"{row}  q left {rest}  density covered {pct(hit)}")
