"""Find small certificates that n is practical plus ordinary pentagonal.

Each certificate gives a power of two, a power of three, two multipliers
and one pentagonal index. Verification only uses addition, multiplication,
integer powers and comparison. The search strategy is not needed to check it.
"""

from math import isqrt
from functools import cache


def P(k):
    return k * (3 * k - 1) // 2


def check(n, certificate):
    a, b, c, r, k = certificate
    if not (a >= 1 and b >= 0 and c >= 1 and r >= 1 and k >= 0):
        return False
    m = 2**a * 3**b
    s = (2 ** (a + 1) - 1) * ((3 ** (b + 1) - 1) // 2)
    return c <= s + 1 and r <= c * s + 1 and m * c * r + P(k) == n


@cache
def primes(top):
    return [
        p for p in range(5, top + 1, 2) if all(p % q for q in range(3, isqrt(p) + 1, 2))
    ]


def root(n, m):
    """Solve u(6u-1) = n mod m for a product of powers of two and three."""
    u = 0
    while True:
        y = (u * (6 * u - 1) - n) % m
        if y == 0:
            return 2 * u
        # The error gains a power of each prime after the first iteration.
        u = (u - y * pow(12 * u - 1, -1, m)) % m


def find(n, bound=199):
    if n < 2:
        raise ValueError("Expected an input of at least two")
    K = (isqrt(24 * (n - 1) + 1) + 1) // 6 + 1
    two = 1 << (K.bit_length() + 1)
    three = 3**10
    m = two * three
    x = root(n, m)
    y = x + three * (((1 - 6 * x) * pow(3 * three, -1, 2 * two)) % (2 * two))
    for c in [1, *primes(bound)]:
        offsets = [v for v in range(c) if (P(v) - n) % c == 0]
        if not offsets:
            continue
        for b in range(11):
            t = 3**b
            for a in range(
                max(1, (K // (c * t)).bit_length()),
                max(0, (K // (c * t)).bit_length() - 8),
                -1,
            ):
                h = t << a
                s = (2 ** (a + 1) - 1) * ((3 * t - 1) // 2)
                if c > s + 1:
                    continue
                limit = c * h * (c * s + 1)
                # All feasible k lie in [low,K). The closest congruent one suffices.
                low = (
                    0 if limit >= n else (isqrt(24 * (n - limit - 1) + 1) + 1) // 6 + 1
                )
                if low >= K:
                    break
                inv = pow(2 * h, -1, c)
                for base in (x % (2 * h), y % (2 * h)):
                    for z in offsets:
                        k = base + 2 * h * ((z - base) * inv % c)
                        k = low + (k - low) % (2 * h * c)
                        if k < K:
                            r = (n - P(k)) // (h * c)
                            cert = a, b, c, r, k
                            if not check(n, cert):
                                raise ValueError(f"Bad witness for {n}")
                            return cert
    return None
