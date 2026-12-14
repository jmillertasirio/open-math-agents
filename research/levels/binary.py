"""Optional search on a binary quadratic form for large n and small m.

The root search is optimized for primes, with no primality assumption
in any returned answer. The final test always reevaluates the equation.
"""

from math import gcd, isqrt
from random import Random

from audit import number, value

SMALL = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47


def root(c, p):
    """Try to find a square root mod p by Tonelli-Shanks, with bounded loops."""
    if p < 3 or p % 2 == 0 or pow(c, p // 2, p) != 1:
        return None
    odd = p - 1
    s = 0
    while odd % 2 == 0:
        odd //= 2
        s += 1
    x = pow(c, (odd + 1) // 2, p)
    if x * x % p == c % p:
        return x
    for b in range(2, 35):
        if pow(b, p // 2, p) == p - 1:
            break
    else:
        return None
    step = pow(b, odd, p)
    t = pow(c, odd, p)
    while t != 1:
        cur = t
        for i in range(1, s):
            cur = cur * cur % p
            if cur == 1:
                break
        else:
            return None
        z = pow(step, 1 << (s - i - 1), p)
        x = x * z % p
        step = z * z % p
        t = t * step % p
        s = i
    return x if x * x % p == c % p else None


def binary(a, b, n):
    """Try a*u²+b*v²=n using roots of −ab and Euclidean descent."""
    power = n & -n
    if power > 16 or not power:
        return
    p = n // power
    if p > 47 and gcd(p, SMALL) != 1:
        return
    w = root(-a * b, p)
    if w is None or gcd(n, a) != 1:
        return
    # Lift one sign to all roots modulo the power of two. Reversing
    # the sign of the complete root makes no difference to the descent.
    u = w * pow(a, -1, p) % p
    for r in range(u, n, p):
        if (a * r * r + b) % power:
            continue
        h, v = n, min(r, n - r)
        while a * v * v > n:
            h, v = v, h % v
        y = isqrt((n - a * v * v) // b)
        if a * v * v + b * y * y == n:
            yield v, y


def index(a, u):
    # u is |2ax−a+2|, including the possibility of x=0.
    if u == a - 2:
        return 0
    x, r = divmod(u + a - 2, 2 * a)
    if r == 0:
        return x
    return None


def narrow(d, n, last_z, trials):
    """Sample z and the remainder, then complete two squares."""
    rng = Random(n ^ d)
    a, b = d, d + 1
    g, h = gcd(2, a), gcd(2, b)
    common = gcd(b * g * g, a * h * h)
    A, B = b * g * g // common, a * h * h // common
    for _ in range(trials):
        z = rng.randrange(last_z + 1)
        target = n - number(d + 2, z) - rng.randrange(d - 1)
        if target < 0:
            continue
        m = (8 * a * b * target + b * (a - 2) ** 2 + a * (b - 2) ** 2) // common
        for u, v in binary(A, B, m):
            x, y = index(a, g * u), index(b, h * v)
            if x is not None and y is not None and value(d, (x, y, z)) == target + number(d + 2, z):
                return x, y, z
    return None
