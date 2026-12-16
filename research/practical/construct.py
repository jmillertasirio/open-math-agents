"""Construct a near-midpoint practical pair using integer arithmetic.

Usage: python3 construct.py Z
The two certified products add to 2Z. They need not be the closest pair.
"""

import argparse
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Product:
    twos: int
    threes: int = 0
    rest: tuple[int, ...] = ()

    def checked_value(self) -> int:
        """Verify the multiplier certificate using only the rule in Scale.lean."""
        if self.twos < 0 or self.threes < 0:
            raise ValueError("negative exponent")
        if self.threes and not self.twos:
            raise ValueError("a factor 3 needs an initial 2")
        m = (1 << self.twos) * 3**self.threes
        for r in self.rest:
            if not 1 <= r <= 2 * m:
                raise ValueError("invalid practical multiplier")
            m *= r
        return m


@dataclass(frozen=True)
class Split:
    method: str
    first: Product
    second: Product

    def values(self, z: int) -> tuple[int, int]:
        x = self.first.checked_value()
        y = self.second.checked_value()
        if z < 1 or x + y != 2 * z:
            raise ValueError("wrong midpoint")
        return x, y

    def verify(self, z: int) -> tuple[int, int]:
        x, y = self.values(z)
        if abs(x - z) ** 18 > 144**18 * z**17:
            raise ValueError("power bound violated")
        return x, y


def power_three(t: int) -> tuple[int, int]:
    """Least power of three >= t and its exponent, for t >= 1."""
    lo, hi = 0, t.bit_length()
    while lo < hi:
        mid = (lo + hi) // 2
        if 3**mid < t:
            lo = mid + 1
        else:
            hi = mid
    return 3**lo, lo


def basic(z: int) -> Split:
    if z <= 6:
        one, two, four, six = Product(0), Product(1), Product(2), Product(1, 1)
        return Split(
            "small",
            *(
                (one, one),
                (two, two),
                (two, four),
                (four, four),
                (four, six),
                (six, six),
            )[z - 1],
        )
    if z < 16:
        k, j = 1, 1
    else:
        k = (z.bit_length() - 1) // 2
        j = power_three(1 << k)[1] - 1
    a, b = 1 << k, 3**j
    v = 1 + (z * pow(b, -1, a) - 1) % a
    u = (z - b * v) // a
    return Split("basic", Product(k + 1, 0, (u,)), Product(1, j, (v,)))


def small_slope(c: int, K: int, modulus: int) -> tuple[int, int]:
    """Return d,e with 1 <= |d| <= K and 0 <= e = c*d mod modulus < modulus/K."""
    if K < 1 or modulus < 1 or modulus % K:
        raise ValueError("need a positive denominator limit dividing the modulus")
    limit = modulus // K
    p, q = modulus, c % modulus
    u, v = 0, 1
    # Consecutive signed coefficients have opposite signs or one is zero.
    # |p*v - q*u| = modulus throughout. At exit p >= limit.
    while q >= limit:
        t, r = divmod(p, q)
        p, q, u, v = q, r, v, u - t * v
    return v, q


def shared(z: int, seed_bits: int, shift: int) -> Split:
    """Choose d dividing the midpoint, with d*b = W**2."""
    d = 1 << (seed_bits - shift)
    b = 1 << (seed_bits + shift)
    w = z // d
    a, j = power_three(2 * b if shift else b)
    t = w // (2 * a)
    y = t + 1 + ((w - a * t) * pow(a, -1, b) - 1) % b
    v = (w - a * y) // b
    return Split(
        "shared",
        Product(seed_bits - shift + 1, j, (y,)),
        Product(2 * seed_bits + 1, 0, (v,)),
    )


def quadratic(z: int, t: int, h: int) -> Split:
    D, B = 1 << t, 1 << (3 * t)
    K, P = 1 << (t // 4), 1 << ((t + 1) // 2)
    W = D * P
    w = z >> h
    a, j = power_three(W >> h)
    A = a << h
    # The cube map on odd residues modulo D is inverted by powering.
    cube = w * pow(3 * a, -1, D) % D
    r = 2 * W + pow(cube, pow(3, -1, D // 2), D)
    alpha = w * pow(a * r, -1, B) % B
    beta = -alpha * pow(r, -1, D**2) % D**2
    d, e = small_slope(D * beta, K, B)

    def point(i: int) -> tuple[int, int]:
        s = d * i
        return r + D * s, alpha - B + e * i + 3 * D**2 * s * s

    # Maintain one endpoint strictly below the target and one at or above.
    # The sign invariant suffices even if the product is not monotone.
    lo, hi = 0, P // abs(d)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        x, y = point(mid)
        if 2 * A * x * y < z:
            lo = mid
        else:
            hi = mid
    x, y = point(hi)
    v = (w - a * x * y) // B
    return Split(
        "quadratic", Product(h + 1, j, (x, y)), Product(h + 3 * t + 1, 0, (v,))
    )


def original(z: int) -> Split:
    """The first construction from Split.md, with the 23/24 exponent."""
    if z <= 0:
        raise ValueError("Z must be positive")
    t = (z.bit_length() - 1) // 6 + 1
    K, B = 1 << (t // 4), 1 << (3 * t)
    seed_bits = t + (t + 1) // 2
    h = (z & -z).bit_length() - 1
    if z * K <= 348 * B * B:
        pair = basic(z)
    elif h >= seed_bits:
        pair = shared(z, seed_bits, 0)
    else:
        pair = quadratic(z, t, h)
    x, _ = pair.values(z)
    if abs(x - z) ** 24 > 44544**24 * z**23:
        raise ValueError("original power bound violated")
    if abs(x - z) * K > 348 * B * B:
        raise ValueError("dyadic bound violated")
    if pair.method == "shared" and abs(x - z) > 6 << (3 * seed_bits):
        raise ValueError("shared factor bound violated")
    return pair


def close_seed(W: int, g: int) -> tuple[int, int]:
    """Return j,r such that a = 3**j * r is odd and W <= g*a <= 16*W/15."""
    j = power_three(W // (30 * g) + 1)[1] - 1
    x = g * 3**j
    r = 2 * ((W + x - 1) // (2 * x)) + 1
    return j, r


def slope(c: int, Q: int, L: int) -> tuple[int, int, int, int]:
    """Signed reduced fraction with s*q*c = L*p + e and 0 <= Q*e < L."""
    d, err = small_slope(c, Q, L)
    p = (d * c - err) // L
    factor = gcd(d, p)
    return (1 if d > 0 else -1), abs(d) // factor, p // factor, err // factor


def progression(z: int, h: int, b: int, D: int, P: int, Q: int) -> Split:
    """Rational approximation and phase choice from Sharp.md."""
    B, W = 1 << b, D * P
    w = z >> h
    exponent, extra = close_seed(W, 1 << h)
    a = 3**exponent * extra
    A = a << h
    cube = w * pow(5 * a, -1, D) % D
    r = 2 * W + pow(cube, pow(3, -1, D // 2), D)
    alpha = w * pow(a * r, -1, B) % B
    beta = -alpha * pow(r, -1, D**2) % D**2
    m = 2 * A * r * r
    L = m * B
    s, q, p, err = slope(m * D * beta + z * D, Q, L)
    offset = q * (m * alpha - z * r)
    C = offset % L - 3 * L
    n = (offset - C) // L
    u = -n * pow(p, -1, q) % q

    def point(i: int) -> tuple[int, int]:
        j = u + q * i
        R = r + D * s * j
        U = C + err * j + 5 * q * m * D**2 * j**2
        return R, R * U - q * z * D**2 * j**2

    lo, hi = 0, (P - u) // q
    if not point(lo)[1] < 0 <= point(hi)[1]:
        raise ArithmeticError("missing sign change")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if point(mid)[1] < 0:
            lo = mid
        else:
            hi = mid
    x, value = point(hi)
    idx = u + q * hi
    k = (n + p * idx) // q
    y = alpha + D * beta * s * idx + 5 * D**2 * idx**2 - B * k
    if value != q * r * r * (2 * A * x * y - z) or (a * x * y - w) % B:
        raise ArithmeticError("progression identity violated")
    v = (w - a * x * y) // B
    return Split(
        "progression",
        Product(h + 1, exponent, (extra, x, y)),
        Product(h + b + 1, 0, (v,)),
    )


def refined(z: int) -> Split:
    """Construct the 17/18 pair and check its signed and absolute errors."""
    if z <= 0:
        raise ValueError("Z must be positive")
    b = (z.bit_length() - 2) // 2
    t = (b + 2) // 3
    e = b - 2 * t
    if e < 18:
        pair = basic(z)
        pair.verify(z)
        return pair

    B, D = 1 << b, 1 << t
    P, Q = 1 << ((e + 1) // 2), 1 << ((e - 3) // 3)
    seed_bits = t + (e + 1) // 2
    h = (z & -z).bit_length() - 1
    if z * Q <= 64 * B**2:
        pair = basic(z)
    elif h > seed_bits - 10:
        pair = shared(z, seed_bits, 10)
    else:
        pair = progression(z, h, b, D, P, Q)
    x, _ = pair.verify(z)
    if abs(x - z) * Q > 64 * B**2 or (pair.method != "basic" and x < z):
        raise ArithmeticError("refined bound violated")
    if pair.method == "shared" and x - z > 12 << (3 * seed_bits + 10):
        raise ArithmeticError("shared factor bound violated")
    return pair


def construct(z: int) -> Split:
    """Keep the closer of the refined and original pairs."""
    pair = refined(z)
    other = original(z)
    result = min((pair, other), key=lambda s: abs(s.first.checked_value() - z))
    result.verify(z)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("z", type=lambda s: int(s, 0), help="positive midpoint")
    z = parser.parse_args().z
    pair = construct(z)
    x, y = pair.verify(z)
    print(f"method = {pair.method}")
    print(f"x = {x} from {pair.first}")
    print(f"y = {y} from {pair.second}")
    print(f"|x-z| = |y-z| = {abs(x - z)}")
