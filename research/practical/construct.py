"""Construct a near-midpoint practical pair using integer arithmetic.

Usage: python3 construct.py Z
The two certified products add to 2Z. They need not be the closest pair.
"""

import argparse
from dataclasses import dataclass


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

    def verify(self, z: int) -> tuple[int, int]:
        x = self.first.checked_value()
        y = self.second.checked_value()
        if z < 1 or x + y != 2 * z:
            raise ValueError("wrong midpoint")
        if abs(x - z) ** 24 > 44544**24 * z**23:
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
    limit = modulus // K
    p, q = modulus, c % modulus
    u, v = 0, 1
    # Consecutive signed coefficients have opposite signs or one is zero.
    # |p*v - q*u| = modulus throughout. At exit p >= limit.
    while q >= limit:
        t, r = divmod(p, q)
        p, q, u, v = q, r, v, u - t * v
    return v, q


def high(z: int, seed_bits: int) -> Split:
    d = 1 << seed_bits
    w = z // d
    a, j = power_three(d)
    t = w // (2 * a)
    y = t + 1 + ((w - a * t) * pow(a, -1, d) - 1) % d
    v = (w - a * y) // d
    return Split(
        "shared", Product(seed_bits + 1, j, (y,)), Product(2 * seed_bits + 1, 0, (v,))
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


def construct(z: int) -> Split:
    if z <= 0:
        raise ValueError("Z must be positive")
    t = (z.bit_length() - 1) // 6 + 1
    K, B = 1 << (t // 4), 1 << (3 * t)
    seed_bits = t + (t + 1) // 2
    h = (z & -z).bit_length() - 1
    if z * K <= 348 * B * B:
        pair = basic(z)
    elif h >= seed_bits:
        pair = high(z, seed_bits)
    else:
        pair = quadratic(z, t, h)
    x, _ = pair.verify(z)
    if abs(x - z) * K > 348 * B * B:
        raise ValueError("dyadic bound violated")
    if pair.method == "shared" and abs(x - z) > 6 << (3 * seed_bits):
        raise ValueError("shared factor bound violated")
    return pair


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
