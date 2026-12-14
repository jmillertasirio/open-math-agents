"""Find and check an explicit witness for a given order m and input n."""

import argparse
from functools import cache
from itertools import permutations, product
from math import isqrt
from random import Random

from audit import affine_rows, intervals, number, value
from binary import narrow


def last_index(d, n):
    """Greatest i with P_(d+2)(i) <= n, including n=0."""
    return (d - 2 + isqrt((d - 2) ** 2 + 8 * d * n)) // (2 * d)


@cache
def rows():
    return list(affine_rows())


def table(d, n):
    q = n // d
    for lo, hi, a, b in intervals(q, rows()[q]):
        if lo <= d and (hi == 0 or d <= hi):
            return a if n - value(d, a) <= d - 2 else b
    raise ArithmeticError("Missing order in the affine data")


def two_squares(p):
    """Try Cornacchia's algorithm. Success is checked even for composite p."""
    if p == 1:
        return 1, 0
    if p < 1 or p % 4 != 1:
        return None
    for r in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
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


def last_gap(d, n):
    """Upper bound on j proven by Bands.to_band for d ≥ 3."""
    q = n // d
    return min(q, (2 * q + 3 * isqrt(2 * q) + d + 1) // (d + 2))


def match(d, n, u, v, w):
    """Undo the odd-square transformation, allowing both indices at T=0."""
    choices = [(1, 0) if t == 1 else ((t + 1) // 2,) for t in (u, v, w)]
    for indices in product(*choices):
        for triple in permutations(indices):
            if 0 <= n - value(d, triple) <= d - 2:
                return triple
    return None


def quick(d, n):
    """Sample all plausible levels in the quadratic range and a few beyond."""
    q = n // d
    rng = Random(n ^ (d << 1))
    end = last_gap(d, n)
    gaps = [j for j in (1, 2, 0, 3, 4, 5) if j <= end]
    if end >= 6:
        gaps.extend(j for j in (end // 2, end) if j >= 6)
    for _ in range(max(64, 10 * q.bit_length())):
        if end >= 6:
            gaps[-1] = rng.randrange(6, end + 1)
        for j in gaps:
            norm = 8 * (q - j) + 3
            u = rng.randrange(1, isqrt(norm) + 1, 2)
            pair = two_squares((norm - u * u) // 2)
            if pair is None:
                continue
            a, b = pair
            result = match(d, n, u, a + b, abs(a - b))
            if result is not None:
                return result
    return None


def spheres(d, n):
    """Enumerate the whole band for d ≥ 3. This can be very slow."""
    q, t = divmod(n, d)
    for j in range(last_gap(d, n) + 1):
        level = q - j
        if (d * j + t) ** 2 < 2 * level:
            continue
        norm = 8 * level + 3
        for u in range(1, isqrt(norm // 3) + 1, 2):
            rem = norm - u * u
            for v in range(u, isqrt(rem // 2) + 1, 2):
                w = isqrt(rem - v * v)
                if w * w + v * v != rem:
                    continue
                result = match(d, n, u, v, w)
                if result is not None:
                    return result
    return None


def direct(d, n):
    """Complete search. Large third indices usually leave small residuals."""
    for z in range(last_index(d + 2, n), -1, -1):
        target = n - number(d + 2, z)
        for y in range(last_index(d + 1, target), -1, -1):
            left = target - number(d + 1, y)
            x = last_index(d, left)
            if left - number(d, x) <= d - 2:
                return x, y, z
    return None


def solve(m, n, exhaustive=False):
    """Return (x,y,z,r), or None when the available searches find no witness."""
    if m < 3 or n < 0:
        raise ValueError("Use an integer order m >= 3 and input n >= 0.")
    d = m - 1
    q = n // d
    if (d >= 3 and q < 4096) or (d >= 334 and q < 30000):
        indices = table(d, n)
    elif n <= 10**9:
        indices = direct(d, n)
    else:
        indices = None
        if d >= 3 and q <= 512 * d:
            indices = quick(d, n)
        if indices is None and d <= 4096:
            trials = min(300_000, 4096 + 8 * d * n.bit_length())
            indices = narrow(d, n, last_index(d + 2, n), trials)
        if indices is None and d > 4096 and q > 512 * d:
            indices = quick(d, n)
        if indices is None and exhaustive:
            indices = spheres(d, n) if d >= 3 and last_gap(d, n) < 10 else direct(d, n)
    if indices is None:
        return None
    r = n - value(d, indices)
    if not (min(indices) >= 0 and 0 <= r <= m - 3):
        raise ArithmeticError("Invalid witness")
    return (*indices, r)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument(
        "--exhaustive",
        action="store_true",
        help="Allow a potentially very long exhaustive fallback above one billion.",
    )
    args = parser.parse_args()
    m, n = args.m, args.n
    if m < 3 or n < 0:
        parser.error("Require m >= 3 and n >= 0")
    found = solve(m, n, args.exhaustive)
    if found is None:
        raise SystemExit("The search found no witness. A quick search can miss solutions.")
    x, y, z, r = found
    print(f"{n} = P_{m + 1}({x}) + P_{m + 2}({y}) + P_{m + 3}({z}) + {r}")
    print(f"{n} = {number(m - 1, x)} + {number(m, y)} + {number(m + 1, z)} + {r}")
    print(f"Remainder {r} is in [0, {m - 3}].")


if __name__ == "__main__":
    main()
