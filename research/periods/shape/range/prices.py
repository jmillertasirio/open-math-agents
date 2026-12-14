"""Directed upper costs on the range 2^36 through 2^96. See Prices.md."""

import argparse
from functools import cache, lru_cache
from fractions import Fraction as Q
from math import factorial, gcd
from pathlib import Path

from profiles import expand

HERE = Path(__file__).resolve().parent
UNIT = 1 << 180
GROWTH = (2, 3, 5, 8, 13, 21, 34, 55, 89, 144)


def up(n, d):
    if n < 0 or d <= 0:
        raise ArithmeticError(n, d)
    return (n + d - 1) // d


def times(x, q):
    return up(x * q.numerator, q.denominator)


def power(n, d):
    """Least nonnegative i with n/d <= 2^i."""
    return ((n - 1) // d).bit_length()


@lru_cache(32768)
def phi(n, d):
    # Both endpoints in units 2^-180. The last term covers the whole tail.
    if not 0 < n <= (d << 96):
        raise ArithmeticError("argument", n, d)
    a = b = u = v = UNIT
    for r in range(1, 122):
        u = u * n // (d * r)
        v = up(v * n, d * r)
        a += u
        b += v
        if u == 0 and n * 2 <= d * r:
            break
        d *= 2
    if n * 2 > d * r:
        raise ArithmeticError("tail ratio")
    return a, b + v


@cache
def atom(t, d):
    # Upper bound on sum (1+n/d)^(-t), n>=0.
    return sum(Q(d, d + i) ** t for i in range(7)) + Q(d, d + 6) ** t * Q(d + 6, t - 1)


@cache
def product(t, fresh, j, s, e):
    out = Q(1)
    for i in range(0 if fresh else 1, j + 1):
        loss = s + max(0, e - s - i - 1)
        if t - loss < 2:
            return None
        out *= atom(t - loss, 2 if i == 0 else 6)
    return out


@lru_cache(16384)
def factor(fresh, j, s, e, top, ratio):
    if top < 2:
        return None
    best = None
    for t in [top] if ratio == 1 else range(2, top + 1):
        cap = product(t, fresh, j, s, e)
        if cap is not None:
            weight = ratio**t * cap
            best = weight if best is None else min(best, weight)
    return best


def read(path):
    with path.open() as f:
        header = next(f)
        if len(header.split()) != 23:
            raise ValueError("envelope header")
        rows = [list(map(int, line.split())) for line in f]
    if len(rows) != 97:
        raise ValueError("envelope length")
    for i, row in enumerate(rows):
        if len(row) != 23 or row[0] != i or row[2] <= 0 or any(x < 0 for x in row):
            raise ValueError("bad envelope", i)
        if i and any(a > b for a, b in zip(rows[i - 1][1:], row[1:], strict=True)):
            raise ValueError("nonmonotone envelope", i)
    return rows


def least(*choices):
    return min((u for u in choices if u is not None), default=None)


class Price:
    def __init__(self, level, envelope):
        self.rows = envelope
        self.k = 1 << level
        self.limit = 2 * self.k
        self.base = phi(self.k, 8)[0]
        self.level = level

    @lru_cache(32768)
    def basic(self, b, p):
        # Here b is four times the coefficient before the p integrations.
        den = 4 << p
        if b < 8 * den:
            raise ArithmeticError("no scale gain", b, p)
        weight = up(UNIT * phi(self.k * den, b)[1] * b**p, self.base * den**p)
        i = power(self.limit * 4, b)
        return weight, self.rows[i]

    def raw(self, a, p, j=0, kind="choose"):
        weight, m = self.basic(4 * a, p)
        if kind == "area":
            if j > 4:
                raise ArithmeticError("border moment")
            return weight * m[1 if j == 0 else 18 + j]
        if j > 8:
            raise ArithmeticError("moment")
        return weight * m[2 + j]

    @lru_cache(32768)
    def slope(self, a, b, p):
        # z <= limit / a. A chord in logarithmic coordinates supplies
        # decay z^-t, using an integer exponent certified by cross-products.
        if not 0 < a < self.limit:
            raise ArithmeticError("slope range")
        n = self.k * (4 << p)
        x = phi(n, b)[0]
        y = phi(n * a, b * self.limit)[1]
        t = 0
        # Rounding the ratio upward at each step is safe.
        while y * self.limit <= x * a:
            y = up(y * self.limit, a)
            t += 1
        return t

    def run(self, a, d, s, p, fixed, j, deep):
        # A fresh run followed by j switches, or j switches alone.
        fresh = not deep
        scale2 = GROWTH[j] * (2 if fresh else 1)
        v2 = max(2 * (d + 1), scale2) if fresh else scale2
        divisor = 2 if fresh and not fixed else 1
        b = min(2 * a * v2 // divisor, 128 * (4 << p))
        if b < 8 * (4 << p):
            return None
        e = s + j - int(deep and fixed)
        t = self.slope(a, b, p) - p
        ratio = max(Q(1), Q(b * divisor, 2 * a * scale2))
        cap = factor(fresh, j, s, e, t, ratio)
        if j == 0 and (s == 0 or d <= 8) and t > s + 1:
            cap = least(cap, 1 + Q(d + 1, t - s - 1))
        if cap is None:
            return None
        weight, m = self.basic(b, p)
        return times(weight * m[10 + e if e else 2], cap)

    @lru_cache(32768)
    def many(self, a, d, s, p=0, fixed=False):
        """Step at least d, s prescribed positive prefix positions."""
        limit = 8 - s + int(fixed)
        if a >= 7 * (1 << p) and not fixed:
            limit = min(limit, 4)
        value = 0
        best = None
        for j in range(limit):
            term = self.run(a, d, s, p, fixed, j, False)
            if term is None:
                break
            value += term
            last = self.run(a, d, s, p, fixed, j + 1, True)
            if last is not None:
                best = least(best, up(value + last, factorial(s)))
        return best

    @lru_cache(32768)
    def mark(self, a, b, p=0, depth=4):
        """Cumulative count, allowing the empty list in the unmarked sum."""
        upper = self.raw(a, p, len(b))
        if not b or depth == 0 or a > 19 * (1 << p) or upper == 0:
            return upper
        cost = self.many(a, 2, len(b), p)
        if cost is None or cost >= upper:
            return upper
        w = a + sum(b)
        for tail in (b, b[1:]):
            cost += up(self.mark(a + w, tail, p + 1, depth - 1) << p, w)
        return min(cost, upper)

    @lru_cache(8192)
    def forced(self, a, b, p, limit=4):
        """Cumulative nonempty forced lists with given prefix coefficients."""
        direct = self.many(a, 2, len(b), p)
        cost = self.many(a, limit + 1, len(b), p)
        if cost is None:
            return direct
        for w, c, t, m in expand(a, b, 2, limit):
            cost += up(m * self.mark(c, t, p + 1) << p, w)
        return least(cost, direct)

    def fixed(self, a, b, limit=4, starts=1):
        # At most 'starts' equations, with right sides spanning 12 integers.
        cost = self.many(a, limit + 1, len(b), fixed=True) * starts
        for w, c, t, m in expand(a, b, 1, limit):
            cost += m * min(starts, up(12, w)) * self.mark(c, t)
        return cost

    def unit(self):
        return self.raw(64, 0)

    def delta(self, c):
        # A first difference at an argument through k/c.
        high = self.many(c, 6, 0, fixed=True)
        for d, _, t, m in expand(1, (), 3, 5):
            high += m * self.mark(c * (d + 1), tuple(c * w for w in t))
        return (
            self.fixed(2 * c, (), 2)
            + 2 * self.raw(6 * c, 0)
            + self.forced(3 * c, (), 0, 2)
            + self.mark(3 * c, (c,))
            + 2 * high
            + 2 * self.unit()
        )

    def leading(self):
        odd = self.many(2, 6, 0, fixed=True)
        for d, _, t, m in expand(1, (), 4, 5):
            odd += m * self.mark(2 * (d + 1), tuple(2 * w for w in t))
        proper = 12 * self.many(3, 5, 1, fixed=True)
        for w, c, t, m in expand(3, (1,), 2, 4):
            proper += up(12, w) * m * self.mark(c, t)
        return odd, 2 * self.delta(3), proper

    def area(self, a, p):
        # Sum the relative lengths of the marks. The first three steps
        # need just the unmarked and singly marked area moments.
        z = self.many(a, 4, 1, p)
        if z is None:
            return None
        for d, _, b, count in expand(1, (), 2, 3):
            c = (d + 1) * a
            cost = self.mark(c, tuple(a * t for t in b), p + 1)
            more = self.raw(c, p + 1, len(b), "area")
            z += up(count * (d * cost + up(more, d + 1)) << p, d * a)
        return z

    def cut(self, i):
        s = 1 << i
        a = 8 * s - 1
        free = up(self.raw(2 * a, i), 8**i)
        z = self.forced(a, (), i)
        y = self.forced(a, (1,), i)
        best = None if z is None or y is None else up(z + y, 8**i)
        if i:
            p = i - 1
            # Drop the first excess and count its allowable interval.
            c = self.forced(a, (), p)
            v = self.forced(a, (1,), p)
            if c is not None and v is not None:
                best = least(best, up((8 * a + self.limit) * (c + v), 8 * a * 16**p))
            mass = self.area(a, p)
            size = self.many(a, 2, 1, p)
            if mass is not None and size is not None:
                best = least(best, up(8 * a * size + self.limit * mass, 8 * a * 16**p))
        if best is None:
            raise ArithmeticError("no forced bound", i)
        return free + best

    def moving(self, depth):
        cost = sum(self.cut(i) for i in range(depth))
        a = 8 * (1 << depth) - 1
        size = self.raw(a, depth - 1) + self.raw(a, depth - 1, 1)
        mass = self.raw(a, depth - 1, 0, "area")
        last = up(8 * a * size + self.limit * mass, 8 * a * 16 ** (depth - 1))
        return 3 * (cost + last)

    def five(self, depth):
        # The marked pattern at step five over a free list.
        cost = 0
        for j in range(1, depth + 1):
            a = 10 * (1 << j) - 4
            end = 3 * self.raw(2 * a, j) + 2 * self.forced(a, (), j, 3)
            if j == depth:
                more = self.mark(a, (4,), j)
            else:
                more = self.forced(a, (4,), j, 3)
            cost += up(end + more, 10**j)
        return 2 * cost

    def not_dividing(self, d, b):
        a = d + 1
        # Include an empty tail, and all tails of step five or more.
        cost = 2 * self.unit() + 2 * self.many(a, 5, len(b))
        special = d == 5 and b == (4,)
        if special:
            cost += self.five(12)
        for w, c, t, m in expand(a, b, 2 if special else 1, 4):
            g = gcd(d, w)
            lcm = d * w // g
            if 12 % g == 0:
                z = self.mark(c, t) * (up(12, lcm) + 2)
            else:
                # Two negative evaluations. Sum over the solutions of
                # dx+wy=l at the spacing of the common period.
                z = 2 * (self.mark(c, t) + up(self.mark(c, t, 1), lcm))
            cost += m * z
        return cost

    def bounds(self):
        odd, full, proper = self.leading()
        out = dict(
            shift=3 * self.raw(16, 0),
            moving=self.moving(14),
            odd=odd,
            full=full,
            proper=proper,
        )
        for d, _, b, m in expand(1, (), 3, 31):
            a = d + 1
            if d in (3, 4, 6):
                if d == 3 and not b:
                    cost = 2 * self.delta(4)
                else:
                    cost = self.fixed(a, b, 4, 12 // d)
            elif d <= 12:
                cost = self.not_dividing(d, b)
            else:
                cost = 2 * self.mark(a, b)
            key = f"d{d}" if d <= 8 else "d9_12" if d <= 12 else "d13_31"
            out[key] = out.get(key, 0) + cost * m
        out["d32_up"] = 2 * self.many(1, 32, 0, fixed=True)
        out["total"] = sum(out.values())
        return out

    @classmethod
    def clear(cls):
        for fn in (cls.basic, cls.slope, cls.many, cls.mark, cls.forced):
            fn.cache_clear()


def calculate(first, last):
    env = read(HERE / "envelope.tsv")
    for level in range(first, last + 1):
        test = Price(level, env)
        out = test.bounds()
        if level == first:
            print("level", *out, sep="\t")
        print(level, *(up(10**6 * v, UNIT) for v in out.values()), sep="\t", flush=True)
        if out["total"] >= Q(14, 5) * UNIT:
            raise ArithmeticError(level, "insufficient margin")
        Price.clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=36)
    parser.add_argument("--last", type=int, default=95)
    args = parser.parse_args()
    calculate(args.first, args.last)
