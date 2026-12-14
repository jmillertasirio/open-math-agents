"""Exact upper bounds used in Sharper.md, including the short profiles."""

from collections import Counter
from functools import cache
from fractions import Fraction as Q

from constants import Interval, exp, log, log2, lt, root

TWO = Interval(2)
q = Q(1, 2)
SMALL = (9, 1650, 300000, 123000000, 5 * 10**10)
UNIFORM = (9, 300000, 10**10, 4 * 10**14, 10**19)


def profiles():
    # A sample with s unit gaps. Keep the coefficient of P separately.
    hist = Counter()

    def walk(s, gaps, d, used):
        if d > 11:
            return
        if d >= 2 and len(used) == s:
            w = sum(b for a, b, c in gaps)
            if w < (1 << s) - 1:
                raise ArithmeticError((s, gaps))
            hist[d, s, w == 1] += 1
        scale = s + 1
        head = scale * gaps[0][0] + gaps[0][2]
        a = b = c = 0

        def use(a, b, c, marks):
            p = scale * a + c
            if p == head or p % head:
                walk(s, [(a, b, c)] + gaps, d + a, marks)

        for ai, bi, ci in gaps:
            a += ai
            b += bi
            c += ci
            use(a, b, c, used)
        for i in range(1, s + 1):
            use(a, b + 1, c + i, used | {i})

    for s in range(4):
        walk(s, [(1, 0, 0)], 1, set())
    expected = [(1, 7, 12, 6), (1, 3, 2, 0), (1, 9, 8, 0), (1, 5, 4, 0)]
    for d in range(8, 12):
        counts = tuple(hist[d, s, False] + hist[d, s, True] for s in range(4))
        if counts != expected[d - 8] or hist[d, 1, True] != int(d % 2 == 0):
            raise ArithmeticError((d, counts))
    return expected


def checks():
    for j in (1, 2, 3):
        lt(9 ** (4 - j) * 10 ** (19 * j), UNIFORM[j] ** 4)
    for j in (1, 3):
        lt(SMALL[j - 1] * SMALL[j + 1], SMALL[j] ** 2)
    lt(exp(Q(128, 8 * 160**2)), "1.001")
    lt(exp(Q(128, 2**89)), "1.001")
    lt(Q(".49") * log2, log(Q(45, 32)))
    lt(Q(".56") * log2, log(Q(381, 256)))
    lt(Q(".169") * log2, log(Q(9, 8)))
    lt(Q(3, 2 * 90), Q(".159") * log2)
    lt(2 / exp(1), Q(".75"))
    lt(1 / log2 * Q(89, 88), 2)
    # R(bt) dwarfs the composition bound even after multiplying by k^16.
    x = 89
    v = Q(".69") * x - 4
    lt(16 * v + 4, 55 * v - 1485)
    lt(64 + 16 * (x + log(x + 1) / log2), 55 * v - 1485)
    # a bound on the weighted number of compositions at exponent 1
    lt(2 / exp(1), Q(3, 4))
    lt(6**4 * 24 * 4**5, 10**19)
    # switched singleton over a free list with a positive deeper mark
    lt(Q("1.01") * Q(21, 2) / 12, 2)
    lt((Q("1.01") * Q(27, 2) / 10) ** 2, 2)
    lt(Q("1.01") * Q(12, 10), 2)
    for i in range(5):
        a, b = q, Q(1)
        for j in range(5):
            a, b = b, b + (1 + (j == i)) * max(a, b / 2)
        if b < 13:
            raise ArithmeticError(i, b)


def evaluate(x, uniform, templates):
    h = 6 * root(x + 1)
    g = [a * TWO ** Q(j * x, 400) for j, a in enumerate(UNIFORM)] if uniform else SMALL

    @cache
    def B(j, b):
        if not (0 <= j <= 4 and 9 <= b <= 96):
            raise ArithmeticError(j, b)
        v = Q(b) / 8
        d = 0
        while 2 ** (d + 1) <= v:
            d += 1
        # 2^{-(x-3) log_2 v} is an exact rational at the endpoints.
        return (
            h
            * Q("1.001")
            * g[j]
            * 2 ** (d * (d - 1) // 2)
            * (v / 2**d) ** d
            * v ** (3 - x)
        )

    def U(j, b):
        return B(j, 3 * q * b) + Q(5, 4) * B(j + 1, 3 * q * b)

    def fixed(c, d, p, fresh_only=False):
        jmax = 5 - p
        out = Interval(0)
        for j in range(jmax + int(not fresh_only)):
            fresh = j < jmax
            growth = [2, 3, 5, 8, 13][j] if fresh else [4, 13 * q, 21 * q][jmax - 3]
            w = max(Q(1), Q(d + 1) / growth) ** 8 * 3**j * (Q(5, 3) if fresh else 1)
            if not j:
                w = 1 + Q(d + 1, 12)
            if not fresh and growth < d + 1:
                raise ArithmeticError(c, d, p)
            out += w * B(p + min(j, jmax - 1), c * max(d + 1, growth))
        return out

    out = {}
    first = U(1, 7) + B(0, 14)
    middle = (
        h
        * Q("1.001")
        * (g[0] + g[1] + Q(5, 4) * g[2])
        * (
            3 * TWO ** (Q(".49") * (6 - x))
            + TWO ** (Q(".56") * (3 - Q(".69") * x)) / (TWO ** Q(".56") - 1)
        )
    )
    last = h * (x + 1) * g[1] * TWO ** (-Q(".31") * x)
    out["moving cutoff"] = 3 * (first + middle + last)
    out["step 1"] = B(0, 10) + 8 * (B(2, 11) + U(2, 10)) + fixed(2, 5, 0)
    delta = fixed(6, 1, 0) + 2 * (B(0, 9) + B(1, 21 * q) + U(1, 9) + fixed(3, 3, 0))
    out["step 2 full"] = 2 * delta
    out["step 2 forced"] = 12 * (
        2 * B(1, 10) + 2 * B(2, 23 * q) + 2 * U(2, 10) + fixed(3, 3, 1)
    )
    out["step 3"] = 3 * delta + 4 * (fixed(5, 1, 1) + fixed(4, 2, 1))
    out["steps 4,6"] = 5 * (
        fixed(5, 1, 0) + 16 * (fixed(11 * q, 1, 2) + fixed(5, 2, 2))
    )
    marked = B(0, 9) + B(1, 19 * q) + 2 * U(1, 9)
    forced = B(0, 9) + Q("1.3") * B(1, 12) + U(1, 9) + 2 * (B(1, 21 * q) + U(1, 9))
    out["steps 5,7 repeated"] = 4 * (3 * B(0, 12) + 2 * forced)
    out["step 7 other"] = 2 * (2 * U(2, 8) + 2 * B(2, 11) + 3 * B(1, 10) + marked)
    out["step 5 other"] = 2 * (
        3 * B(1, 11)
        + 3 * B(2, 11)
        + 2 * (marked + U(1, 8))
        + B(0, 16)
        + 100 * (x + 1) * (B(0, 16) + U(0, 8))
    )
    z = Interval(0)
    for d, counts in enumerate(templates, 8):
        z += B(0, d + 1)
        for s in range(1, 4):
            z += counts[s] * (U(s, d + 1) + B(s, d + [0, 2, 5 * q, 9 * q][s]))
        if d % 2 == 0:
            z += B(1, d + 3 * q)
    out["steps 8-11"] = 2 * z
    out["steps 12+"] = 2 * (
        fixed(1, 12, 0, True)
        + 2 * B(2, 21 * q)
        + 3 * B(3, 23 * q)
        + B(4, 13)
        + 5 * Q(7, 6) ** 4 * B(4, 13)
        + 243 * Q(4, 3) ** 8 * B(4, 14)
    )
    out["shift"] = 3 * B(0, 16)
    out["total"] = sum(out.values())
    lt(out["total"], 2)
    return out


def main():
    checks()
    templates = profiles()
    finite = evaluate(89, False, templates)
    infinite = evaluate(120, True, templates)
    print("term\tcompact_ceil_1e6\tuniform_ceil_1e6")
    for name in finite:
        print(
            name,
            *[(10**6 * z[name].hi).__ceil__() for z in (finite, infinite)],
            sep="\t",
        )


if __name__ == "__main__":
    main()
