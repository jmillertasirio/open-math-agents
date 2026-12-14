"""Cross-check the profiles, periodic counts and small inputs of the range proof."""

from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import comb, gcd
from pathlib import Path

from profiles import expand

HERE = Path(__file__).resolve().parent


def check(ok, *details):
    if not ok:
        raise ValueError(details)


def choices(gaps):
    if gaps:
        for p in accumulate(gaps):
            if p == gaps[0] or p % gaps[0]:
                yield p


def small(limit):
    def visit(gaps, m):
        yield gaps
        for p in choices(gaps):
            if p + m <= limit:
                yield from visit((p,) + gaps, m + p)
        for p in range(m + 1, limit - m + 1):
            yield from visit((p,) + gaps, m + p)

    yield from visit((), 0)


def sample(test, marks, tails):
    # Enumerate actual lists over an uneven tail, using only the
    # integer gap rule. Carry a second list for P+1 to recover slopes.
    a = 7
    ceiling = max(len(x) for x in marks)
    count = 0
    for tail in tails:
        m = sum(tail)
        mark_points = tuple(accumulate(tail))
        for y in (1, 2 * m + 3):
            p = m + y
            observed = Counter()

            def grow(gaps, larger):
                nonlocal count
                n = sum(gaps)
                step = sum(larger) - n
                if step > test:
                    return
                check(step >= 1, "slope")
                if step < test:
                    check(
                        tuple(
                            i
                            for i, t in enumerate(accumulate(gaps))
                            if t in choices(gaps)
                        )
                        == tuple(
                            i
                            for i, t in enumerate(accumulate(larger))
                            if t in choices(larger)
                        ),
                        "changed legality",
                        gaps,
                    )
                vals = tuple(zip(accumulate(gaps), accumulate(larger), strict=True))
                for b in marks:
                    for pos in combinations(vals, len(b)):
                        x = a * n
                        z = a * step
                        for t, (first, second) in zip(b, pos, strict=True):
                            x += t * first
                            z += t * (second - first)
                        observed[b, x, z] += 1
                        count += 1
                if step < test:
                    for x, z in vals:
                        if x == gaps[0] or x % gaps[0]:
                            grow((x,) + gaps, (z,) + larger)

            grow((p,) + tail, (p + 1,) + tail)
            predicted = Counter()
            for b in marks:
                for w, c, t, weight in expand(a, b, 1, test):
                    for pos in combinations(mark_points, len(t)):
                        amount = (
                            w * y
                            + c * m
                            + sum(q * v for q, v in zip(t, pos, strict=True))
                        )
                        predicted[b, amount, w] += weight
            check(observed == predicted, "profile", test, ceiling, p, tail)
    return count


def kernels():
    pairs = set()
    for d, _, b, _ in expand(1, (), 5, 12):
        if d == 6:
            continue
        for w, _, _, _ in expand(d + 1, b, 1, 4):
            pairs.add((d, w))
    count = 0
    for d, w in pairs:
        g = gcd(d, w)
        period = d * w // g
        # Positive multiples in a rectangle, without using a congruence formula.
        cap = 2 * period + 24
        pop = Counter(
            x + y for x in range(d, cap + 1, d) for y in range(w, cap + 1 - x, w)
        )
        for n in range(cap + 1):
            check(g == 1 or n % g == 0 or pop[n] == 0, "support", d, w, n)
            check(period * pop[n] <= period + n, "count", d, w, n)
            if n >= period + 1:
                check(pop[n] - pop[n - period] == int(n % g == 0), "period", d, w, n)
            if 12 % g == 0:
                diff = pop[n] - pop[n - 1] - pop[n - 12] + pop[n - 13]
                check(
                    abs(diff) <= (12 + period - 1) // period + 2, "difference", d, w, n
                )
            count += 1
    print(
        f"Checked {count:,} arguments across {len(pairs):,} pairs of free coefficients."
    )


def initial():
    rows = [
        list(map(int, line.split()))
        for line in (HERE / "envelope.tsv").read_text().splitlines()[1:]
    ]
    census = [Counter() for _ in range(1025)]
    with (HERE.parent / "census.tsv").open() as f:
        next(f)
        for line in f:
            n, h, a, *_ = map(int, line.split())
            census[n][h] = a
    heights = Counter()
    for gaps in small(48):
        heights[sum(gaps), len(gaps)] += 1
    check(
        heights
        == Counter({(n, h): a for n in range(49) for h, a in census[n].items()}),
        "height census",
    )
    sums = [0] * 23
    for n, data in enumerate(census):
        for h, c in data.items():
            sums[1] += c * (h + 1)
            for j in range(9):
                sums[2 + j] += c * comb(h, j)
                if j > 0:
                    sums[10 + j] += c * (h + 9) ** j
                    if j <= 4:
                        sums[18 + j] += c * (h + 1) * comb(h, j)
        if not n:
            continue
        # A partial sum gives a rational lower bound on the denominator.
        price = t = Q(1)
        for j in range(1, 60):
            t *= Q(n, j << (j - 1))
            price += t
        octaves = rows[(n - 1).bit_length()]
        for j in range(1, len(sums)):
            check(octaves[j] * price >= sums[j], "initial estimate", n, j)
    print(
        f"Rechecked {sum(heights.values()):,} small lists and 22 envelopes through 1,024."
    )


def main():
    initial()
    kernels()
    marks = [(), (7,), (3, 5), (1, 4, 2)]
    short = sample(4, marks, small(12))
    longer = sample(31, [()], [(), (1,), (3, 1), (4, 2, 1), (5, 2, 2, 1), (1,) * 5])
    print(
        f"All {short + longer:,} concrete lengths and slopes agree with the grouped profiles."
    )


if __name__ == "__main__":
    main()
