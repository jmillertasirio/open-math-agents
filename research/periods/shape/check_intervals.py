"""Check coverage and the final arithmetic in the saved comparisons.
This does not prove the estimates underlying the columns.
"""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from math import factorial

HERE = Path(__file__).resolve().parent
MICRO = 10**6


def rows(source):
    with (HERE / source).open() as f:
        length = len(next(f).split("\t"))
        for line in f:
            v = line.rstrip("\n").split("\t")
            assert len(v) == length, source
            yield v


def ints(src):
    return [tuple(map(int, row)) for row in rows(src)]


def exact():
    a = [1]
    gaps = []
    for row in rows("../compact/results.tsv"):
        k, v, d, r, delta = map(int, row[:5])
        assert k == len(a) and v == d + r and v > 0 and delta == v - a[-1]
        a.append(v)
        if k < 14:
            continue
        gap, h1, h2 = map(int, row[5:])
        assert (
            gap == v - a[k - 1] - a[k - 12] + a[k - 13]
            and gap > 0
            and h1 > 0
            and h2 >= 0
        )
        assert h1 + h2 == 2 * gap
        gaps.append((Fraction(gap, a[(k - 1) // 4]), k))
    assert min(gaps) == (Fraction(7890, 7729), 280)
    assert len(gaps) == 8179
    print(
        f"{len(gaps):,} individual differences through length {k:,}. Least ratio to the quarter-length count is {min(gaps)[0]}."
    )
    return k


def short():
    # Inclusive integer endpoints. Parity rows are ordered even then odd.
    for directory, path in (("bands", "bounds.tsv"), ("forest", "margins.tsv")):
        data = ints(f"{directory}/{path}")
        assert len(data) % 2 == 0 and data
        for a, b in zip(data[::2], data[1::2], strict=True):
            first, last = a[:2]
            assert b[:2] == (first, last)
            assert last - first + 1 == 1 << ((first - 1).bit_length() - 9)
            margins = []
            for j, t in enumerate([a, b]):
                _, _, parity, k, *v = t
                assert parity == j and k % 2 == j and first <= k <= last
                if directory == "bands":
                    cap, *columns, diff, raw = v
                    base = first - 1
                    scale = int(
                        sum(
                            Fraction(
                                base**j, 8**j * factorial(j) * 2 ** (j * (j - 1) // 2)
                            )
                            for j in range(24)
                        )
                    )
                    assert cap >= 16 and len(columns) == 11
                    assert sum(columns) <= diff < sum(columns) + len(columns)
                    assert raw > 0 and diff == MICRO * raw // scale
                else:
                    pos, *costs, total, diff = v
                    assert len(costs) == 6 and min(costs) >= 0
                    assert sum(costs) - 5 <= total <= sum(costs)
                    assert diff == pos - total
                margins.append(diff)
            yield directory, first, last, margins


def charges():
    bounds = ints("bridge/charges.tsv")
    assert len(bounds) == 9
    u = 7680
    for i, (a, b, c, d) in enumerate(bounds, 13):
        assert a == u and b == 1 << i and 0 < c <= d
        u = b
    for folder, e1, e2 in (("near", 17, 18), ("bridge", 18, 24)):
        table = ints(folder + "/costs.tsv")
        assert len(table) == 2 * (e2 - e1)
        for e in range(e1, e2):
            i = 2 * (e - e1)
            left, right = 1 << e, 2 << e
            x, y = (left - 14) // 8, (right - 6) // 8
            assert bounds[0][0] < x <= y <= bounds[-1][1]
            margins = []
            for parity, row in enumerate(table[i : i + 2]):
                u, p, *costs, total, location = row
                assert (u, p) == (e, parity) and len(costs) == 13 and min(costs) >= 0
                assert (costs[0] == 0) == (parity == 0)
                assert left <= location < right and location % (left // 256) == 0
                assert max(costs) <= total <= sum(costs)
                main = 3 * min(t[2 + p] for t in bounds if t[0] < y and x <= t[1])
                margins.append(main - total)
            yield folder, left, right, margins


def later():
    data = ints("window/costs.tsv")
    assert len(data) == 12
    for j, row in enumerate(data, 24):
        e, *terms, odd, even_total, odd_total = row
        assert e == j and len(terms) == 11 and min(terms) >= 0 and odd >= 0
        assert max(terms) <= even_total <= sum(terms)
        assert max(odd, even_total) <= odd_total <= even_total + odd
        yield "window", 1 << j, 2 << j, [3300000 - even_total, 6000000 - odd_total]
    main = 3 * 938000
    data = ints("range/costs.tsv")
    assert len(data) == 60
    for j, row in enumerate(data, 36):
        e, *terms, total = row
        assert e == j and len(terms) == 14 and min(terms) > 0
        assert 0 <= sum(terms) - total < len(terms)
        yield "range", 1 << j, 2 << j, [main - total]
    # The infinite comparison has two independent routes for its final step.
    # At this scale the lower bound for each of the three gains is Phi(k/8).
    tail = list(rows("beyond/costs.tsv"))
    assert [v[0] for v in tail] == [
        "shift",
        "moving",
        "odd",
        "full",
        "proper",
        "d3",
        "d4",
        "d5",
        "d6",
        "d7",
        "d8",
        "d9_12",
        "d13_31",
        "d32_up",
        "total",
    ]
    v = [int(t[1]) for t in tail]
    # The last column sums before rounding upwards. Each separate term also
    # rounds up. Check both as a precaution.
    assert min(v) > 0 and 0 <= sum(v[:-1]) - v[-1] < len(v) - 1
    assert sum(v[:-1]) < 212000 and v[-1] == 167008
    yield "beyond", 1 << 96, None, [3 * MICRO - v[-1]]


def alternative():
    main = 3 * 938000
    summary = list(rows("discrete/prices.tsv"))
    assert len(summary) == 13 and summary[-1][0] == "total"
    margins = []
    for j in (1, 2):
        v = [int(t[j]) for t in summary]
        assert min(v) > 0 and 0 <= sum(v[:-1]) - v[-1] < len(v) - 1
        margins.append(main - v[-1])
    yield "discrete", 1 << 96, None, margins


def coverage(last, intervals):
    summary = defaultdict(list)
    for name, a, b, c in intervals:
        assert last is not None and last <= a <= last + 1 and (b is None or a < b)
        assert min(c) > 0, (name, a, c)
        summary[name].append((a, b, c))
        last = b
    assert last is None
    for name, v in summary.items():
        a, b = v[0][0], v[-1][1]
        stop = str(b) if b is not None else "unbounded"
        print(
            f"{name:10} {a} through {stop} in {len(v)} interval(s), least margin {min(min(q) for _, _, q in v)} millionths of the local scale."
        )


if __name__ == "__main__":
    assert __debug__
    coverage(exact(), [*short(), *charges(), *later()])
    print("Alternative last interval")
    coverage(1 << 96, alternative())
    print(
        "The saved inequalities cover all lengths from 14. See the individual proofs for their hypotheses."
    )
