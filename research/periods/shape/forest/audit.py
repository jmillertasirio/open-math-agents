"""Check the geometric expansion against the gap rule and independent tables."""

from collections import Counter
from itertools import accumulate, product
from math import gcd
from pathlib import Path
from plan import ROOTS, plan, requests, tree

HERE = Path(__file__).resolve().parent


def lists(limit):
    # Coefficient of the first free gap in each of the current gaps.
    def walk(m, gaps, a):
        yield m, sum(a), (0, *accumulate(reversed(gaps)))
        if not m:
            for p in range(1, limit + 1):
                yield from walk(p, (p,), (1,))
            return
        for i, p in enumerate(accumulate(gaps)):
            if m + p > limit:
                break
            if not i or p % gaps[0]:
                yield from walk(m + p, (p, *gaps), (sum(a[: i + 1]), *a))
        for p in range(m + 1, limit - m + 1):
            yield from walk(m + p, (p, *gaps), (1, *(0 for _ in gaps)))

    yield from walk(0, (), ())


def fixture(dst, budget, n):
    hist = Counter()
    for cut, d, b in tree(n, {}, budget=budget):
        a = 2 * d[-1]
        if cut or len(b) > 3 or n * (1 << len(b)) > a * budget:
            continue
        g = gcd(a, *b)
        key = tuple(i // g for i in (a, *b))
        z = (n - sum(d)) // g
        if z >= 0:
            hist[key] = max(z, hist[key])
    (dst / "hist.txt").write_text("\n".join(requests(hist)) + "\n")
    return plan(dst, n // 2, n, hist, budget=budget)


def stored(dst, n):
    data = (dst / f"known{n}.bin").read_bytes()
    assert len(data) == 16 * 11 * (n + 1)
    step = 16 * (n + 1)
    return {
        d: [
            int.from_bytes(data[j : j + 16], "little", signed=True)
            for j in range((d - 1) * step, d * step, 16)
        ]
        for d in range(1, 12)
    }


def compare(dst, n, rows, test=120):
    # Replay every term omitted from the exact part through test,
    # using the unexpanded series directly at the leaves.
    known = stored(dst, n)
    answer = [[0] * 12]
    with (HERE.parent / "spectrum" / "steps.tsv").open() as f:
        next(f)
        for k in range(1, test + 1):
            m, *t = map(int, next(f).split()[:12])
            assert m == k
            answer.append([0, *t])
    by_length = [[] for i in range(test // 2 + 1)]
    for m, e, b in lists(test // 2):
        by_length[m].append((e, b))
    for m in range(1, test // 2 + 1):
        c = Counter(e for e, b in by_length[m])
        for d in range(1, 12):
            assert c[d] == answer[m][d]
    branches = 0
    selections = 0
    for (cut, d, b), v in rows.items():
        if cut < 0:
            continue
        a = 2 * d[-1]
        index = sum(d)
        upper = (test - index) // (a - sum(b))
        if upper < 0:
            continue
        branches += 1
        poly = [0] * (test + 1)
        for m in range(upper + 1):
            for e, h in by_length[m]:
                if e < cut:
                    continue
                for positions in product(h, repeat=len(b)):
                    z = (
                        index
                        + a * m
                        - sum(i * j for i, j in zip(b, positions, strict=True))
                    )
                    if z <= test:
                        poly[z] += v
                        selections += 1
        for stride in d:
            for x in range(stride, test + 1):
                poly[x] += poly[x - stride]
        for x in range(1, test + 1):
            known[d[0]][x] += poly[x] - poly[x - 1]
            if x >= 12:
                known[d[0]][x] -= poly[x - 12]
            if x >= 13:
                known[d[0]][x] += poly[x - 13]
    for d in ROOTS:
        for k in range(1, test + 1):
            v = sum(
                sign * answer[k - j][d]
                for j, sign in [(0, 1), (1, -1), (12, -1), (13, 1)]
                if j <= k
            )
            assert v == known[d][k], (d, k, v, known[d][k])
    print(
        f"{branches} residual terms with {selections} selections give all {len(ROOTS) * test} signed differences.",
        flush=True,
    )


def check_losses(dst, n):
    known = stored(dst, n)
    series = [[0] * 12]
    with (HERE.parent / "spectrum" / "steps.tsv").open() as f:
        next(f)
        for i in range(1, n + 1):
            k, *r = map(int, next(f).split()[:12])
            assert k == i
            series.append([0, *r])
    checks = 0
    prev = n // 2
    for line in (dst / "Cost.log").read_text().splitlines():
        w = line.split()
        hi, *v = map(int, w[:12])
        assert len(v) == 11 and min(v) >= 0 and prev < hi <= n
        for d in ROOTS:
            for k in range(prev + 1, hi + 1):
                y = (
                    series[k][d]
                    - series[k - 1][d]
                    - series[k - 12][d]
                    + series[k - 13][d]
                )
                assert known[d][k] - v[d - 1] <= y, (d, k)
                if d == 1 and k % 2 == 0:
                    assert y == known[d][k] == 0
                checks += 1
        prev = hi
    assert prev == n
    print(
        f"{checks:,} bounds on individual steps passed against the reference table.",
        flush=True,
    )
