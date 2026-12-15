"""Replay every expansion on direct gap lists, including the terms left out."""

from collections import Counter
from functools import cache
from itertools import product
from diagram import TABLE, RANGES, HERE, configure, extra, candidate
import sys

sys.path.insert(0, str(HERE.parent / "forest"))
from audit import lists  # noqa:E402


def terms(source, lo, hi):
    with source.open() as f:
        a, b, s = map(int, next(f).split())
        assert a == lo and b == hi
        for i in range(s):
            cut, n, *v = map(int, next(f).split())
            D = tuple(v[:n])
            c, r, *w = v[n:]
            assert len(w) == r and D and c and (cut == -1 or cut >= 0)
            yield cut, D, tuple(w), c
        assert next(f, None) is None


def replay(folder, limit=128):
    configure()
    values = [[0] * (limit + 1) for d in range(65)]
    groups = [[] for i in range(limit // 2 + 1)]
    for m, e, b in lists(limit):
        if e <= 64:
            values[e][m] += 1
        if m < len(groups):
            groups[m].append((e, b))
    with (HERE.parent / "spectrum" / "steps.tsv").open() as f:
        next(f)
        for k in range(1, limit + 1):
            i, *r = map(int, next(f).split())
            assert k == i and r == [v[k] for v in values[1:32]]

    @cache
    def evaluate(D, b, lo, hi):
        # Restrict the inner step to the indicated interval.
        C = 2 * D[-1]
        w = C - sum(b)
        z = sum(D)
        n = (limit - z) // w
        assert w > sum(b) and n < len(groups)
        t = Counter()
        for m in range(n + 1):
            for e, V in groups[m]:
                if lo <= e <= hi:
                    for v in product(V, repeat=len(b)):
                        k = z + C * m - sum(x * y for x, y in zip(v, b, strict=True))
                        if k <= limit:
                            t[k] += 1
        for stride in D:
            for k in range(stride, limit + 1):
                if k - stride in t:
                    t[k] += t[k - stride]
        return t

    def add(out, D, b, c, lo=0, hi=limit):
        if sum(D) > limit:
            return
        for k, v in evaluate(D, b, lo, hi).items():
            out[k] += v * c

    checks = 0
    for left, right in RANGES:
        parts = [[0] * (limit + 1) for _ in values]
        for cut, D, b, c in terms(folder / f"plan{right}", left, right):
            add(parts[D[0]], D, b, c)
            if cut > 0:
                add(parts[D[0]], D, b, -c, 1, cut - 1)
        if right > 16384:
            if right > 28672:
                add(parts[7], (7,), (2, 4), 1, 0, 0)
                add(parts[7], (7,), (2, 4), 1, 2)
            if candidate(right, 8, 3):
                add(parts[8], (8, 32), (1, 2, 4, 16), 1)
                add(parts[8], (8,), (1, 2, 4), 1, 0, int(right > 32768))
                add(parts[8], (8,), (1, 2, 4), 1, 3)
            else:
                add(parts[8], (8,), (1, 2, 4), 1)
        for d in range(16, 65):
            for b, c in TABLE[d].items():
                if not candidate(right, d, len(b)):
                    add(parts[d], (d,), b, c)
        for d in range(16 if right == 16384 else 1, 65):
            assert parts[d] == values[d], (right, d)
            checks += limit
    # The extra columns for the first inner step at powers of two.
    output = {d: [0] * (limit + 1) for d in (16, 32)}
    for cut, D, b, c in terms(folder / "free" / "plan49152", 8192, 49152):
        assert cut == -1 and len(b) <= 3
        add(output[D[0]], D, b, c)
    for D, b, c in extra(49152):
        if len(b) > 3:
            add(output[D[0]], D, b, c)
    for d, v in output.items():
        b = tuple(1 << i for i in range(d.bit_length() - 1))
        t = [0] * (limit + 1)
        add(t, (d,), b, 1, 1, 1)
        assert v == t
        checks += limit
    print(
        f"{checks:,} step counts from expanded plans match direct gap lists through length {limit}.",
        flush=True,
    )
