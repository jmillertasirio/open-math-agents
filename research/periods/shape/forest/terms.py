"""Expand a marked series by one progression, with independent border marks."""

from collections import Counter
from functools import cache
import itertools


def catalog(limit, heights=None):
    rows = [[] for i in range(limit + 1)]

    def visit(d, gaps, weights, edges):
        # Each gap before P has a coefficient of P, coefficients of selected
        # prefixes, and a flag for a run created by reaching P.
        if heights is not None:
            heights[d, len(weights), len(gaps) + 1] += 1
        elif d:
            # The suffixes down to and including the original free gap.
            W = [(1, [0] * len(weights))]
            for j, row, _ in reversed(gaps):
                a, b = W[-1]
                W.append(
                    (
                        a + j,
                        [x + (row[i] if i < len(row) else 0) for i, x in enumerate(b)],
                    )
                )
            assert W[-1] == (d, list(weights))
            rows[d].append((W, edges))
        if gaps:
            first = gaps[0][0]
            coefficient = 0
            for i, (p, _, _) in enumerate(gaps):
                coefficient += p
                if d + coefficient > limit:
                    break
                if i and coefficient % first == 0:
                    continue
                # Copy a prefix stopping strictly before P.
                new = tuple(
                    sum(row[j] if j < len(row) else 0 for _, row, _ in gaps[: i + 1])
                    for j in range(len(weights))
                )
                head = (coefficient, new, not i and gaps[0][2])
                visit(
                    d + coefficient,
                    (head, *gaps),
                    tuple(x + y for x, y in zip(weights, new, strict=True)),
                    edges,
                )
        if 2 * d <= limit:
            # Copy through P and choose one more old prefix (possibly zero).
            banned = edges
            if gaps and gaps[0][2]:
                banned |= 1 << (len(weights) - 1)
            head = (d, (*weights, 1), True)
            visit(2 * d, (head, *gaps), (*(2 * x for x in weights), 1), banned)

    visit(1, (), (), 0)

    return rows


THRESHOLD = 16
table = catalog(THRESHOLD)


@cache
def step(e, C, weights):
    assert 1 <= e <= THRESHOLD and C > 2 * sum(weights) and all(v > 0 for v in weights)
    groups = Counter()
    for W, edges in table[e]:
        # All choices on the old list or the new suffixes through P.
        for q in itertools.product(range(len(W) + 1), repeat=len(weights)):
            rem = []
            a = [v * C for v in W[-1][1]]
            w = e * C
            for option, v in zip(q, weights, strict=True):
                if not option:
                    rem.append(v)
                else:
                    t, b = W[option - 1]
                    w -= v * t
                    for i, x in enumerate(b):
                        a[i] -= v * x
            s = edges
            # Inclusion and exclusion on the edges joining successive marks.
            while True:
                b = list(rem)
                z = 0
                for i, v in enumerate(a):
                    z += v
                    if s >> i & 1:
                        continue
                    b.append(z)
                    z = 0
                assert (
                    not z and all(x > 0 for x in b) and sum(b) == w - C + sum(weights)
                )
                assert sum(b) < w and w >= e * (C - sum(weights))
                groups[w, tuple(sorted(b))] += (-1) ** s.bit_count()
                if not s:
                    break
                s = (s - 1) & edges
    return [(w, b, v) for (w, b), v in groups.items() if v]


def cores():
    for e, group in enumerate(table[:17]):
        if e < 2:
            continue
        for items, edges in group:
            f = len(items[-1][1])
            yield " ".join(
                map(str, (e, f, len(items), *(u for t, b in items for u in (t, *b))))
            )


def powers():
    top = 65536 // (17 * 17)
    rows = Counter()
    catalog(top, rows)
    return (
        "\n".join(
            f"{e} {f} {j} {count}"
            for (e, f, j), count in sorted(rows.items())
            if e >= 8
        )
        + "\n"
    )


def emit():
    return "\n".join(cores()) + "\n"


if __name__ == "__main__":
    print(emit(), end="")
