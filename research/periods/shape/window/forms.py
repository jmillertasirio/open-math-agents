"""Export the two finite sets of forms for Window.cpp."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "range"))
from profiles import expand  # noqa: E402


def placements(coefficients):
    """Choose a prefix for each coefficient. Rank zero means the empty prefix."""
    for size in range(len(coefficients) + 1):
        for ranks in product(range(size + 1), repeat=len(coefficients)):
            w = [0] * (size + 1)
            for i, c in zip(ranks, coefficients, strict=True):
                w[i] += c
            if all(w[1:]):
                yield tuple(w[1:])


def check_shapes():
    for c in ((1,), (2,), (1, 2), (4,), (2, 4), (1, 2, 4)):
        d = 1 + sum(c)
        table = Counter()
        for w, a, b, num in expand(1, (), d, d):
            assert (w, a) == (d, d + 1)
            table[b] += num
        assert table == Counter(placements(c))


def dump(a, b, lo, hi):
    print(0, a, len(b), *b, lo, hi)
    forms = [(d, *r) for d in range(lo, hi + 1) for r in expand(a, b, d, d)]
    print(len(forms))
    for d, w, c, t, num in forms:
        assert a * d <= w and c == a + w and num > 0
        if a >= 6 and sum(b) < a:
            assert (d == 1) == (w < 2 * a)
        print(d, w, c, num, len(t), *t)


def generate():
    check_shapes()
    items = {}

    def want(a, b, lo, hi):
        oldlo, oldhi = items.get((a, b), (lo, hi))
        items[a, b] = min(lo, oldlo), max(hi, oldhi)

    want(1, (), 1, 31)
    for a in (2, 3, 4, 5, 6, 8):
        want(a, (), 1 if a >= 5 else 2, 11 if a == 2 else 7)
    for d, _, b, _ in expand(1, (), 3, 12):
        want(d + 1, b, 1, 5 if d >= 6 else 6)
    want(3, (1,), 2, 7)
    print(len(items))
    for (a, b), (i, j) in items.items():
        dump(a, b, i, j)

    # Single-border kernels for steps two through five. Each forced
    # expansion uses either the full border or a positive prefix.
    params = ((12, 1), (14, 4), (12, 2), (12, 1), (14, 2), (10, 4))
    for u, (a, b) in enumerate(params):
        for p in range(8):
            c = a << p
            s = c - b
            rule = expand(s, (), 2, 6) + expand(s, (b,), 2, 6)
            print(u, p, c, b, len(rule))
            for w, e, v, num in rule:
                print(w, e, num, len(v), *v)


if __name__ == "__main__":
    generate()
