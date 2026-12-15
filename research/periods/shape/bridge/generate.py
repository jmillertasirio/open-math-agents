"""Generate the finite sets of prefix forms used in this check.

Run in an empty work directory. Coefficients of an outer multiplier are
recovered by centered division by 257 and verified by a separate evaluation.
"""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

SHAPE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SHAPE / "spectrum"))
from weights import independent, expand, placements  # noqa: E402


def verify_weights():
    separate = independent(32)
    ordered = [Counter() for _ in separate]
    for d, a, b, k in expand(1, (), 1, 32):
        assert a == d + 1 and len(b) <= 5
        ordered[d][b] += k
    for d in range(1, 33):
        result = Counter()
        for w, k in separate[d].items():
            assert sum(w) == d - 1
            for b in placements(w):
                result[b] += k
        assert ordered[d] == result
    # There is precisely one full set of binary weights at these steps.
    for d in (16, 32):
        w = tuple(1 << i for i in reversed(range(d.bit_length() - 1)))
        assert separate[d][w] == 1
        assert sum(1 for x in separate[d] if len(x) >= len(w)) == 1
    with open("signs.txt", "w") as out:
        for d in range(1, 9):
            for j in range(6):
                marks = [
                    b
                    for b in sorted(ordered[d])
                    if len(b) == j
                    for _ in range(ordered[d][b])
                ]
                print(len(marks), *(u for b in marks for u in b), file=out)
    with open("step32.txt", "w") as out:
        remainder = Counter()
        for w, k in separate[32].items():
            if len(w) < 5:
                for b in placements(w):
                    remainder[b] += abs(k)
        for b, r in sorted(remainder.items()):
            print(r, len(b), *b, file=out)
    return separate


def ordered_rules():
    items = {}

    def want(a, b, lo, hi):
        i, j = items.get((a, b), (lo, hi))
        items[a, b] = min(lo, i), max(hi, j)

    want(1, (), 1, 31)
    for a in [2, 3, 4, 5, 6, 8]:
        want(a, (), 1 if a >= 5 else 2, 11 if a == 2 else 7)
    for d, _, b, _ in expand(1, (), 3, 12):
        want(d + 1, b, 1, 5 if d >= 6 else 6)
    want(3, (1,), 2, 7)
    with open("ordered.txt", "w") as out:
        print(len(items), file=out)
        for (a, b), (i, j) in items.items():
            print(0, a, len(b), *b, i, j, file=out)
            rows = tuple((d, *r) for d in range(i, j + 1) for r in expand(a, b, d, d))
            print(len(rows), file=out)
            for d, w, c, t, k in rows:
                print(d, w, c, k, len(t), *t, file=out)


def kernels():
    params = ((12, 1), (14, 4), (12, 2), (12, 1), (14, 2), (10, 4))
    with open("kernels.txt", "w") as out:
        for u, (a, b) in enumerate(params):
            for p in range(8):
                c = a << p
                s = c - b
                rows = expand(s, (), 2, 8) + expand(s, (b,), 2, 8)
                print(u, p, c, b, len(rows), file=out)
                for w, e, v, h in rows:
                    print(w, e, h, len(v), *v, file=out)


def affine(total, counts, high):
    def rules(q):
        result = Counter()
        for d in range(2, high + 1):
            for b, w in counts.items():
                for u, e, t, s in expand(q - total, b, d, d):
                    assert e == q - total + u
                    result[d, u, t] += s * w
        return result

    q = 257
    rows = []
    check = Counter()
    for (d, u, t), s in sorted(rules(q).items()):
        index = d * q - u
        assert 0 <= index <= d * total
        parts = [divmod(z + 128, q) for z in t]
        check[d, 2 * q * d - index, tuple(i * 2 * q + j - 128 for i, j in parts)] += s
        rows.append((d, index, s, len(t), *(a for pair in parts for a in pair)))
    assert check == rules(2 * q)
    return rows


def shifted():
    rows = affine(1, {(): 1, (1,): 1}, 7)
    with open("shift.txt", "w") as out:
        print(len(rows), file=out)
        for r in rows:
            print(*r, file=out)


def marked(separate):
    jobs = []
    for d in [6, 7, 8, 9, 10, 11, 14]:
        for w, k in sorted(separate[d].items()):
            jobs.append((d, k, tuple(reversed(w)), 0))
    assert len(jobs) == 18
    jobs.extend(
        [(8, 1, (1, 4), 1), (8, 1, (1, 2), 1), (4, 1, (1, 2), 0), (8, 1, (1,), 0)]
    )
    with open("multiple.txt", "w") as out:
        print(len(jobs), file=out)
        for i, (d, k, w, flag) in enumerate(jobs):
            counts = Counter()
            for b in product(range(len(w) + 1), repeat=len(w)):
                if flag and b[-1] == 0:
                    continue
                if set(b) | {0} != set(range(max(b) + 1)):
                    continue
                t = tuple(
                    sum(x for x, j in zip(w, b, strict=True) if j == index)
                    for index in range(1, max(b) + 1)
                )
                counts[t] += 1
            high = {1: 8, 2: 7, 3: 4}[len(w)]
            rows = affine(sum(w), counts, high)
            print(i, d, k, len(w), *w, flag, high, len(rows), file=out)
            for r in rows:
                print(*r, file=out)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    separate = verify_weights()
    ordered_rules()
    kernels()
    shifted()
    marked(separate)


if __name__ == "__main__":
    main()
