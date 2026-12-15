"""Make and check the signed groupings. Run in a fresh build directory."""

import sys
from collections import Counter
from pathlib import Path
from math import gcd

shape = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(shape / "bridge"))
from generate import affine, expand, independent, placements  # noqa: E402

# Jobs with the same key contribute to the same upper bound.
delta, odd, designated, inner, free = range(5)
pairs = {
    (1, 2),
    (1, 3),
    (1, 4),
    (2, 3),
    (2, 4),
    (1, 6),
    (2, 5),
    (2, 6),
    (1, 8),
    (2, 7),
    (3, 6),
    (4, 5),
    (2, 8),
    (4, 6),
    (1, 10),
    (2, 9),
    (3, 8),
    (4, 7),
    (5, 6),
    (1, 12),
    (2, 11),
    (3, 10),
    (4, 9),
    (5, 8),
    (6, 7),
}
triples = {(1, 2, 4), (1, 2, 8), (1, 4, 6), (2, 3, 6), (1, 4, 8), (2, 4, 7)}


def supported(v):
    if len(v) == 1:
        return True
    if len(v) not in [2, 3]:
        return False
    return tuple(x // gcd(*v) for x in v) in (pairs if len(v) == 2 else triples)


def pull(d, e):
    rows = {}
    for _, a, b, num in expand(1, (), d, d):
        if d != 6 and not b:
            continue
        for w, u, t, n in expand(a, b, e, e):
            assert a == d + 1 and u == a + w and sum(t) <= w - a
            rows.setdefault(w, Counter())[t] += n * num
    return rows


def separate(r, row):
    work = Counter(row)
    profile = {}
    for t in sorted(work, key=len, reverse=True):
        if sum(t) != r or t != tuple(sorted(t)):
            continue
        y = work[t]
        if not y:
            continue
        q = Counter(placements(t))
        if y % q[t]:
            return
        a = y // q[t]
        profile[t] = a
        for z, value in q.items():
            work[z] -= a * value
    return profile if not any(work.values()) else None


def jobs(signed):
    # e selects the sign of the difference, after the coefficient is applied.
    for d in range(3, 9):
        for e in (1, -1):
            for v, m in sorted(signed[d].items()):
                yield (delta, d, e, d), e * m, tuple(reversed(v))
    yield (odd, 4, 0, 4), 1, (1, 2)
    for d, b in ((2, 4), (4, 2)):
        yield (designated, d, 2, 8), 1, (1, b)

    # Split the ordered rules of the inner step e at fixed excess weight w.
    for d, steps in [(2, (3, 4, 5)), (3, (2, 3)), (4, (2, 3)), (6, (1, 2))]:
        for e in steps:
            for w, row in sorted(pull(d, e).items()):
                r = separate(w - 1 - d, row)
                assert r
                check = Counter()
                for v, m in r.items():
                    for b in placements(v):
                        check[b] += m
                assert row == check
                if not all(map(supported, r)):
                    continue
                for v, m in sorted(r.items()):
                    yield (inner, d, e, w), m, v

    # On a free list, put a nonempty subset of the marks on the full length.
    # Use the resulting price only when the residual weights match exactly.
    for d, v, depth in [
        (7, (2, 4), 2),
        (8, (1, 2, 4), 2),
        (10, (4, 5), 2),
        (14, (2, 4, 7), 2),
        (15, (4, 10), 0),
        (16, (1, 2, 4, 8), 0),
    ]:
        assert sum(v) == d - 1 and signed[d][tuple(reversed(v))] == 1
        for p in range(depth + 1):
            for mask in range(1, (1 << len(v)) - 1):
                b = tuple(a for i, a in enumerate(v) if mask >> i & 1)
                if d == 10 and b != (4,):
                    continue
                if d == 14 and b != (2, 4):
                    continue
                if d == 15 and b != (4,):
                    continue
                if d == 16 and b not in [(1, 2, 4), (1, 2, 8), (1, 4, 8)]:
                    continue
                yield (free, d, p, (2 * d << p) - sum(v) + sum(b)), 1, b


def rows(v, flag=False):
    p = Counter(placements(v))
    if flag:
        # Last border full iff the last complementary prefix is empty.
        p.subtract(placements(v[:-1]))
        assert min(p.values()) >= 0
        p = +p
    hi = {1: 8, 2: 7, 3: 4}[len(v)]
    return hi, affine(sum(v), p, hi)


def write(signed):
    tasks = list(jobs(signed))
    assert len(tasks) == len(set(tasks))
    with open("layers.txt", "w") as out:
        print(len(tasks), file=out)
        for index, (key, m, v) in enumerate(tasks):
            role, d, e, w = key
            assert m and supported(v) and sum(v) < w
            hi, r = rows(v, role == designated)
            print(index, *key, m, len(v), *v, hi, len(r), file=out)
            for z in r:
                print(*z, file=out)
        hi, r = rows((1,))
        print(hi, len(r), file=out)
        for z in r:
            print(*z, file=out)
    print(len(tasks), "families in", len({k for k, _, _ in tasks}), "sums")


def variable(d, v):
    """Use a separate envelope on each of these rows."""
    if d < 32:
        return d != 16 or len(v) != 4
    return (
        d in (36, 40, 44, 48, 56, 60, 64)
        and len(v) >= d.bit_length() - 1 - (32 < d < 48)
        and (d != 48 or v != (32, 8, 4, 2, 1))
    )


def compute_rows(signed):
    for d in range(7, 65):
        for v, m in sorted(signed[d].items()):
            if not variable(d, v) and not (
                d in (16, 32) and len(v) == d.bit_length() - 1
            ):
                continue
            assert v == tuple(sorted(v, reverse=True)) and m
            yield d if m > 0 else -d, *reversed(v)


def profiles():
    signed = independent(64)
    for is_signed, data in [
        (True, signed),
        (False, independent(128, unrestricted=True)),
    ]:
        with open(
            "signed-weights.txt" if is_signed else "total-weights.txt", "w"
        ) as out:
            for d in range(9 if is_signed else 32, len(data)):
                assert data[d]
                for v, m in sorted(data[d].items()):
                    assert (is_signed or m > 0) and sum(v) == d - 1
                    print(d, len(v), m, *v, file=out)
    with open("compute.txt", "w") as out:
        seen = set()
        for row in compute_rows(signed):
            assert row not in seen
            seen.add(row)
            print(*row, file=out)
    write(signed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    profiles()
