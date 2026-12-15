"""Combine all bounds as integer inequalities, testing every k individually."""

from __future__ import annotations
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from math import factorial
import sys
from diagram import FREE_LIMIT, TABLE, RANGES, configure, candidate, HERE, extra

sys.path.insert(0, str(HERE.parent / "blocks"))
import verify as blocks  # noqa:E402


def grid(lo, hi):
    assert lo >= 8192 and lo < hi
    while lo < hi:
        lo += 1 << (lo.bit_length() - 9)
        yield lo
    assert lo == hi


def scale(k):
    # Normalization for display only.
    return int(
        sum(
            Fraction(k**j, 8**j * factorial(j) * (1 << (j * (j - 1) // 2)))
            for j in range(24)
        )
    )


def rows(path):
    with path.open() as src:
        for line in src:
            yield tuple(map(int, line.split()))


def series(path, w):
    t = {}
    for n, *v in rows(path):
        assert len(v) == w and n > next(reversed(t), -1) and min(v) >= 0
        t[n] = v
    assert t
    return t


def losses(path, lo, hi):
    data = series(path, 32)
    assert list(data) == list(grid(lo, hi))
    for v in data.values():
        assert all(v[i] == 0 for i in (0, 7, 8, 16, 23, 24))
    return data


def differences(x):
    return [0] * 13 + [
        x[k] + x[k - 13] - x[k - 1] - x[k - 12] for k in range(13, len(x))
    ]


def from_table(path, steps, last):
    data = [(0,) * len(steps)]
    with path.open() as f:
        assert next(f).split() == ["k", *("T" + str(i) for i in steps)]
        for k, line in enumerate(f, 1):
            i, *v = map(int, line.split())
            assert k == i and len(v) == len(steps) and min(v) >= 0
            data.append(v)
    assert len(data) == last + 1
    return {
        d: differences(x) for d, x in zip(steps, zip(*data, strict=True), strict=True)
    }


def exact(src, K):
    data = (src / f"known{K}.bin").read_bytes()
    size = 16 * (K + 1)
    assert len(data) == size * 64
    return [[0]] + [
        [
            int.from_bytes(data[i : i + 16], "little", signed=True)
            for i in range(j, j + size, 16)
        ]
        for j in range(0, len(data), size)
    ]


def single(d, k):
    return sum(
        v
        for j, v in [(0, 1), (1, -1), (12, -1), (13, 1)]
        if k - j >= d and (k - j) % d == 0
    )


def selection(path, lo, hi):
    # Which inner steps are still outstanding at the indicated root?
    # Each recorded root includes its empty term in the exact calculation.
    by = {}
    with path.open() as f:
        a, b, c = map(int, next(f).split())
        assert a == lo and b == hi
        count = 0
        for line in f:
            count += 1
            cut, h, d, *v = map(int, line.split())
            if d >= 16 or d == 7 and hi > 28672 or d == 8:
                assert cut == -1
            if h == 1 and cut > 0:
                by[d] = min(by.get(d, cut), cut)
        assert count == c
    return by


def direct(path):
    # A short list of optional complete columns from Divide.
    data = {}
    for f in path.glob("t[0-9]*.txt"):
        d = int(f.stem[1:])
        assert 16 <= d <= 64 and d not in data
        t = [0] + list(map(int, f.read_text().split()))
        assert len(t) > 8192 and min(t) >= 0
        data[d] = differences(t)
    return data


def buckets(folder):
    h = blocks.validate_heights(folder / "heights")
    groups = defaultdict(dict)
    for name, j in blocks.workload().items():
        j.check(h)
        lo, _ = j.differences(j.read(folder / (name + ".txt")))
        level = j.d in (16, 32) and j.c != 2 * j.d
        key = (j.c, j.marks)
        tag = (j.d, -1 if level else len(j.marks), j.n)
        assert key not in groups[tag]
        groups[tag][key] = lo
    by = defaultdict(list)
    for (d, f, n), values in groups.items():
        if d == 8:
            need = {(64, (1, 2, 4, 16)): 1}
        elif f < 0:
            need = {
                (2 * D[-1], b): v for D, b, v in extra(n) if D[0] == d and len(b) > 3
            }
        else:
            need = {
                (2 * d, tuple(sorted(b))): v for b, v in TABLE[d].items() if len(b) == f
            }
        assert need == dict.fromkeys(values, 1)
        by[d, f].append([sum(q) for q in zip(*values.values(), strict=True)])
    return by


def signed(path):
    data = defaultdict(dict)
    for d, f, n, v in rows(path):
        assert 7 <= d <= 64 and 1 <= f <= 6 and n not in data[d, f] and v >= 0
        data[d, f][n] = v
    for d in range(7, 65):
        for f in {len(b) for b in TABLE[d]}:
            row = data[d, f]
            assert list(row) == [8192, *grid(8192, 65536)]
    return data


def capped(path):
    # The cap bound at length zero is exact.
    values = [1]
    for k, t in rows(path):
        assert k == len(values) and t >= 1
        values.append(t)
    return values


class Splits:
    def __init__(self, folder, ceiling):
        self.table = {}
        for key in (
            "rank7",
            "rank8",
            "without8",
            "forced7",
            "forced8",
            "forced16",
            "forced32",
        ):
            src = ceiling if key in ("forced16", "forced32") else folder
            q = series(src / f"{key}.tsv", 2 if key == "forced8" else 1)
            assert min(q) <= 8192 and max(q) >= RANGES[-1][1]
            self.table[key] = (list(q), q)

    def bound(self, key, n, i=0):
        u, v = self.table[key]
        m = u[bisect_left(u, n)]
        return v[m][i]


class Family:
    def __init__(self, src, blocks_folder, forest, ceiling):
        self.loss = losses(src / "losses.tsv", RANGES[0][0], RANGES[-1][1])
        self.marks = from_table(
            HERE.parent / "marks" / "steps.tsv", range(1, 16), 16384
        )
        self.complete = direct(src)
        self.bucket = buckets(blocks_folder)
        self.pre = signed(ceiling / "signed.tsv")
        self.split = Splits(forest, ceiling)
        self.pulse = {a: series(ceiling / f"pulse{a}.tsv", 5) for a in (342, 512)}
        self.cap = {L: capped(ceiling / f"cap{L}.tsv") for L in (48, 96)}
        self.outside = {
            L: series(ceiling / f"outside{L}.tsv", 227) for L in (16, *self.cap)
        }
        self.tall = {L: series(ceiling / f"tall{L}.tsv", 2) for L in self.outside}
        for L, q in self.outside.items():
            assert list(q) == [
                8192,
                *grid(8192, 65536 if L == 16 else len(self.cap[L]) - 1),
            ]
            assert list(self.tall[L]) == [8192, *grid(8192, 65536)]
        for L, q in self.pulse.items():
            assert list(q) == list(range(1, len(q) + 1))
        self.free = exact(src / "free", FREE_LIMIT)
        self.src = src
        self.terms = {d: sorted(set(len(b) for b in TABLE[d])) for d in range(16, 65)}

    def band(self, lo, hi):
        self.lo, self.hi = lo, hi
        self.x = exact(self.src, hi)
        self.left = selection(self.src / f"plan{hi}", lo, hi)
        assert all(self.x[1][k] == 0 for k in range(0, hi + 1, 2))
        self.raw = {
            d: [f for f in self.terms[d] if not candidate(hi, d, f)] for d in self.terms
        }

    def cell(self, n):
        self.n = n
        self.under = self.loss[n]
        for d in range(1, 16):
            assert d in self.left or not self.under[16 + d]
        self.extra = defaultdict(list)
        for j, d in enumerate((1, 2, 3, 4, 6)):
            if d not in self.left:
                continue
            M = (n - d) // ((d + 1) * self.left[d])
            for L, p in self.pulse.items():
                if n <= len(p) and M <= L:
                    self.extra[d].append((p, j))
        self.rest = {d: sum(self.pre[d, f][n] for f in self.raw[d]) for d in self.terms}
        self.ready = [
            L
            for L, v in self.outside.items()
            if n in v and (L == 16 or n < len(self.cap[L]))
        ]
        assert self.ready
        self.charges = {a: self.split.bound(a, n) for a in self.split.table}
        self.charges["reserved"] = self.split.bound("forced8", n, 1)
        for d in (7, 8):
            s = self.pre[d, len(next(iter(TABLE[d])))][n]
            self.charges[f"rank{d}"] = min(self.charges[f"rank{d}"], s)

    def small(self, k):
        if k <= 16384:
            return sum(self.marks[d][k] for d in range(1, 16)), 0, 0, 0
        h = self.hi
        # Every contribution at step one is zero at even k, including
        # the omitted branches when the first free gap is inside T1.
        exact_sum = inner = root = 0
        for d in range(1 if k % 2 else 2, 16):
            if d == 8 or (d == 7 and h > 28672):
                continue
            exact_sum += self.x[d][k]
            inner += self.under[d]
            u = self.under[16 + d]
            for q, j in self.extra[d]:
                u = min(u, q[k][j])
            root += u
        c = self.charges
        branches = 0
        if h > 28672:
            branches = max(-c["rank7"], single(7, k) + self.x[7][k] - c["forced7"])
        if not candidate(h, 8, 3):
            return exact_sum, -inner, -root, branches - c["rank8"]
        t = self.x[8][k] + max(a[k] for a in self.bucket[8, 4] if len(a) > k)
        if h <= 32768:
            v = single(8, k) + t - c["reserved"]
        else:
            v = min(0, t) - c["without8"]
        branches += max(-c["rank8"], v)
        return exact_sum, -inner, -root, branches

    def steps(self, k):
        # The whole of each signed family, or a certified lower bound
        # from a rounded histogram for the same family.
        x = [0] * 65
        for d, t in self.rest.items():
            x[d] = self.x[d][k] - t
        use = {}
        for (d, f), jobs in self.bucket.items():
            if d == 8:
                continue
            if f < 0:
                if k > FREE_LIMIT:
                    continue
                f = d.bit_length() - 1
                amount = single(d, k) + self.free[d][k] - self.charges[f"forced{d}"]
            else:
                amount = 0
            assert f in self.raw[d]
            for a in jobs:
                if len(a) > k:
                    gain = a[k] + amount + self.pre[d, f][self.n]
                    use[d, f] = max(use.get((d, f), 0), gain)
        for (d, _), gain in use.items():
            x[d] += gain
        for d, v in self.complete.items():
            if len(v) > k:
                assert x[d] <= v[k], (k, d, x[d], v[k])
                x[d] = v[k]
        return x

    def upper(self, k, L, x):
        n = self.n
        o = self.outside[L][n]

        def choose(a, b):
            return sum(max(x[d], -o[d - 32]) for d in range(a, b + 1))

        p = choose(32, 47)
        q = choose(48, 64)
        r = -sum(o[65 - 32 : 256 - 32])
        # d>=256 with P>L. When 256*(L+1)>n this is impossible.
        u = -self.tall[L][n][0] if 256 * (L + 1) <= n else 0
        if L == 16:
            t = self.tall[L][n][1]
        else:
            t = self.cap[L][k - 1] + self.cap[L][k - 12]
        return p, q, r, u, -t

    def value(self, k):
        a, b, c, e = self.small(k)
        x = self.steps(k)
        high = [(self.upper(k, L, x), L) for L in self.ready]
        y, L = max(high, key=lambda z: sum(z[0]))
        terms = (a, b, c, e, x[16], sum(x[17:32]), *y)
        return sum(terms), L, *terms


def comparisons(data):
    for lo, hi in RANGES:
        data.band(lo, hi)
        start = lo
        for n in grid(lo, hi):
            data.cell(n)
            unit = scale(start)
            for j in range(2):
                first = start + 1 + (start + 1 - j) % 2
                gain, k = min((data.value(i), i) for i in range(first, n + 1, 2))
                slack, L, *terms = gain
                assert k % 2 == j and sum(terms) == slack
                yield (
                    start + 1,
                    n,
                    j,
                    k,
                    L,
                    *(x * 10**6 // unit for x in terms),
                    slack * 10**6 // unit,
                    slack,
                )
            start = n


COLUMNS = "first last parity argmin cap exact residual high split d16 d17to31 d32to47 d48to64 d65to255 d256up capped margin units".split()


def table(data):
    yield "\t".join(COLUMNS)
    for row in comparisons(data):
        yield "\t".join(map(str, row))


def check(path):
    with path.open() as src:
        assert next(src).split() == COLUMNS
        line = iter(src)
        least = {}
        for lo, hi in RANGES:
            start = lo
            for last in grid(lo, hi):
                for parity in range(2):
                    row = list(map(int, next(line).split()))
                    assert len(row) == len(COLUMNS)
                    a, b, p, k, L, *v, r, d = row
                    assert (
                        (a, b, p) == (start + 1, last, parity)
                        and a <= k <= b
                        and k % 2 == p
                    )
                    assert d > 0 and r == d * 10**6 // scale(start)
                    assert sum(v) <= r < sum(v) + len(v)
                    least[p] = min(least.get(p, (r, k)), (r, k))
                start = last
        assert next(line, None) is None
    print(
        f"All cells through {last:,} passed. Minimum even and odd margins with locations are {least[0]} and {least[1]}."
    )


if __name__ == "__main__":
    assert __debug__
    configure()
    check(HERE / "bounds.tsv")
