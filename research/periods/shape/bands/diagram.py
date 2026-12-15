"""Choose exact and residual contributions for each finite interval."""

from collections import Counter
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "forest"))
sys.path.insert(0, str(HERE.parent / "spectrum"))
import terms  # noqa:E402
from plan import BUDGET, requests, read  # noqa:E402
from weights import independent  # noqa:E402

# Labels preserve the leading step throughout the expansion.
RANGES = (
    (8192, 16384),
    (16384, 20480),
    (20480, 24576),
    (24576, 28672),
    (28672, 32768),
    (32768, 36864),
    (36864, 40960),
    (40960, 49152),
    (49152, 53248),
)
FREE_LIMIT = 49152
TABLE = independent(64)


def configure():
    if terms.THRESHOLD < 32:
        terms.THRESHOLD = 32
        terms.table = terms.catalog(32)
    for d in range(1, 33):
        assert Counter({tuple(sorted(b)): v for b, v in TABLE[d].items()}) == Counter(
            {b: v for w, b, v in terms.step(d, 1, ()) if w == d}
        )


def goal(k, D, b):
    C = 2 * D[-1]
    g = gcd(C, *b)
    key = tuple(z // g for z in (C, *b))
    n = (k - sum(D)) // g
    ok = len(b) <= 3 and n * (1 << len(b)) <= key[0] * BUDGET
    return ok, key, n


def candidate(k, d, f):
    if k > FREE_LIMIT and (d == 8 or d >= 16):
        return False
    if k <= 16384 and d < 16:
        return False
    if d == 7 or d == 8:
        return True
    if d >= 32:
        return f <= (3 if k <= 36864 else 2)
    if d >= 16:
        return f <= 3 and (f <= 2 or k <= 36864 or (d >= k // 2048 and k <= 40960))
    return True


def depth(k, D, b):
    d = D[0]
    s = len(b)
    if k > FREE_LIMIT and len(D) == 1:
        return {
            2: 32,
            3: 24,
            4: 24,
            6: 16,
            9: 16,
            10: 16,
            12: 12,
            13: 16,
            14: 16,
            15: 16,
        }.get(d, (16, 16, 12, 5)[s])
    if len(D) == 1:
        if d in (14, 15):
            return 16
        if d == 12:
            return 12
        if k > 32768 and d in (2, 3, 4, 6):
            return {2: 32, 3: 24, 4: 20, 6: 14}[d]
        if k <= 32768:
            cut = {
                2: 24 if k <= 24576 else 32,
                3: 24,
                4: 12 if k <= 20480 else 16 if k <= 24576 else 20,
                6: 14,
            }
            if d in cut:
                assert (k - d) // ((d + 1) * cut[d]) <= 342
                return cut[d]
        return (16, 16, 12, 5)[s]
    return (12, 16, 14, 10)[s] if k > 32768 and len(D) == 2 else (10, 10, 7, 5)[s]


def actions(k):
    raw = Counter()

    def visit(D, b, v):
        ok, key, n = goal(k, D, b)
        if n < 0:
            return
        if ok and (k <= FREE_LIMIT or k * 2 ** len(b) <= 2 * D[-1] * BUDGET):
            cut = -1
        elif len(b) > 3:
            cut = 0
        else:
            cut = depth(k, D, b)
        raw[cut, D, b] += v
        for e in range(1, cut):
            for w, u, t in terms.step(e, 2 * D[-1], b):
                visit((*D, w), u, v * t)

    for d in range(1, 65):
        for b, v in TABLE[d].items():
            if not candidate(k, d, len(b)):
                continue
            t = tuple(sorted(b))
            if (d == 8 and k <= 32768) or (d == 7 and k > 28672):
                # Take the empty term and all internal free lists exactly.
                for w, u, c in terms.step(1, 2 * d, t):
                    assert goal(k, (d, w), u)[0]
                    visit((d, w), u, c * v)
                if d == 7:
                    continue
            if d == 8:
                # For T8 take the second inner step as well.
                # Its four-mark term is supplied separately.
                assert t == (1, 2, 4) and v == 1
                for w, u, c in terms.step(2, 16, t):
                    if len(u) == 4:
                        assert (w, u, c) == (32, (1, 2, 4, 16), 1)
                    else:
                        visit((8, w), u, c)
            else:
                visit((d,), t, v)
    return {key: v for key, v in raw.items() if v}


def extra(k):
    for d in (16, 32):
        b = tuple(1 << i for i in range(d.bit_length() - 1))
        assert TABLE[d][b[::-1]] == 1
        for w, u, v in terms.step(1, 2 * d, b):
            assert v == 1 and goal(k, (d, w), u)[0] == (len(u) <= 3)
            yield (d, w), u, v


def extra_requests(k, hist):
    for D, b, _ in extra(k):
        if len(b) <= 3:
            ok, key, n = goal(k, D, b)
            assert ok
            hist[key] = max(hist.get(key, 0), n)


def save_extra(folder):
    k = FREE_LIMIT
    data = [(D, b, v) for D, b, v in extra(k) if len(b) <= 3]
    folder.mkdir()
    with (folder / f"plan{k}").open("w") as f:
        print(RANGES[0][0], k, len(data), file=f)
        for D, b, v in data:
            print(-1, len(D), *D, v, len(b), *b, file=f)


def full():
    configure()
    hist = Counter()
    retained = read()
    for key, n in read(HERE / "keep.txt").items():
        retained[key] = max(n, retained.get(key, 0))
    for _, k in RANGES:
        for cut, D, b in actions(k):
            if cut == -1:
                ok, key, n = goal(k, D, b)
                assert ok
                if k > FREE_LIMIT and D[0] != 7 and retained.get(key, -1) < n:
                    continue
                hist[key] = max(hist[key], n)
    extra_requests(FREE_LIMIT, hist)
    return hist


def effort(key, n):
    return (n / (key[0] - sum(key[1:]) / 2)) ** len(key) / len(key)


def counts(hist, prev):
    n = Counter()
    for key, v in hist.items():
        u = prev.get(key, 0)
        if v > u:
            n[len(key) - 1] += (effort(key, v) - effort(key, u)) / 1e9
    return [round(n[s], 2) for s in range(4)]


def save(dst, prev, hist):
    for lo, k in RANGES:
        active = Counter()
        for (cut, D, b), v in actions(k).items():
            if cut == -1:
                _, key, n = goal(k, D, b)
                if hist.get(key, -1) < n:
                    assert D[0] < 16 and D[0] != 8
                    cut = 0
            active[cut, D, b] += v
        data = [(*a, v) for a, v in sorted(active.items()) if v]
        with (dst / f"plan{k}").open("w") as f:
            print(lo, k, len(data), file=f)
            for cut, D, b, v in data:
                print(cut, len(D), *D, v, len(b), *b, file=f)
    new = {key: n for key, n in hist.items() if prev.get(key, -1) < n}
    (dst / "hist.txt").write_text("\n".join(requests(new)) + "\n")
    save_extra(dst / "free")
    return new


def stats():
    configure()
    prev = read()
    h = Counter()
    for _, k in RANGES:
        a = actions(k)
        by = Counter()
        for cut, D, b in a:
            if cut != -1:
                continue
            ok, key, n = goal(k, D, b)
            old = max(prev.get(key, 0), h[key])
            assert ok
            if n > old:
                by[D[0]] += (effort(key, n) - effort(key, old)) / 1e9
                h[key] = n
        print(
            k,
            len(a),
            counts(h, prev),
            len(h),
            sorted((d, round(z)) for d, z in by.items() if z >= 30),
        )


if __name__ == "__main__":
    stats()
