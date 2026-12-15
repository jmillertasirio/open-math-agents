"""Construct exact and residual branches of the marked series identity."""

from collections import Counter
from math import gcd
from pathlib import Path
from terms import step

HERE = Path(__file__).resolve().parent
ROOTS = (1, 2, 3, 4, 5, 6, 9, 10, 11)
# upper endpoint of the expansion and its range of use
RANGES = [(53248, 65536), (65536, 81920), (81920, 98304), (98304, 131072)]
BUDGET = 8192


def read(source=HERE / "keep.txt"):
    hist = {}
    for line in source.read_text().splitlines():
        n, c, *b = map(int, line.split())
        key = (c, *b)
        assert key not in hist and gcd(*key) == 1
        assert 0 < n <= 131072 and all(v > 0 for v in b) and b == sorted(b)
        assert len(b) <= 3 and 2 * sum(b) < c and n * (1 << len(b)) <= c * BUDGET
        hist[key] = n
    return hist


def requests(hist):
    def effort(key):
        return (hist[key] / (key[0] - sum(key[1:]) / 2)) ** len(key) / len(key)

    for key in sorted(hist, key=lambda x: (-len(x), -effort(x), x)):
        name = "h_" + "_".join(map(str, key))
        c, *b = key
        yield " ".join(map(str, (name, hist[key], c, len(b), *b)))


def tree(upper, hist, roots=ROOTS, budget=BUDGET):
    terms = Counter()

    def visit(d, b, v):
        c = 2 * d[-1]
        s = len(b)
        g = gcd(c, *b)
        key = tuple(x // g for x in (c, *b))
        # -1 takes the complete series from its histogram.
        # 0 omits the entire series at a cost.
        # Positive cutoffs omit only the upper steps.
        if s > 3:
            cut = 0
        elif upper * (1 << s) <= c * budget:
            cut = -1 if hist.get(key, -1) >= (upper - sum(d)) // g else 0
        else:
            cut = ((16, 16, 12, 5) if len(d) == 1 else (10, 10, 7, 5))[s]
        terms[cut, d, b] += v
        for e in range(1, cut):
            for w, x, y in step(e, c, b):
                visit((*d, w), x, v * y)

    for d in roots:
        for w, b, v in step(d, 1, ()):
            assert w == d
            visit((d,), b, v)
    return {k: v for k, v in terms.items() if v}


def plan(folder, lo, hi, hist, roots=ROOTS, budget=BUDGET):
    rows = tree(hi, hist, roots, budget)
    counts = Counter()
    with (folder / f"plan{hi}").open("w") as out:
        print(lo, hi, len(rows), file=out)
        for (cut, d, b), v in sorted(rows.items()):
            counts[min(cut, 1)] += 1
            print(cut, len(d), *d, v, len(b), *b, file=out)
    print(hi, "exact, raw, upper", counts[-1], counts[0], counts[1], flush=True)
    return rows


def write(folder):
    hist = read()
    (folder / "hist.txt").write_text("\n".join(requests(hist)) + "\n")
    for lo, hi in RANGES:
        plan(folder, lo, hi, hist)


if __name__ == "__main__":
    write(Path.cwd())
