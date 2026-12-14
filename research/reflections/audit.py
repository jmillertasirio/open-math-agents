"""Independent certificate audit. No import from the data generator.

Read the Lean expression as a map of forbidden words to multipliers.
Transport each weighted sum of inequalities from the last frame to the
first using transpose matrices, without computing a feasibility cone.
Count live words by appending and checking suffixes. Optionally enumerate
the projective cones with *unnormalized* residues as a second check.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(p, message):
    if not p:
        raise ValueError(message)


def parse(src):
    src = src.split("def rules : Exclusions :=", 1)[1].split("set_option", 1)[0]
    tokens = iter(re.findall(r"[0-9]+|\S", src))
    found = {}

    def read(w):
        symbol = next(tokens)
        if symbol == "o":
            return
        require(symbol == "(", "Opening parenthesis missing")
        kind = next(tokens)
        if kind == "b":
            for d in range(3):
                read(w + (d,))
        else:
            require(kind == "f" and next(tokens) == "[", "Malformed leaf")
            weights = []
            while True:
                weights.append(int(next(tokens)))
                delimiter = next(tokens)
                if delimiter == "]":
                    break
                require(delimiter == ",", "Missing comma")
            found[w] = weights
        require(next(tokens) == ")", "Unclosed node")

    read(())
    require(next(tokens, None) is None, "Trailing data")
    return found


def check_leaf(w, codes):
    require(0 < len(w) <= 39 and codes, "Empty or oversized leaf")
    groups = [{} for _ in w]
    for code in codes:
        require(code >= 0, "Negative multiplier")
        weight, i = divmod(code, 256)
        for j in reversed(range(len(w))):
            width = 4 if w[j] == 0 else 3
            if i < width:
                require(i not in groups[j], "Duplicate summand")
                groups[j][i] = weight + 1
                break
            i -= width
        else:
            raise ValueError("Multiplier past last wall")
    v = (0, 0, 0)
    for j in reversed(range(len(w))):
        d = w[j]
        a, b, c = v
        p, q, r, s = (groups[j].get(i, 0) for i in range(4))
        if d == 0:
            v = a + p + q, b - r - s, c + p - q + r - s
        if d == 1:
            v = a - p + q + r, b + p, c + q - r
        if d == 2:
            v = a - p, b + p - q - r, c + q - r
        if j:
            # Pull a linear functional back by 3 times the orthogonal step.
            x, y, z = v
            x, y, z = ((x, y, -z), (y, -z, x), (-z, x, y))[(d - w[j - 1]) % 3]
            v = x - 2 * (y + z), y - 2 * (x + z), z - 2 * (x + y)
    require(v == (0, 0, 0), f"No cancellation at {w}")


def forward(forbidden):
    live = [()]
    counts = [1]
    chunks = defaultdict(int)

    def append(w):
        return all(w[j:] not in forbidden for j in range(len(w)))

    for k in range(1, 40):
        live = [w + (m,) for w in live for m in range(3) if append(w + (m,))]
        counts.append(len(live))
        for w in live:
            for lth in range(1, min(3, k) + 1):
                chunks[w[-lth:]] += 1 << (64 * (k - lth))
    return counts, chunks


def check_counts(text, counts, chunks):
    hits = re.findall(r"collect rules (\d+) (\[[0-2,]*\])=\s*(0x[0-9a-f]+)", text)
    require(len(hits) == 34, "Unexpected number of chunks")
    seen = set()
    for size, word, val in hits:
        w = tuple(map(int, re.findall("[012]", word)))
        require(w not in seen and int(size) + len(w) == 39, "Misplaced suffix")
        seen.add(w)
        expected = (
            chunks.get(w, 0) if w else sum(n << (64 * i) for i, n in enumerate(counts))
        )
        require(expected == int(val, 16), f"Chunk mismatch at {w}")
    listed = [
        (int(a), int(b), int(c))
        for a, b, c in re.findall(r"theorem count(\d+) : Bound (\d+) (\d+)", text)
    ]
    require(
        listed == [(i, i, counts[i]) for i in [10, *range(21, 40, 2)]],
        "Incorrect word count",
    )
    for k in range(15, 20):
        require(400 * (k + 1) * counts[2 * k + 1] < 3**k, "Initial growth check failed")
    require(
        16 * 243 > 21 * counts[10] and counts[10] < 243, "Concatenation check failed"
    )


# In the original coordinates the third coordinate is even. Use all
# twelve residue patterns and both integral normals, with no cyclic
# normalization. A and B represent the zero residue at the even
# coordinate, or at either of the odd coordinates, respectively.
P = [(1, a, b) for a, b in product((1, -1), repeat=2)]


def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def add(a, b, u=1, v=1):
    return tuple(i * u + j * v for i, j in zip(a, b))


def prim(r):
    g = gcd(*r)
    return tuple(i // g for i in r)


def act(v, n):
    return add(v, n, 3, -2 * dot(v, n))


def cut(S, n):
    if not S:
        return []
    H = [dot(p, n) for p in S]
    if max(H) <= 0:
        return []
    if min(H) >= 0:
        return S
    T = []
    for i, (p, h) in enumerate(zip(S, H)):
        k = H[i - 1]
        if h * k < 0:
            T.append(prim(add(S[i - 1], p, abs(h), abs(k))))
        if h >= 0:
            T.append(p)
    return T


def opts(r):
    return [a for a in P if dot(a, r) % 3 == 0]


def base(r):
    a, b, c = r
    H = []
    for i, j in [(0, a), (1, b)]:
        for s in (1, -1):
            u = (j + c * s) % 3
            if u:
                H.append(
                    (
                        (u if u == 1 else -1) * int(i == 0),
                        (u if u == 1 else -1) * int(i == 1),
                        s if u == 1 else -s,
                    )
                )
    return H


R = [r for r in product(range(3), repeat=3) if dot(r, r) % 3 == 2]
A, B = (1, 1, 0), (2, 0, 1)
X = [(1, 0, 0), (1, 1, 1), (0, 1, 0), (1, 1, -1)]
Y = [(1, 0, 0), (1, 1, 1), (1, -1, 1)]
J = {
    (r, m): [
        (s, next(v for v in opts(s) if v != m), base(s))
        for j in range(3)
        for s in [tuple(x % 3 for x in add(r, m, 1, j))]
    ]
    for r in R
    for m in opts(r)
}


def f(S, r, m):
    T = [prim(act(p, m)) for p in S]
    for s, v, ff in J[r, m]:
        U = T
        for a in ff:
            U = cut(U, a)
        if U:
            yield U, s, v


def original(counts):
    S = [(X, A, opts(A)[0])]
    T = [(Y, B, opts(B)[0])]
    for i in range(1, 40):
        require(len(S) + 2 * len(T) == counts[i], f"Different cone count at length {i}")
        if i < 39:
            S = [e for t in S for e in f(*t)]
            T = [e for t in T for e in f(*t)]
    print("The independent 12-residue computation agrees at all 39 lengths.")


def mutants(found, text, counts, chunks):
    w = max(found, key=len)
    c = found[w]
    tests = [
        lambda: check_leaf(w, []),
        lambda: check_leaf(w, [c[0] + 256] + c[1:]),
        lambda: check_leaf(w, [255] + c[1:]),
        lambda: check_leaf(w, c + [c[0]]),
        lambda: check_leaf(w, [-1] + c[1:]),
        lambda: check_counts(text.replace("0x", "0x1", 1), counts, chunks),
        lambda: check_counts(
            text.replace("Bound 31 2239", "Bound 31 2238"), counts, chunks
        ),
        lambda: check_counts(
            text.replace("rules 39 []=", "rules 38 []="), counts, chunks
        ),
    ]
    for test in tests:
        try:
            test()
        except ValueError:
            continue
        raise ValueError("A corrupted certificate survived")
    print(f"All {len(tests)} damaged samples were rejected.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full", action="store_true", help="Also run the 12-residue calculation."
    )
    parser.add_argument(
        "--mutations",
        action="store_true",
        help="Check that damaged inputs are rejected.",
    )
    args = parser.parse_args()
    found = parse((HERE / "Rules.lean").read_text())
    require(len(found) == 594, "Unexpected leaf count")
    for w, lst in found.items():
        check_leaf(w, lst)
    counts, chunks = forward(found)
    text = (HERE / "Counts.lean").read_text()
    check_counts(text, counts, chunks)
    print(
        f"Checked {len(found)} certificates, {sum(counts)} surviving words including the empty word, and 34 packed counts."
    )
    if args.mutations:
        mutants(found, text, counts, chunks)
    if args.full:
        original(counts)


if __name__ == "__main__":
    main()
