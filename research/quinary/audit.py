"""Recompute the A377224 certificates with the Python standard library.

The Lean kernel independently verifies the final mathematical implications.
Use python3 audit.py --masks to repeat both billion-value sweeps.
"""

import argparse
import ast
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PERMS = list(permutations(range(3)))
ORDER = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
THREE = [11, 13, 17, 19, 23, 29, 37, 41, 47, 61, 73, 109, 127]
SEVEN = [11, 17, 23, 29, 31, 37, 43, 53, 73]


def require(test, message):
    if not test:
        raise ValueError(message)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mul(a, b):
    return tuple((x * b) for x in a)


def action(A, v):
    return tuple(dot(r, v) for r in A)


def project(v, p):
    u = next((x for x in v if x % p), None)
    require(u is not None, f"Zero direction modulo {p}")
    return tuple(x * pow(u, -1, p) % p for x in v)


def det(a, b, c):
    return sum(a[i] * (b[(i+1)%3] * c[(i+2)%3] - b[(i+2)%3] * c[(i+1)%3])
               for i in range(3))


def params(p, u, v, i):
    y, z = (1, i-1) if i else (0, 1)
    d, t = y*y - z*z, 2*y*z
    return project((-y*y-z*z, u*d+v*t, -v*d+u*t), p)


def matrix(p, code):
    a, x, y, z = (((code >> (5*j)) & 31) - 16 for j in range(4))
    require(a*a + x*x + y*y + z*z == p, f"Quaternion at {p}")
    A = ((p-2*(y*y+z*z), 2*(x*y-a*z), 2*(x*z+a*y)),
         (2*(x*y+a*z), p-2*(x*x+z*z), 2*(y*z-a*x)),
         (2*(x*z-a*y), 2*(y*z+a*x), p-2*(x*x+y*y)))
    return tuple(r if (sum(r) - p) % 5 == 0 else mul(r, -1) for r in A)


class Book:
    def __init__(self, row):
        p, c, u, v = map(int, row[:4])
        self.p, self.c = p, c
        require(p > 2 and p != 5 and all(p % d for d in range(2, isqrt(p)+1)), f"Prime {p}")
        require((u*u + v*v + 1) % p == 0, f"Parametrization at {p}")
        self.A, self.U = [], []
        keys = int(row[4], 16)
        pages = ast.literal_eval(row[5])
        require(len(pages) == p+1 and 0 <= c <= p+1, f"Page count at {p}")
        for n, code in enumerate(pages):
            i = code >> 20
            require(i <= p and ((keys >> (7*i)) & 127) == n, f"Index {p} {n}")
            w = params(p, u, v, i)
            A = matrix(p, code)
            require(dot(w, w) % p == 0 and all(not any(x % p for x in r)
                    or project(r, p) == w for r in A), f"Plane {p} {n}")
            require(abs(det(*A)) == p**3 and all(dot(r, t) == (p*p if a == b else 0)
                    for a, r in enumerate(A) for b, t in enumerate(A)), f"Rotation {p} {n}")
            good = (all((sum(r)-p) % 5 == 0 for r in A) if n < c
                    else any(sum(r) % 5 == 0 for r in A))
            require(good, f"Residue at 5 for {p} {n}")
            self.A.append(A)
            self.U.append(w)
        require(len(set(self.U)) == p+1, f"Directions at {p}")


def books_and_links(source):
    pattern = (r"private def b(\d+) := makeBook \1 (\d+) (\d+) (\d+) (0x[0-9a-f]+)"
               r"\s+(\[[\d,\s]+\])")
    books = {int(m[0]): Book(m) for m in re.findall(pattern, source)}
    require(len(books) == 19, "Book count")
    links = {}
    for x, y, number in re.findall(r"theorem l(\d+)_(\d+) : linked b\1 b\2 (0x[\da-f]+) :=", source):
        p, q, code = int(x), int(y), int(number, 16)
        P, B = books[p], books[q]
        lookup = {v: i for i, v in enumerate(B.U)}
        rows = []
        for i, A in enumerate(P.A[:P.c]):
            row = [lookup[project(action(A, v), q)] for v in B.U[:B.c]]
            require(len(set(row)) == B.c and all(
                k == ((code >> (7*(i*B.c+j))) & 127) for j, k in enumerate(row)),
                f"Link {p} {q} row {i}")
            require(all(((code >> (P.c*(7*B.c+j)+i)) & 1) == int(k < B.c)
                        for j, k in enumerate(row)), f"Mask {p} {q} row {i}")
            rows.append(row)
        require((code >> (8*P.c*B.c)) == 0, f"Extra bits {p} {q}")
        links[p, q] = rows
    require(len(links) == 175, "Link count")
    return books, links


def tags(L, two):
    if two:
        return combinations(L, 2)
    return ((j, j) for j in L)


def key(a):
    i, j = a
    return i if i == j else j*(j-1)//2+i


def read_cert(raw):
    b, data, axes, stride, rank = ast.literal_eval(raw.replace("⟨", "(").replace("⟩", ")"))
    return b, data, axes, stride, rank


def permute(v, index):
    return tuple(v[j] for j in PERMS[index])


def permutations_at_auxiliaries(source, books):
    """Compute all six permutations and both representative maps from the normals."""
    regex = r"private def s(\d+) : Swaps := ⟨(0x[\da-f]+),(0x[\da-f]+),(0x[\da-f]+)⟩"
    tables = {}
    for q, raw, single, double in re.findall(regex, source):
        q = int(q)
        B = books[q]
        lookup = {u: i for i, u in enumerate(B.U[:B.c])}
        rows = [
            [lookup[project(permute(u, d), q)] for u in lookup]
            for d in range(6)
        ]
        require(all(len(set(row)) == B.c for row in rows), f"Action at {q}")
        encoded = sum(i << (7*j) for j, i in enumerate(x for row in rows for x in row))
        require(encoded == int(raw, 16), f"Encoded permutations at {q}")
        turns = {}
        for two, word in enumerate([single, double]):
            code = 0
            for a in tags(range(B.c), two):
                d = min(range(6), key=lambda i: key(image(rows[i], a)))
                code += d << (3*key(a))
                turns[a] = d
            require(code == int(word, 16), f"Representatives at {q} for {two+1} directions")
        require(q not in tables, f"Duplicate permutations at {q}")
        tables[q] = rows, turns
    require(set(tables) == {3, 7, *ORDER}, "Permutation table coverage")
    return tables


def image(row, a):
    return tuple(sorted(row[x] for x in a))


def verify_graph(test, flags, cert, books, links, stats, turns=None):
    p, q, r = test
    P, B, R = books[p], books[q], books[r]
    first, second = flags
    require(p > 7 and (q > 7 or not first) and (r > 7 or not second), f"Driver {test}")
    two = q != r
    width = R.c * (R.c-1) // 2 if second else R.c
    bits, data, axes, stride, ranks = cert

    def label(a, h):
        if stride:
            row = ranks >> (stride*key(a))
            i, j = [((row >> (16+5*x)) & 31)-1 for x in h]
            require(i >= 0 and j >= 0, f"Missing compatible direction {test}")
            z = (row & 65535) + key((i, j))
        else:
            z = key(a)*width+key(h) if two else key(a)
        return (data[z//256] >> (bits*(z%256))) & ((1 << bits)-1)

    def axis(value):
        i, j = divmod(value-16, 6)
        return tuple(tuple(w[k] for k in PERMS[j]) for w in axes[i])

    states = {}
    for a in tags(range(B.c), first):
        if two:
            L = [j for j in range(R.c) if all(links[q, r][i][j] < R.c for i in a)]
            for h in tags(L, second):
                states[a, h] = label(a, h)
        else:
            states[a, ()] = label(a, ())

    if turns is not None:
        states = {(a, h): v for (a, h), v in states.items() if not turns[q][1][a]}
    stats["states"] += len(states)
    stats["trials"] += len(states) * P.c
    for (a, h), value in states.items():
        require(value > 0, f"Zero label {test}")
        keep = []
        for i in range(P.c):
            z = tuple(sorted(links[p, q][i][x] for x in a))
            f = tuple(sorted(links[p, r][i][x] for x in h)) if two else ()
            if z[-1] >= B.c or (two and f[-1] >= R.c):
                continue
            stats["selected"] += 1
            d = 0
            if turns is not None:
                d = turns[q][1][z]
                z = image(turns[q][0][d], z)
                require(turns[q][1][z] == 0, f"Representative {test}")
                if two:
                    f = image(turns[r][0][d], f)
            w = states.get((z, f), 0)
            if w >= min(value, 16):
                keep.append((i, w, d))
        if value < 16:
            require(len(keep) < 2, f"Bad deletion rank {test}")
            stats["max_rank"] = max(stats["max_rank"], value)
            continue
        stats["live"] += 1
        x, b = axis(value)
        v = dot(x, x)
        require(dot(b, x) == 1 and gcd(*x) == 1, f"Primitive axis {test}")
        require(v <= 20000000002 or v % 20 != 2, f"Norm conflict {test}")
        if v % 20 == 2:
            stats["max_2"] = max(stats["max_2"], v)
        stats["max_all"] = max(stats["max_all"], v)
        require(len(keep) == 2, f"Axis degree {test}")
        i, j = (u for u, _, _ in keep)
        require(det(P.U[i], P.U[j], x) % p != 0, f"Dependent rows {test}")
        for k, w, d in keep:
            y, _ = axis(w)
            require(permute(action(P.A[k], x), d) in (mul(y, p), mul(y, -p)), f"Move {test}")


def verify_tests(source):
    books, links = books_and_links(source)
    rx = (r"theorem v[\d_]+ : Blocks (\([\d,]+\)) :=\s+"
          r"(pair|triple)_test \(c:=(true|false)\)(?: \(d:=(true|false)\))?"
          r" \(C:=(⟨.*?⟩)\)\s+b\d+o")
    tests = []
    turns = permutations_at_auxiliaries(source, books)
    stats, folded = Counter(), Counter()
    for triple, kind, c, d, data in re.findall(rx, source, re.S):
        t = ast.literal_eval(triple)
        require((kind == 'pair') == (t[1] == t[2]), f"Kind {t}")
        args = t, (c == 'true', d == 'true'), read_cert(data), books, links
        verify_graph(*args, stats)
        verify_graph(*args, folded, turns)
        tests.append(t)
    listed = ast.literal_eval(re.search(r"private def tests : List Test := (.*)", source)[1])
    require(tests == listed and len(tests) == 231, "Test coverage")
    tab = {frozenset(t) for t in tests}
    require(len(tab) == len(tests), "Duplicate tests")

    def covered(T):
        return any(s.issubset(T) for s in tab)

    require(all(covered(t) for t in combinations(ORDER, 3)), "Triple coverage")
    require(all(covered((3, p)) for p in THREE), "Tests at 3")
    require(covered((3, 31, 59)) and covered((3, 43, 53)), "Mixed tests at 3")
    require(all(covered((7, p)) for p in SEVEN), "Tests at 7")
    require(all(covered((7, p, q)) for p, q in combinations(set(ORDER)-set(SEVEN), 2)),
            "Mixed tests at 7")
    pairs = [t for t in combinations(ORDER, 2) if covered(t)]
    require(len(pairs) == 32 and str(pairs).replace(" ", "") in source, "Pair list")
    print(f"{len(books)} books, {len(links)} transport tables, {len(tab)} tests")
    print("Original graph", dict(stats))
    print("Representatives", dict(folded))
    for extras in [(), (3,), (7,), (3, 7)]:
        remain = [t for l in range(3) for t in combinations(ORDER, l) if not covered(t+extras)]
        # The split probabilities here condition on coprimality to the 14 primes.
        print(f"Divisible by {extras or 'neither'} leaves {len(remain)} of 16384 patterns")


def w(i):
    x = -(i+1)//2 if i & 1 else i//2
    return x*(5*x+1)//2


def verify_small():
    c = Counter(2*w(t)+w(y)+w(z) for t, y, z in product(range(11), repeat=3) if y <= z)
    require([i for i in range(87) if c[i] == 0] == [1], "Small gap")
    require([i for i in range(87) if c[i] == 1] == [0, 2, 3, 5, 7, 14, 16, 19, 37, 43, 58, 61, 79],
            "Unique small triples")
    print("Exact counts through 86 passed")


def masks(source, rich=False):
    pat = (r"\((?:b|k|i|x|j|d):=(\d+)\)\s*") * 6
    rows = [list(map(int, row)) for row in re.findall(pat, source)]
    low = 87 if rich else 2
    require(len(rows) == (103 if rich else 35), "Band count")
    for b, k, i, x, j, d in rows:
        require(w(b+k) == low and k < i, "Band endpoint")
        first = sum(1 << (2*w(t)) for t in range(x+1))
        A = 0
        for z in range(j+1):
            A |= first << w(z)
        A &= (1 << d)-1
        seen = twice = triple = 0
        for r in range(i):
            if rich:
                triple |= A & twice
                twice |= A & seen
            seen |= A
            mask = triple if rich else seen
            width = w(b+r+1)-w(b+r)
            if r >= k:
                require(((mask+1) & ((1 << width)-1)) == 0, f"Band {b}, row {r}")
            seen >>= width
            twice >>= width
            triple >>= width
        low = w(b+i)
    require(low > 10**9, "Final endpoint")
    print(f"Verified {len(rows)} bands through {low-1} with {'three hits' if rich else 'one hit'}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--masks', action='store_true')
    args = parser.parse_args()
    lean = (HERE / 'Reduction.lean').read_text()
    verify_tests(lean)
    verify_small()
    if args.masks:
        masks(lean)
        masks((HERE / 'Unique.lean').read_text(), True)
