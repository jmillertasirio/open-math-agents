"""Audit the two projective graphs, sign cones and exact contradiction witnesses.

Only the Python standard library is used. The test reads the packed tables
from the Lean file. It makes no use of the search or generation routines.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import re

E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ZERO = (0, 0, 0)
PARITY = {(1, 1, 0), (3, 3, 2)}
SYM = [(*perm, (0, 0, sign)) for perm in (E[:2], E[:2][::-1]) for sign in (1, -1)]


def check(condition, what):
    if not condition:
        raise ValueError(what)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def ev(matrix, point):
    return tuple(dot(r, point) for r in matrix)


def row(r, matrix):
    return ev(zip(*matrix), r)


def scale(r, k):
    return tuple(a*k for a in r)


def mod(r, p):
    return tuple(x % p for x in r)


def line(r, p):
    u = next((a for a in r if a % p), None)
    check(u is not None, "zero direction")
    return mod(scale(r, pow(u, -1, p)), p)


def dependent(rows):
    # Independent test for a *positive* linear dependence. Row reduce
    # the three equations, require a one-dimensional kernel, and inspect
    # the signs of all entries of its generator.
    n = len(rows)
    a = [list(map(Fraction, col)) for col in zip(*rows)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        u = next((i for i in range(k, 3) if a[i][j]), None)
        if u is None:
            continue
        a[k], a[u] = a[u], a[k]
        a[k] = [b/a[k][j] for b in a[k]]
        for i in range(3):
            if i != k:
                a[i] = [b - a[i][j]*c for b, c in zip(a[i], a[k])]
        pivots.append(j)
    if len(pivots) != n-1:
        return False
    w = next(j for j in range(n) if j not in pivots)
    return all(a[i][w] < 0 for i in range(n-1))


def conflict(rows, word):
    indices = [(word >> (6*i)) % 64 for i in range(4)]
    count = indices.index(63) if 63 in indices else 4
    check(2 <= count and indices[count:] == [63]*(4-count), "padding")
    index = indices[:count]
    check(max(index) < len(rows), "row index")
    check(dependent([rows[i] for i in index]), "dependence")


def parse(source, name, kind):
    block = source.split(f"private def {name} : {kind} :=", 1)[1].strip().split("\n\n", 1)[0]
    return literal_eval(block.replace("⟨", "(").replace("⟩", ")"))


def norm(x):
    return dot(x, x)


def matmul(a, b):
    return tuple(row(r, b) for r in a)


def check_orthogonal(a, p):
    check(matmul(a, tuple(zip(*a))) == tuple(scale(e, p*p) for e in E), "similarity")
    expected = {mod(scale(t, p), 4) for t in PARITY}
    check(all(mod(ev(a, t), 4) in expected for t in PARITY), "parity")


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def reflect(g):
    return tuple(add(scale(e, 3), scale(g, -2*c)) for e, c in zip(E, g))


def projective(p, residues, lines, instructions):
    check(set(residues) == {(-i*i) % p for i in range(1, p)}, "quadratic residues")
    check(len(set(lines)) == len(lines) == p*(p+1)//2, "projective size")
    used = set()
    for v in product(range(p), repeat=3):
        j = v[0]+p*v[1]+p*p*v[2]
        instr = (instructions >> (16*j)) & 65535
        if norm(v) % p not in residues:
            check(instr == 0, "projection on invalid class")
            continue
        i, u, w = instr % 256, (instr >> 8) % 16, instr >> 12
        check(i < len(lines), "projection index")
        r = lines[i]
        check(mod(scale(r, u), p) == v and mod(scale(v, w), p) == r, "projection")
        check(r == line(v, p), "line representative")
        used.add(i)
    check(len(used) == len(lines), "unreachable line")


def edges(p, states, moves, raw, code):
    result = []
    for w, r in raw:
        step = code % 1048576
        code >>= 20
        a, j, factor = SYM[step % 4], (step >> 2) % 4096, step >> 14
        check(j < len(states), "edge index")
        t, v = states[j][:2]
        check(mod(ev(a, w), 3) == t, "wrong mod 3")
        check(mod(ev(a, r), p) == mod(scale(v, factor), p), "wrong projective edge")
        result.append((j, matmul(a, moves)))
    check(code == 0, "excess edge data")
    return result


def tests_ok(tests):
    check(len(set(tests)) == len(tests) == 16, "projections")
    for u, v, w in tests:
        diag = (scale(u, 3), v, scale(w, 2))
        check(matmul(tuple(zip(u, v, w)), diag) == tuple(scale(e, 6) for e in E), "form")
        for t in PARITY:
            check(dot(t, u) % 2 and dot(t, v) % 4 == 3 and not dot(t, w) % 2, "orientation")


def rows(tests, w, a):
    selected = [test for test in tests if mod(ev(test, w), 3) == (1, 0, 0)]
    check(len(selected) == 4, "test count")
    return [(row(u, a), row(v, a)) for u, v, _ in selected]


def partition(clauses, tree, counts, ranks):
    bits, extra, distant = tree
    cells = []
    read = set()

    def visit(i, strict, depth):
        check(depth <= 32 and i not in read and 32*i < bits.bit_length(), "tree position")
        read.add(i)
        word = (bits >> (32*i)) % (1 << 32)
        if word & 1:
            j = (word >> 1) % 256
            if j < 24:
                p, q = clauses[j//2]
                if j % 2:
                    p, q = q, p
                right = [scale(p, -1), q]
            else:
                check(j-24 < len(extra), "extra cut")
                p = extra[j-24]
                right = [scale(p, -1)]
            check((p[0]+p[1]) % 2 == 1, "split through a lattice point")
            visit(i+1, [p]+strict, depth+1)
            visit(i+(word >> 9), right+strict, depth+1)
        elif word % 4 == 0:
            conflict(strict, word >> 2)
            counts["local"] += 1
        else:
            index = word >> 2
            check(index == len(cells) < len(distant), "leaf index")
            data = distant[index]
            k, lane = data % 32, (data >> 5) % 4
            check(k > 0, "rank")
            axis = tuple((data >> (7+6*t)) % 64 - 32 for t in range(3)) if k == 31 else None
            cells.append((k, lane, axis, strict, data >> (25 if axis else 7)))
            ranks[k] += 1

    visit(0, [], 0)
    check(len(cells) == len(distant), "unread leaves")
    check(len(read) == (bits.bit_length()+31)//32, "unread nodes")
    return cells


def audit(source, prime):
    tests = parse(source, "tests", "List M")
    tests_ok(tests)
    p, inv, back, residues, lines, proj, states, roots = parse(source, f"book{prime}", "Book")
    check(p == prime and inv*p % 3 == 1 and back*3 % p == 1, "inverses")
    projective(p, residues, lines, proj)
    for a in SYM:
        check_orthogonal(a, 1)
    ws = [w for w in product(range(3), repeat=3) if norm(w) % 3 == 2]
    root = edges(p, states, E, product(ws, lines), roots)
    check(len({j for j, _ in root}) == len(states), "unreached state")
    counts, ranks = Counter(), Counter()
    graph, cells = [], []
    for w, r, g, h, a, b, tree, e0, e1, e2, e3 in states:
        arcs = []
        fs = rows(tests, w, E)
        for u, code in [(g, e0), (h, e1)]:
            m = reflect(u)
            check_orthogonal(m, 3)
            check(dot(u, w) % 3 == 0 and u[0] == 1, "mirror")
            dest = [(add(w, scale(u, k)), ev(m, r)) for k in range(3)]
            arcs.append(edges(p, states, m, dest, code))
        for m, code in [(a, e2), (b, e3)]:
            check_orthogonal(m, p)
            check(mod(ev(m, r), p) == ZERO, "p-divisibility")
            t = mod(scale(ev(m, w), inv), 3)
            fs += rows(tests, t, m)
            dest = [(t, v) for v in lines if mod(row(v, m), p) == ZERO]
            check(len(dest) == p, "inverse image count")
            arcs.append(edges(p, states, m, dest, code))
        graph.append(arcs)
        cells.append(partition(fs, tree, counts, ranks))
    for i, local in enumerate(cells):
        w, _, g, h = states[i][:4]
        for rank, lane, axis, rs, code in local:
            if axis:
                check(0 < norm(axis) <= 314 and gcd(*axis) == 1, "axis length")
                check(mod(axis, 3) == w, "axis orientation")
                for v in product(range(3), repeat=3):
                    if v != ZERO:
                        check(any(dot(v, a) % 3 for a in [g, h, axis]), "singular frame")
            for j in ([0, 1] if axis else [lane]):
                for t, m in graph[i][j]:
                    for k, _, target, right, _ in cells[t]:
                        if k < rank:
                            continue
                        word, code = code % (1 << 24), code >> 24
                        if axis and ev(m, axis) in [scale(target, 3), scale(target, -3)]:
                            check(word == 0, "alignment marker")
                            counts["aligned"] += 1
                            continue
                        conflict(rs+[row(x, m) for x in right], word)
                        counts["transitions"] += 1
            check(code == 0, "unused witnesses")
    return len(states), counts, ranks


def norm_test(limit):
    # Compare multiplicities with the polygonal indices directly, without
    # constructing a pair by either of the two algebraic maps in Lean.
    direct, binary = Counter(), Counter()
    for y in range(isqrt(limit)+1):
        for z in range(isqrt(limit)+1):
            value = y*(3*y-1)//2 + z*(2*z-1)
            if value <= limit:
                direct[value] += 1
    r = isqrt(6*limit+1)
    for a in range(-r, r+1):
        if a % 3 != 2:
            continue
        bmax = isqrt((6*limit+1-a*a)//3)
        for b in range(-bmax, bmax+1):
            diff = abs(a-b)
            if a+3*b >= -1 and (diff == 1 or diff % 4 == 3):
                value, rem = divmod(a*a+3*b*b-1, 6)
                check(rem == 0, "norm residue")
                binary[value] += 1
    check(direct == binary, "norm multiplicities")
    return len(direct), sum(direct.values())


def damages(source, prime):
    marker = f"private def book{prime} : Book :="
    start = source.index(marker)
    end = source.index("end Ordinary456", start)
    part = source[start:end]

    def changed(piece):
        check(piece != part, "unchanged mutation")
        return source[:start]+piece+source[end:]

    def flip(j, pos):
        words = list(re.finditer(r"0x[0-9a-f]+", part))
        w = words[j]
        return changed(part[:w.start()]+hex(int(w.group(), 16) ^ (1 << pos))+part[w.end():])

    yield flip(0, 0)
    yield flip(0, 43)
    yield flip(1, 9)
    yield flip(1, 14)
    yield flip(-2, 1)
    yield flip(-1, 2)
    yield flip(-1, 14)
    yield changed(part.replace(f"⟨{prime},{pow(prime,-1,3)},", f"⟨{prime},0,", 1))
    yield source.replace("⟨⟨-1,0,-1⟩,⟨1,-2,-1⟩", "⟨⟨-1,0,-1⟩,⟨1,2,-1⟩", 1)


if __name__ == "__main__":
    source = Path(__file__).with_name("Reduction.lean").read_text()
    changed = 0
    for p in (5, 7):
        n, counts, ranks = audit(source, p)
        print(f"p = {p}, {n} states, {sum(ranks.values())} nonlocal leaves, {ranks[31]} active")
        print("Witnesses", sorted(counts.items()))
        for broken in damages(source, p):
            try:
                audit(broken, p)
            except ValueError:
                changed += 1
                continue
            raise ValueError(f"Undetected mutation after {changed} rejections")
    print(f"Rejected {changed} mutations.")
    squares = {j*j % 35 for j in range(35)}
    rest = [n for n in range(35) if (6*n+1) % 35 in squares]
    check(rest == [0, 4, 8, 13, 14, 15, 18, 20, 25, 28, 29, 34], "residual classes")
    print("Residual classes of n modulo 35", rest)
    values, pairs = norm_test(250000)
    print(f"Through 250,000, matched {pairs} pairs on {values} binary sums.")
