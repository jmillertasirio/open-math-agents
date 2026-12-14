"""Check the numerical certificates independently and recover example indices."""

import argparse
from collections import Counter
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run this checker with Python assertions enabled.")


def dot(v, w):
    return sum(x * y for x, y in zip(v, w, strict=True))


def gram(matrix, weights):
    cols = list(zip(*matrix))
    return [[sum(a * b * c for a, b, c in zip(u, v, weights)) for v in cols] for u in cols]


def origin_and_steps(p, tag):
    # t and the three generators of its affine residue class.
    if len(tag) == 1:
        k, = tag

        def coord(bit):
            return next(a for a in range(20) if p*a % 10 == 3 and p*a % 4 == 1 + 2*bit)

        yield (coord(k % 2), coord(k // 2), pow(p, -1, 4))
        yield (20, 0, 0)
        yield (0, 20, 0)
        yield (0, 0, 4)
    else:
        q, i, j, k = tag

        def row(z):
            x = next(t for t in range(2*q) if t % 2 == 1-k and (t-i*z) % q == 0)
            y = next(t for t in range(14*q) if t % 2 == k and p*t % 7 == 5 and (t-j*z) % q == 0)
            return x, y, z

        h = pow(p, -1, 3)
        start = row(h)
        yield start
        yield (2*q, 0, 0)
        yield (0, 14*q, 0)
        yield tuple(a-b for a, b in zip(row(h+3), start))


def check_map(p, tag, code, matrix, basis):
    if len(tag) == 1:
        gram0 = [[1, 0, 0], [0, 1, 0], [0, 0, 5]]
        assert gram(matrix, [1, 1, 5]) == [[v*p*p for v in r] for r in gram0]
        for i, t in enumerate(basis):
            x, y, z = (dot(r, t) for r in matrix)
            assert (x % 10, y % 10, z % 4) == ((0, 0, 0) if i else (3, 3, 1))
        return matrix[code], matrix[2]
    d = code
    assert 0 < d and 9 % d == 0
    gram0 = [[84, 42, 0], [42, 36, 0], [0, 0, 280]]
    assert gram(matrix, [21, 15, 280]) == [[v*(d*p)**2 for v in r] for r in gram0]
    for i, t in enumerate(basis):
        x, y, z = (dot(r, t) for r in matrix)
        assert x % d == 0
        assert (y % (14*d), z % (3*d)) == ((0, 0) if i else (5*d, d))
    return matrix[1], matrix[2]


def read_tree(data, p, tag, totals):
    def take(bits):
        nonlocal data
        data, a = divmod(data, 2**bits)
        return a

    pairs = []
    maps = []
    pentagonal = len(tag) == 3
    basis = None if pentagonal else list(origin_and_steps(p, tag))
    for _ in range(take(5)):
        code = 1 if pentagonal else take(1 if len(tag) == 1 else 4)
        matrix = [[take(16) - 32768 for _ in range(3)] for _ in range(3)]
        if pentagonal:
            q, i, j = tag
            pentagonal_map(totals["last"], scale(p, frame(q, i, j)), matrix)
            pairs.append((matrix[1], matrix[2]))
        else:
            pairs.append(check_map(p, tag, code, matrix, basis))
        maps.append((1 if len(tag) == 1 else code, matrix))

    def walk(path):
        assert len(path) < 32
        i = take(5)
        if i:
            assert i <= len(pairs)
            totals["branches"] += 1
            for v in pairs[-i]:
                walk(path + [v])
        else:
            width = 1 + take(6)
            coeff = [take(width) for _ in path]
            assert path and coeff[0]
            for col in zip(*reversed(path)):
                assert dot(coeff, col) == 0
            totals["leaves"] += 1

    walk([])
    assert data == 0
    totals["clauses"] += len(pairs)
    totals["trees"] += 1
    return maps


def parse(six, text):
    totals = Counter()
    book = {}
    for label, p, body, witness in re.findall(
            r"def b([0-9]+) : Entry := ⟨([0-9]+),\[(.*?)\](.*?)⟩\n", text, re.S):
        p = int(p)
        assert p == int(label) and p not in book and gcd(p, 40 if six else 210) == 1
        records = {}
        for line in body.strip().splitlines():
            left, right = line.split(",0x")
            tag = tuple(map(int, re.findall(r"-?[0-9]+", left)))
            if six:
                assert len(tag) == 1 and tag[0] in range(4)
                cells = [tag]
            else:
                q, i, j, k = tag
                assert q in [1, 3, 9] and 0 <= i < q and 0 <= j < q and 0 <= k < 2
                cells = list(product(range(i, 9, q), range(j, 9, q), [k]))
            maps = read_tree(int(right.split("⟩")[0], 16), p, tag, totals)
            for cell in cells:
                assert cell not in records
                records[cell] = maps
        assert len(records) == (4 if six else 162)
        if not six and p*p % 210 == 1:
            x, y, z = map(int, re.findall(r"-?[0-9]+", witness))
            assert 21*x*x + 15*y*y + 280*z*z == 4*p*p
            assert y % 14 == 5 and z % 3 == 1 and y <= 5 and z <= 1
            totals["unit cofactor"] += 1
        book[p] = records
    order = re.search(r"def table : List Entry := \[(.*)\]", text).group(1)
    assert list(book) == [int(x[1:]) for x in order.split(", ")]
    for a in range(1, 1001):
        eligible = (a == 11 or a >= 17) and gcd(a, 40) == 1 if six else a >= 29 and gcd(a, 210) == 1
        if eligible:
            assert any(a % p == 0 for p in book)
    assert totals["branches"] + totals["trees"] == totals["leaves"]
    totals["factors"] = len(book)
    return book, totals


def seed(six, p):
    base, shift = (40, 23) if six else (210, 211)
    a = (shift * pow(p*p, -1, base)) % base
    if a == 1:
        a += base
    n = (p*p*a - shift) // base
    if six:
        for z in range(-isqrt(a//5), isqrt(a//5)+1):
            if z*p % 4 != 1:
                continue
            for y in range(-isqrt(a-5*z*z), isqrt(a-5*z*z)+1):
                if y*p % 10 != 3:
                    continue
                u = a-5*z*z-y*y
                for x in (isqrt(u), -isqrt(u)):
                    if x*p % 10 == 3 and x*x == u:
                        return n, (x, y, z)
    else:
        for z in range(-isqrt(a//70), isqrt(a//70)+1):
            if z*p % 3 != 1:
                continue
            r = isqrt((4*a-280*z*z)//15)
            for y in range(-r, r+1):
                if y*p % 7 != 5:
                    continue
                u = 4*a-280*z*z-15*y*y
                v = isqrt(u//21)
                for w in (v, -v):
                    x = (w-y)//2
                    if w == 2*x+y and 21*w*w == u and (x+y) % 2 == 1:
                        return n, (x, y, z)
    raise ValueError((six, p, a))


def polygonal(k, x):
    return ((k-2)*x*x - (k-4)*x) // 2


def example(six, p, records):
    n, t = seed(six, p)
    x, y, z = t
    if six:
        cell = (x*p % 4 // 2 + 2*(y*p % 4 // 2),)
    else:
        u = pow(z, -1, 9)
        cell = (u*x % 9, u*y % 9, y % 2)
    for d, matrix in records[cell]:
        x, y, z = (dot(r, t)//d for r in matrix)
        if six:
            if z > 1 or min(x, y) > 3:
                continue
            a, b, c = (3-max(x, y))//10, (1-z)//4, (3-min(x, y))//10
        else:
            if y > 5 or z > 1:
                continue
            if x % 10 != 3:
                x = -x
            a, b, c = (3-x)//10, (1-z)//3, (5-y)//14
        k = 6 if six else 8
        assert min(b, c) >= 0
        assert n == polygonal(7, a) + polygonal(k, b) + polygonal(k+1, c)
        return n, a, b, c
    raise ValueError((p, cell))


def mutations(six, text):
    matches = list(re.finditer("0x[0-9a-f]+", text))
    match = matches[0]
    number = int(match[0], 16)
    w = 1 if six else 4
    first_branch = 5 + (144+w)*(number % 32)
    # Damage a matrix, a tree branch, or a final certificate bit.
    changes = [number ^ (1 << (5+w)), number ^ (31 << first_branch),
               number ^ (1 << (number.bit_length()-1))]
    if not six:
        changes.append(number & ~(15 << 5))
    cases = [text[:match.start()] + hex(v) + text[match.end():] for v in changes]
    lines = text.splitlines(keepends=True)
    i = next(i for i, s in enumerate(lines) if "0x" in s)
    cases.append("".join(lines[:i] + lines[i+1:]))
    if not six:
        cases.append(text.replace("⟨7,-9,-2⟩", "⟨8,-9,-2⟩", 1))
    for damaged in cases:
        try:
            parse(six, damaged)
        except AssertionError:
            continue
        raise ValueError("Accepted a damaged table")
    return len(cases)


def scale(p, a):
    return [[p*x for x in r] for r in a]


def multiply(a, b):
    return [[dot(r, c) for c in zip(*b)] for r in a]


def frame(q, i, j):
    return [[i, q, 0], [1, 0, 0], [j, 0, q]]


def pentagonal_map(last, a, b):
    weights = (3, 5, 15) if last == 6 else (21, 35, 15)
    assert gram(a, weights) == gram(b, weights)
    for u, v, mod in zip(a, b, (2, 6, 4 if last == 6 else 14)):
        assert all((x-y) % mod == 0 for x, y in zip(u, v))


def entry(last, p, q, body, exceptions, index, totals):
    assert q % 4 == 0 and q > 0 and 46656 % q == 0
    assert gcd(p, 120 if last == 6 else 840) == 1
    records, missing = {}, set()
    rows = body.strip().splitlines()
    for k, line in enumerate(rows, 1):
        m = re.fullmatch(r"\s*⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+)⟩,?", line)
        assert m
        r, x, z = map(int, m.groups()[:3])
        assert r > 0 and q % r == 0 and 0 <= x < r and 0 <= z < r
        assert x % 2 == 1 and z % 2 == 1 and r % 2 == 0
        tag = r, x, z
        maps = read_tree(int(m[4], 16), p, tag, totals)
        used = 0
        for i, j in product(range(x, q, r), range(z, q, r)):
            if i % 4 == 1:
                assert (i, j) not in records
                records[i, j] = k, tag, maps
                used += 1
        assert used
    for cell in product(range(1, q, 4), range(1, q, 2)):
        index, number = divmod(index, 1024)
        if number:
            assert cell in records and records[cell][0] == number
        else:
            assert cell not in records
            missing.add(cell)
    assert not index
    assert sorted(missing) == [tuple(map(int, v)) for v in re.findall(r"\((\d+),(\d+)\)", exceptions)]
    totals["cells"] += len(records) + len(missing)
    return q, records, missing


def pentagonal(last, text, totals):
    book = {}
    pattern = (r"def b(\d+) : Entry := ⟨(\d+),(\d+),\[\n(.*?)\],\n +"
               r"\[(.*?)\],\n +(0x[0-9a-f]+)⟩\n")
    for label, p, q, body, ex, data in re.findall(pattern, text, re.S):
        p = int(p)
        assert p not in book and p == int(label)
        book[p] = entry(last, p, int(q), body, ex, int(data, 16), totals)
    order = re.search(r"def table : List Entry := \[(.*)\]", text)[1]
    main = [int(x[1:]) for x in order.split(", ")]
    assert list(book) == main + ([11, 17, 29] if last == 9 else [])
    assert all(not book[p][2] for p in main)
    for d in range(2, 1001):
        if gcd(d, 120 if last == 6 else 840) == 1:
            assert any(d % p == 0 for p in book)
    totals["factors"] = len(book)
    return book


def check_turn(zone, turn, targets, kill):
    d, *rest, k = turn
    assert len(rest) == 18 and d > 0 and 120**2 % d == 0 and k > 0 and 46656 % k == 0
    a = [rest[i:i+3] for i in range(0, 9, 3)]
    b = [rest[i:i+3] for i in range(9, 18, 3)]
    unit = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert multiply(a, a) == scale(d*d, unit)
    assert multiply(a, frame(*zone)) == scale(d, b)
    pentagonal_map(9, frame(*zone), b)
    assert all(v % k == 0 for row in b for v in row[1:])
    x, y, z = (row[0] for row in b)
    for t in targets:
        q, i, j = t
        assert q % k == 0
        for s in (1, -1):
            if (s*x-i*y) % k == (z-j*y) % k == 0:
                assert not kill and s == 1 and t == zone
    return d, a


def exceptional(text, book, totals):
    turns = {}
    zones = {}
    for key, kind, body in re.findall(r"def (\w+) : (Zone|Turn) := (.*)", text):
        values = list(map(int, re.findall(r"-?\d+", body)))
        if kind == "Zone":
            assert len(values) == 3 and key not in zones
            zones[key] = tuple(values)
        else:
            assert key not in turns
            turns[key] = values
    assert len(turns) == 12 and len(zones) == 8
    covered = set()
    for i, j, data in re.findall(r"def leaf(\d+)_(\d+) : ℕ := (0x[0-9a-f]+)", text):
        i, j = int(i), int(j)
        assert (i, j) not in covered
        covered.add((i, j))
        read_tree(int(data, 16), 11, (288, i, j), totals)
    assert len(covered) == 7
    # Exact comparison at the common refinement, including the one surviving child.
    def children(zones):
        cells = set()
        for q, i, j in zones:
            assert q > 0 and 288 % q == 0 and 0 <= i < q and 0 <= j < q
            for cell in product(range(i, 288, q), range(j, 288, q)):
                assert cell not in cells
                cells.add(cell)
        return cells

    def residual(p):
        q, _, ex = book[p]
        return children((q, i, j) for i, j in ex)

    final = [zones["z" + key] for key in "ABC"]
    large = final + [zones[f"discard{i}"] for i in range(4)]
    assert not (covered & children(large))
    assert residual(11) == covered | children(large)
    assert residual(17) == children([zones["zD"]])
    assert residual(29) == children([zones["zA"]])
    for i in range(4):
        check_turn(zones[f"discard{i}"], turns[f"skip{i}"], large, True)
    # Test both reflection orders and both linear forms on each remaining cell.
    fixed = set()
    for p, names in ((11, "ABC"), (17, "D"), (29, "A")):
        remain = [zones["z" + n] for n in names]
        for name, z in zip(names, remain):
            d, a = check_turn(z, turns["f"+name], remain, False)
            e, b = check_turn(z, turns["g"+name], remain, False)
            m = re.search(fr"theorem rule{name} : Lock f{name} g{name} "
                          r"\((-?\d+)\) \((-?\d+)\) \((-?\d+)\)", text)
            assert m
            c, i, j = map(int, m.groups())
            assert c % 2 == 1 and (d*e) % 2 == 0
            ab, ba = multiply(a, b), multiply(b, a)
            for row in ([1, -i, 0], [0, -j, 1]):
                av, bv = multiply([row], ab)[0], multiply([row], ba)[0]
                assert [x+y for x, y in zip(av, bv)] == [c*x for x in row]
            norm = p*p*(21*i*i + 35 + 15*j*j)
            if norm % 840 == 599:
                fixed.add((norm-599)//840)
    assert fixed == {51} and polygonal(5, 6) == 51
    totals["turns"] = len(turns)
    totals["lines"] = 5


def pexample(last, p, record):
    q, entries, _ = record
    if last == 6:
        m, shift, u, v, residue, mod = 120, 47, 3, 5, 1, 4
    else:
        m, shift, u, v, residue, mod = 840, 599, 21, 35, 5, 14
    # Use an ordinary cell here. Rational reflections are audited separately.
    r = shift*pow(p*p, -1, m) % m
    for t in range(r, r + m*100, m):
        n = (p*p*t - shift)//m
        for z in range(-isqrt(t//15), isqrt(t//15)+1):
            if z*p % mod != residue:
                continue
            bound = isqrt((t-15*z*z)//v)
            for y in range(-bound, bound+1):
                if y*p % 6 != 1:
                    continue
                b = t-15*z*z-v*y*y
                x = isqrt(b//u)
                if u*x*x != b or x % 2 != 1 or gcd(x, y, z) != 1:
                    continue
                x = x if (x-y) % 4 == 0 else -x
                a = pow(y, -1, q)
                cell = x*a % q, z*a % q
                if cell not in entries:
                    continue
                _, (h, i, j), maps = entries[cell]
                w = (y, (x-i*y)//h, (z-j*y)//h)
                assert [dot(b, w) for b in frame(h, i, j)] == [x, y, z]
                for _, matrix in maps:
                    X, Y, Z = (dot(row, w) for row in matrix)
                    if Y > 1 or Z > residue:
                        continue
                    X = X if X % 10 == 3 else -X
                    A, B, C = (3-X)//10, (1-Y)//6, (residue-Z)//mod
                    assert B >= 0 and C >= 0 and n == polygonal(7, A) + polygonal(5, B) + polygonal(last, C)
                    return n, A, B, C
                raise ValueError("No admissible map in a certified cell.")
    raise ValueError((p, last))


def pverify(last, text, show):
    totals = Counter(last=last)
    book = pentagonal(last, text, totals)
    if last == 9:
        exceptional(text, book, totals)
    assert totals["branches"] + totals["trees"] == totals["leaves"]
    if show:
        print(last, dict(totals))
        examples = [pexample(last, p, rec) for p, rec in book.items()]
        print(f"Checked {len(examples)} examples. Largest (n, a, b, c) = {max(examples)}")


def pmutations(last, text):
    m = re.search("0x[0-9a-f]+", text)
    n = int(m[0], 16)
    first = 5 + (n % 32)*144
    changes = [n ^ (1 << 5), n ^ (31 << first), n ^ (1 << (n.bit_length()-1))]
    cases = [text[:m.start()] + hex(c) + text[m.end():] for c in changes]
    index = re.search(r"\],\n +(0x[0-9a-f]+)⟩", text)
    cases.append(text[:index.start(1)] + "0x0" + text[index.end(1):])
    cases.append(text.replace("b997]", "b991]", 1) if last == 6 else text.replace("(1,71)", "(1,73)", 1))
    if last == 9:
        cases.extend(text.replace(before, after, 1) for before, after in [
            ("def leaf141_285", "def leaf141_141"), ("⟨-1,5,0⟩", "⟨-2,5,0⟩"),
            ("Lock fA gA (-23)", "Lock fA gA (-21)"), ("⟨144,5,141⟩", "⟨144,5,143⟩"),
            ("def skip2 : Turn := ⟨4,", "def skip2 : Turn := ⟨3,")])
    for case in cases:
        assert case != text
        try:
            pverify(last, case, False)
        except AssertionError:
            continue
        raise ValueError("Accepted a damaged table.")
    return len(cases)


def full_sources():
    return "\n".join((HERE / f"{m}.lean").read_text() for m in [
        "AllSixth", "AllNinth", "AllRare", "ExceptNine", "AllTableSix", "AllTableEight"])


def expand_matrix_word(m, tag):
    """Recover the large table's 16-bit words from the compact 12-bit words."""
    t = int(m[0], 16)
    n = t % 32
    t >>= 5
    value, k = n, 5
    for _ in range(n):
        value |= (t % (1 << tag)) << k
        t >>= tag
        k += tag
        for _ in range(9):
            value |= (t % 4096 - 2048 + 32768) << k
            t >>= 12
            k += 16
    return hex(value | (t << k))


def compare(short, full):
    for namespace, tag, factors in [
            ("Pent.Sixth", 0, [7, 11, 13, 17, 19, 23]),
            ("Pent.Ninth", 0, [19, 23]),
            ("Six", 1, [11, 17, 19, 21, 23]),
            ("Eight", 4, [29, 37])]:
        def extract(src):
            result = {}
            sections = re.findall(r"namespace Lifts\." + re.escape(namespace) + r"\n(.*?)end Lifts\." +
                                  re.escape(namespace) + r"\n", src, re.S)
            for sec in sections:
                for p, body in re.findall(r"def b(\d+) : Entry := (.*?)\n\n", sec, re.S):
                    assert int(p) not in result
                    result[int(p)] = body
            return result

        actual, large = extract(short), extract(full)
        assert list(actual) == factors
        for p in factors:
            decoded = re.sub(r"(?<=,)0x[0-9a-f]+", lambda m: expand_matrix_word(m, tag), actual[p])
            assert decoded == large[p]
    print("All 15 compact entries decode to the same certificates.")


def grids(short):
    """Check both grids without the normalization by a common unit."""
    target = (21, 35, 15)
    for name, weights, size in (("Diagonal", (7, 7, 1), 40), ("Even", target, 16)):
        body = short.split(f"def from{name} : List M := [\n")[1].split("\n\n")[0]
        matrices = []
        x, y, z = weights
        for line in body.splitlines():
            vals = list(map(int, re.findall(r"-?\d+", line)))
            assert len(vals) == 9
            mat = [vals[i:i+3] for i in (0, 3, 6)]
            a, b, c, d, e, f, g, h, i = vals
            det = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
            assert det and 120**3 % det == 0
            assert gram(mat, target) == scale(120**2, [[x, 0, 0], [0, y, 0], [0, 0, z]])
            if name == "Even":
                assert all(v % 2 == 0 for v in mat[2])
            matrices.append(mat)
        assert len(matrices) == size
        needed = 0
        for i, j, k in product(range(61), repeat=3):
            if (x*i*i+y*j*j+z*k*k) % 120 not in (71, 119):
                continue
            if name == "Even" and (k % 2 or (k % 12 == 0 and
                                             (not (i-2*j) % 12 or not (i+2*j) % 12))):
                continue
            for matrix in matrices:
                p, q, r = (dot(v, (i, j, k)) for v in matrix)
                if p % 120 == q % 120 == r % 120 == 0 and (name == "Diagonal" or r % 240 == 120):
                    needed += 1
                    break
            else:
                raise ValueError((name, i, j, k))
        print(f"Grid {name} verified at all {61**3} inputs using {len(matrices)} maps for {needed} cases.")


def run(source, damage):
    text = source.replace("private def ", "def ")
    core = text.split("namespace Lifts.Pent.Sixth\n", 1)[1]
    for last in (6, 9):
        if last == 6:
            fragment = core.split("end Lifts.Pent.Sixth", 1)[0]
        else:
            fragment = core.split("namespace Lifts.Pent.Ninth\n", 1)[1].split("theorem avoids", 1)[0]
        pverify(last, fragment, True)
        if damage:
            print(f"Rejected {pmutations(last, fragment)} mutations.")
    for name in ("Six", "Eight"):
        six = name == "Six"
        fragment = core.split(f"namespace Lifts.{name}\n", 1)[1].split(f"end Lifts.{name}", 1)[0]
        book, totals = parse(six, fragment)
        print(name, dict(totals))
        examples = [example(six, p, rec) for p, rec in book.items()]
        print(f"Checked {len(examples)} examples. Largest (n, a, b, c) = {max(examples)}")
        if damage:
            print(f"Rejected {mutations(six, fragment)} mutations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="skip corruption tests")
    args = parser.parse_args()
    small = (HERE / "Reduction.lean").read_text()
    big = full_sources()
    grids(small)
    compare(small, big)
    run(big, not args.quick)
