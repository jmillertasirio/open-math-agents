"""Check the numerical certificates independently and recover example indices."""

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
    basis = list(origin_and_steps(p, tag))
    for _ in range(take(5)):
        code = take(1 if len(tag) == 1 else 4)
        matrix = [[take(16) - 32768 for _ in range(3)] for _ in range(3)]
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


if __name__ == "__main__":
    for name in ("Six", "Eight"):
        six = name == "Six"
        text = (HERE / f"Table{name}.lean").read_text()
        book, totals = parse(six, text)
        print(name, dict(totals))
        examples = [example(six, p, records) for p, records in book.items()]
        print(f"Checked {len(examples)} examples. Largest (n, a, b, c) = {max(examples)}")
        print(f"Rejected {mutations(six, text)} mutations.")
