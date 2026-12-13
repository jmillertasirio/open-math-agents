"""Independent checks of the 18 lists of plane transformations and the binary criterion."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import re

PRIMES = (3, 7, 11, 13, 17, 19, 23, 29, 31, 89, 97, 101, 107, 131, 137, 151, 179, 193)
D = (1, 5, 5)
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ZERO = (0, 0, 0)
CORE = {(2, 1, 1), (2, 2, 2)}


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


def similar(a, p):
    # Integral matrix A with transpose(A) D A = p^2 D.
    for i, c in enumerate(zip(*a)):
        v = row(tuple(x*y for x, y in zip(D, c)), a)
        check(v == scale(E[i], p*p*D[i]), "quadratic form")
    check(all(sum(r) % 4 == p % 4 for r in a), "sign residues")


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
    indices = [(word >> (4*i)) % 16 for i in range(4)]
    count = indices.index(15) if 15 in indices else 4
    check(2 <= count and indices[count:] == [15]*(4-count), "padding")
    index = indices[:count]
    check(max(index) < len(rows), "row index")
    check(dependent([rows[i] for i in index]), "dependence")


def vectors(src, key, typ):
    chunk = src.split(f"private def {key} : List {typ} := [", 1)[1].split("]", 1)[0]
    data = [tuple(map(int, a)) for a in re.findall(r"⟨(-?\d+),(-?\d+),(-?\d+)⟩", chunk)]
    if typ == "V":
        return data
    check(len(data) % 3 == 0, "matrix dimensions")
    return [tuple(data[i:i+3]) for i in range(0, len(data), 3)]


def number(src, key):
    n = src.split(f"private def {key} : ℕ := ", 1)[1].split()[0]
    return int(n, 16)


def read_books(src):
    pat = r"private def book(\d+) : Book := ⟨(\d+),(\d+),(\d+),(\d+),\[([^\]]+)\].map unpack⟩"
    books = {}
    for name, p, b, u, v, records in re.findall(pat, src):
        check(name == p and int(p) not in books, "book number")
        books[int(p)] = (int(b), int(u), int(v), [int(s, 16) for s in records.split(",")])
    check(tuple(books) == PRIMES, "different prime list")
    return books


def verify(src):
    moves = vectors(src, "moves", "M")
    backs = vectors(src, "inverses", "M")
    keep = vectors(src, "keep", "V")
    local = number(src, "localData")
    table = number(src, "dictionary")
    check((len(moves), len(backs), len(set(keep))) == (10, 10, 9), "local table")
    for a, b in zip(moves, backs):
        similar(a, 5)
        check(tuple(row(c, a) for c in b) == tuple(scale(e, 25) for e in E), "inverse")

    def cone(x):
        return [*E[1:], *(r for a in moves if mod(ev(a, x), 5) == ZERO for r in a[1:])]

    for i, j in product(range(5), repeat=2):
        x = (2, i, j)
        if x not in keep:
            conflict(cone(x), (local >> (16*(5*i+j))) % 65536)

    rank_counts = Counter()
    indices = set()
    density = Fraction(1)
    directions = 0
    for p, (b, u, v, records) in read_books(src).items():
        check(all(p % k for k in range(2, isqrt(p)+1)), "primality")
        check((u*u + v*v + 5) % p == 0 and b*p % 5 == 1, "plane parameters")
        check(len(records) == p+1, "direction count")
        directions += len(records)
        directions_p = []
        for y, z in [(0, 1)] + [(1, i) for i in range(p)]:
            g = (-(y*y+z*z), u*(y*y-z*z)+2*v*y*z, v*(z*z-y*y)+2*u*y*z)
            check((5*g[0]**2+g[1]**2+g[2]**2) % p == 0, "isotropic")
            directions_p.append(line(g, p))
        check(len(set(directions_p)) == p+1, "repeated plane")

        def word(i, j):
            return (records[i] >> (90 + 16*j)) % 65536

        for i, record in enumerate(records):
            check(record >> (90+16*9) == 0, "unused data")
            entries = [(record >> (10*j)) % 1024 - 512 for j in range(9)]
            a = tuple(tuple(entries[k:k+3]) for k in (0, 3, 6))
            similar(a, p)
            check({line(r, p) for r in a if mod(r, p) != ZERO} == {directions_p[i]}, "wrong plane")
            for j, x in enumerate(keep):
                w = word(i, j)
                rank = w >> 12
                rank_counts[rank] += 1
                if rank == 15:
                    check(x in CORE and w == 15 << 12, "axis")
                elif rank:
                    k = w % 16
                    h = (w >> 4) % 256
                    check(k < len(moves) and h <= p, "transition index")
                    t = moves[k]
                    check(mod(ev(t, x), 5) == ZERO, "move domain")
                    check(line(row(directions_p[h], t), p) == directions_p[i], "transport")
                    for l, z in enumerate(keep):
                        if mod(ev(backs[k], z), 5) == ZERO:
                            check(word(h, l) >> 12 < rank, "rank descent")
                else:
                    indices.add(w)
                    z = mod(scale(ev(a, x), b), 5)
                    rows = cone(x) + [row(r, a) for r in cone(z)]
                    conflict(rows, (table >> (16*w)) % 65536)
        squares = {i*i % p for i in range(p)}
        fails = sum(-(40*n+19) % p not in squares for n in range(p))
        check(2*fails == p-1, "density")
        density *= Fraction(fails, p)

    check(indices == set(range(209)), "unused dictionary entries")
    check(not table >> (16*len(indices)), "unused dictionary bits")
    return directions, rank_counts, density


def binary(limit):
    # Compare the squarefree-part criterion to direct enumeration of G7+T.
    polygon = set()
    z = 0
    while True:
        g = z*(5*z-3)//2
        if g > limit:
            break
        x = 0
        while g+x*(x+1)//2 <= limit:
            polygon.add(g+x*(x+1)//2)
            x += 1
        z = 1-z if z <= 0 else -z
    bound = 20*limit+7
    prime = bytearray(b"\x01")*(isqrt(bound)+1)
    for p in range(2, len(prime)):
        if prime[p]:
            for j in range(p*p, len(prime), p):
                prime[j] = 0
    # Divide the progression itself. Any remaining factor is one prime.
    numbers = [20*i+7 for i in range(limit+1)]
    good = bytearray(b"\x01")*(limit+1)
    split = {1, 3, 7, 9}
    for p in range(3, len(prime), 2):
        if p == 5 or not prime[p]:
            continue
        for i in range(-7*pow(20, -1, p) % p, len(numbers), p):
            odd = False
            while numbers[i] % p == 0:
                numbers[i] //= p
                odd = not odd
            if odd and p % 20 not in split:
                good[i] = 0
    for i, p in enumerate(numbers):
        check((i in polygon) == (good[i] and p % 20 in split), ("binary", i))
    return len(polygon)


def corruptions(src):
    def flip(start, shift):
        loc = src.index("0x", src.index(start))
        token = re.match(r"0x[0-9a-f]+", src[loc:]).group()
        return src[:loc] + hex(int(token, 16) ^ (1 << shift)) + src[loc+len(token):]

    yield flip("private def localData", 0)
    yield flip("private def dictionary", 0)
    yield flip("private def book3 ", 0)
    yield flip("private def book3 ", 90)
    yield flip("private def book3 ", 90+12)
    yield flip("private def book193 ", 31)
    yield flip("private def book193 ", 90+16*8)
    yield src.replace("book3 : Book := ⟨3,2,", "book3 : Book := ⟨3,1,", 1)
    yield src.replace("⟨⟨0,-10,-5⟩", "⟨⟨0,-11,-5⟩", 1)


if __name__ == "__main__":
    source = Path(__file__).with_name("Reduction.lean").read_text()
    count, ranks, missing = verify(source)
    print(f"{count} plane directions, {sum(ranks.values())} states, {ranks[0]} dependencies")
    print("Ranks", sorted(ranks.items()))
    print(f"Congruence coverage {1-missing} ({100*float(1-missing):.12f}%)")
    print(f"Binary test through 250,000, {binary(250000)} represented values")
    for number_of_changes, damaged in enumerate(corruptions(source), start=1):
        try:
            verify(damaged)
        except ValueError:
            continue
        raise ValueError(f"Undetected change {number_of_changes}")
    print(f"Rejected {number_of_changes} deliberate changes.")
