"""Independent exact checks of the certificates embedded in Reduction.lean.

This file uses only the Python standard library. Lean never calls Python.
The input is the checked Lean proof, with no copy of the tables here.
"""

from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re

PRIMES = [p for p in range(5, 332) if all(p % k for k in range(2, isqrt(p) + 1))]
ORIGIN = (0, 0, 0)
ONE = (1, 1, 0)
UNIT = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def require(ok, label):
    if not ok:
        raise ValueError(label)


def dot(x, y):
    return sum(i * j for i, j in zip(x, y, strict=True))


def cross(a, b):
    x, y, z = a
    r, s, t = b
    return y*t-z*s, z*r-x*t, x*s-y*r


def det(a, b, c):
    return dot(a, cross(b, c))


def plus(a, b, s=1, t=1):
    return tuple(s*x+t*y for x, y in zip(a, b, strict=True))


def mod(a, p):
    return tuple(x % p for x in a)


def line(a, p):
    t = mod(a, p)
    require(any(t), ("zero line", p))
    k = pow(next(x for x in t if x), -1, p)
    return tuple(k*x % p for x in t)


def apply(A, t):
    return tuple(dot(r, t) for r in A)


def product(A, B):
    return tuple(apply(tuple(zip(*B)), r) for r in A)


def uniform(A, d):
    require(d > 0 and d % 2, ("multiplier", d))
    require(mod(apply(A, ONE), 2) == ONE, ("parity", A))
    require(all(dot(a, b) == d*d*(i == j) for i, a in enumerate(A)
                for j, b in enumerate(A)), ("orthogonality", d, A))


def rotation(p, word):
    a, b, c, d = ((word >> (6*i) & 63)-32 for i in range(4))
    require(a*a+b*b+c*c+d*d == p, ("quaternion", p, word))
    A = ((p-2*(c*c+d*d), 2*(b*c-a*d), 2*(b*d+a*c)),
         (2*(b*c+a*d), p-2*(b*b+d*d), 2*(c*d-a*b)),
         (2*(b*d-a*c), 2*(c*d+a*b), p-2*(b*b+c*c)))
    uniform(A, p)
    return A


def check_return(P, d, x, b):
    uniform(P, d)
    M, h = product(P, P), d*d
    require(h % 3 == 0 and det(*M) == h**3, "return denominator or determinant")
    trace = sum(M[i][i] for i in range(3))
    require(trace % 3, "trace divisible by 3")
    require(apply(M, x) == tuple(h*i for i in x), ("return axis", x))
    require(0 < dot(x, x) <= 12_000_000_002 and dot(b, x) == 1, "axis bound or primitivity")
    normals = [plus(a, e, 1, -h) for a, e in zip(M, UNIT)]
    require(any(det(u, v, b) for u in normals for v in normals), "nonunique axis")


def clash(a, b, c, d):
    if c != d:
        weights = det(b, c, d), -det(a, c, d), det(a, b, d), -det(a, b, c)
    elif b != c:
        w = cross(a, b)
        weights = det(w, b, c), det(w, c, a), dot(w, w), 0
    else:
        weights = dot(b, b), -dot(a, b), 0, 0
    require(min(weights) >= 0 and weights[0], ("nonpositive circuit", weights))
    require(all(dot(col, weights) == 0 for col in zip(a, b, c, d)), "circuit sum")
    return sum(t > 0 for t in weights)


def read_normal(p, book, path, code):
    X, U, B, _ = path[(code >> 3) & 15]
    i, probe = code >> 7, code & 7
    A = book[i]
    d = p if i else 1
    if i:
        require(all(mod(cross(r, U), p) == ORIGIN for r in A), ("inadmissible matrix", code))
    a, c = 1-2*((probe >> 1) & 1), 1-2*(probe & 1)
    v = plus(A[probe >> 2], A[2], a, c)
    require(dot(v, X) % 3 == d % 3, ("wrong sign", code))
    return apply(tuple(zip(*B)), v)


def replay(words, p, book, root, R, denom, path, stats, shortcut=None):
    op = next(words) if shortcut is None else shortcut
    k = int(next(words), 0)
    X, U, B, D = path[0]
    depth = len(path) - 1
    stats["max_depth"] = max(depth, stats["max_depth"])
    if op == "s":
        stats["splits"] += 1
        require(0 <= k < 4, "reflection id")
        t = (1, 1-2*(k >> 1), 1-2*(k & 1))
        require(dot(t, X) % 3 == 0, ("nonintegral reflection", t, X))
        H = tuple(plus(e, t, 3, -2*w) for w, e in zip(t, UNIT))
        for j in range(3):
            state = mod(plus(X, t, 1, j), 3), line(apply(H, U), p), product(H, B), 3*D
            replay(words, p, book, root, R, denom, [state]+path, stats)
    elif op == "d":
        require(0 <= k < 1 << 64, "oversized circuit")
        size = clash(*(read_normal(p, book, path, k >> j & 65535) for j in range(0, 64, 16)))
        stats[f"circuits_{size}"] += 1
    else:
        require(op == "j", ("unknown action", op))
        H = tuple(vector(words) for _ in UNIT)
        uniform(H, 1)
        X, U, B, D = path[k]
        require(D == denom and product(H, B) == R, "wrong return")
        require(mod(apply(H, X), 3) == ONE and line(apply(H, U), p) == root, "return residues")
        stats["jumps"] += 1


def vector(words):
    return tuple(int(next(words)) for _ in range(3))


def rules(p, table, book, stats):
    words = iter(re.findall(r"0x[0-9a-f]+|-?\d+|[A-Za-z]+", table))
    roots = []
    for kind in words:
        require(kind in ("straight", "branch", "loopAt"), ("rule", kind))
        j = int(next(words), 0)
        U = j >> 18, j >> 9 & 511, j & 511
        require(line(U, p) == U and dot(U, U) % p == 0, ("root normal", p, U))
        stats["roots"] += 1
        roots.append(U)
        R = denom = None
        if kind == "loopAt":
            R = tuple(vector(words) for _ in UNIT)
            denom = int(next(words))
            check_return(R, denom, vector(words), vector(words))
            stats["loops"] += 1
        replay(words, p, book, U, R, denom, [(ONE, U, UNIT, 1)], stats,
               "d" if kind == "straight" else None)
    return roots


def verify_prime(src, p, stats):
    block = re.search(rf"private def lenses{p} := library {p}\s*\[([^]]+)\]\s*"
                      rf"private def rules{p} : List Rule :=\s*\[([^]]+)\]", src)
    require(block, ("missing data", p))
    book = [UNIT] + [rotation(p, int(x)) for x in block[1].split(",")]
    require(len(book) == p+2, "matrix count")
    stats["quaternions"] += p+1
    roots = rules(p, block[2], book, stats)
    hit = re.search(rf"solves \(p:={p}\) \(book:=lenses{p}\) \(L:=rules{p}\) "
                    r"\(u:=(\d+)\) \(v:=(\d+)\)\s*\(T:=(0x[0-9a-f]+)\)", src)
    require(hit, ("missing coverage check", p))
    u, v, T = map(lambda i: int(i, 0), hit.groups())
    require((u*u+v*v+1) % p == 0, ("initial isotropic point", p))
    points = set()
    for i in range(p+1):
        y, z = (1, i-1) if i else (0, 1)
        N = line((-(y*y+z*z), u*(y*y-z*z)+2*v*y*z, v*(z*z-y*y)+2*u*y*z), p)
        require(dot(N, N) % p == 0 and N not in points, ("parametrization", p, i))
        points.add(N)
        k = T & 1023
        T >>= 10
        a, b, c = roots[k >> 2]
        if k & 2:
            a, b = b, a
        require(line((a, b, -c if k & 1 else c), p) == N, ("coverage", p, i))
    require(T == 0, "unused table entry")
    # Enumerate the conic directly, independently of the formula above.
    all_lines = {(1, a, b) for a in range(p) for b in range(p) if (1+a*a+b*b) % p == 0}
    all_lines.update((0, 1, b) for b in range(p) if (1+b*b) % p == 0)
    require(all_lines == points, ("missed normal", p))
    stats["normals"] += len(points)
    stats["primes"] += 1


def verify_tables(src):
    stats = Counter()
    for declaration in ("def H1", "def H2", "private def auxiliaryPrimes"):
        data = re.search(r"\[([\d,\s]+)\]", src.split(declaration, 1)[1])
        require(data and list(map(int, data[1].split(","))) == PRIMES, "prime list mismatch")
    for p in PRIMES:
        verify_prime(src, p, stats)
    require(stats["roots"] + 2*stats["splits"] == stats["jumps"] +
            sum(stats[f"circuits_{k}"] for k in range(2, 5)), "tree count")
    print("Proof data:", dict(sorted(stats.items())))
    remaining, unit = Fraction(1), Fraction(1)
    for p in PRIMES:
        squares = {a*a % p for a in range(p)}
        bad = sum(-2*(6*i+1) % p not in squares for i in range(p))
        require(2*bad == p-1, "square count")
        remaining *= Fraction(bad, p)
        unit *= Fraction(bad, p-1)
    print(f"Uncovered among all residues: {float(remaining):.12g}")
    print(f"Uncovered among units: {unit} = 2^-{len(PRIMES)}")


def verify_intervals(src):
    bands = re.findall(r"band \(b:=(\d+)\) \(k:=(\d+)\) \(i:=(\d+)\) "
                       r"\(x:=(\d+)\) \(j:=(\d+)\) \(d:=(\d+)\)", src)
    end = 0
    for row in bands:
        b, skip, count, x, j, depth = map(int, row)
        require((b+skip)**2 == end and count > skip, ("interval start", end))
        tri = sum(1 << (i*(i+1)//2) for i in range(x+1))
        mask = 0
        for z in range(j+1):
            mask |= tri << (z*(3*z-1)//2)
        mask &= (1 << depth)-1
        window = 0
        for i in range(b, b+count):
            gap = 2*i+1
            window |= mask
            if i >= b+skip:
                require(((window+1) & ((1 << gap)-1)) == 0, ("missing point", i))
            window >>= gap
        end = (b+count)**2
    require(end > 10**9, "missing final interval")
    print(f"All integers in [0, {end-1}] covered by {len(bands)} bands.")


def mutations(src):
    samples = [
        (5, r"straight 0x202 ", "straight 0x200 "),
        (5, r"straight 0x202 0x[0-9a-f]+", "straight 0x202 0"),
        (5, r"\(T:=0xc010000201407\)", "(T:=0x0)"),
        (5, r"(private def lenses5 := library 5\s*\[)\d+", r"\g<1>0"),
        (11, r"loopAt 0x40601 ⟨⟨-22", "loopAt 0x40601 ⟨⟨-23"),
        (11, r"loopAt 0x40601 (.*?) 27 ", r"loopAt 0x40601 \g<1> 9 "),
        (11, r"(loopAt 0x40601 .*?)j 0 ", r"\g<1>j 1 "),
    ]
    for p, pattern, replacement in samples:
        bad, count = re.subn(pattern, replacement, src, count=1)
        require(count == 1 and bad != src, ("mutation did not apply", pattern))
        try:
            verify_prime(bad, p, Counter())
        except (ValueError, IndexError):
            continue
        raise ValueError(("mutation accepted", pattern))
    print(f"Rejected {len(samples)} deliberate corruptions.")


if __name__ == "__main__":
    source = Path(__file__).with_name("Reduction.lean").read_text()
    verify_tables(source)
    mutations(source)
    verify_intervals(source)
