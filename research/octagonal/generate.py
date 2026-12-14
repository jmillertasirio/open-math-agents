"""Make Lean hints for K = x² + xy + 9y² + 70z².

Run in an empty directory. The only output files are T{p}L{k}.lean for
each modulus p^k and T{p}End.lean for the final line certificate. The
checker applies exact integer tests to the hints in those files.
"""

from itertools import product, combinations
from collections import defaultdict
from functools import cache
from math import gcd, isqrt
from random import Random
from pathlib import Path
import sys


def K(v):
    x, y, z = v
    return x * x + x * y + 9 * y * y + 70 * z * z


def ip(a, b):
    return K(tuple(x + y for x, y in zip(a, b))) - K(a) - K(b)


def vectors(n):
    for z in range(-isqrt(n // 70), isqrt(n // 70) + 1):
        for y in range(-isqrt(4 * n // 35), isqrt(4 * n // 35) + 1):
            r = 4 * n - 35 * y * y - 280 * z * z
            if r < 0:
                continue
            if isqrt(r) ** 2 == r:
                t = isqrt(r)
                if t % 8 > 4:
                    t = -t
                yield (t - y) // 2, y, z
                if t:
                    yield (-t - y) // 2, y, z


def dot(a, b):
    x, y, z = a
    return x * b[0] + y * b[1] + z * b[2]


def mv(M, v):
    return tuple(dot(row, v) for row in M)


mul3 = mv


def cross(t, u):
    a, b, c = t
    d, e, f = u
    return b * f - c * e, c * d - a * f, a * e - b * d


def normal(t, p, q):
    k = next(a for a in t if a % p)
    u = pow(k, -1, q)
    return tuple((a * u) % q for a in t)


def proj(t, p):
    return normal(t, p, p)


@cache
def matrix(p):
    # Find the first two columns, then use the polar form to
    # determine the third column up to its sign.
    D = {}
    B = list(vectors(9 * p * p))
    for a in vectors(p * p):
        u, v, w = a
        form = 2 * u + v, u + 18 * v, 140 * w
        for b in B:
            if dot(form, b) != p * p:
                continue
            x, y, z = cross(a, b)
            c = (4 * (18 * x - y), 4 * (2 * y - x), z)
            if any(i % p for i in c):
                continue
            c = tuple(i // p for i in c)
            if (c[2], c[1]) > (0, 0):
                c = tuple(-i for i in c)
            assert K(c) == 70 * p * p and ip(c, a) == ip(c, b) == 0
            for last in (c, tuple(-i for i in c)):
                M = tuple(zip(a, b, last))
                C = {proj(t, p) for t in M if any(x % p for x in t)}
                if C:
                    assert len(C) == 1
                    D.setdefault(C.pop(), M)
    assert len(D) == p + 1
    return tuple(D.items())


@cache
def planeIndex(p):
    # Enumerate the p+1 points of each line once.
    D = defaultdict(list)
    for i, ((x, y, z), _) in enumerate(matrix(p)):
        if z:
            a = pow(z, -1, p)
            U = [(1, b, -(x + b * y) * a % p) for b in range(p)] + [(0, 1, -y * a % p)]
        elif y:
            U = [(1, -x * pow(y, -1, p) % p, c) for c in range(p)] + [(0, 0, 1)]
        else:
            U = [(0, 1, c) for c in range(p)] + [(0, 0, 1)]
        for v in U:
            D[v].append(i)
    return D


bads = [(1, 0, 0), (1, 2, 1), (1, 2, 2)]


def options(p, v):
    return planeIndex(p).get(v, [])


@cache
def move(p, i):
    M = matrix(p)[i][1]
    if M[1][1] % 2 == 0:
        return None
    if M[0][1] % 2 == 1:
        M = (tuple(-a - b for a, b in zip(*M[:2])), *M[1:])
    return M


def inv(p, T):
    return next(j for j, (d, _) in enumerate(matrix(p)) if all(dot(d, t) % p == 0 for t in zip(*T)))


def trans(p, i, q, v):
    M = move(p, i)
    if M is None:
        return None
    return proj(mv(M, v), q)


@cache
def step3dir(a):
    return [
        (move(3, i), [b for b in bads if inv(3, move(3, i)) in options(3, b)])
        for i in options(3, a)
    ]


def unit(x):
    d = gcd(*x)
    return tuple(a // d for a in x)


def det(m):
    d, a, b, c, x, y, z, s, t, u = m
    return a * (y * u - t * z) - b * (x * u - z * s) + c * (x * t - y * s)


def mult(a, b):
    q, i, j, k, l, m, n, o, p, r = a
    d, u, v, w, x, y, z, c, f, g = b
    return unit(
        (
            q * d,
            i * u + j * x + k * c,
            i * v + j * y + k * f,
            i * w + j * z + k * g,
            l * u + m * x + n * c,
            l * v + m * y + n * f,
            l * w + m * z + n * g,
            o * u + p * x + r * c,
            o * v + p * y + r * f,
            o * w + p * z + r * g,
        )
    )


Id = (1, 1, 0, 0, 0, 1, 0, 0, 0, 1)


def infinite(m):
    return (m[1] + m[5] + m[9]) % m[0] and det(m) > 0


def axis(M):
    d, a, b, c, x, y, z, s, t, u = M
    a -= d
    y -= d
    u -= d
    for v in (
        (y * u - t * z, z * s - u * x, x * t - s * y),
        (c * t - b * u, a * u - s * c, b * s - t * a),
        (b * z - y * c, c * x - a * z, a * y - x * b),
    ):
        if any(v):
            return unit(v)
    raise AssertionError


def mm(M, d):
    t = (d, *sum(M, ()))
    return t if det(t) > 0 else (d, *(-a for a in t[1:]))


def reverse(B):
    a, b, c, j, k, l, s, t, u = B[1:]
    return unit(
        (
            B[0] ** 2,
            k * u - l * t,
            c * t - b * u,
            b * l - c * k,
            l * s - j * u,
            a * u - s * c,
            c * j - a * l,
            j * t - k * s,
            b * s - a * t,
            a * k - b * j,
        )
    )


def follow(m, x):
    return unit(mul3((m[1:4], m[4:7], m[7:10]), x))


def canonical(v):
    t = unit(v)
    return max(t, tuple(-a for a in t))


def axisSolve(V, p, q, verbose=True, *, paired=False):
    """Find an invariant line by composing moves on a loop, then propagate it."""
    cells = set(V)
    I = defaultdict(list)
    for c in V:
        I[c[1:] if paired else c[1]].append(c)
    H = {c: [] for c in V}
    edges = {c: [] for c in V}
    for c in V:
        a, v = c[:2]
        for M, _ in step3dir(a):
            if paired:
                # The two projective directions use different primes.
                z = (proj(mv(M, v), p), proj(mv(M, c[2]), q))
            else:
                z = normal(mul3(M, v), p, q)
            assert len(I[z]) == 1
            m = mm(M, 3)
            b = I[z][0]
            edges[c].append((M, b))
            H[c].append((m, b))
            H[b].append((reverse(m), c))
    W = {}
    for c in sorted(V):
        if c in W:
            continue
        X = {c: Id}
        todo = [c]
        u = None
        for a in todo:
            for m, b in H[a]:
                A = mult(m, X[a])
                if b in X:
                    B = mult(reverse(X[b]), A)
                    if infinite(B):
                        u = axis(B)
                        break
                else:
                    X[b] = A
                    todo.append(b)
            if u:
                break
        if u is None:
            cyc = set()
            for a in todo:
                for m, b in H[a]:
                    A = mult(m, X[a])
                    B = mult(reverse(X[b]), A)
                    cyc.add(B)
            for b, f in product(cyc, repeat=2):
                if infinite(mult(b, f)):
                    u = axis(mult(b, f))
                    break
        assert u is not None and len(u) == 3, (p, c, len(todo))
        X = {c: canonical(u)}
        todo = [c]
        for a in todo:
            for m, b in H[a]:
                z = canonical(follow(m, X[a]))
                if b in X:
                    assert z == X[b], (p, c, a, b, z, X[b])
                else:
                    X[b] = z
                    todo.append(b)
        W.update(X)
    assert set(W) == cells
    joint = {}
    bad = []
    for c in V:
        (A, e), (B, f) = edges[c]
        v = W[c]

        def rows(M, b):
            return [mv(tuple(zip(*M)), cross(W[b], j)) for j in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]

        for (i, r), (j, s) in product(enumerate(rows(A, e)), enumerate(rows(B, f))):
            w = cross(r, s)
            if not any(x % 3 for x in w):
                continue
            assert canonical(w) == v
            k = next(a // b for a, b in zip(w, v) if b)
            joint[c] = (i, j, k)
            break
        if c not in joint:
            bad.append((c, v))
    if verbose:
        allnorms = {K(v) for v in W.values()}
        print(
            "Axes",
            p,
            q,
            len(cells),
            "unique",
            len(I),
            "norms",
            len(allnorms),
            "max",
            max(allnorms),
            "big",
            sorted(n for n in allnorms if n > 210000000000 and n % 2 and gcd(n, 35) == 1)[:3],
            "bad",
            len(bad),
            flush=True,
        )
    assert not bad, bad[:2]
    return W, edges, joint


def leanOptions():
    return "set_option maxRecDepth 32768 in\nset_option maxHeartbeats 200000000 in\n"


def split(name, L, pred, n, step):
    a = ""

    def dive(L, n, h):
        nonlocal a
        if n <= step:
            t = "by decide +kernel"
        else:
            mid = n // 2
            dive(f"({L}.take {mid})", mid, h + "L")
            dive(f"({L}.drop {mid})", n - mid, h + "R")
            t = f"split_all (L:={L}) {mid} {h}L {h}R"
        a += leanOptions() + f"theorem {h} : {L}.all ({pred}) = true := {t}\n\n"

    dive(L, n, name)
    return a


def v(x):
    return "⟨" + ",".join(map(str, x)) + "⟩"


def mat(M):
    return v(map(v, M))


def seq(x):
    return "[" + ",".join(map(str, x)) + "]"


def opt():
    return "set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\n"


def eq(n, t):
    return opt() + f"theorem {n} : {t}=true := by decide +kernel\n\n"


def number(q, t):
    x, y, z = t
    assert all(0 <= a < q for a in (x, y, z))
    return x + q * (y + q * z)


def code(q, c):
    b, t = c
    return 3 * number(q, t) + b[2]


def pack(u, w):
    assert all(0 <= x < 1 << w for x in u)
    return sum(x << (i * w) for i, x in enumerate(u))


def table(s, at="i", l=0):
    if not s:
        return "0"
    if len(s) == 1:
        return s[0]
    m = len(s) // 2
    return f"(if {at}<{l + m} then {table(s[:m], at, l)} else {table(s[m:], at, l + m)})"


def numbers(u):
    w = max(1, max(u, default=0).bit_length())
    arg = "i" if len(u) > 128 else "_"
    return (
        f"(atBits {w} (fun {arg} => "
        + table([hex(pack(u[i : i + 128], w)) for i in range(0, len(u), 128)])
        + "))"
    )


def prime(n):
    i = max(2, n)
    while any(i % j == 0 for j in range(2, isqrt(i) + 1)):
        i += 1
    return i


def perfect(D):
    """Build a deterministic displacement table for the finite set of queried keys."""
    # A displacement for each bucket. The individual bit positions and
    # matrix arguments are then checked within Lean.
    if not D:
        return "(fun _ => 0)"
    keys = sorted(D)
    n = len(keys)
    a = prime(n // 3 + 2)
    b = prime(5 * n // 4 + 8)
    rng = Random(78)
    for attempt in range(100):
        if attempt and attempt % 8 == 0:
            a = prime(a + 1)
            b = prime(b + 1)
        mod = (1 << 89) - 1
        s = rng.randrange(1, mod)
        buckets = [[] for _ in range(a)]
        for x in keys:
            buckets[x % a].append((x * s % mod % b, x))
        if any(len({i for i, x in L}) != len(L) for L in buckets):
            continue
        T = [None] * b
        disp = [0] * a
        for i in sorted(range(a), key=lambda i: -len(buckets[i])):
            L = buckets[i]
            offset = next((j for j in range(b) if all(T[(k + j) % b] is None for k, x in L)), None)
            if offset is None:
                break
            disp[i] = offset
            for k, x in L:
                T[(k + offset) % b] = D[x]
        else:
            assert all(T[(x * s % mod + disp[x % a]) % b] == D[x] for x in keys)
            return (
                f"(fun k => {numbers([x or 0 for x in T])} (address {a} {b} {s} {numbers(disp)} k))"
            )
    raise AssertionError((len(D), a, b))


def inverse(t, p, q):
    return pow(next(x for x in t if x % p), -1, q)


def reverseM(m, p):
    a, b, c = zip(*m)
    H = (cross(b, c), cross(c, a), cross(a, b))
    assert all(x % p == 0 for r in H for x in r)
    t = tuple(tuple(x // p for x in r) for r in H)
    return t if dot(t[0], a) > 0 else tuple(tuple(-x for x in r) for r in t)


def opposite(m, p):
    a, b, c = zip(*m)
    H = (cross(b, c), cross(c, a), cross(a, b))
    assert all(x % p == 0 for r in H for x in r)
    u = next(w for w in H if any(x % (p * p) for x in w))
    r = tuple(i // p for i in u)
    assert all(dot(r, c) % (p * p) == 0 for c in zip(*m))
    return r


def bez(x):
    def eu(a, b):
        if not b:
            return abs(a), 1 if a > 0 else -1, 0
        d, u, r = eu(b, a % b)
        return d, r, u - r * (a // b)

    g, i, j = eu(*x[:2])
    l, m, n = eu(g, x[2])
    assert l == 1
    return i * m, j * m, n


def pull(M, v):
    A = tuple(zip(*M))
    return [mul3(A, cross(v, x)) for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]


@cache
def matrixlist(p):
    return [move(p, i) or T for i, (_, T) in enumerate(matrix(p))]


def matrixfun(name, p):
    return opt() + f"def {name} (i : ℕ) : M := " + table(list(map(mat, matrixlist(p)))) + "\n\n"


def fromtag(a):
    i = a[2]
    assert a == bads[i]
    return i


def phase(p, q, a, v):
    w = mul3(a, v)
    return 4 * inverse(w, p, q) + matrixlist(3).index(a)


def clean(p, q, C):
    """Eliminate cells with a missing successor and record a decreasing rank."""
    active = set(C)
    assert len(active) == len(C), (len(active), len(C))
    T = {}
    for c in sorted(active):
        a, v = c
        T[c] = [(M, normal(mul3(M, v), p, q)) for M, L in step3dir(a)]
    ranks = {}
    data = {}
    inc = set()
    while True:
        dead = []
        V = {v for a, v in active}
        for c in sorted(active):
            for M, t in T[c]:
                if t in V:
                    continue
                ranks[c] = max(ranks.get((b, t), 1) for b in bads) + 1
                data[c] = phase(p, q, M, c[1])
                inc.add(t)
                dead.append(c)
                break
        if not dead:
            break
        active.difference_update(dead)
    for i, c in enumerate(sorted(active)):
        ranks[c] = 0
        data[c] = i
    assert set(ranks) == set(C)
    w = max(ranks.values()).bit_length() or 1
    idx = {
        number(q, t): pack([ranks.get((b, t), 1) for b in bads], w) for t in inc | {v for a, v in C}
    }
    st = f"(readStage {q} (readTable {q} {len(active)} {numbers([code(q, c) for c in sorted(active)])}) moves3 {w} {perfect(idx)})"
    print("S", q, len(C), len(active), len(V), max(ranks.values()), len(st), flush=True)
    return sorted(active), len(active) == len(V), data, st


def levels(p, t):
    if t == 1:
        return "(Or.inl rfl)"
    return f"(Or.inr ⟨Int.prime_iff_natAbs_prime.mpr (by decide),by decide,by decide,{t - 1},by decide⟩)"


def refine(p, u, R):
    """Pair possible endpoints at modulus p^(u-1) to locate a point modulo p^u."""
    q = p ** (u - 1)
    h = q // p
    w = p * q
    C = []
    arms = []
    aux = {}
    fibers = {}
    pins = defaultdict(list)
    info = []
    for k, (a, v0) in enumerate(R):
        pins[3 * number(h, tuple(x % h for x in v0)) + fromtag(a)].append(k)
    D = matrixlist(p)
    for k, (a, c) in enumerate(R):
        Y = []
        for i in options(p, tuple(x % p for x in c)):
            A = D[i]
            t = normal(mul3(A, a), 3, 3)
            j = fromtag(t)
            s = mul3(A, c)
            assert not any(x % p for x in s)
            if h == 1:
                r = opposite(A, p)
                name = (j, r)
                if name not in fibers:
                    members = [m for m, (b, bv) in enumerate(R) if b == t and dot(r, bv) % p == 0]
                    fibers[name] = len(fibers), members
                z, E = fibers[name]
                y = 0
            else:
                b = tuple(x // p for x in s)
                x = normal(b, p, h)
                y = inverse(b, p, h)
                z = 0
                J = reverseM(A, p)
                E = [
                    v
                    for v in pins.get(3 * number(h, x) + j, [])
                    if all(y % q == 0 for y in cross(mul3(J, R[v][1]), c))
                ]
            arms.append(i + 65536 * j + 196608 * (y + h * z))
            Y.append([(j, pull(A, R[j][1])) for j in E])
        assert len(Y) == 2
        for (i, P), (j, B) in product(*Y):
            e = next(i for i, x in enumerate(P) if any(z % p for z in x))
            f = next(i for i, x in enumerate(B) if any(z % p for z in x))
            d = cross(P[e], B[f])
            X = normal(d, p, w)
            assert tuple(x % q for x in X) == c
            C.append((a, X))
            aux[a, X] = ((k * len(R) + i) * len(R) + j, e + 4 * f + 16 * inverse(d, p, w))
        info.append(len(C))
    V, final, data, st = clean(p, w, C)
    s = f"""import T{p}L{u - 1}

/-! From modulus {q} to {w}. -/
namespace Oct.Shift.Lattice.P{p}

"""
    get = (
        table([v([tag, v(r), seq(E)]) for (tag, r), (k, E) in fibers.items()])
        if fibers
        else "⟨0,V.zero,[]⟩"
    )
    if h == 1:
        bs = "(fun _ => [])"
    else:
        A0 = {}
        X = []
        for a, B in sorted(pins.items()):
            A0[a] = len(B) + (65536 * len(X))
            X.extend(B)
        bs = f"(readBins {h} {perfect(A0)} {numbers(X)})"
    arg = "i" if len(fibers) > 1 else "_"
    s += opt() + f"def G{u} : Guide := ⟨{len(fibers)},(fun {arg} => {get}),{bs}⟩\n\n"
    s += opt() + f"def S{u} : Stage := {st}\n\n"
    hints = perfect({aux[c][0]: aux[c][1] + 16 * w * data[c] for c in C})
    s += (
        opt()
        + f"def F{u} := readPairs movesP inverseP {h} {w} {len(R)} {numbers(arms)} {hints}\n\n"
    )
    s += eq(f"valid{u}", f"prepared {p} {h} S{u - 1}.T G{u}")
    pred = f"fun i => checkOne {p} {h} S{u - 1}.T G{u} S{u} (S{u - 1}.T.get i) (F{u} i)"

    def cut(lo, hi, lst, title):
        n = info[hi - 1] - (info[lo - 1] if lo else 0)
        if hi - lo < 2 or (hi - lo <= 100 and n <= 180):
            return eq(title, f"{lst}.all ({pred})")
        m = (hi + lo) // 2
        return (
            cut(lo, m, f"({lst}.take {m - lo})", title + "L")
            + cut(m, hi, f"({lst}.drop {m - lo})", title + "R")
            + opt()
            + f"theorem {title} : {lst}.all ({pred})=true := split_all (L:={lst}) {m - lo} {title}L {title}R\n\n"
        )

    s += cut(0, len(R), f"(List.range S{u - 1}.T.n)", f"checks{u}")
    s += f"""theorem layer{u} {{d : ℕ}} (b : Bad d {p}) : Cover d {w} S{u}.T :=
  lift_cover (h:={h}) (f:=F{u}) b {levels(p, u - 1)}
    (layer{u - 1} b) valid{u} checks{u}

end Oct.Shift.Lattice.P{p}
"""
    return s, V, final


def wrap(p, k, R):
    """Supply two independent equations at each terminal cell."""
    q = p**k
    W, H, J = axisSolve(R, p, q)
    X = {c: i for i, c in enumerate(R)}
    owner = {number(q, x): i for i, (_, x) in enumerate(R)}
    P = []
    for a, x in R:
        key = a, x
        u = W[key]
        i, j, r = J[key]

        def arrow(M, d, n):
            z = inverse(mul3(M, x), p, q)
            return v([v([f"moves3 {matrixlist(3).index(M)}", z]), X[d], n])

        assert K(u) <= 210000000000, K(u)
        P.append(v([v(u), v(bez(u)), arrow(*H[key][0], i), arrow(*H[key][1], j), r]))
    s = f"""import T{p}L{k}

/-! The forced lines at {p}. -/
namespace Oct.Shift.Lattice.P{p}

"""
    s += (
        opt()
        + f"def locks : Locks := ⟨(fun i => {table(P)}),(fun x => {perfect(owner)} (number {q} x))⟩\n\n"
    )
    s += split("locked", f"(List.range S{k}.T.n)", f"pinned {p} {q} S{k}.T locks", len(R), 48)
    s += (
        opt()
        + f"""theorem resolves {{d : ℕ}} (a : Eligible d) (h : Root {p} d) : Equation d := by
  by_contra bad
  have pr : Nat.Prime {p} := by decide +kernel
  have b : Bad d {p} := ⟨a,bad,pr,by decide,by decide,hit_of_root pr h⟩
  have l : Level {p} {q} := ⟨Int.prime_iff_natAbs_prime.mpr pr,by decide,by decide,{k},by decide⟩
  exact finish b l (layer{k} b) locked

end Oct.Shift.Lattice.P{p}
"""
    )
    return s


def mmul(A, B):
    T = tuple(zip(*B))
    return tuple(tuple(dot(x, y) for y in T) for x in A)


@cache
def commutes(p, i, j, B):
    D = matrixlist(p)
    M = mmul(mmul(D[j], B), reverseM(D[i], p))
    if any(x % (p * p) for k in M for x in k):
        return None
    return tuple(tuple(x // (p * p) for x in r) for r in M)


@cache
def row(p, i):
    return opposite(matrixlist(p)[i], p)


def edge_refine(p, R):
    """Eliminate single impossible edges by commuting a 3-move before pairing."""
    D = matrixlist(p)
    E = {}
    base = {}
    F = {}
    paths = []
    extras = {}
    choices = []
    arms = []
    n = len(R)
    adj = {}
    for k, (a, c) in enumerate(R):
        for s, i in enumerate(options(p, c)):
            A = D[i]
            t = proj(mv(A, a), 3)
            r = row(p, i)
            if (t, r) not in F:
                J = [j for j, (b, x) in enumerate(R) if b == t and dot(r, x) % p == 0]
                F[t, r] = len(F), J
            slot, ids = F[t, r]
            arms.append(i + 65536 * fromtag(t) + 196608 * slot)
            base[number(p, c) * 2 + s] = i
            out = []
            for B, _ in step3dir(a):
                u = proj(mv(B, c), p)
                ok = [
                    (b, j, commutes(p, i, j, B))
                    for b, j in enumerate(options(p, u))
                    if commutes(p, i, j, B)
                ]
                assert len(ok) == 1
                side, j, N = ok[0]
                base[number(p, u) * 2 + side] = j
                m = extras.setdefault(N, len(extras))
                paths.append(
                    matrixlist(3).index(B) + 4 * (inverse(mv(B, c), p, p) + p * (side + 2 * m))
                )
                out.append((u, side, N))
            for j in ids:
                _, v0 = R[j]
                e = (a, c, s, v0)
                E[e] = [(u, b, proj(mv(N, v0), p)) for u, b, N in out]
                adj[e] = ((2 * k + s) * n + j, [inverse(mv(N, v0), p, p) for _, _, N in out])
            choices.append(ids)
    good = set(E)
    ranks = {}
    hints = {}
    seen = {u[1:] for u in E}
    while True:
        active = {a[1:] for a in good}
        gone = []
        for e in sorted(good):
            for j, f in enumerate(E[e]):
                if f in active:
                    continue
                ranks[e] = max(ranks.get((a, *f), 1) for a in bads) + 1
                seen.add(f)
                h, I = adj[e]
                hints[h] = 2 * I[j] + j
                gone.append(e)
                break
        if not gone:
            break
        good.difference_update(gone)
    for e in good:
        ranks[e] = 0
    w = max(1, max(ranks.values()).bit_length())
    grades = {
        (number(p, c) * 2 + s) * p**3 + number(p, z): pack(
            [ranks.get((a, c, s, z), 1) for a in bads], w
        )
        for c, s, z in seen
    }
    print("Edges", p, len(ranks), len(good), "ranks", max(ranks.values()), flush=True)
    C = []
    aux = {}
    info = []
    q = p * p
    for k, (a, c) in enumerate(R):
        Y = []
        for s, i in enumerate(options(p, c)):
            Y.append(
                [(j, pull(D[i], R[j][1])) for j in choices[2 * k + s] if (a, c, s, R[j][1]) in good]
            )
        for (i, P), (j, B) in product(*Y):
            r = next(i for i, x in enumerate(P) if any(z % p for z in x))
            t = next(i for i, x in enumerate(B) if any(z % p for z in x))
            d = cross(P[r], B[t])
            X = normal(d, p, q)
            assert tuple(x % p for x in X) == c
            C.append((a, X))
            aux[a, X] = ((k * n + i) * n + j, r + 4 * t + 16 * inverse(d, p, q))
        info.append(len(C))
    V, final, data, st = clean(p, q, C)
    src = f"""import T{p}L1
import Edges

/-! Pruning the p-moves at {p}, then joining surviving endpoints. -/
namespace Oct.Shift.Lattice.P{p}

"""
    get = table([v([fromtag(t), v(r), seq(L)]) for (t, r), (i, L) in F.items()])
    src += opt() + f"def G2 : Guide := ⟨{len(F)},(fun i => {get}),(fun _ => [])⟩\n\n"
    src += opt() + f"def S2 : Stage := {st}\n\n"
    pairs = perfect({aux[c][0]: aux[c][1] + 16 * q * data[c] for c in C})
    src += opt() + f"def F2 := readPairs movesP inverseP 1 {q} {n} {numbers(arms)} {pairs}\n\n"
    src += opt() + f"def aux3 (i : ℕ) : M := {table(list(map(mat, extras)))}\n\n"
    src += opt() + f"def edgeMap := decodeBook {p} {w} movesP {perfect(base)} {perfect(grades)}\n\n"
    src += (
        opt() + f"def ways := decodeWays {p} {n} moves3 aux3 {numbers(paths)} {perfect(hints)}\n\n"
    )
    src += eq("valid2", f"prepared {p} 1 S1.T G2")
    src += split("checked", "(List.range S1.T.n)", f"edgeOK {p} 1 S1.T G2 edgeMap F2 ways", n, 12)
    pred = f"fun i => joinOK {p} 1 S1.T G2 edgeMap S2 (S1.T.get i) (F2 i)"

    def cut(lo, hi, lst, title):
        m = info[hi - 1] - (info[lo - 1] if lo else 0)
        if hi - lo < 2 or (hi - lo <= 60 and m <= 180):
            return eq(title, f"{lst}.all ({pred})")
        k = (hi + lo) // 2
        return (
            cut(lo, k, f"({lst}.take {k - lo})", title + "L")
            + cut(k, hi, f"({lst}.drop {k - lo})", title + "R")
            + opt()
            + f"theorem {title} : {lst}.all ({pred})=true := split_all (L:={lst}) {k - lo} {title}L {title}R\n\n"
        )

    src += cut(0, n, "(List.range S1.T.n)", "checks2")
    src += f"""theorem layer2 {{d : ℕ}} (b : Bad d {p}) : Cover d {q} S2.T :=
  edge_lift (h:=1) (f:=F2) b (Or.inl rfl)
    (layer1 b) valid2 checked checks2

end Oct.Shift.Lattice.P{p}
"""
    return src, V, final


def modv(u, p):
    return tuple(t % p for t in u)


def conic(p):
    """Return rows A,B,C with B(x)^2 - A(x)C(x) = -2K(x) modulo p."""
    # The first two dual isotropic lines form a hyperbolic plane.
    r = matrix(p)[0][0]
    s = matrix(p)[1][0]
    x, y, z = r
    w = (140 * (18 * x - y), 140 * (2 * y - x), 35 * z)
    k = 4900 * pow(dot(w, s), -1, p)
    s = modv([k * x for x in s], p)
    x, y, z = cross(r, s)
    b = modv([pow(70, -1, p) * i for i in (2 * x + y, x + 18 * y, 140 * z)], p)
    a = modv([2 * x for x in r], p)
    for t in product([0, 1], repeat=3):
        assert (dot(b, t) ** 2 - dot(a, t) * dot(s, t) + 2 * K(t)) % p == 0
    return a, b, s


def par(H, i):
    a, b, c = H
    if not i:
        return c
    t = i - 1
    return tuple(x + 2 * t * y + t * t * z for x, y, z in zip(a, b, c))


def layer(p):
    """Intersect pairs of admissible lines in each of the three classes modulo 3."""
    H = conic(p)
    src = (
        f"""import First

/-! First layer at {p} by intersecting pairs of lines. -/
namespace Oct.Shift.Lattice.P{p}

"""
        + matrixfun("moves3", 3)
        + matrixfun("movesP", p)
    )
    src += (
        opt()
        + "def inverseP (i : ℕ) : M := "
        + table([mat(reverseM(M, p)) for M in matrixlist(p)])
        + "\n\n"
    )
    src += f"def chart : M := {mat(H)}\n\n"
    src += eq("identity", f"coefficients {p} chart")
    order = {a: i for i, (a, M) in enumerate(matrix(p))}
    S = []
    rows = []
    D = matrixlist(p)
    for z, a in enumerate(bads):
        R = []
        blocks = []
        index = {}
        for i in range(p + 1):
            v0 = par(H, i)
            mid = order[proj(v0, p)]
            if trans(p, mid, 3, a) in bads:
                R.append(i)
                blocks.append(0)
                continue
            j = next(j for j, t in enumerate(v0) if t % p)
            M = D[mid]
            u = modv([r[j] * pow(v0[j], -1, p) for r in M], p)
            assert all(all((m - t * b) % p == 0 for m, b in zip(r, v0)) for r, t in zip(M, u))
            blocks.append(mid + (p + 1) * number(p, u))
        for i, j in combinations(R, 2):
            w = cross(par(H, i), par(H, j))
            cell = a, proj(w, p)
            index[cell] = (i * (p + 1) + j, inverse(w, p, p))
            S.append(cell)
        rows.append((R, blocks, index))
    S = sorted(S)
    V, final, data, st = clean(p, p, S)
    src += opt() + f"def S1 : Stage := {st}\n\n"
    for z, (R, blocks, index) in enumerate(rows):
        plan = perfect({h: u + p * data[c] for c, (h, u) in index.items()})
        src += (
            opt()
            + f"def r{z} : Sheet := readSheet {p} movesP {seq(R)} {numbers(blocks)} {plan}\n\n"
        )
        src += eq(f"class{z}", f"classify {p} chart {z} r{z}")
        src += split(
            f"test{z}",
            f"r{z}.keep",
            f"checkAt {p} chart {z} S1 r{z}",
            len(R),
            max(2, 320 // max(1, len(R))),
        )
    src += f"""theorem layer1 {{d : ℕ}} (b : Bad d {p}) : Cover d {p} S1.T :=
  secant_cover b identity ⟨class0,test0⟩ ⟨class1,test1⟩ ⟨class2,test2⟩

end Oct.Shift.Lattice.P{p}
"""
    return src, V, final


def layers(p):
    """Start at p, lift until a direction determines the low class, and pin lines."""
    a, R, done = layer(p)
    Path(f"T{p}L1.lean").write_text(a)
    k = 1
    while not done or (p == 191 and k == 1):
        k += 1
        assert k <= 8
        if k == 2:
            a, R, done = edge_refine(p, R)
        else:
            a, R, done = refine(p, k, R)
        Path(f"T{p}L{k}.lean").write_text(a)
    a = wrap(p, k, R)
    Path(f"T{p}End.lean").write_text(a)
    print("Passed", p, k, len(R), flush=True)


PRIMES = [
    11,
    31,
    41,
    43,
    53,
    59,
    61,
    67,
    71,
    73,
    79,
    89,
    97,
    103,
    113,
    127,
    131,
    137,
    139,
    149,
    151,
    157,
    163,
    167,
    173,
    179,
    181,
    191,
    193,
    197,
    199,
]
if __name__ == "__main__":
    for p in list(map(int, sys.argv[1:])) or PRIMES:
        layers(p)
        planeIndex.cache_clear()
        commutes.cache_clear()
