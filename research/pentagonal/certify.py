"""Generate exact, independently kernel-checkable reflection trees for Sun's two signs.

Run with Python >= 3.10. Every row operation here is on integers.
The generated Lean file contains the data and proofs that all tests succeed.
"""
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path

I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
O = (0, 0, 0)
P = tuple((1, b, c) for b, c in product((1, -1), repeat=2))
X0 = ((0, 1, 1), (1, 2, 0))
SIGN = tuple(product((1, -1), repeat=3))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def vec(x, y, a=1, b=1):
    return tuple(a*i+b*j for i, j in zip(x, y))


def scale(x, a):
    return tuple(a*i for i in x)


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f-c*e, c*d-a*f, a*e-b*d


def mod(x, m):
    return tuple(i % m for i in x)


def leading(x):
    return next(t for t in x if t)


def line(x, p):
    return mod(scale(x, pow(leading(x), -1, p)), p)


def norm(x):
    return dot(x, x)


def ev(A, v):
    return tuple(dot(r, v) for r in A)


def row(x, B):
    return tuple(dot(x, r) for r in zip(*B))


def mul(A, B):
    return tuple(row(r, B) for r in A)


def det(A):
    return dot(A[0], cross(A[1], A[2]))


def reflect(v, d):
    # d times reflection across v^perp
    k, r = divmod(2*d, norm(v))
    assert not r
    return tuple(vec(e, v, d, -k*i) for e, i in zip(I, v))


def sym(A, sig):
    swap, csign, sign = sig
    a, b, c = A
    if swap == -1:
        a, b = b, a
    return scale(a, sign), scale(b, sign), scale(c, sign*csign)


@cache
def lenses(p):
    # The identity and p+1 isotropic reflections. A signed permutation
    # puts the even coordinate last and preserves the sum modulo four.
    D = isqrt(2*p)
    found = {}
    for v in product(range(-D, D+1), repeat=3):
        if norm(v) not in (p, 2*p):
            continue
        key = line(mod(v, p), p)
        if key in found:
            continue
        A = reflect(v, p)
        col = tuple(zip(*A))
        perm = [next(i for i, t in enumerate(r) if t % 2) for r in col]
        g = next(g for g in SIGN if all(dot(t, g) % 4 == 1 for t in col))
        found[key] = tuple(scale(A[i], g[i]) for i in perm)
    assert len(found) == p+1
    return tuple((sym(A, s), d) for A,d in [(I, 1)]+[(A,p) for A in found.values()]
                 for s in SIGN)


@cache
def local(X, U, p):
    # A successful projection forces the scalar product of this row
    # with the current point to be strictly positive in a failed orbit.
    for_rows = {}
    for i, (A, d) in enumerate(lenses(p)):
        if mod(ev(A, U), d) != O:
            continue
        a, b, c = ev(A, X)
        if (a+b+c) % 3 or (a-c-d) % 3:
            continue
        for_rows.setdefault(vec(A[0], A[2], 1, -1), i)
    return tuple(for_rows.items())


def feasible(rows):
    # Slice the open cone at first_row.v = ||first_row||^2, eliminate
    # one variable and compare strict rational bounds in the other.
    if not rows:
        return True
    a = next(iter(rows))
    u = cross(a, I[1])
    if u == O:
        u = cross(a, I[0])
    v = cross(a, u)
    plus, minus, conditions = [], [], []
    for r in rows:
        j, k, s = dot(u, r), dot(v, r), dot(a, r)
        if j:
            (plus if j > 0 else minus).append((abs(j), k, s))
        else:
            conditions.append((k, s))
    conditions.extend((k*i+h*j, s*i+w*j) for j, k, s in plus for i, h, w in minus)
    lo = hi = None
    for k, s in conditions:
        if k > 0:
            if lo is None or -s*lo[1] > lo[0]*k:
                lo = (-s, k)
        elif k < 0:
            if hi is None or s*hi[1] < hi[0]*(-k):
                hi = (s, -k)
        elif s <= 0:
            return False
    return hi is None or lo is None or lo[0]*hi[1] < lo[1]*hi[0]


def dependence(rows):
    # Positive null vector of a minimal circuit in R^3.
    for a, b in combinations(rows, 2):
        if cross(a, b) == O and dot(a, b) < 0:
            return (a, b), (gcd(*b), gcd(*a))
    for a, b, c in combinations(rows, 3):
        r = cross(a, b)
        if r == O or dot(r, c):
            continue
        i = next(j for j in range(3) if r[j])
        w = (cross(b, c)[i], cross(c, a)[i], r[i])
        if min(w) > 0 or max(w) < 0:
            return (a, b, c), tuple(map(abs, w))
    for a, b, c, d in combinations(rows, 4):
        u, v = cross(a, b), cross(c, d)
        w = dot(b, v), -dot(a, v), dot(d, u), -dot(c, u)
        if min(w) > 0 or max(w) < 0:
            return (a, b, c, d), tuple(map(abs, w))
    raise ArithmeticError("Expected an exact positive dependence")


def impossible(rows, depth):
    vectors, weights = dependence(rows)
    common = gcd(*weights)
    assert all(sum(w*r[j] for w, r in zip(weights, vectors)) == 0 for j in range(3))
    args = []
    for r, w in zip(vectors, weights):
        i, m = rows[r]
        assert 0 <= depth-i < 64 and m < 1024
        args.append(depth-i + 64*m + 65536*(w//common-1))
    return ("dead", *args)


@dataclass(frozen=True)
class State:
    X: tuple
    U: tuple
    B: tuple = I
    d: int = 1

    def choices(self):
        return [i for i, v in enumerate(P) if dot(v, self.X)%3 == 0]

    def children(self, i, p):
        v = P[i]
        R = reflect(v, 3)
        for j in range(3):
            yield State(mod(vec(self.X, v, 1, j), 3), mod(ev(R, self.U), p),
                        mul(R, self.B), 3*self.d)

    def collect(self, rows, p, depth):
        out = rows.copy()
        for r, m in local(self.X, self.U, p):
            out.setdefault(row(r, self.B), (depth, m))
        return out

    def closure(self, root, p):
        for sig in SIGN:
            H = sym(I, sig)
            if mod(ev(H, self.X), 3) != root.X:
                continue
            u = mod(ev(H, self.U), p)
            if line(u, p) != root.U:
                continue
            A = mul(H, self.B)
            B = mul(A, A)
            if sum(B[k][k] for k in range(3))%3:
                return (H, leading(u), A, self.d)


def possible(s, i, p, depth, rows):
    new = s.collect(rows, p, 0)
    if not feasible(new):
        return
    if not depth:
        yield [s]
        return
    for child in s.children(i, p):
        j, = [j for j in child.choices() if j != i]
        for path in possible(child, j, p, depth-1, new):
            yield [s]+path


def plan(root, p, limit):
    # Look ahead from a chosen edge. Either no branch survives, or all
    # survivors have a common prefix reaching the same projective state.
    for depth in range(limit+1):
        for i in root.choices():
            paths = list(possible(root, i, p, depth, {}))
            if not paths:
                return depth, i, None
            for seq in list(zip(*paths))[1:]:
                if len(set(seq)) != 1:
                    break
                answer = seq[0].closure(root, p)
                if answer is not None:
                    return depth, i, answer
    raise ValueError((p, root, "no plan"))


def expand(s, i, p, level, depth, rows, past, answer):
    new = s.collect(rows, p, level)
    if not feasible(new):
        return impossible(new, level)
    path = [s]+past
    if answer:
        H, k, A, d = answer
        for j, t in enumerate(path):
            if (t.d == d and mul(H, t.B) == A and mod(ev(H,t.X),3) == path[-1].X
                    and mod(ev(H, t.U), p) == mod(scale(path[-1].U, k), p)):
                return "jump", j, H, k
    assert level < depth
    next_trees = []
    for child in s.children(i, p):
        j, = [j for j in child.choices() if j != i]
        next_trees.append(expand(child, j, p, level+1, depth, new, path, answer))
    return "split", i, *next_trees


def fixed(A, d):
    B = mul(A, A)
    C = tuple(vec(r, e, 1, -d*d) for r,e in zip(B, I))
    x = next(cross(a,b) for a,b in combinations(C, 2) if cross(a,b) != O)
    x = tuple(t//gcd(*x) for t in x)
    assert ev(C, x) == O
    for radius in range(max(map(abs, x))+1):
        for b in product(range(-radius, radius+1), repeat=3):
            if dot(x, b) == 1:
                return x, b
    raise ArithmeticError(x)


def triple(x):
    return "⟨"+",".join(str(i) if isinstance(i,int) else triple(i) for i in x)+"⟩"


def render(t, count):
    count[t[0]] += 1
    if t[0] == "dead":
        return f".dead {t[1]} ["+",".join(map(str,t[2:]))+"]"
    if t[0] == "jump":
        return f".jump {t[1]} {triple(t[2])} {t[3]}"
    return f".split {t[1]} "+" ".join("("+render(u,count)+")" for u in t[2:])


def projective(p):
    residues = sorted({(-i*i)%p for i in range(1,p)})
    points = [t for t in product(range(p),repeat=3)
              if t != O and leading(t) == 1 and norm(t)%p in residues]
    assert len(points) == p*(p+1)//2
    return residues, points


def emit(p, cutoff=5, limit=10):
    residues, points = projective(p)
    count = dict(dead=0,jump=0,split=0)
    used = []
    rules = []
    for X in X0:
        for U in points:
            s = State(X,U)
            depth, i, ret = plan(s, p, limit)
            result = expand(s, i, p, 0, depth, {}, [], ret)
            if ret:
                H, k, A, d = ret
                x, b = fixed(A, d)
                assert norm(x) <= 12*cutoff+2
                used.append((X,U,x,norm(x)))
            else:
                x = b = O
                A, d = I, 0
            route = "⟨"+triple(X)+","+triple(U)+","+triple(A)+","+str(d)+"⟩"
            rules.append("  ⟨"+route+",\n    "+render(result,count)+",\n    "+triple(x)+","+triple(b)+"⟩")
    print(p, len(rules), count, 'fixed axes', used)
    notebook = ",\n".join("  ⟨"+triple(A)+","+str(d)+"⟩" for A,d in lenses(p))
    rules = ",\n".join(rules)
    q = pow(3,-1,p)
    return f"""import Cover

namespace PentaOrbit

def lenses{p} : List Lens := [
{notebook}]

def rules{p} : List Rule := [
{rules}]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cert{p} : rules{p}.all (valid {p} lenses{p} {cutoff}) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cover{p} : covers {p} {residues} rules{p} := by
  decide +kernel

theorem solve{p} {{n : ℕ}} {{δ x y z : ℤ}} (hn : {cutoff}<n)
    (hs : Squarefree (6*n+1)) (hδ : δ=1 ∨ δ= -1)
    (hr : (2*(6*(n:ℤ)+1))%{p} ∈ ({residues} : List ℤ))
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3) :
    success n δ :=
  solveBy (q:={q}) (by decide) (by decide) hn hs hδ hr cover{p} cert{p} h hx

end PentaOrbit
"""


def witness(p):
    for a in range(isqrt(p)//3, -1, -1):
        h = p-9*a*a
        for i in range(isqrt(h//18), -1, -1):
            q = h-18*i*i
            if 2*q >= p:
                continue
            for j in range(isqrt(q//2)+1):
                d = isqrt(q-2*j*j)
                if d*d == q-2*j*j:
                    return a, i, j, d
    return None


def check_table(src):
    exceptions = []
    book = 0
    for p in range(5, 3600):
        if gcd(p, 6) != 1:
            continue
        w = witness(p)
        if w is None:
            exceptions.append(p)
            continue
        a, i, j, d = w
        assert 9*a*a + 18*i*i + 2*j*j + d*d == p
        assert 2*j*j + d*d < 9*a*a + 18*i*i
        assert max(w) < 64
        code = a + 64*(i + 64*(j + 64*d))
        book |= code << (24*(p//2))
    assert exceptions == [5, 7, 23, 25, 41, 59, 67, 77]
    assert ("let book : ℕ := "+hex(book)+"\n") in src
    print("Reproduced quaternion table and eight special cases.")


def check(path):
    check_table((path/"MinorReduction.lean").read_text())
    src = (path/"SplitProof.lean").read_text()
    for p in (5, 7):
        result = emit(p).removeprefix("import Cover\n\n")
        if result not in src:
            raise ValueError(f"Disagreement for p={p}")
    print("Both generated reflection certificates match SplitProof.lean.")


if __name__ == "__main__":
    check(Path(__file__).resolve().parent)
