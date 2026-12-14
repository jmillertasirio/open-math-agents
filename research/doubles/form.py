"""Pack the transfer, sign and cycle certificates into Lean source.

The split and ramified cases use the same layout except for an extra
factor of three, its line tag, and the optional two-cell sign check.
"""

from pathlib import Path
import sys
from algebra import Id, axis, det, terminal, unit
from dyn import graph, search, rotate
import subprocess
import os
import itertools
from math import gcd, isqrt


def v(a):
    return "⟨" + ",".join(map(str, a)) + "⟩"


def mat(a):
    return v([v(a[i : i + 3]) for i in (0, 3, 6)])


def words(A):
    return " ".join(map(str, A))


def seq(A):
    return "[" + ", ".join(A) + "]"


def pack(A, w):
    n = 0
    for i, x in enumerate(A):
        assert 0 <= x < 1 << w, (x, w)
        n |= x << (w * i)
    return n


def egcd(a, b):
    if not b:
        return (1 if a > 0 else -1), 0
    x, y = egcd(b, a % b)
    return y, x - y * (a // b)


def bez(a):
    x, y, z = a
    u, v = egcd(x, y)
    p, q = egcd(gcd(x, y), z)
    assert p * u * x + p * v * y + q * z == 1
    return (p * u, p * v, q)


def norm(a):
    x, y, z = a
    return x * x + y * y + 5 * z * z


def witness(N):
    if N % 40 != 23:
        return (1, 0, 0)
    for z in range(1, -isqrt(N // 5) - 1, -4):
        for y in range(3, -isqrt(N - 5 * z * z) - 1, -10):
            k = N - 5 * z * z - y * y
            x = isqrt(k)
            if x * x == k and gcd(x, y, z) == 1:
                if x % 10 != 3:
                    x = -x
                assert x % 10 == 3
                return x, y, z
    raise ValueError(N)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def ev(M, t):
    return tuple(dot(M[i : i + 3], t) for i in (1, 4, 7))


def mm(A, B):
    return (A[0] * B[0], *(dot(A[i : i + 3], B[j::3]) for i in (1, 4, 7) for j in (1, 2, 3)))


class Book:
    """A chart of projective lines normalized by the first unit coordinate."""

    def __init__(self, q):
        p = next(i for i in range(2, q + 1) if q % i == 0)
        self.q = q
        self.p = p
        self.inv = [pow(i, -1, q) if i % p else 0 for i in range(q)]
        self.V = []
        self.ids = [-1] * (3 * q * q)
        squares = {i * i % p for i in range(1, p)}
        for k in range(3):
            for i in range(q):
                for j in range(q):
                    s = (1, i, j)
                    s = s[-k:] + s[:-k]
                    if any(x % p for x in s[:k]) or (-5 * norm(s)) % p not in squares:
                        continue
                    self.ids[(k * q + i) * q + j] = len(self.V)
                    self.V.append(s)
        self.size = len(self.V)
        self.twin = [self.lookup((y, x, z)) for x, y, z in self.V]

    def lookup(self, s):
        k = next(k for k in range(3) if s[k] % self.p)
        q = self.q
        h = self.inv[s[k] % q]
        n = self.ids[(k * q + s[(k + 1) % 3] * h % q) * q + s[(k + 2) % 3] * h % q]
        assert n >= 0
        return n

    def literal(self):
        return v(
            [
                self.p,
                self.q,
                self.size,
                hex(pack(itertools.chain.from_iterable(self.V), 8)),
                hex(pack(self.inv, 8)),
                hex(pack((max(k, 0) for k in self.ids), 16)),
                hex(pack(self.twin, 16)),
            ]
        )

    def level(self):
        k = 1
        while self.p**k < self.q:
            k += 1
        assert self.p**k == self.q
        return v(["by decide", "by decide", v([k, "by decide"])])

    def factor(self, m):
        d = m[0]
        q = self.q
        e = gcd(d, q)
        if e == 1:
            return ((0,) * 3, (0,) * 3)
        j = next(j for j in (1, 2, 3) if any(x % self.p for x in m[j::3]))
        col = tuple(x % e for x in m[j::3])
        k = next(i for i in range(3) if col[i] % self.p)
        u = pow(col[k], -1, e)
        row = tuple((x * u) % e for x in m[3 * k + 1 : 3 * k + 4])
        assert all(
            (m[3 * i + j + 1] - col[i] * row[j]) % e == 0 for i in range(3) for j in range(3)
        )
        return col, row

    def images(self, m, i):
        e = gcd(m[0], self.q)
        w = ev(m, self.V[i])
        assert all(x % e == 0 for x in w)
        a = self.factor(m)[0]
        return [
            self.lookup(tuple(x // e + y * (self.q // e) * j for x, y in zip(w, a)))
            for j in range(e)
        ]


def orient(m, k):
    d = m[0]
    u, v, w = ev(m, (1 + 2 * (k % 2), 1 + 2 * (k // 2), 1))
    assert (u * v * w) % 2 == 1
    if (w - d) % 4:
        m = (*m[:7], *(-a for a in m[7:]))
    return m, (u * d % 4) // 2 + 2 * ((v * d % 4) // 2)


def packTree(L):
    T = iter(L)

    def walk(n):
        x = next(T)
        yield x, 5
        if x:
            yield from walk(n + 1)
            yield from walk(n + 1)
        else:
            A = [0] * n
            for _ in range(next(T)):
                j = next(T)
                a = next(T)
                A[j] = a
            assert A[0] > 0
            w = max(A).bit_length()
            yield w - 1, 6
            yield pack(A, w), n * w

    out = list(walk(0))
    assert list(T) == []
    return out


def opts():
    return "set_option maxRecDepth 25000 in\nset_option maxHeartbeats 0 in\n"


def matrix_code(D, R, m, ram):
    d = m[0]
    factors = sum(D.factor(m) + R.factor(m), ())
    a = gcd(d, D.q)
    b = gcd(d, R.q)
    h = gcd(d, 3) if ram else 1
    assert a * b * h == d
    return (
        ((h << 229) if ram else 0)
        + a
        + (b << 8)
        + (pack((x + 4096 for x in m[1:]), 13) << 16)
        + (pack(factors, 8) << 133)
    )


def compress(A, runs):
    lines = [
        "G " + str(len(P)) + " " + " ".join(words((i, *x, *y)) for i, (x, y) in enumerate(P))
        for P in A
    ]
    proc = subprocess.run(
        ["./compress", str(runs)], input="\n".join(lines) + "\n", capture_output=True, text=True
    )
    print(proc.stderr.splitlines()[-1], flush=True)
    proc.check_returncode()
    assert len(proc.stdout.splitlines()) == len(lines)
    for line in proc.stdout.splitlines():
        n, *t = map(int, line.split()[1:])
        yield t[:n], packTree(t[n:])


keys = [(1, 0, 1), (1, 0, 2), (0, 1, 1), (0, 1, 2)]


def destination(m, k):
    h = gcd(m[0], 3)
    gen = [ev(m, keys[k])] + [tuple(3 * a for a in m[i::3]) for i in (1, 2, 3)]
    assert all(a % h == 0 for u in gen for a in u)
    for j, key in enumerate(keys):
        if all(all((a // h - x * (u[j // 2] // h)) % 3 == 0 for x, a in zip(key, u)) for u in gen):
            return j
    raise ValueError((m, k))


class Form:
    def __init__(self, name, p, q, old, step=160, rounds=2):
        self.D = D = Book(q)
        self.R = R = Book(p)
        self.old = old
        self.ram = name == "ar"
        self.tags = 16 if self.ram else 4
        self.refbits = 20 if self.ram else 18
        self.modulus = (3 if self.ram else 1) * p * q
        self.p = p
        self.q = q
        self.step = step
        self.rounds = rounds
        self.ft = f"{name}{self.modulus}"
        self.ns = f"L{q}R{p}"
        self.sz = self.tags * R.size * D.size
        self.moves = {}
        self.bits = 0
        self.batches = []
        self.records = []
        self.count = 0
        self.cover = 0
        if old:
            width = R.size * self.tags
            for i, s in enumerate(D.V):
                j = old.D.lookup(s)
                self.bits |= ((old.bits >> (j * width)) % (1 << width)) << (i * width)
        self.initial = self.bits

    def cell(self, h):
        return h // self.tags // self.R.size, h // self.tags % self.R.size, h % self.tags

    def twin(self, h):
        i, j, k = self.cell(h)
        return (
            (self.D.twin[i] * self.R.size + self.R.twin[j]) * self.tags
            + (k // 2 % 2 + 2 * (k % 2))
            + (4 * ((k // 4 + 2) % 4) if self.ram else 0)
        )

    def record(self, h):
        t = self.twin(h)
        assert h <= t and not (self.bits >> h) & 1, h
        self.bits |= (1 << h) | (1 << t)

    def ref(self, h, m, target=None):
        i, j, k = self.cell(h)
        m, r = orient(m, k % 4)
        if self.ram:
            r += 4 * destination(m, k // 4)
        if target is not None:
            for x in self.D.images(m, i):
                for y in self.R.images(m, j):
                    z = (x * self.R.size + y) * self.tags + r
                    assert z == target or (self.bits >> z) & 1, (h, m, x, y, z, target)
                    self.cover += 1
        return self.moves.setdefault(m, len(self.moves)) + (r << 16)

    def dump(self):
        if not self.count:
            return
        data = 0
        shift = 0
        for x, w in self.records:
            assert 0 <= x < 1 << w
            data |= x << shift
            shift += w
        self.batches.append((self.count, data, self.bits))
        self.records = []
        self.count = 0

    def item(self, h, M, T):
        self.records.extend([(h, 28), (len(M) if T else 0, 5)])
        if T:
            self.records.extend(
                (self.ref(h, m) + (side << self.refbits), self.refbits + 1)
                for m, side in reversed(M)
            )
            self.records.extend(T)
        else:
            self.records.append((self.ref(h, M, -1), self.refbits))
        self.record(h)
        self.count += 1
        if self.count >= self.step or len(self.records) > 5000:
            self.dump()

    def trace(self):
        with open(self.ft + ".trace") as f:
            n, m = map(int, next(f).split())
            assert n == self.modulus
            A = [tuple(map(int, next(f).split())) for _ in range(m)]
            L = []
            P = []
            for line in f:
                v = list(map(int, line.split()))
                if v == [-1]:
                    break
                h, j, *R = v
                if j:
                    L.append((h, A[j - 1], False))
                else:
                    pairs = [(orient(A[a], h % 4)[0], s) for a in R[1:] for s in (0, 1)]
                    L.append((h, pairs, True))
                    P.append([(m[1 + 3 * s : 4 + 3 * s], m[7:]) for m, s in pairs])
            trees = compress(P, self.rounds)
            for h, m, t in L:
                if not t:
                    self.item(h, m, None)
                else:
                    S, G = next(trees)
                    self.item(h, [m[i] for i in S], G)
            assert list(trees) == []
        self.dump()
        active = [int(line.split()[0]) for line in Path(self.ft + ".sur").read_text().splitlines()]
        assert (
            self.bits.bit_count() + len({k for h in active for k in (h, self.twin(h))}) == self.sz
        )
        print(
            self.ft,
            len(L),
            len(P),
            len(self.moves),
            len(self.batches),
            "covered",
            self.cover,
            "left",
            len(active),
            flush=True,
        )

    def next_pair(self):
        from zap import trim

        subprocess.run(["./ahead", self.ft, "19", "1"], check=True)
        data, rest = trim(self.ft)
        A = graph(self.ft)
        L = []
        W = []
        for h, m, T in data:
            if not T:
                W.append((h, m, None, None))
                continue
            (t,) = T
            target = abs(t) - 1
            if t < 0:
                m = rotate(m)
            pairs = []
            view = []
            for i in (0, 1):
                for a in [Id] + [x for x, _ in A[target if i else h]]:
                    b = mm(a, m) if i else a
                    for side in (0, 1):
                        pairs.append((a, side, i))
                        view.append((b[1 + 3 * side : 4 + 3 * side], b[7:]))
            L.append(view)
            W.append((h, m, target, pairs))
        trees = compress(L, self.rounds)
        self.dump()
        self.links = len(self.batches)
        for h, m, t, pairs in W:
            if t is None:
                self.item(h, m, None)
                continue
            S, G = next(trees)
            assert len(S) < 31
            self.records.extend([(h, 28), (31, 5), (t, 28), (self.ref(h, m, t), 20), (len(S), 5)])
            for j in reversed(S):
                a, side, i = pairs[j]
                self.records.append((self.ref(t if i else h, a) + (side << 20) + (i << 21), 22))
            self.records.extend(G)
            self.record(h)
            self.count += 1
            if self.count >= self.step or len(self.records) > 5000:
                self.dump()
        assert list(trees) == []
        self.dump()
        self.linkend = len(self.batches)
        return rest

    def finish(self):
        self.links = self.linkend = 0
        if self.ft in ["ar273", "ar399"]:
            out = self.next_pair()
        else:
            out, L, W = search(self.ft)
            assert not L
        for h, path, m in out:
            if m is None:
                self.item(h, path, None)
                continue
            self.dump()
            if det(m) < 0:
                path = path * 2
            A = Id
            i = h
            hops = []
            for b, j in path:
                code = self.ref(i, b, j)
                A = mm(b, A)
                hops.append(v([v(self.cell(j)), code, mat(A[1:])]))
                i = j
            assert i == h and unit(A) == terminal(m)
            T = A[1] + A[5] + A[9]
            g = gcd(T, A[0])
            D = A[0] // g
            C = T // g
            u = pow(C, -1, D)
            x = axis(A)
            y = witness(norm(x))
            ax = v([u, D, C, v(x), v(bez(x)), v(y), v(bez(y))])
            r = v([v(self.cell(h)), ax, seq(hops)])
            self.record(h)
            self.batches.append((0, r, self.bits))
        self.dump()
        assert self.bits == (1 << self.sz) - 1

    def output(self, final=False):
        q = self.q
        p = self.p
        q0 = self.old.q if self.old else 0
        prefix = "A" if self.ram else "Q"
        imp = f"{prefix}{q0}P{p}" if q0 else ("RRoutes" if self.ram else "Routes")
        part = "Ram." if self.ram else ""
        title = "3 exactly once and " if self.ram else ""
        once = "(h : Once n) " if self.ram else ""
        data = "h," if self.ram else ""
        arg = "h " if self.ram else ""
        # Match the original proof text even where Lean permits the optional switches twice.
        extra = "" if self.ram or p <= 13 else " +kernel"
        full_opts = opts() if self.ram or p > 13 else ""
        if getattr(self, "linkend", 0):
            imp = "RLook"
        ns = self.ns
        head = f"""import {imp}

/-! Checking {title}the two split-prime conditions at local moduli {q} and {p}. -/

namespace Coupled.{part}{ns}

"""
        if not q0:
            head += f"def large : Book := {self.R.literal()}\n\n"
        root = self
        while root.old:
            root = root.old
        R = f"{root.ns}.large"
        head += f"def small : Book := {self.D.literal()}\n\ndef F : Grid := ⟨small,{R}⟩\n\n"
        u, vv = egcd(q, p)
        head += f"""{opts()}theorem reflects : small.reflects=true := by decide +kernel

"""
        if not q0:
            head += f"""{opts()}theorem rightReflects : large.reflects=true := by decide +kernel

{opts()}theorem rightComplete : large.complete=true := by decide +kernel

"""
        head += f"""theorem prepare {{n : ℕ}} {once}(l : Hit {self.D.p} n) (r : Hit {self.R.p} n) : Data n F :=
  ⟨{self.D.level()},{self.R.level()},{data}l,r,
    ⟨{u},{vv},by decide⟩,reflects,{root.ns}.rightReflects⟩

"""
        codes = pack(
            (matrix_code(self.D, self.R, m, self.ram) for m in self.moves), 231 if self.ram else 229
        )
        head += f"def book : ℕ := {hex(codes)}\n\n"
        start = "0"
        chain = []
        if q0:
            start = "s0"
            old = self.old.ns
            head += f"def s0 : ℕ := {hex(self.initial)}\n\n"
            head += f"""{opts()}theorem copies : tile {old}.small small {R} {old}.last s0=true :=
  by decide +kernel

"""
            chain.append(f"  have h0 : Valid n F s0 := promote ({old}.bound {arg}l r bad) copies")
        else:
            chain.append("  have h0 := empty n F")
        for i, (k, d, b) in enumerate(self.batches, 1):
            term = f"s{i}" if i < len(self.batches) else "last"
            head += f"def {term} : ℕ := {hex(b)}\n\n"
            if k:
                fn = (
                    "scan"
                    if getattr(self, "links", 0) < i <= getattr(self, "linkend", 0)
                    else "batch"
                )
                head += f"{opts()}theorem e{i} : {fn} F book {k} {start} {hex(d)} = some {term} :=\n  by decide +kernel\n\n"
                chain.append(f"  have h{i} := {fn}_sound g bad h{i - 1} e{i}")
            else:
                head += f"def r{i} : Route := {d}\n\n"
                head += f"{opts()}theorem e{i} : routes F book [r{i}] {start} = some {term} :=\n  by decide +kernel\n\n"
                chain.append(f"  have h{i} := routes_sound g bad h{i - 1} e{i}")
            start = term
        head += (
            f"""{opts()}theorem bound {{n : ℕ}} {once}(l : Hit {self.D.p} n) (r : Hit {self.R.p} n) (bad : Failure n) : Valid n F last := by
  have g := prepare {arg}l r
"""
            + "\n".join(chain)
            + f"\n  exact h{len(self.batches)}\n\n"
        )
        if final:
            head += f"""{opts()}theorem complete : small.complete=true := by decide +kernel

{full_opts}theorem full : last=2^(width F.R*F.L.count)-1 := by decide +kernel{extra}

theorem solve {{n : ℕ}} {once}(l : Hit {self.D.p} n) (r : Hit {self.R.p} n) : Goal n := by
  by_contra fail
  have v := bound {arg}l r (failure fail)
  rw [full] at v
  exact conclude (F:=F) (prepare {arg}l r) complete {root.ns}.rightComplete v

"""
        head += f"end Coupled.{part}{ns}\n"
        path = Path(f"{prefix}{q}P{p}.lean")
        path.write_text(head)
        print(path, len(head), len(self.batches), self.bits.bit_count(), self.sz, flush=True)


def run(name, p, qs, step=160, rounds=2):
    a = None
    for q in qs:
        a = Form(name, p, q, a, step=step, rounds=rounds)
        a.trace()
        if q == qs[-1]:
            a.finish()
        a.output(q == qs[-1])


if __name__ == "__main__":
    run(
        sys.argv[1],
        int(sys.argv[2]),
        list(map(int, sys.argv[3:])),
        step=int(os.getenv("STEP", 160)),
        rounds=int(os.getenv("ROUNDS", 2)),
    )
