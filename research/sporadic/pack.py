"""Recreate and compare the data declarations for the sign proof.

The readable input is certificate.txt. Its independent verifier is audit.py.
This encoder has no role in Lean's trust boundary.
"""

import argparse
from collections import Counter
from math import gcd
from pathlib import Path
from audit import ID, cell, cross, det, end, matrix, mul, read, require

HERE = Path(__file__).resolve().parent


class Bits:
    """Pack fields in order starting from the least significant bit."""

    def __init__(self):
        self.count = 0
        self.value = 0

    def add(self, value, width):
        require(0 <= value < 2**width, "field overflow")
        self.value |= value << self.count
        self.count += width


def transform(A, B):
    """Clear denominators of B times the inverse of A."""
    a, b, c = A
    adj = tuple(zip(cross(b, c), cross(c, a), cross(a, b)))
    d = det(A)
    R = [i for r in mul(B, adj) for i in r]
    g = gcd(d, *R) * (-1 if d < 0 else 1)
    return (d//g, *(x//g for x in R))


def index(q, i, j):
    return i//4*(q//2) + j//2


def project(q, B):
    """Pick an origin, then shorten one generator by adding the other."""
    U, V, W = B
    a = U[0]*pow(V[0], -1, q) % q
    b = W[0]*pow(V[0], -1, q) % q
    (r, s), (u, v) = [(U[j]-a*V[j], W[j]-b*V[j]) for j in (1, 2)]
    m = q//gcd(r, s, q)
    n, k = min((q//gcd(u-z*r, v-z*s, q), z) for z in range(m))
    result = Bits()
    for field in (a, b):
        result.add(field, 11)
    for field in (k, m, n):
        result.add(field, 10)
    return result.value


def bezout(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g, x, y = bezout(b, a % b)
    return g, y, x-(a//b)*y


def dual(u):
    if not any(u):
        return 0, 0, 0
    a, b, c = u
    g, s, t = bezout(a, b)
    h, x, y = bezout(g, c)
    require(h == 1, "primitive vector expected")
    return s*x, t*x, y


def bracket(v):
    return "⟨" + ",".join(map(str, v)) + "⟩"


def matlit(A):
    return bracket(map(bracket, A))


def hop(d, P):
    B = matrix(iter(d[4:13]))
    R = matrix(iter(d[14:]))
    P = mul(R, P)
    return bracket([d[2], d[3], matlit(R), d[13], matlit(B), project(1728, B), matlit(P)]), P


def route(edges, T):
    D, C = T[0], T[0]+T[10]
    require(D >= 2 and gcd(D, C) == 1, "recurrence denominator")
    X, Y = T[11:14], T[14:17]
    axis = bracket([pow(C,-1,D), D, C, bracket(X), bracket(dual(X)), bracket(Y), bracket(dual(Y))])
    entries = []
    P = ID
    for edge in edges:
        entry, P = hop(edge, P)
        entries.append(entry)
    hops = "[\n      " + ",\n      ".join(entries) + "]"
    return bracket([edges[0][0], edges[0][1], axis, hops])


def lift(q, r, bits):
    """Tile by repeating each row and then repeating the row groups."""
    width = q//2
    n = r//q
    row = (1 << width)-1
    m = ((1 << (width*n))-1)//row
    a = sum((((bits >> (width*i)) & row)*m) << (width*n*i)
            for i in range(q//4))
    size = width*n*(q//4)
    return a * (((1 << (size*n))-1)//((1 << size)-1))


def items(filename):
    with filename.open() as lines:
        pending = []
        for line in lines:
            op, args = read(line)
            if op == "C":
                edges = []
                for _ in range(next(args)):
                    tag, fields = read(next(lines))
                    require(tag == "J", "cycle edge")
                    edges.append(list(fields))
                tag, axis = read(next(lines))
                require(tag == "A", "cycle axis")
                yield "C", 1728, *edges[0][:2], route(edges, list(axis))
                pending.extend(reversed(edges[1:]))
            elif op == "B":
                for e in pending:
                    yield "I", 1728, *e[:2], e[4:13]
                pending.clear()
                q, i, j = args
                tag, fields = read(next(lines))
                require(tag in ("I", "G"), "unknown elimination")
                yield tag, q, i, j, list(fields)
            else:
                raise ValueError(op)
            end(args)
        require(not pending, "unexpected end of data")


class Encoder:
    def __init__(self, stream):
        entries = list(stream)
        counts = Counter()
        self.records = []
        for op, q, i, j, payload in entries:
            if op == "C":
                continue
            A = cell(q, i, j)
            it = iter(payload)
            matrices = [matrix(it) for _ in range(next(it) if op == "G" else 1)]
            counts.update(transform(A, B) for B in matrices)
        self.lookup = {T: i for i, (T, _) in enumerate(reversed(counts.most_common()))}
        self.book = self.dictionary()
        for op, q, i, j, payload in entries:
            if op == "C":
                self.records.append((q, index(q,i,j), op, payload))
                continue
            data = Bits()
            data.add(i//4, 9)
            data.add(j//2, 10)
            A = cell(q, i, j)
            fields = iter(payload)
            n = next(fields) if op == "G" else 0
            data.add(n, 4)
            if op == "G":
                for B in reversed([matrix(fields) for _ in range(n)]):
                    data.add(self.lookup[transform(A, B)], 12)
                self.tree(data, fields)
            else:
                B = matrix(fields)
                data.add(self.lookup[transform(A, B)], 12)
                data.add(project(q, B), 52)
            end(fields)
            self.records.append((q, index(q,i,j), op, data))

    def dictionary(self):
        book = Bits()
        for d, *entries in self.lookup:
            book.add(d, 13)
            for x in entries:
                book.add(x+4096, 13)
        return book.value

    def tree(self, data, args, depth=0):
        i = next(args)
        data.add(i, 4)
        if i:
            self.tree(data, args, depth+1)
            self.tree(data, args, depth+1)
        else:
            weights = [0]*depth
            for _ in range(next(args)):
                j, w = next(args), next(args)
                weights[j] += w
            require(weights[0] > 0 and depth <= 9, "tree path")
            width = max(weights).bit_length()
            data.add(width-1, 5)
            for weight in weights:
                data.add(weight, width)

    def chunks(self, budget=32000):
        bucket = []
        price = 0
        for rec in self.records:
            q, pos, tag, data = rec
            cost = 6800 if tag == "C" else data.count+36
            if bucket and (bucket[0][0] != q or price + cost > budget
                           or ((bucket[0][2] == "C") != (tag == "C"))):
                yield bucket
                bucket = []
                price = 0
            bucket.append(rec)
            price += cost
        if bucket:
            yield bucket

    def compile(self, budget=32000):
        q = 0
        bits = 0
        stages = []
        for bucket in self.chunks(budget):
            level = bucket[0][0]
            if q and q != level:
                nextbits = lift(q, level, bits)
                stages.append(("T", level, 0, q, bits, nextbits, 0))
                bits = nextbits
            q = level
            cycle = bucket[0][2] == "C"
            buf = Bits()
            prior = bits
            ids = Bits()
            for _, pos, _, data in bucket:
                if not cycle:
                    buf.add(data.value, data.count)
                bits |= 1 << pos
                ids.add(pos, 19)
            if cycle:
                text = "[\n  " + ",\n  ".join(r[3] for r in bucket) + "]"
            else:
                text = hex(buf.value)
            stages.append(("C" if cycle else "B", q, len(bucket), text,
                           prior, bits, ids.value))
        require(q == 1728 and bits == (1 << (q*q//8))-1, "incomplete mask")
        return stages

OPTIONS = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 80000000 in\n"
STENCIL = """def stencil : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => (1 <<< (a%524288)) ||| stencil n (a >>> 19)
"""


def head(name):
    return f"import {name}\n\nnamespace HexMix.Signs\n\n"


def tail():
    return "\nend HexMix.Signs\n"


def setup(book):
    return head("Signs") + STENCIL + "\ndef book : ℕ := " + hex(book) + "\n" + tail()


def signify(q):
    c = "rfl" if q == 1728 else "(Or.inl rfl)"
    for bound in (144,288,864):
        if q > bound:
            c = f"(Or.inr {c})"
    return c


def genstage(stage, i, reset=False):
    op, q, num, d, before, after, ids = stage
    key = str(i)
    defs = ""
    prior = f"mask{i-1}"
    proof = f"(stage{i-1} bad)"
    if i == 1:
        proof = "(empty n 144)"
        prior = "0"
    change = after ^ before
    lo = (change & -change).bit_length()-1
    if op == "T" or reset or i == 1 or q <= 288:
        val = hex(after)
    elif change == 0:
        val = prior
    elif change.bit_length()-lo <= 19*num+1024:
        val = f"{prior} ||| ({hex(change >> lo)} <<< {lo})"
    else:
        val = f"{prior} ||| stencil {num} {hex(ids)}"
    defs += f"def mask{key} : ℕ := {val}\n\n"
    if op == "T":
        pair = {"144":"(Or.inl ⟨rfl,rfl⟩)",
                "288":"(Or.inr (Or.inl ⟨rfl,rfl⟩))",
                "864":"(Or.inr (Or.inr ⟨rfl,rfl⟩))"}[str(d)]
        call = f"promote {proof} {pair} (by decide +kernel)"
    elif op == "C":
        defs += f"def loops{key} : List Route := {d}\n\n"
        call = f"routes_sound (R := loops{key}) bad {proof} (by decide +kernel)"
    else:
        call = (f"batch_sound (book := book) (q := {q}) (k := {num})\n"
                f"    (data := {d})\n    bad {proof} {signify(q)} (by decide +kernel)")
    bad = " (bad : Failure n)"
    return (defs + OPTIONS + f"theorem stage{key} {{n : ℕ}}{bad} : Valid n {q} mask{key} :=\n"
            "  " + call + "\n\n")


def build(enc, budget=48000, length=28):
    """Each file checks a consecutive stretch and assumes its initial mask."""
    st = enc.compile(budget)
    result = {"Dictionary": setup(enc.book)}
    modules = []
    cs = []
    # Bound resident memory for the larger rotation certificates.
    a = 0
    while a < len(st):
        b = min(a + (length if a < 392 else 6), len(st))
        name = f"Segment{len(modules)+1:02d}"
        modules.append(name)
        body = head("Dictionary")
        start = st[a]
        q = start[3] if start[0] == "T" else start[1]
        body += f"def start{a} : ℕ := {hex(start[4])}\n\n"

        for i in range(a+1,b+1):
            step = st[i-1]
            s = genstage(step, i, i == b or (i-a)%10 == 0)
            s = s.replace("(bad : Failure n)", f"(bad : Failure n) (base : Valid n {q} start{a})")
            if i == 1:
                s = s.replace("(empty n 144)", "base")
            elif i == a+1:
                s = s.replace(f"mask{a}", f"start{a}").replace(f"(stage{a} bad)", "base")
            else:
                s = s.replace(f"(stage{i-1} bad)", f"(stage{i-1} bad base)")
            if step[0] == "T" and i == a+1:
                s = s.replace("(bad : Failure n)", "(_bad : Failure n)")
            body += s
        result[name] = body.rstrip() + "\n" + tail()
        cs.append((q,a,b,st[b-1][1]))
        a = b
    body = "".join(f"import {name}\n" for name in modules)
    body += "\nnamespace HexMix.Signs\n\n"
    body += OPTIONS + "theorem certified : Impossible := by\n  intro n bad\n"
    last = "(empty n 144)"
    for q,a,b,r in cs:
        body += f"  have ok{b} : Valid n {r} mask{b} := stage{b} bad {last}\n"
        last = "ok"+str(b)
    body += f"  exact finish (bits := mask{b}) (by decide +kernel) {last}\n"
    result['Tables'] = body + tail()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="Regenerate the local Lean files from the certificate.")
    args = parser.parse_args()
    encoder = Encoder(items(HERE / "certificate.txt"))
    output = build(encoder)
    print(f"{len(encoder.records)} records and {len(encoder.lookup)} dictionary entries.")
    for name, src in output.items():
        file = HERE / f"{name}.lean"
        if args.write:
            file.write_text(src)
        else:
            require(file.read_text() == src, "mismatch in " + name)
    print(f"{len(output)} Lean files {'written' if args.write else 'matched'}.")
