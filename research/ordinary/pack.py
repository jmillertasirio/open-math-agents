"""Recreate and compare the data declarations inside Tables.lean.

The readable input is certificate.txt. Its independent verifier is audit.py.
This encoder has no role in Lean's trust boundary.
"""

from math import gcd
from pathlib import Path
from audit import cell, cross, det, end, matrix, mul, read, require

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
    return i//4*72 + j//2 if q == 144 else 2592 + i//4*216 + j//2


def project(q, B):
    """Pick an origin, then shorten one generator by adding the other."""
    U, V, W = B
    a = U[0]*pow(V[0], -1, q) % q
    b = W[0]*pow(V[0], -1, q) % q
    (r, s), (u, v) = [(U[j]-a*V[j], W[j]-b*V[j]) for j in (1, 2)]
    m = q//gcd(r, s, q)
    n, k = min((q//gcd(u-z*r, v-z*s, q), z) for z in range(m))
    result = Bits()
    for field in (a, b, k, m, n):
        result.add(field, 9)
    return result.value


class Encoder:
    def __init__(self):
        self.matrices = {}
        self.steps = []
        self.mask = 0
        self.cycles = []

    def put_matrix(self, data, A, B):
        i = self.matrices.setdefault(transform(A, B), len(self.matrices))
        data.add(i, 10)

    def dictionary(self):
        book = Bits()
        for d, *entries in self.matrices:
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
            require(weights[0] > 0 and depth <= 8, "path length or latest weight")
            width = max(weights).bit_length()
            data.add(width-1, 5)
            for weight in weights:
                data.add(weight, width)

    def jump(self, data, q, A, B):
        data.add(0, 4)
        self.put_matrix(data, A, B)
        data.add(project(q, B), 45)

    def proof(self, data, q, A, stream, depth=0):
        require(depth <= 3, "subdivision depth")
        op, args = read(next(stream))
        if op == "P":
            p, s = args
            data.add((2 if p == 2 else 5)+s, 4)
            for j in range(p):
                if s == p:
                    F = ((1, 0, 0), (0, 1, 0), (j, 0, p))
                else:
                    F = ((1, 0, 0), (j, p, s), (0, 0, 1))
                self.proof(data, q, mul(A, F), stream, depth+1)
        elif op == "G":
            data.add(1, 4)
            n = next(args)
            data.add(n, 4)
            for B in reversed([matrix(args) for _ in range(n)]):
                self.put_matrix(data, A, B)
            self.tree(data, args)
        elif op == "I":
            self.jump(data, q, A, matrix(args))
        else:
            raise ValueError(op)
        end(args)

    def eliminate(self, q, i, j, stream=None, jump=None):
        data = Bits()
        data.add(i//4, 7)
        data.add(j//2, 8)
        if jump is None:
            self.proof(data, q, cell(q, i, j), stream)
        else:
            self.jump(data, q, cell(q, i, j), jump)
        start = self.mask
        self.mask |= 1 << index(q, i, j)
        self.steps.append((q, data, start, self.mask))

    def run(self, stream):
        others = []
        for line in stream:
            op, args = read(line)
            if op == "C":
                steps = []
                for _ in range(next(args)):
                    tag, fields = read(next(stream))
                    require(tag == "J", "cycle jump")
                    steps.append(list(fields))
                tag, axis = read(next(stream))
                require(tag == "A", "axis")
                # The Lean cycle lemma eliminates the first vertex.
                # Use ordinary jumps in reverse to remove the other vertices.
                start = self.mask
                self.mask |= 1 << index(432, *steps[0][:2])
                self.cycles.append((start, steps, list(axis), self.mask))
                others.extend(reversed(steps[1:]))
            elif op == "B":
                for e in others:
                    self.eliminate(432, *e[:2], jump=matrix(iter(e[4:13])))
                others.clear()
                self.eliminate(*args, stream=stream)
            else:
                raise ValueError(op)
            end(args)
        require(not others, "unexpected certificate order")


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


def hop(d):
    B = matrix(iter(d[4:13]))
    R = matrix(iter(d[14:]))
    return bracket([d[2], d[3], matlit(R), d[13], matlit(B), project(432, B)])


def route(edges, T):
    D, C = T[0], T[0]+T[10]
    require(D % 2 == 0 and C % 2 == 1, "recurrence parity")
    X, Y = T[11:14], T[14:17]
    axis = bracket([D, C, bracket(X), bracket(dual(X)), bracket(Y), bracket(dual(Y))])
    hops = "[\n      " + ",\n      ".join(map(hop, edges)) + "]"
    return bracket([edges[0][0], edges[0][1], axis, hops])


def batches(steps, cap=24000):
    start, price = 0, 0
    for i, (q, data, mask, _) in enumerate(steps):
        cost = data.count+20
        if i and (steps[i-1][-1] != mask or q != steps[i-1][0] or price+cost > cap):
            yield steps[start:i]
            start, price = i, 0
        price += cost
    yield steps[start:]


LIMITS = "set_option maxRecDepth 16384 in\nset_option maxHeartbeats 12000000 in\n"


def generate(g):
    data = ["def book : ℕ := " + hex(g.dictionary())]
    cert = "(empty n)"
    last, k = 0, 0

    def step(mask, proof):
        nonlocal k, last, cert
        k += 1
        data.append(f"def mask{k} : ℕ := " + hex(mask))
        data.append(LIMITS + f"theorem stage{k} {{n : ℕ}} (bad : Failure n) : Valid n mask{k} :=\n  " + proof)
        cert = f"(stage{k} bad)"
        last = mask

    for batch in batches(g.steps):
        q = batch[0][0]
        if batch[0][2] != last:
            require(last == g.cycles[0][0], "mask before cycles")
            rows = ",\n  ".join(route(e, t) for _, e, t, _ in g.cycles)
            data.append("def loops : List Route := [\n  " + rows + "]\n")
            step(g.cycles[-1][3], f"routes_sound (R := loops) bad {cert} (by decide +kernel)")
        require(batch[0][2] == last, "mask before batch")
        buf = Bits()
        for _, b, _, _ in batch:
            buf.add(b.value, b.count)
        level = "(Or.inl rfl)" if q == 144 else "(Or.inr rfl)"
        proof = (f"batch_sound (book := book) (q := {q}) (k := {len(batch)})\n"
                 f"    (data := {hex(buf.value)})\n    bad {cert} {level} (by decide +kernel)")
        step(batch[-1][3], proof)
    data.append(LIMITS + "theorem certified : Impossible := by\n  intro n bad\n"
                f"  exact finish (bits := mask{k}) (by decide +kernel) {cert}")
    return "\n\n".join(data)


if __name__ == "__main__":
    encoder = Encoder()
    with (HERE / "certificate.txt").open() as stream:
        encoder.run(stream)
    computed = generate(encoder)
    source = (HERE / "Tables.lean").read_text()
    original = source[source.index("def book : ℕ"):source.index("\nend SevenMix.Both")].strip()
    require(original == computed, "data differ from the embedded Lean declarations")
    print(f"Matched {len(computed.encode())} bytes, {len(encoder.matrices)} rational matrices, "
          f"{len(encoder.steps)} eliminations and {len(encoder.cycles)} cycles.")
