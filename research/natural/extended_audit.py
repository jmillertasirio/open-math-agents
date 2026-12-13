"""Replay every edge, including the second projective digit when used.

Run next to the Lean sources with Python 3.10 or newer. This uses only
the standard library. No generator, serialized search state or Lean
process is used.
"""
from ast import literal_eval
from collections import Counter
from decimal import Decimal
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import argparse
import re

from audit import (
    E, SYM, ZERO, add, check, check_orthogonal, conflict, dot, ev, line,
    matmul, mod, norm, reflect, row, rows, scale, tests_ok,
)

HERE = Path(__file__).resolve().parent
MASK = (1 << 24) - 1


def parse(text):
    return literal_eval(text.strip().replace("⟨", "(").replace("⟩", ")"))


def block(text, name):
    return text.split("def " + name + " : ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0].strip()


def collect(text, refs, label):
    groups = []
    for i, name in enumerate(refs[1:-1].split(",")):
        check(name == label+str(i), "group order")
        group = parse(block(text, name))
        check(len(groups) == i*32 and 0 < len(group) <= 32, "group length")
        groups.extend(group)
    return groups


def read(text):
    table = block(text, "atlas")
    names = re.search(r"\[group\d+(?:,group\d+)*\]", table).group()
    states = collect(text, names, "group")
    p, inv, back, residues, lines, inverses, _, roots = parse(table.replace(names, "[]"))
    frames = collect(text, block(text, "table"), "frames") if text.startswith("import Lifted") else []
    return p, inv, back, residues, lines, inverses, states, roots, frames


def projective(p, residues, lines, instructions):
    check(p > 3 and all(p % j for j in range(2, isqrt(p)+1)), "primality")
    values = {(-i*i) % p for i in range(1, p)}
    check(residues == sorted(values), "nonzero negative squares")
    check(len(set(lines)) == len(lines) == p*(p+1)//2, "line count")
    # Enumerate the whole affine space and independently normalize it.
    directions = {line(x, p) for x in product(range(p), repeat=3) if norm(x) % p in values}
    check(sorted(directions) == lines, "projective coverage")
    for i in range(p):
        inv, instructions = instructions % 64, instructions >> 6
        check(inv == (pow(i, -1, p) if i else 0), "modular inverse")
    check(instructions == 0, "excess inverse data")


def edges(p, states, moves, raw, code):
    result = []
    for w, r in raw:
        step = code & MASK
        code >>= 24
        a, j, factor = SYM[step % 4], (step >> 2) % 65536, step >> 18
        check(j < len(states), "edge index")
        t, v = states[j][:2]
        check(mod(ev(a, w), 3) == t, "wrong mod 3")
        check(mod(ev(a, r), p) == mod(scale(v, factor), p), "wrong projective edge")
        result.append((j, matmul(a, moves)))
    check(code == 0, "excess edge data")
    return result


def decode(data, lifted=False):
    rank, lane = data % 256, (data >> 8) % 4
    check(0 < rank, "rank")
    if rank < 255 or lifted:
        return rank, lane, None, data >> 10
    axis = tuple((data >> (10+18*t)) % 262144 - 131072 for t in range(3))
    return rank, lane, axis, data >> 64


def partition(clauses, tree, counts, ranks, lifted):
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
            k, lane, axis, code = decode(data, lifted)
            cells.append((k, lane, axis, strict, code))
            ranks[k] += 1

    visit(0, [], 0)
    check(len(cells) == len(distant), "unread leaves")
    check(len(read) == (bits.bit_length()+31)//32, "unread nodes")
    return cells


def cross(v, u):
    a, b, c = v
    x, y, z = u
    return b*z-c*y, c*x-a*z, a*y-b*x


def probe(m, r, p):
    for e in E:
        f = row(cross(e, r), m)
        if mod(f, p) != ZERO:
            return f
    raise ValueError("no independent probe")


def check_axis(axis, state):
    w, _, g, h = state[:4]
    check(0 < norm(axis) <= 12000000002 and gcd(*axis) == 1, "axis length or content")
    check(mod(axis, 3) == w, "axis orientation")
    check(dot(cross(g, h), axis) % 3 != 0, "singular frame")


def audit(tests, data):
    p, inv, back, residues, lines, proj, states, roots, frames = data
    check(inv*p % 3 == 1 and back*3 % p == 1, "inverses")
    projective(p, residues, lines, proj)
    for a in SYM:
        check_orthogonal(a, 1)
    check(len(roots) == 27, "residues modulo three")
    seen = set()
    for w, code in zip(product(range(3), repeat=3), roots):
        if norm(w) % 3 != 2:
            check(code == 0, "invalid root")
            continue
        seen.update(j for j, _ in edges(p, states, E, product([w], lines), code))
    check(len(seen) == len(states), "unreached state")

    @lru_cache(None)
    def preimages(m):
        return [v for v in lines if mod(row(v, m), p) == ZERO]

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
            dest = [(t, v) for v in preimages(m)]
            check(len(dest) == p, "inverse image count")
            arcs.append(edges(p, states, m, dest, code))
        graph.append(arcs)
        cells.append(partition(fs, tree, counts, ranks, bool(frames)))

    @lru_cache(maxsize=65536)
    def agree(m, u, v):
        return (mod(cross(ev(m, u), v), p*p) == ZERO
                and mod(cross(row(v, m), u), p*p) == ZERO)

    def outgoing(i, lane):
        for t, m in graph[i][lane]:
            for k, _, target, right, code in cells[t]:
                yield t, m, k, target, right, code

    def follow(i, left, rank, lane, axis, code, u=None):
        if axis is not None:
            check_axis(axis, states[i])

        def compare(m, k, target, right, w):
            if k < rank:
                return w
            word, w = w & MASK, w >> 24
            if axis and ev(m, axis) in (scale(target, 3), scale(target, -3)):
                check(word == 0, "alignment marker")
                counts["aligned"] += 1
            else:
                conflict(left+[row(x, m) for x in right], word)
                counts["lift" if u else "transitions"] += 1
            return w

        for j in ([0, 1] if axis else [lane]):
            for _, m, k, target, right, pos in outgoing(i, j):
                if u is None:
                    code = compare(m, k, target, right, code)
                elif k == 255:
                    for v, step in frames[pos][4]:
                        b, _, a, _ = decode(step)
                        if b >= rank and agree(m, u, v):
                            code = compare(m, b, a, right, code)
        check(code == 0, "unused descent data")

    used = set()
    for i, local in enumerate(cells):
        for rank, lane, axis, rs, code in local:
            if not frames or rank < 255:
                follow(i, rs, rank, lane, axis, code)
                continue
            check(code < len(frames) and code not in used, "frame index")
            used.add(code)
            f, g, a, b, marks = frames[code]
            if not f and not g:
                check(a == b == 0 and len(marks) == 1 and marks[0][0] == ZERO, "unrestricted mark")
                k, j, ax, bits = decode(marks[0][1])
                check(ax is not None, "unrestricted axis")
                counts["axis"] += 1
                follow(i, rs, k, j, ax, bits, ZERO)
                continue
            for j, target, packing in [(2, f, a), (3, g, b)]:
                for t, m, k, _, right, _ in outgoing(i, j):
                    if k < 255:
                        continue
                    word, packing = packing & MASK, packing >> 24
                    if probe(m, states[t][1], p) not in target:
                        conflict(rs+[row(x, m) for x in right], word)
                        counts["probe"] += 1
                    else:
                        check(word == 0, "nonzero probe marker")
                check(packing == 0, "unused probe data")
            check([v for v, _ in marks] == sorted({cross(x, y) for x in f for y in g}), "missing lifts")
            for v, w in marks:
                check(line(v, p) == states[i][1], "lift of wrong point")
                rank2, lane2, axis2, code2 = decode(w)
                counts["axis" if axis2 else "refine"] += 1
                follow(i, rs, rank2, lane2, axis2, code2, v)
    check(len(used) == len(frames), "unexamined frame")
    return len(states), counts, ranks


def damage(data):
    def replace(index, x):
        a = list(data)
        a[index] = x
        return tuple(a)

    p, _, _, residues, lines, inv, states, roots, frames = data
    yield replace(1, 0)
    yield replace(2, 0)
    yield replace(3, residues[1:])
    yield replace(4, lines[::-1])
    yield replace(5, inv ^ 64)
    yield replace(7, [1] + roots[1:])
    j = next(i for i, x in enumerate(roots) if x)
    yield replace(7, roots[:j] + [roots[j] ^ (1 << 18)] + roots[j+1:])
    for idx in range(7, 11):
        t = list(states[0])
        t[idx] ^= (1 << 18)
        yield replace(6, [tuple(t)]+states[1:])
    t = list(states[0])
    bits, cuts, leaves = t[6]
    t[6] = (bits ^ 1, cuts, leaves)
    yield replace(6, [tuple(t)]+states[1:])
    if frames:
        a, b, x, y, z = frames[0]
        yield replace(8, [(a, b, x, y, z[:-1])] + frames[1:])
        yield replace(8, [(a, b, x | (1 << (x.bit_length()+48)), y, z)] + frames[1:])
        yield replace(8, [(a, b, x, y, [(z[0][0], 0)]+z[1:])] + frames[1:])


def count(ps):
    m, remaining = 1, 1
    for p in [5, 7]+ps:
        check(gcd(m, p) == 1, "coprimality")
        ss = {(-i*i) % p for i in range(1, p)}
        remaining *= sum((12*n+2) % p not in ss for n in range(p))
        m *= p
    pct = Decimal(100*(m-remaining))/m
    print(f"Covered {m-remaining:,} of {m:,} ({pct:.12f}%). Remaining {remaining:,}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*")
    parser.add_argument("--mutate", action="store_true", help="also check deliberately damaged data")
    args = parser.parse_args()
    core = (HERE / "OrbitCore.lean").read_text()
    tests = parse(block(core, "tests"))
    tests_ok(tests)
    primes = args.primes or sorted(int(f.stem[5:]) for f in HERE.glob("Prime[0-9]*.lean"))
    for prime in primes:
        text = (HERE / f"Prime{prime}.lean").read_text()
        data = read(text)
        check(data[0] == prime, "wrong prime")
        n, counts, ranks = audit(tests, data)
        print(f"{prime}: {n} states, {sum(ranks.values())} nonlocal leaves, {ranks[255]} active")
        print("Witnesses", sorted(counts.items()), flush=True)
        if args.mutate:
            rejected = 0
            for broken in damage(data):
                try:
                    audit(tests, broken)
                except ValueError:
                    rejected += 1
                    continue
                raise ValueError(f"Undetected mutation after {rejected} rejections")
            print(f"Rejected {rejected} mutations.", flush=True)
    count(primes)
