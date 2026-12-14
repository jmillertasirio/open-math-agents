"""Regenerate the conic and paired-prime files for the A255916 parity proof.

Run this in an empty directory. The search considers all 820 pairs of
primes in [11,199] other than 23. At each pair delete labels until stable.
Keep a pair if its projection onto the two high directions is injective
on the remaining labels. An empty remainder is allowed.
"""

from collections import defaultdict
from functools import cache
from math import isqrt
from pathlib import Path
from generate import (
    K,
    axisSolve,
    bads,
    bez,
    code,
    dot,
    inverse,
    mat,
    matrixlist,
    move,
    mv,
    number,
    numbers,
    opposite,
    options,
    perfect,
    proj,
    reverseM,
    step3dir,
    table,
    trans,
    v as lean_vec,
    planeIndex,
)

PRIMES = [p for p in range(11, 200) if p != 23 and all(p % d for d in range(2, isqrt(p) + 1))]


@cache
def lines(p):
    # K(x,y,z)=0
    V = []
    sq = defaultdict(list)
    for z in range(p):
        sq[70 * z * z % p].append(z)
    for x, y in [(1, y) for y in range(p)] + [(0, 1)]:
        for z in sq[-(x * x + x * y + 9 * y * y) % p]:
            V.append((x, y, z))
    assert len(V) == p + 1
    return V


@cache
def entries(p):
    V = lines(p)
    U = {a: {} for a in bads}
    for v in V:
        (i,) = options(p, v)
        A = move(p, i)
        if not A:
            continue
        # If p divides K(x) then x is in the kernel.
        (z,) = [r for r in V if dot(opposite(A, p), r) % p == 0]
        for a in bads:
            b = trans(p, i, 3, a)
            if b in bads:
                U[a][v] = (b, z, A)
    return U


@cache
def transfer(p, M, x):
    return proj(mv(M, x), p)


def atlas(p):
    U = entries(p)
    S = sorted((a, x) for a in bads for x in U[a])
    key = {s: i for i, s in enumerate(S)}

    def flat(site):
        return site[1] + p * site[2]

    f = [len(S)] * (3 * p * p)
    for j, (a, x) in enumerate(S):
        i = 3 * flat(x) + a[2]
        assert f[i] == len(S)
        f[i] = j
    dest = [key[U[a][x][:2]] for a, x in S]
    ids = {flat(x): options(p, x)[0] for x in lines(p)}
    assert len(ids) == p + 1
    L = matrixlist(p)
    rejected = next(M for M in L if M[1][1] % 2 == 0)
    assert all(
        not M[1][2] % 2 and not M[0][2] % 2 and (not M[1][1] % 2 or not M[0][1] % 2) for M in L
    )
    rev = [reverseM(M, p) for M in L]

    def branch(vs):
        return table([mat(M) for M in vs])

    return f"""import Transport

/-! Conic moves and destination table at {p}. -/

namespace Oct.Shift.Lattice.Joint.U{p}

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def matrix (i : ℕ) : M := {branch(L)}

def inverse (i : ℕ) : M := {branch(rev)}

def index (v : V) : ℕ := {perfect(ids)} (v.y.toNat+{p}*v.z.toNat)

def atLine (v : V) := matrix (index v)

def data := makeIndex {p} {len(S)} {numbers([code(p, s) for s in S])}
  {numbers(f)} atLine {numbers(dest)}

def backAt (i : ℕ) := inverse (index (data.get i).v)

theorem blocked_here : forbidden {p} {mat(rejected)}=true := by decide +kernel

theorem cover : (plane {p}).all (on_conic {p} atLine data.sites)=true := by decide +kernel

theorem moves : (List.range data.n).all (fun i => entry {p} data (backAt i) i)=true := by
  decide +kernel

theorem ready {{d : ℕ}} (h : Eligible d) (e : ¬Equation d) (u : {p}∣d) :
    Sound {p} d data := by
  have b : Ram d {p} := ⟨h,e,by decide +kernel,by decide,by decide,u⟩
  exact sound (B:=backAt) b (conic_cover b blocked_here cover) moves

end Oct.Shift.Lattice.Joint.U{p}
"""


m3 = matrixlist(3)


def prepared(p, q):
    A = entries(p)
    B = entries(q)
    left = [sum(len(A[b]) for b in bads[:i]) for i in range(1, 4)]
    right = [sum(len(B[b]) for b in bads[:i]) for i in range(1, 4)]
    Z = [(a, x, y) for a in bads for x in sorted(A[a]) for y in sorted(B[a])]
    S = set(Z)
    out = {}
    T = {}
    for a, x, y in Z:
        c, z, M = A[a][x]
        e, u, N = B[a][y]
        s = (c, z, transfer(q, M, y))
        t = (e, transfer(p, N, x), u)
        T[a, x, y] = (
            s,
            t,
            [(H, [(k, transfer(p, H, x), transfer(q, H, y)) for k in K]) for H, K in step3dir(a)]
            if s in S and t in S
            else [],
        )
    step = 2
    while True:
        removed = []
        for a, x, y in S:
            s, t, L = T[a, x, y]
            res = None
            if s not in S:
                res = (0, inverse(mv(A[a][x][2], y), q, q))
            elif t not in S:
                res = (1, inverse(mv(B[a][y][2], x), p, p))
            else:
                for H, targets in L:
                    if all(w not in S for w in targets):
                        res = (
                            2 + m3.index(H),
                            inverse(mv(H, x), p, p) + p * inverse(mv(H, y), q, q),
                        )
                        break
            if res is not None:
                assert step < 32
                out[a, x, y] = step + 32 * (res[0] + 6 * res[1])
                removed.append((a, x, y))
        if not removed:
            break
        S.difference_update(removed)
        step += 1
    if len(S) != len({c[1:] for c in S}):
        return None
    nx, ny = left[-1], right[-1]
    R = sorted(S)
    W, H, J = axisSolve(R, p, q, False, paired=True)
    X = {c: i for i, c in enumerate(R)}
    owner = {number(p, x) + p**3 * number(q, y): i for i, (_, x, y) in enumerate(R)}
    pins = []
    for a, x, y in R:
        key = a, x, y
        u = W[key]
        i, j, r = J[key]

        def arrow(M, d, n):
            c = inverse(mv(M, x), p, p)
            t = inverse(mv(M, y), q, q)
            return f"path moves {m3.index(M)} {c} {t} {X[d]} {n}"

        assert K(u) <= 210000000000
        pins.append(
            lean_vec([lean_vec(u), lean_vec(bez(u)), arrow(*H[key][0], i), arrow(*H[key][1], j), r])
        )
    if not pins:
        pins = ["⟨V.zero,V.zero,path moves 0 0 0 0 0,path moves 0 0 0 0 0,0⟩"]
    count = [len(A[a]) * len(B[a]) for a in bads]
    assert sum(count) == len(Z)
    codes = [out.get(k, 0) for k in Z]
    raw = f"route {nx} {ny} {left[0]} {left[1]} {right[0]} {right[1]} {numbers(codes)}"

    # Bound the number of labels per individual kernel calculation.
    def split(c, k, name):
        goal = (
            f"theorem {name} : {c}.all (rowOK {p} {q} U{p}.data U{q}.data program hints)=true := "
        )
        if k * ny <= 4800:
            return goal + "by decide +kernel\n\n"
        h = k // 2
        return (
            split(f"({c}.take {h})", h, name + "L")
            + split(f"({c}.drop {h})", k - h, name + "R")
            + goal
            + f"split_all (L:={c}) {h} {name}L {name}R\n\n"
        )

    source = f"""namespace Oct.Shift.Lattice.Joint.K{p}Z{q}

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def moves (i : ℕ) : M := {table([mat(H) for H in m3])}

def program := decode {p} moves ({raw})

def hints : Hints := ⟨fun x y => {perfect(owner)} (number {p} x+{p**3}*number {q} y),
  fun i => {table(pins)}⟩

{split(f"(List.range U{p}.data.n)", nx, "verified")}theorem resolves {{d : ℕ}} (h : Eligible d) (c : {p}∣d) (t : {q}∣d) : Equation d := by
  by_contra e
  exact close (U{p}.ready h e c) (U{q}.ready h e t) (by decide) verified

end Oct.Shift.Lattice.Joint.K{p}Z{q}
"""
    return source, (len(Z), len(S), step, len(source), nx * ny)


def save(items, index):
    name = f"C{index:03}"
    s = (
        "import Joint\n"
        + "".join(f"import U{p}\n" for p in sorted({t for key in items for t in key}))
        + "\n"
    )
    for (p, q), (body, stats) in items.items():
        print(name, p, q, *stats, flush=True)
        s += body + "\n"
    Path(f"{name}.lean").write_text(s.rstrip() + "\n")


def main():
    if list(Path(".").glob("*.lean")):
        raise SystemExit("Run in a new empty directory.")
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    for p in PRIMES:
        Path(f"U{p}.lean").write_text(atlas(p))
        planeIndex.cache_clear()
    current = {}
    total = 0
    n = 0
    index = 1
    for q in PRIMES:
        for p in PRIMES:
            if p >= q:
                break
            entry = prepared(p, q)
            transfer.cache_clear()
            if entry is None:
                continue
            size = entry[1][0]
            if current and (total + size > 23000 or len(current) == 25):
                save(current, index)
                index += 1
                current = {}
                total = 0
            current[p, q] = entry
            total += size
            n += 1
    if current:
        save(current, index)
    assert (len(PRIMES), n, index) == (41, 615, 115)
    print(f"{len(PRIMES)} primes, {n} pairs in {index} files.")


if __name__ == "__main__":
    main()
