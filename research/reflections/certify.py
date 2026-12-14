"""Recover the forbidden words and their positive dependence certificates.

Projective points are primitive rays. A cone is stored in the current
coordinates as the cyclic list of extreme rays of its closure. Intersect
it with each successive strict half-space by cutting edges. Only deletion
of a word needs a certificate, so the correctness of this geometric search
is not required to trust the Lean result.
"""

from argparse import ArgumentParser
from collections import Counter
from math import gcd
from pathlib import Path
import textwrap


def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def add(a, b, i=1, j=1):
    return tuple(i * x + j * y for x, y in zip(a, b))


def primitive(a):
    u = gcd(*a)
    assert u > 0
    return tuple(x // u for x in a)


def cycle(p, j):
    return p[-j:] + p[:-j]


def step(p, j):
    s = 2 * sum(p)
    a, b, c = cycle(tuple(3 * x - s for x in p), j)
    return (a, b, -c)


def cut(S, n):
    if not S:
        return []
    H = [dot(p, n) for p in S]
    if max(H) <= 0:
        return []
    if min(H) >= 0:
        return S
    T = []
    for i, (p, h) in enumerate(zip(S, H)):
        k = H[i - 1]
        if h * k < 0:
            T.append(primitive(add(S[i - 1], p, abs(h), abs(k))))
        if h >= 0:
            T.append(p)
    return T


rays = [
    [(1, 0, 0), (1, -1, 1), (0, -1, 0), (1, -1, -1)],
    [(0, 1, 0), (1, 1, 1), (1, 1, -1)],
    [(-1, 0, 0), (-1, -1, 1), (-1, -1, -1)],
]
forms = [
    [(1, 0, 1), (1, 0, -1), (0, -1, 1), (0, -1, -1)],
    [(-1, 1, 0), (1, 0, 1), (1, 0, -1)],
    [(-1, 1, 0), (0, -1, 1), (0, -1, -1)],
]


def advance(S, e, a):
    T = [primitive(step(p, (a - e) % 3)) for p in S]
    for h in forms[a]:
        T = cut(T, h)
    return T


def init(m):
    """Extend live words whose suffix still occurs. Save all other minimal failures."""
    D = {(i,): r for i, r in enumerate(rays)}
    miss = []
    sis = []
    rows = [3]
    for k in range(1, m + 1):
        A = {}
        bad = []
        for w, S in D.items():
            for i in range(3):
                t = w + (i,)
                if t[1:] not in D:
                    continue
                T = advance(S, w[-1], i)
                if T:
                    A[t] = T
                else:
                    bad.append(t)
        miss.extend(bad)
        D = A
        rows.append(len(D))
        sis.append((len(bad), len(miss)))
    return rows, miss, sis


IDENTITY = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def rows(w):
    T = IDENTITY
    R = []
    for k, e in enumerate(w):
        if k:
            T = tuple(step(c, (e - w[k - 1]) % 3) for c in T)
        R = [tuple(dot(c, v) for c in T) for v in forms[e]] + R
    return R


def dual(R):
    """Eliminate two variables and certify infeasibility of the open cone."""
    # Eliminate the two coordinates perpendicular to the first row.
    a = R[0]
    u = cross(a, IDENTITY[0])
    if not any(u):
        u = cross(a, IDENTITY[1])
    v = cross(a, u)
    p = []
    q = []
    L = []
    for i, r in enumerate(R):
        j = dot(r, u)
        k = dot(r, v)
        s = dot(r, a)
        if j:
            (p if j > 0 else q).append((abs(j), k, s, i))
        else:
            L.append((k, s, {i: 1}))
    for j, k, s, i in p:
        for h, g, z, m in q:
            L.append((h * k + j * g, h * s + j * z, {i: h, m: j}))
    lo = hi = None
    for row in L:
        k, s, B = row
        if not k:
            if s <= 0:
                return close(R, B)
        elif k > 0:
            if lo is None or s * lo[0] < lo[1] * k:
                lo = row
        elif hi is None or s * hi[0] > hi[1] * k:
            hi = row
        if lo and hi and lo[1] * (-hi[0]) + hi[1] * lo[0] <= 0:
            C = Counter({i: -hi[0] * w for i, w in lo[2].items()})
            C.update({i: lo[0] * w for i, w in hi[2].items()})
            return close(R, C)
    raise ValueError("empty cone needed")


def close(R, B):
    """Use the first row to cancel the remaining component, then compress."""
    h = dot(R[0], R[0])
    k = sum(dot(R[0], R[i]) * w for i, w in B.items())
    D = Counter({i: h * w for i, w in B.items()})
    D[0] -= k
    g = gcd(*D.values())
    assert all(d >= 0 for d in D.values())
    assert all(sum(d * R[i][j] for i, d in D.items()) == 0 for j in range(3))
    return [i + 256 * (d // g - 1) for i, d in sorted(D.items()) if d]


def tree(W):
    A = {}
    for w in W:
        cur = A
        for x in w[:-1]:
            cur = cur.setdefault(x, {})
        cur[w[-1]] = dual(rows(w))
    return A


def leaves(A):
    if not A:
        return "o"
    if isinstance(A, list):
        return "(f [" + ",".join(map(str, A)) + "])"
    return "(b " + " ".join(leaves(A.get(i)) for i in range(3)) + ")"


def rejection(T, w):
    for x in w:
        T = T.get(x)
        if not T:
            return False
        if isinstance(T, list):
            return True
    return False


def tally(T, m):
    words = [()]
    out = [1]
    for i in range(m):
        words = [
            (e,) + w for w in words for e in range(3) if not rejection(T, (e,) + w)
        ]
        out.append(len(words))
    return out


def render(T):
    # The long lines in the certificate are data. Allow breaks after commas.
    grouped = leaves(T).replace(",", ", ")
    body = textwrap.fill(
        grouped,
        width=107,
        initial_indent="  ",
        subsequent_indent="    ",
        break_long_words=False,
    )
    return """import Tally

/-!
# Certificates for the 594 forbidden prefixes

Generated by certify.py and checked by the kernel. At an internal
node the three subtrees are for the next mark 0, 1 and 2.
-/

namespace TriCount

open Exclusions

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 16384 in
def rules : Exclusions :=
@BODY

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 16384 in
theorem approved : valid rules=true := by decide +kernel

end TriCount
""".replace("@BODY", body)


def collect(T, n, w):
    """Track counts by the last three marks. One chunk fits a Lean kernel check."""
    if rejection(T, w):
        return 0
    if n == 0:
        return 1
    return 1 + (sum(collect(T, n - 1, (i,) + w) for i in range(3)) << 64)


def certificates(T):
    proof = []

    def emit(w):
        k = 39 - len(w)
        name = "suffix" + "".join(map(str, w))
        if rejection(T, w) or len(w) == 3:
            val = collect(T, k, w)
            reason = "by decide +kernel"
        else:
            children = [emit((i,) + w) for i in range(3)]
            val = 1 + (sum(t[0] for t in children) << 64)
            reason = (
                "branch "
                + " ".join(t[1] for t in children)
                + " (by decide +kernel) (by decide +kernel)"
            )
        if w:
            seq = "[" + ",".join(map(str, w)) + "]"
            proof.append(
                f"  have {name} : collect rules {k} {seq}=\n      {hex(val)} :=\n    {reason}\n"
            )
        else:
            proof.append("  exact " + reason)
        return val, name

    value, _ = emit(())
    return (
        f"""import Packed
import Rules

/-!
# Verified numbers of words for the reflection walk

One traversal counts admissible words for all lengths up to 39.
Split at short suffixes to limit the memory needed for each check.
The inequality in each conclusion is all the argument needs.
-/

namespace TriCount

theorem branch {{T : Exclusions}} {{k x y z u : ℕ}} {{w : List ℕ}}
    (a : collect T k (0::w)=x) (b : collect T k (1::w)=y) (c : collect T k (2::w)=z)
    (e : reject T w=false) (h : 1+base*(x+y+z)=u) : collect T (k+1) w=u := by
  rw [collect,e]
  simp only [Bool.false_eq_true,↓reduceIte,a,b,c,h]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 32768 in
theorem packed_count : collect rules 39 []=
    {hex(value)} := by
"""
        + "".join(proof)
        + "\n"
    )


def counts(T, vals):
    out = certificates(T)
    for n in [10, *range(21, 40, 2)]:
        out += f"""
theorem count{n} : Bound {n} {vals[n]} :=
  extract approved packed_count (by decide) (by decide) (by decide +kernel)
"""
    return out + "\nend TriCount\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="Write both Lean files to this directory instead of checking for exact agreement.",
    )
    target = parser.parse_args().out
    vals, F, _ = init(38)
    print(f"{len(F)} forbidden words, longest has length {max(map(len, F))}.")
    T = tree(F)
    nums = tally(T, 39)
    if [1] + vals != nums:
        raise ValueError("Tally mismatch")
    output = {"Rules.lean": render(T), "Counts.lean": counts(T, nums)}
    for name, s in output.items():
        if target is not None:
            target.mkdir(parents=True, exist_ok=True)
            (target / name).write_text(s)
            print("Wrote", target / name)
        else:
            if s.encode() != Path(__file__).with_name(name).read_bytes():
                raise ValueError(f"Version mismatch in {name}.")
            print("Reproduced", name)
    print("Counts by length, including zero:", nums)


if __name__ == "__main__":
    main()
