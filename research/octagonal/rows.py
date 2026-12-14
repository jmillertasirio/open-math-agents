"""Produce the congruence tables and case splits for the finite parity check."""

from math import prod
from pathlib import Path

P = [
    11,
    13,
    17,
    19,
    23,
    29,
    31,
    37,
    41,
    43,
    47,
    53,
    59,
    61,
    67,
    71,
    73,
    79,
    83,
    89,
    97,
    101,
    103,
    107,
    109,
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
W = prod(P[:5]) * 210
LIMIT = W * (1 << 20)
RESIDUES = [1, 79, 109, 121, 151, 169]


def roots(p, s):
    return {(-x * x * pow(2 * s, -1, p)) % p: x for x in range(1, p)}


def row(p, s):
    d = roots(p, s)
    b = sum(1 << j for j in range(p) if j not in d)
    data = sum(x << (8 * j) for j, x in d.items())
    k = 0
    while s > 1 and (p << k) < (1 << 20) + p:
        k += 1
    return f"⟨{p},{pow(s, -1, p)},{k},{hex(b)},{hex(data)}⟩"


def tables():
    result = ""
    for name, l, s in [("front", P[:3], 1), ("middle", P[3:5], 1), ("back", P[5:], W)]:
        result += (
            f"def {name} : List Row :=\n  ["
            + ",\n   ".join(row(p, s) for p in l)
            + "]\n\n"
        )
    return result


def start_points(b):
    D = [b]
    m = 210
    for p in P[:3]:
        d = roots(p, 1)
        D = [v + i * m for v in D for i in range(p) if (v + i * m) % p not in d]
        m *= p
    assert m == 510510 and len(D) == 378
    return D


def file(b, number=None):
    D = start_points(b)
    s = f"""import Bands

/-! Finite sieve for eligible integers congruent to {b} modulo 210. -/

namespace Oct.Shift.Sweep.B{b}

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 {b} =
    [{",".join(map(str, D))}] := by decide +kernel

"""
    proofs = []
    for a in D[:number]:
        s += f"theorem scan{a} : batch {a} = true := by decide +kernel\n"
        proofs.append(f"scan{a}")
    if number is None:
        s += f"\ntheorem checked : complete {b} = true := by\n  unfold complete\n  rw [expand]\n  exact "
        for i, t in enumerate(proofs):
            if i and i % 4 == 0:
                s += "\n    "
            s += "cons " + t + " ("
        s += "by rfl" + ")" * len(proofs) + "\n"
    return s + f"\nend Oct.Shift.Sweep.B{b}\n"


if __name__ == "__main__":
    for b in RESIDUES:
        Path(f"B{b}.lean").write_text(file(b))
