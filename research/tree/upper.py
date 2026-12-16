"""Regenerate the upper-bound certificates for the 100-billion prefix."""

from argparse import ArgumentParser
from math import prod
from pathlib import Path
import subprocess
import tempfile

from certificates import classify, leg
from examples import path, practical_in

HERE = Path(__file__).resolve().parent
N, T = 10**11, 100000004922
WIDTH = 15_000_000
PLAN = [
    (1024, 450, 14254, 800),
    (128, 400, 3604, 700),
    (32, 450, 1600, 700),
    (8, 460, 1800, 900),
    (1, 1226, 3680, 2500),
]


def table(folder, sanitize):
    """Search a short interval for candidate summands."""
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Wshadow", "-Werror"]
    if sanitize:
        flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    binary = folder / "Window"
    target = folder / "window"
    subprocess.run(["g++", *flags, HERE / "Window.cpp", "-o", binary], check=True)
    subprocess.run([binary, str(N), str(WIDTH), target], check=True)
    flags = target.read_bytes()
    if len(flags) != 2 * WIDTH or max(flags) > 1:
        raise ValueError("Malformed window")
    return flags[::2], flags[1::2]


def pack(xs):
    """Encode the checked factor layers from low to high byte."""
    value = 0
    for p, e in reversed(xs):
        if p in (2, 3) and 1 <= e < 32:
            value = (value << 8) + (p - 2) * 32 + e
        elif 5 <= p < 387 and p % 2 and e == 1:
            value = (value << 8) + 64 + (p - 5) // 2
        elif 0 < p < 65536 and 0 < e < 256:
            value = (value << 32) + (p << 16) + (e << 8)
        else:
            raise ValueError(f"Factor cannot be encoded: {p} to the power {e}")
    return value


def code(n):
    """Stop as soon as a single multiplier can finish the certificate."""
    t, fac = classify(n)
    if t:
        raise ValueError(f"No positive certificate for {n}")
    s, m = 1, 1
    for j, (p, e) in enumerate(fac):
        if m * (s + 1) >= n:
            return pack(fac[:j])
        s *= (p ** (e + 1) - 1) // (p - 1)
        m *= p**e
    return pack(fac)


def outer_rows(v):
    """One witness for each residue modulo 65536."""
    for r in range(65536):
        for j, ok in enumerate(v[r::65536]):
            if ok and j <= 222:
                c = code(N - 2 - 4 * (r + 65536 * j))
                if c.bit_length() <= 64:
                    yield j + (c << 8)
                    break
        else:
            raise ValueError(f"Missing outer residue {r}")


def fold_row(pairs, radix):
    data = 0
    for c in reversed(pairs):
        if not 0 <= c < radix:
            raise ValueError("Row digit does not fit")
        data = data * radix + c
    return data


def emit_row(idx, size, radix, pairs):
    start = idx * size
    bits = fold_row(pairs, radix)
    return f"""lemma row{idx} : Rows outer {start} {start + len(pairs)} :=
  scanned (show scan outer {radix} {len(pairs)} {start}
    {hex(bits)} = true by decide +kernel)
"""


def group(labels):
    if len(labels) == 1:
        return labels[0]
    k = len(labels) // 2
    return f"(Rows.join {group(labels[:k])} {group(labels[k:])})"


def outer(v):
    xs = list(outer_rows(v))
    size = 512
    chunks = [xs[i : i + size] for i in range(0, len(xs), size)]
    statements = "\n".join(
        emit_row(i, size, 1 << 72, row) for i, row in enumerate(chunks)
    )
    combined = group([f"row{i}" for i in range(len(chunks))])
    return f"""import Column

/- Generated finite checks of the residues in the outer interval. -/

namespace PracticalTree

namespace Cert

namespace Outer

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

{statements}
theorem rows : Rows outer 0 {len(xs)} :=
  {combined}

end Outer

end Cert

end PracticalTree
"""


def grid(u, v, M, U, a, L, limit):
    """For each residue greedily cover the remaining quotient positions."""
    mask = sum(x << i for i, x in enumerate(u[a : a + M * U : M]) if x)
    rows = []
    for r in range(M):
        options = [
            (mask << j, j)
            for j, ok in enumerate(v[r : r + M * min(limit, U) : M])
            if ok
        ]
        needed = (1 << U) - (1 << L)
        shifts = []
        while needed:
            count, neg = max(
                (((b & needed).bit_count(), -j) for b, j in options), default=(0, 0)
            )
            if not count:
                raise ValueError(f"Uncovered position in residue {r} mod {M}")
            shifts.append(-neg)
            needed &= ~(mask << -neg)
        rows.append(shifts)
    print(
        f"Modulus {M}, {mask.bit_count()} first summands, {sum(map(len, rows))} shifts"
    )
    return rows, mask


def proof(n):
    c = code(n)
    if not 0 < c < (1 << 128):
        raise ValueError(f"Invalid code for {n}")
    return c


def block(u, v, M, L, U, limit):
    a = (N // 4) % M
    upper = a + M * U
    rows, A = grid(u, v, M, U, a, L, limit)
    lenrow = max(map(len, rows))
    parts = []
    for i in range(0, U, 256):
        count = min(U - i, 256)
        values = [
            proof(N - 4 * (a + M * j)) if A >> j & 1 else 0 for j in range(i, i + count)
        ]
        bits = fold_row(values, 1 << 128)
        val = A & (((1 << count) - 1) << i)
        parts.append(f"""lemma part{len(parts)} : Marks {N} {a} {M} {hex(val)} :=
  marks (show readMask {N} {a} {M} {count} {i}
    {hex(bits)} = {hex(val)} by decide +kernel)
""")
    union = group([f"part{i}" for i in range(len(parts))]).replace(
        "Rows.join", "Marks.join"
    )
    data = [
        fold_row([j + (proof(N - 2 - 4 * (r + M * j)) << 16) for j in row], 1 << 144)
        for r, row in enumerate(rows)
    ]
    rhs = []
    radix = 1 << (144 * lenrow)
    size = 32
    for i in range(0, M, size):
        chunk = data[i : i + size]
        bits = fold_row(chunk, radix)
        rhs.append(f"""lemma row{len(rhs)} : Rows test {i} {i + len(chunk)} :=
  scanned (show scan test {radix} {len(chunk)} {i}
    {hex(bits)} = true by decide +kernel)
""")
    check = group([f"row{i}" for i in range(len(rhs))])
    return f"""namespace Mod{M}

def mask : ℕ := {hex(A)}

{chr(10).join(parts)}
lemma checked : Marks {N} {a} {M} mask :=
  Marks.change {union} (by decide +kernel)

abbrev test := line {N} {M} {L} {U} {lenrow} mask

{chr(10).join(rhs)}
lemma rows : Rows test 0 {M} :=
  {check}

theorem covered : Covered {N} {a + M * L} {upper} :=
  grid (by decide) checked rows

end Mod{M}
"""


def middle(u, v):
    return (
        """import Grid

/- Generated finite checks of the five middle intervals. -/

namespace PracticalTree

namespace Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

"""
        + "\n".join(block(u, v, *args) for args in PLAN)
        + """
end Cert

end PracticalTree
"""
    )


def endpoints(u, v):
    near = 1226
    ps = practical_in(N - 30000, T + 11000)
    route = {}
    stops = []
    data = []
    for k in range(near):
        x = N - 2 * k - 2
        a = next((a for a in range(k + 1) if u[a] and v[k - a]), -1)
        if a >= 0:
            c = proof(N - 4 * a)
            d = proof(N - 2 - 4 * (k - a))
            data.append(2 * (a + (c << 16) + (d << 144)))
        elif x not in ps:
            t, f = classify(x)
            if not t:
                raise ValueError(f"Expected negative at {x}")
            m = prod(p**e for p, e in f)
            data.append(2 * m + 1)
        else:
            xs = path(x, T, N - 30000, ps)
            if not xs:
                raise ValueError(f"Broken path at {x}")
            stops.append(x)
            for p, q in zip(xs, xs[1:]):
                route[p] = q
            data.append(0)
    print(f"Boundary has {len(stops)} exits and {len(route)} distinct steps")
    lines = [f"lemma to{T} : Visits {T} {T} := here _"]
    for p, q in sorted(route.items(), reverse=True):
        lines.append(f"""lemma to{p} : Visits {p} {T} :=
  visit_step (exact_step (show {leg(p, q)} = true by decide +kernel)) to{q}""")
    lines.append(
        f"""def stops : List ℕ := {stops}

lemma paths : ∀ p ∈ stops, Visits p {T} := by
  intro p hp
  simp only [stops,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with """
        + "|".join("rfl" for p in stops)
        + "\n"
        + "\n".join(f"  · exact to{p}" for p in stops)
    )
    radix = 1 << 273
    size = 128
    parts = []
    for i in range(0, near, size):
        batch = data[i : i + size]
        bits = fold_row(batch, radix)
        parts.append(f"""lemma row{len(parts)} : Rows (border {N} stops) {i} {i + len(batch)} :=
  scanned (show scan (border {N} stops) {radix} {len(batch)} {i}
    {hex(bits)} = true by decide +kernel)""")
    lines.extend(parts)
    lines.append(f"""theorem checked : Rows (border {N} stops) 0 {near} :=
  {group([f"row{i}" for i in range(len(parts))])}""")
    return (
        """import Border

/- Generated checks at the upper boundary. -/

namespace PracticalTree

namespace Cert

namespace Endpoints

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

"""
        + "\n\n".join(lines)
        + """

end Endpoints

end Cert

end PracticalTree
"""
    )


def run(output, sanitize):
    with tempfile.TemporaryDirectory(prefix="summands-") as tmp:
        u, v = table(Path(tmp), sanitize)
    if output:
        output.mkdir(exist_ok=True, parents=True)
    for name, source in (
        ("Outer", outer(v)),
        ("Middle", middle(u, v)),
        ("Endpoints", endpoints(u, v)),
    ):
        f = name + ".lean"
        if output:
            (output / f).write_text(source)
            print("Wrote", f)
        elif (HERE / f).read_text() != source:
            raise ValueError(f"Certificate mismatch in {f}")
        else:
            print(f"{f} reproduced exactly")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write regenerated Lean modules here")
    parser.add_argument(
        "--sanitize", action="store_true", help="instrument the candidate search"
    )
    args = parser.parse_args()
    run(args.out, args.sanitize)
