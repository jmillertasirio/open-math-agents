"""Independent audit of the simultaneous prime divisors in A255916.

Read the matrices and terminal directions from the public Lean sources.
Compute every isotropic line, delete impossible sites with a work queue,
and compare the result with the recorded sites, without needing the
rank strategy, perfect hashes, matrix enumeration or axis search.
"""

import argparse
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from audit import (
    BASIS,
    LOW,
    MATRIX,
    PRIMES,
    V,
    act,
    cross,
    definition,
    dot,
    line,
    normal,
    parity_image,
    projective_plane,
    quad,
    require,
    rotations,
    scale,
)

HERE = Path(__file__).resolve().parent
P = [p for p in PRIMES if p != 23]
PATH = r"path moves (\d+) (\d+) (\d+) (\d+) (\d+)"
PIN = re.compile("⟨" + ",".join([V, V, PATH, PATH]) + r",(-?\d+)⟩")
NAME = r"Oct\.Shift\.Lattice\.Joint\.K(\d+)Z(\d+)"


def unpack(text, size):
    width = int(re.search(r"atBits (\d+)", text)[1])
    chunks = [int(t, 16) for t in re.findall("0x[0-9a-f]+", text)]
    require(
        len(chunks) == (size + 127) // 128
        and all(s.bit_length() <= 128 * width for s in chunks),
        "Word count",
    )
    mask = (1 << width) - 1
    return [(chunks[i // 128] >> (i % 128 * width)) & mask for i in range(size)]


def conic(p, text):
    matrices = rotations(text, "matrix", p)
    inverses = rotations(text.replace("def inverse ", "def inverseP "), "inverseP", p)
    roots = [r for r in projective_plane(p) if quad(r) % p == 0]
    require(len(roots) == p + 1, f"Conic size at {p}")
    rows = [{} for _ in LOW]
    used = set()
    for A, B in zip(matrices, inverses):
        require(
            all(act(B, act(A, u)) == scale(p * p, u) for u in BASIS), f"Inverse at {p}"
        )
        # Find the tangent point directly from the congruences for each row.
        (x,) = [v for v in roots if all(z % p == 0 for z in act(A, v))]
        (y,) = [v for v in roots if all(z % p == 0 for z in act(B, v))]
        require(x not in used, f"Repeated tangent at {p}")
        used.add(x)
        for k, r in enumerate(rows):
            j = parity_image(A, k)
            if j is not None:
                r[x] = (j, y, A)
    require(
        len(used) == p + 1 and any(A[1][1] % 2 == 0 for A in matrices),
        f"Coverage at {p}",
    )
    sites = [(k, x) for k, row in enumerate(rows) for x in sorted(row)]
    data = definition(text, "data")
    mod, n = map(int, re.search(r"makeIndex (\d+) (\d+)", data).groups())
    require((mod, n) == (p, len(sites)), f"Site count at {p}")
    encoded = [k + 3 * (x + p * (y + p * z)) for k, (x, y, z) in sites]
    require(unpack(data, n) == encoded, f"Site coordinates at {p}")
    for k, x in sites:
        i, y, _ = rows[k][x]
        require(y in rows[i], f"Image absent at {p}")
    return rows


def low_moves(text):
    moves = rotations(text, "moves", 3)
    active = [[A for A in moves if not dot(line(A, 3), r) % 3] for r in LOW]
    require(all(len(ms) == 2 for ms in active), "Moves at 3")
    return moves, active


def survivors(p, q, left, right, active):
    """A site needs both transported sites and at each low move a surviving projection."""

    @lru_cache(maxsize=None)
    def shift(A, x, m):
        return normal(act(A, x), m, m)

    sites = [
        (k, x, y) for k in range(3) for x in sorted(left[k]) for y in sorted(right[k])
    ]
    live = set(sites)
    pending = deque()
    incoming = defaultdict(list)
    tags = defaultdict(int)
    for point in sites:
        k, x, y = point
        tags[x, y] += 1
        a, h, M = left[k][x]
        b, t, N = right[k][y]
        u = (a, h, shift(M, y, q))
        v = (b, shift(N, x, p), t)
        if u not in live or v not in live:
            pending.append(point)
            continue
        incoming[u].append(point)
        incoming[v].append(point)
        for A in active[k]:
            z = (shift(A, x, p), shift(A, y, q))
            incoming[z].append(point)
    for z in list(incoming):
        if len(z) == 2 and not tags[z]:
            pending.extend(incoming.pop(z))
    while pending:
        point = pending.popleft()
        if point not in live:
            continue
        live.remove(point)
        pending.extend(incoming.pop(point, ()))
        z = point[1:]
        tags[z] -= 1
        if tags[z] == 0:
            pending.extend(incoming.pop(z, ()))
    shift.cache_clear()
    return sites, live


def audit_pair(text, p, q, sites, live, moves):
    words = unpack(definition(text, "program"), len(sites))
    require(
        {s for s, a in zip(sites, words) if a % 32 == 0} == live,
        f"Surviving labels at {p},{q}",
    )
    ordered = sorted(live)
    pins = [tuple(map(int, s)) for s in PIN.findall(text)]
    require(len(pins) == len(ordered), f"Axis count at {p},{q}")
    norms = []
    for (k, x, y), pin in zip(ordered, pins):
        u = pin[:3]
        require(gcd(*u) == 1 and dot(u, pin[3:6]) == 1, "Axis is not primitive")
        n = quad(u)
        require(0 < n <= 210_000_000_000, "Axis exceeds bound")
        norms.append(n)
        forms = []
        for i in (6, 11):
            a, r, s, j, t = pin[i : i + 5]
            A = moves[a]
            require(all(z % 3 == 0 for z in act(A, LOW[k])), "Move at 3")
            _, v, w = ordered[j]
            for source, target, m, f in [(x, v, p, r), (y, w, q, s)]:
                require(
                    f % m and tuple(f * z % m for z in act(A, source)) == target,
                    "Projected move",
                )
            z = pins[j][:3]
            require(
                act(A, u) in (scale(3, z), scale(-3, z)), "Wrong axis at destination"
            )
            forms.append(act(tuple(zip(*A)), cross(z, BASIS[t])))
        require(
            pin[-1] % 3 and cross(*forms) == scale(pin[-1], u), "Cross product on axis"
        )
    return norms


def sources():
    groups = {}
    for name in sorted(HERE.glob("C[0-9][0-9][0-9].lean")):
        text = name.read_text()
        for a, b, part in re.findall(
            r"namespace " + NAME + r"\n(.*?)\nend Oct\.Shift\.Lattice\.Joint\.",
            text,
            re.S,
        ):
            key = int(a), int(b)
            require(key not in groups, f"Repeated pair {key}")
            groups[key] = part
    require(len(groups) == 615, "Pair count")
    return groups


def count(groups):
    """Enumerate independent sets of zero primes. Each complementary entry has (p-1)/2 choices."""
    text = (HERE / "Signatures.lean").read_text()
    rows = re.findall(r"\((\d+),\[([0-9,]*)\]\)", text)
    parsed = {int(p): [int(k) for k in qs.split(",") if k] for p, qs in rows}
    require(list(parsed) == PRIMES and len(rows) == len(PRIMES), "Sieve primes")
    expected = {p: [q for q in PRIMES if (p, q) in groups] for p in PRIMES}
    require(parsed == expected, "Sieve rows")
    edges = re.findall(
        r"Lattice\.Joint\.K(\d+)Z(\d+)\.resolves", (HERE / "Columns.lean").read_text()
    )
    require(
        [(int(a), int(b)) for a, b in edges] == sorted(groups), "Pair theorem indexing"
    )
    neighbors = {p: {q for q in P if (min(p, q), max(p, q)) in groups} for p in P}
    leaves = 0

    def explore(allowed, choices, lifted):
        nonlocal leaves
        leaves += 1
        subtotal = choices
        square = lifted
        while allowed:
            p = allowed.pop()
            # Changing a nonzero nonsquare to a zero at p changes
            # (p-1)/2 to 1 and its p lifts to (p-1) lifts.
            sub, sub2 = explore(
                allowed - neighbors[p], choices // ((p - 1) // 2), lifted // p * 2
            )
            subtotal += sub
            square += sub2
        return subtotal, square

    modulus = prod(PRIMES)
    cold = prod((p - 1) // 2 for p in PRIMES)
    remaining, second = explore(set(P), cold, modulus * cold)
    require(
        int(definition(text, "remaining").split(":=")[1]) == remaining,
        "Omitted classes",
    )
    require(str(modulus - remaining) in text, "Covered classes")
    text2 = (HERE / "FactorCount.lean").read_text()
    for name, expected in [("omitted", second), ("covered", modulus**2 - second)]:
        n = re.search(r"def " + name + r" : ℕ :=\s*(\d+)", text2)
        require(n and int(n[1]) == expected, "Classes at prime squares")
    print(
        f"{leaves} allowed sets of zero primes, {remaining}/{modulus} classes omitted."
    )
    print(f"After excluding prime squares, {second}/{modulus**2} classes omitted.")


def mutations(groups, moves, active, data):
    """Check failures on the first pair without editing any source files."""
    first = (HERE / "U11.lean").read_text()
    pair = groups[11, 13]
    sites, live = survivors(11, 13, data[11], data[13], active)
    total = 0

    def reject(check, source, changed, reason):
        nonlocal total
        require(changed != source, "No change to the certificate")
        try:
            check(changed)
        except ValueError as error:
            require(reason in str(error), f"Wrong rejection: {error}")
        else:
            raise ValueError(f"Mutation accepted: {reason}")
        total += 1

    def chart(text):
        return conic(11, text)

    def kernel(text):
        return audit_pair(text, 11, 13, sites, live, moves)

    def repeat(text, name):
        form = definition(text, name)
        a, b = list(MATRIX.finditer(form))[:2]
        return text.replace(form, form[: b.start()] + a[0] + form[b.end() :])

    reject(chart, first, first.replace("5,-18,60", "5,-17,60", 1), "Gram identity")
    broken = repeat(first, "inverse")
    reject(chart, first, broken, "Inverse at 11")
    reject(chart, first, repeat(broken, "matrix"), "Repeated tangent")
    reject(
        chart, first, first.replace("makeIndex 11 17", "makeIndex 11 16"), "Site count"
    )
    reject(chart, first, first.replace("afad4c", "afad4d"), "Site coordinates")
    reject(low_moves, pair, pair.replace("1,-8,0", "1,-7,0", 1), "Gram identity")
    prog = definition(pair, "program")
    a = re.search("0x[0-9a-f]+", prog)
    i = next(i for i, s in enumerate(sites) if s in live)
    width = int(re.search(r"atBits (\d+)", prog)[1])
    flip = int(a[0], 16) ^ (1 << (width * i))
    reject(kernel, pair, pair.replace(a[0], hex(flip), 1), "Surviving labels")
    reject(kernel, pair, pair.replace(prog, prog.replace(a[0], "0")), "Word count")
    axis = PIN.search(pair)[0]
    reject(kernel, pair, pair.replace(axis, "", 1), "Axis count")
    for before, after, reason in [
        ("⟨2,3,0⟩", "⟨4,6,0⟩", "Axis is not primitive"),
        ("⟨-1,1,0⟩", "⟨1,1,0⟩", "Axis is not primitive"),
        ("⟨2,3,0⟩", "⟨2,3,100000⟩", "Axis exceeds bound"),
        ("⟨2,3,0⟩", "⟨2,3,1⟩", "Wrong axis at destination"),
        ("moves 2 4 11", "moves 0 4 11", "Move at 3"),
        ("moves 2 4 11", "moves 2 3 11", "Projected move"),
        ("moves 2 4 11", "moves 2 4 10", "Projected move"),
        ("-16⟩", "-15⟩", "Cross product"),
        ("-16⟩", "-17⟩", "Cross product"),
    ]:
        reject(
            kernel, pair, pair.replace(axis, axis.replace(before, after, 1), 1), reason
        )
    print(f"Rejected {total} altered certificates for the expected reasons.")


def run(check_bad=False):
    groups = sources()
    count(groups)
    data = {p: conic(p, (HERE / f"U{p}.lean").read_text()) for p in P}
    moves, active = low_moves(groups[11, 13])
    if check_bad:
        mutations(groups, moves, active, data)
    n = other = clear = 0
    all_norms = []
    for p, q in combinations(P, 2):
        sites, live = survivors(p, q, data[p], data[q], active)
        single = len(live) == len({(x, y) for _, x, y in live})
        require(single == ((p, q) in groups), f"Choice of primes at {p},{q}")
        if not single:
            other += 1
            continue
        n += len(sites)
        if not live:
            clear += 1
        text = groups[p, q]
        require(rotations(text, "moves", 3) == moves, "Different low matrices")
        all_norms.extend(audit_pair(text, p, q, sites, live, moves))
    print(
        f"{len(groups)} verified pairs, {clear} empty, {other} ambiguous. "
        f"{n:,} sites, {len(all_norms):,} directions, {len(set(all_norms))} distinct norms. "
        f"Maximum {max(all_norms):,}."
    )
    require(
        (n, len(all_norms), max(all_norms)) == (2206840, 47708, 2078616106), "Totals"
    )


def regenerate():
    with tempfile.TemporaryDirectory(prefix="conic-") as folder:
        subprocess.run(
            [sys.executable, str(HERE / "generate_pairs.py")],
            cwd=folder,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        names = [f"U{p}.lean" for p in P] + [f"C{i:03}.lean" for i in range(1, 116)]
        require(
            set(names) == {f.name for f in Path(folder).glob("*.lean")},
            "Generated files",
        )
        for name in names:
            require(
                (Path(folder) / name).read_bytes() == (HERE / name).read_bytes(),
                f"Mismatch at {name}",
            )
        print(f"Reproduced {len(names)} Lean files byte for byte.")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--regenerate", action="store_true")
    args.add_argument("--mutations", action="store_true")
    options = args.parse_args()
    run(options.mutations)
    if options.regenerate:
        regenerate()
