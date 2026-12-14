"""Audit the new A255916 parity calculations using only the standard library.

Read the rotations and terminal axes from the generated Lean files. Enumerate
projective directions directly, then lift by digits. This procedure uses no
secant chart, transport hints, pruning ranks or hashes from the search.
With --regenerate also reproduce all generated sources in a temporary directory.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASIS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
LOW = ((1, 0, 0), (1, 2, 1), (1, 2, 2))
OLD = (13, 17, 19, 23, 29, 37, 47, 83, 101, 107, 109)
PRIMES = [p for p in range(11, 200) if all(p % d for d in range(2, isqrt(p) + 1))]
NEW = [p for p in PRIMES if p not in OLD]

V = r"⟨(-?\d+),(-?\d+),(-?\d+)⟩"
MATRIX = re.compile("⟨" + ",".join([V] * 3) + "⟩")
ARROW = r"⟨⟨moves3 (\d+),(\d+)⟩,(\d+),(\d+)⟩"
LOCK = re.compile("⟨" + ",".join([V, V, ARROW, ARROW]) + r",(-?\d+)⟩")


def require(test, message):
    if not test:
        raise ValueError(message)


def quad(t):
    x, y, z = t
    return ((2 * x + y) ** 2 + 35 * y * y + 280 * z * z) // 4


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def act(A, v):
    return dot(A[0], v), dot(A[1], v), dot(A[2], v)


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def scale(c, v):
    return tuple(x * c for x in v)


def normal(v, p, q):
    a, b, c = v
    u = pow(a if a % p else b if b % p else c, -1, q)
    return (u * a % q, u * b % q, u * c % q)


def definition(text, name):
    return next(t for t in text.splitlines() if t.startswith("def " + name + " "))


def rotations(text, name, p):
    matrices = []
    for match in MATRIX.findall(definition(text, name)):
        t = tuple(map(int, match))
        A = (t[:3], t[3:6], t[6:])
        for v in product((0, 1), repeat=3):
            require(quad(act(A, v)) == p * p * quad(v), f"Gram identity {name} at {p}")
        if name != "inverseP":
            require(
                all(A[i][2] % 2 == 0 for i in (0, 1)) and A[0][1] * A[1][1] % 2 == 0,
                f"Parity at {p}",
            )
        matrices.append(A)
    require(len(matrices) == p + 1, f"Matrix count at {p}")
    return matrices


def line(A, p):
    rows = {normal(r, p, p) for r in A if any(x % p for x in r)}
    require(len(rows) == 1, f"Rank at {p}")
    return rows.pop()


def projective_plane(p):
    for i in range(p):
        for j in range(p):
            yield 1, i, j
        yield 0, 1, i
    yield 0, 0, 1


def parity_image(A, k):
    if A[1][1] % 2:
        v = normal(act(A, LOW[k]), 3, 3)
        if v in LOW:
            return LOW.index(v)
    return None


def initial(p, matrices):
    """Visit every projective point and find all vanishing rows by dot products."""
    lines = [line(A, p) for A in matrices]
    require(len(set(lines)) == p + 1, f"Duplicate line at {p}")
    squares = {i * i % p for i in range(1, p)}
    cells = set()
    incidence = {}
    for x, y, z in projective_plane(p):
        v = x, y, z
        if -2 * quad(v) % p not in squares:
            continue
        hits = [i for i, (a, b, c) in enumerate(lines) if (a * x + b * y + c * z) % p == 0]
        require(len(hits) == 2, f"Incidence at {p} on {v}")
        for k in range(3):
            if all(parity_image(matrices[i], k) is not None for i in hits):
                incidence[v] = hits
                cells.add((k, v))
    return cells, incidence


def prune(p, q, cells, moves):
    """A missing direction rules out each predecessor. Any surviving tag suffices."""
    count = Counter(v for k, v in cells)
    pred = defaultdict(list)
    dead = deque()
    for s in cells:
        k, v = s
        for A in moves[k]:
            y = normal(act(A, v), p, q)
            if y in count:
                pred[y].append(s)
            else:
                dead.append(s)
                break
    while dead:
        s = dead.popleft()
        if s in cells:
            cells.remove(s)
            v = s[1]
            count[v] -= 1
            if count[v] == 0:
                dead.extend(pred[v])
    return cells


def digits(p, q, cells, k, v, i, j, A):
    """A(v+q t)/p mod q depends on just one linear form in the two free digits."""
    h = q // p
    b = parity_image(A, k)
    y = act(A, v)
    require(b is not None and all(z % p == 0 for z in y), f"Transport at {q}")
    w = tuple(z // p for z in y)
    r = line(A, p)
    pivot = i if r[i] else j
    # A has rank one modulo p. Scanning this single coordinate runs
    # through all possible values of r[i]*t[i]+r[j]*t[j].
    C = act(A, BASIS[pivot])
    allowed = []
    for t in range(p):
        u = tuple(a + h * t * c for a, c in zip(w, C))
        if (b, normal(u, p, q)) in cells:
            allowed.append(t * r[pivot] % p)
    return r[i], r[j], allowed


def refine(p, q, cells, matrices, incidence):
    result = set()
    for k, v in cells:
        first = next(a for a in range(3) if v[a] % p)
        i, j = [a for a in range(3) if a != first]
        pair = incidence[tuple(t % p for t in v)]
        (a, b, left), (c, d, right) = (digits(p, q, cells, k, v, i, j, matrices[t]) for t in pair)
        inv = pow(a * d - b * c, -1, p)
        for r, s in product(left, right):
            x = list(v)
            x[i] += q * ((r * d - s * b) * inv % p)
            x[j] += q * ((s * a - r * c) * inv % p)
            result.add((k, tuple(x)))
    return result


def table(text, layer, q):
    """Decode just the sorted surviving cells. Ignore all elimination hints."""
    word = definition(text, f"S{layer}").split(" moves3 ")[0]
    header = re.search(r"readTable (\d+) (\d+) \(atBits (\d+)", word)
    m, n, width = map(int, header.groups())
    blocks = [int(b, 16) for b in re.findall("0x[0-9a-f]+", word)]
    require(m == q and len(blocks) == (n + 127) // 128, f"Table shape at {q}")
    cells = []
    for t in range(n):
        bits = (blocks[t // 128] >> (width * (t % 128))) % (1 << width)
        w, k = divmod(bits, 3)
        u, x = divmod(w, q)
        z, y = divmod(u, q)
        require(z < q, f"Coordinate at {q}")
        cells.append((k, (x, y, z)))
    return cells


def axes(text, cells, low, p, q):
    locks = [tuple(map(int, L)) for L in LOCK.findall(definition(text, "locks"))]
    require(len(cells) == len(locks) == len({s[1] for s in cells}), f"Axis count at {q}")
    norms = set()
    for (k, v), lock in zip(cells, locks):
        x = lock[:3]
        require(gcd(*x) == 1 and dot(x, lock[3:6]) == 1, f"Primitive vector at {q}")
        require(0 < quad(x) <= 210_000_000_000, f"Large vector at {q}")
        norms.add(quad(x))
        forms = []
        for i in (6, 10):
            a, u, j, t = lock[i : i + 4]
            A = low[a]
            require(all(z % 3 == 0 for z in act(A, LOW[k])), f"Low move at {q}")
            w = tuple(z * u % q for z in act(A, v))
            require(u % p and cells[j][1] == w, f"High move at {q}")
            y = locks[j][:3]
            require(act(A, x) in (scale(3, y), scale(-3, y)), f"Direction at {q}")
            forms.append(act(tuple(zip(*A)), cross(y, BASIS[t])))
        mult = lock[-1]
        require(mult % 3 and cross(*forms) == scale(mult, x), f"Pullback at {q}")
    return norms


def column(p, folder=HERE):
    def source(level):
        return (folder / f"T{p}L{level}.lean").read_text()

    s = source(1)
    matrices = rotations(s, "movesP", p)
    inverses = rotations(s, "inverseP", p)
    for A, B in zip(matrices, inverses):
        require(all(act(B, act(A, t)) == scale(p * p, t) for t in BASIS), f"Inverse at {p}")
    low = rotations(s, "moves3", 3)
    moves = [[A for A in low if dot(line(A, 3), v) % 3 == 0] for v in LOW]
    require([len(a) for a in moves] == [2, 2, 2], "Low incidence")
    cells, incidence = initial(p, matrices)
    q, i = p, 1
    sizes = []
    while True:
        before = len(cells)
        cells = prune(p, q, cells, moves)
        tab = table(s, i, q)
        require(sorted(cells) == tab, f"Surviving cells at {q}")
        sizes.append((before, len(cells)))
        if not (folder / f"T{p}L{i + 1}.lean").exists():
            break
        cells = refine(p, q, cells, matrices, incidence)
        q *= p
        i += 1
        s = source(i)
    norms = axes((folder / f"T{p}End.lean").read_text(), tab, low, p, q)
    print(f"{p}   layers {sizes}   largest axis norm {max(norms)}", flush=True)
    return sizes, norms


def count():
    m = prod(PRIMES)
    b = 1
    for p in PRIMES:
        u = {i * i % p for i in range(1, p)}
        misses = sum((-2 * (210 * n + 211)) % p not in u for n in range(p))
        require(misses == (p + 1) // 2, f"Residues at {p}")
        b *= misses
    statement = (HERE / "All.lean").read_text()
    require(str(PRIMES).replace(" ", "") in statement, "List of primes")
    totals = (HERE / "Density.lean").read_text()
    for word in (f"modulus : ℕ := {m}", f"omitted : ℕ := {b}", f"S.card={m - b}"):
        require(word in totals, word)
    require(m // b == 2_060_059_976_971, "Proportion")
    print(f"Exact residue count at {len(PRIMES)} primes\n{m - b} guaranteed of {m}\n{b} omitted")


def regenerate(primes):
    with tempfile.TemporaryDirectory(prefix="parity-") as folder:
        subprocess.run(
            [sys.executable, str(HERE / "generate.py"), *map(str, primes)],
            cwd=folder,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        expected = {
            f.name
            for p in primes
            for suffix in ("L*", "End")
            for f in HERE.glob(f"T{p}{suffix}.lean")
        }
        actual = {f.name for f in Path(folder).glob("*.lean")}
        require(expected == actual, f"File mismatch {expected ^ actual}")
        for f in sorted(expected):
            require(
                (HERE / f).read_bytes() == (Path(folder) / f).read_bytes(),
                f"Different bytes for {f}",
            )
        print(f"Reproduced all {len(expected)} generated Lean files byte for byte.")


def mutations():
    """Make one small error at a time in a disposable copy of the 11-column."""
    with tempfile.TemporaryDirectory(prefix="parity-negative-") as folder:
        root = Path(folder)
        for f in HERE.glob("T11*.lean"):
            if f.name.startswith(("T11L", "T11End")):
                (root / f.name).write_bytes(f.read_bytes())
        for i, (file, pattern, replacement, expected) in enumerate(
            [
                ("L1", r"(def movesP .*?⟨⟨)5,", r"\g<1>4,", "Gram identity"),
                ("L3", r"(readTable \d+ )\d+", r"\g<1>5", "Table shape"),
                ("End", r"(⟨⟨1,0,0⟩,⟨)1,0,0", r"\g<1>0,0,0", "Primitive vector"),
                ("End", r"(moves3 2,)53684", r"\g<1>53685", "High move"),
                ("End", r"(moves3 3,53684⟩,0,1⟩,)-2", r"\g<1>-3", "Pullback"),
            ]
        ):
            path = root / f"T11{file}.lean"
            original = path.read_text()
            changed, n = re.subn(pattern, replacement, original, count=1)
            require(n == 1 and original != changed, f"Missing mutation {i + 1}")
            path.write_text(changed)
            try:
                column(11, root)
            except ValueError as exc:
                require(expected in str(exc), f"Wrong rejection {exc}")
            else:
                raise ValueError(f"Mutation {i + 1} accepted")
            path.write_text(original)
        print(f"{i + 1} altered certificates rejected for the expected reasons.")


def check_rows():
    import rows

    require(rows.P == PRIMES and rows.W == 223092870, "Prime inputs")
    require(rows.tables() in (HERE / "Bands.lean").read_text(), "Finite tables")
    for i in (1, 79, 109, 121, 151, 169):
        require(
            rows.file(i).encode() == (HERE / f"B{i}.lean").read_bytes(),
            f"Different finite row at {i}",
        )
    print("Reproduced six interval modules and their common prime data.")
    witnesses = [
        (54953066439391, -3, 680120, 2453495),
        (228024422731849, 1, 184270, 7757105),
        (102402903031909, 9, 286463, 5076971),
        (37580212935001, 3, 725731, 435807),
    ]
    for d, x, y, z in witnesses:
        require(all(pow(-2 * d, (p - 1) // 2, p) != 1 for p in PRIMES), f"Prime test at {d}")
        require(x % 2 and 21 * x * x + 280 * y * y + 15 * z * z == 4 * d, f"Equation at {d}")
    a, b = 226707, 175250
    n = a * (3 * a - 2) + b * (7 * b - 5) // 2
    require(210 * n + 211 == witnesses[0][0] and n == 261681268758, "Index")
    print("All four equations and the exceptional polygonal representation passed.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*", help="Optional subset of new primes")
    parser.add_argument("--regenerate", action="store_true", help="Repeat the search in isolation")
    parser.add_argument("--mutations", action="store_true", help="Also check five damaged inputs")
    args = parser.parse_args()
    primes = args.primes or NEW
    require(len(set(primes)) == len(primes) and set(primes) <= set(NEW), "Invalid prime list")
    count()
    check_rows()
    sizes = []
    norms = set()
    for p in primes:
        levels, values = column(p)
        sizes.append(levels)
        norms.update(values)
    print(f"New primes {len(primes)}   levels {sum(map(len, sizes))}")
    print(f"Unpruned cells {sum(x for table in sizes for x, _ in table)}")
    print(f"Retained cells {sum(x for table in sizes for _, x in table)}")
    print(f"Terminal cells {sum(seq[-1][1] for seq in sizes)}   distinct norms {len(norms)}")
    print(f"Largest norm {max(norms)}")
    if args.mutations:
        mutations()
    if args.regenerate:
        regenerate(primes)


if __name__ == "__main__":
    main()
