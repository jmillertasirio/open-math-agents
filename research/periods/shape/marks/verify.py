"""Check the compressed marked queries, signed series and progression starts."""

import argparse
import hashlib
from fractions import Fraction
from itertools import accumulate, islice, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
SHAPE = HERE.parent
COMPACT = SHAPE.parent / "compact"
SPEC = SHAPE / "spectrum"
sys.path.insert(0, str(SPEC))
from weights import check, independent as signed_weights  # noqa: E402

D = 15
N = 8192
HASHES = {
    "full.deep": "b9b56a5a2d6085a751cde761da66c74c9a0fa465a79dadc54e1343bcc7bb49ee",
    "full.pairs": "4f2172937c88235f4cd4f05625d49596431cc2f55e58a2434a60d5c130b8a9ab",
    "full.triples": "c7436664581d26040b025e9f896bb92ca5fc6f0877e7991b46b744d2fbc91b75",
    "m8192.txt": "9c72872c0f73abbe75eb9aba46aab4ce6d2de32d42938aa2ca50e4a105ea9ad2",
}


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_archive(folder):
    for name in ("starts.tsv", "results.tsv"):
        assert (folder / name).read_bytes() == (COMPACT / name).read_bytes()
    for name, value in HASHES.items():
        assert digest(folder / name) == value, name


def read(path, n):
    with path.open() as f:
        table = [[0] * (D + 1)]
        assert next(f).split() == ["k", *(f"T{d}" for d in range(1, D + 1))]
        for k, line in enumerate(f, 1):
            m, *t = map(int, line.split())
            assert m == k and len(t) == D and min(t) >= 0
            table.append([0, *t])
        assert len(table) == n + 1
    with (SPEC / "steps.tsv").open() as f:
        next(f)
        for k, line in enumerate(islice(f, min(N, n)), 1):
            assert list(map(int, line.split()[: D + 1])) == [k, *table[k][1:]]
    return table


def check_outputs():
    table = read(HERE / "steps.tsv", 2 * N)
    with (COMPACT / "results.tsv").open() as f:
        next(f)
        a = [1] + [int(line.split()[1]) for line in f]
    t = list(accumulate(a))
    assert all(v[1] == t[(i - 1) // 2] for i, v in enumerate(table) if i)
    rows = ["steps\tlower_millionths\targmin\tupper_millionths\targmax"]
    for label, terms in [
        ("1+2", (1, 2)),
        ("3", (3,)),
        ("4+5", (4, 5)),
        ("6-7", (6, 7)),
        ("8", (8,)),
        ("9-15", range(9, D + 1)),
        ("1-15", range(1, D + 1)),
    ]:
        x = [sum(v[d] for d in terms) for v in table]
        r = [
            (Fraction(x[k] - x[k - 1] - x[k - 12] + x[k - 13], a[(k - 1) // 4]), k)
            for k in range(N + 1, 2 * N + 1)
        ]
        lo, u = min(r)
        hi, v = max(r)
        rows.append(f"{label}\t{lo * 10**6 // 1}\t{u}\t{-(-hi * 10**6 // 1)}\t{v}")
    assert lo > 0
    assert (HERE / "extrema.tsv").read_text() == "\n".join(rows) + "\n"
    print("Checked 15 steps through 16384 and every recorded extremum.")


def independent(folder, run, signed, table, n):
    tasks = []
    for d, group in enumerate(signed):
        for b, c in sorted(group.items()):
            tasks.append((d, c, b, f"i{len(tasks)}"))
    # Also test off-diagonal weights and repeated marks on short inputs.
    cases = [
        (1, ()),
        (5, (1,)),
        (7, (2, 1)),
        (8, (1, 1, 1)),
        (11, (1, 2, 2)),
        (20, (2, 3, 4)),
    ]
    lines = [
        " ".join(map(str, (name, n - d, 2 * d, len(b), *b))) for d, c, b, name in tasks
    ]
    for j, (a, b) in enumerate(cases):
        lines.append(" ".join(map(str, (f"x{j}", 15 * (a - sum(b)), a, len(b), *b))))
    (folder / "jobs").write_text("\n".join(lines) + "\n")
    run("Hist", n // 2, "sample", "jobs")

    def values(name, lim):
        s = (folder / name).read_bytes()
        assert len(s) == 16 * (lim + 1)
        return [int.from_bytes(s[i : i + 16], "little") for i in range(0, len(s), 16)]

    for d in range(1, D + 1):
        row = [0] * (n + 1)
        for e, c, b, name in tasks:
            if d == e:
                for i, v in enumerate(values(name, n - d), d):
                    row[i] += c * v
        for k in range(d, n + 1):
            row[k] += row[k - d]
        assert row == [v[d] for v in table], d
    print(f"{len(tasks)} signed series reproduce all {D * n:,} step counts.")
    words = []
    for m in range(16):
        words.extend(
            (m, b)
            for b in {
                tuple(i for i in range(m + 1) if word[:i] == word[m - i :])
                for word in product((0, 1), repeat=m)
            }
        )
    for j, (a, b) in enumerate(cases):
        top = 15 * (a - sum(b))
        expected = [0] * (top + 1)
        for m, u in words:
            for z in product(u, repeat=len(b)):
                i = a * m - sum(v * w for v, w in zip(b, z, strict=True))
                if i <= top:
                    expected[i] += 1
        assert values(f"x{j}", top) == expected
    print(
        f"Compared {len(cases)} series with {len(words)} distinct sets from all words through length 15."
    )


def later(folder, run):
    # The triangular table is made directly from projected gap lists.
    rows = signed_weights(64)
    lines = [
        " ".join(map(str, (d, len(b), c, *b)))
        for d, row in enumerate(rows)
        if d >= 16
        for b, c in sorted(row.items())
    ]
    (folder / "signed.txt").write_text("\n".join(lines) + "\n")
    run("Divide", 512, "sample", "signed.txt", 1024, 16, 64)
    run("Starts", 1024, "triangle")
    assert (
        digest(folder / "triangle")
        == "72a108e97a1fa05ca418856325623436a6554c3020ecf8fbf928de873611b4e7"
    )
    tri = [
        list(map(int, line.split()))
        for line in (folder / "triangle").read_text().splitlines()
    ]
    for d in range(16, 65):
        counts = [int(x) for x in (folder / f"t{d}.txt").read_text().split()]
        assert counts == [0] + [row[d - 1] if row[0] >= d else 0 for row in tri]
    print("All 50,176 step counts from 16 to 64 agree with the triangular table.")


def build(folder, jobs, sanitize, mode, archive=None):
    folder = folder.resolve()
    env = dict(os.environ, OMP_NUM_THREADS=str(jobs))
    flags = "-std=c++20 -Wall -Wextra -Werror -march=native -fopenmp -O3".split()
    if sanitize:
        flags.extend(("-fsanitize=undefined", "-fno-sanitize-recover=all"))

    def run(program, *args, output=None):
        start = time.monotonic()
        exe = folder / program
        source = SPEC if program == "Starts" else HERE
        subprocess.run(
            ["g++", *flags, source / f"{program}.cpp", "-o", exe],
            check=True,
            cwd=folder,
        )
        with (
            (folder / (output or f"{program}.log")).open("wb") as f,
            (folder / f"{program}.err").open("wb") as e,
        ):
            subprocess.run(
                [exe, *map(str, args)],
                check=True,
                cwd=folder,
                env=env,
                stdout=f,
                stderr=e,
            )
        print(f"{program} passed in {time.monotonic() - start:.1f} seconds", flush=True)

    if mode == "sample":
        n, key = 512, "sample"
        run("Export", n, key, "m512.txt", output="results.tsv")
        run("Test", n, key)
        assert (folder / "results.tsv").read_bytes() == b"".join(
            (COMPACT / "results.tsv").read_bytes().splitlines(keepends=True)[: n + 1]
        )
    else:
        n = N
        place = folder if archive is None else archive.resolve()
        key = place / "full"
        if archive is None:
            run("Export", n, key, "m8192.txt", output="results.tsv")
        verify_archive(place)
        if mode == "export":
            return
    ordered, signed = check(D)
    lines = [
        " ".join(map(str, (d, len(w), c, *w)))
        for d, row in enumerate(ordered)
        for w, c in sorted(row.items())
    ]
    (folder / "ordered.txt").write_text("\n".join(lines) + "\n")
    run("Lengths", 2 * n, key, "ordered.txt", output="steps.tsv")
    table = read(folder / "steps.tsv", 2 * n)
    if mode == "sample":
        independent(folder, run, signed, table, 2 * n)
        later(folder, run)
    else:
        assert (folder / "steps.tsv").read_bytes() == (HERE / "steps.tsv").read_bytes()
        print("The full table agrees byte for byte.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--archive", type=Path)
    modes = parser.add_mutually_exclusive_group()
    for arg in ["sample", "run", "export"]:
        modes.add_argument("--" + arg, action="store_true")
    options = parser.parse_args()
    assert 1 <= options.jobs <= 64 and __debug__
    if not options.export:
        check_outputs()
    if options.save is None and (options.run or options.export):
        parser.error("Specify a new directory with --save")
    if options.archive and not options.run:
        parser.error("--archive requires --run")
    mode = "run" if options.run else "export" if options.export else "sample"
    if options.save:
        options.save.mkdir(parents=True)
        build(options.save, options.jobs, options.sanitize, mode, options.archive)
    elif options.sample or options.sanitize:
        with tempfile.TemporaryDirectory() as dst:
            build(Path(dst), options.jobs, options.sanitize, mode)


if __name__ == "__main__":
    main()
