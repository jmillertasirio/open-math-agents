"""Verify the improvement over the quarter-length count with Python 3.11+."""

from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from subprocess import run, PIPE
from sys import executable
from tempfile import TemporaryDirectory
from compare import HERE, SHAPE, render, require, solve

TOTAL = SHAPE.parent / "compact" / "results.tsv"
STEPS = SHAPE / "marks" / "steps.tsv"
COUNTS = HERE / "counts.tsv"
COSTS = HERE / "costs.tsv"
BOUNDS = HERE / "bounds.tsv"
HASHES = {
    TOTAL: "5ce65795b93e8f0ff0c7a8afd27a0971377b7b86e5bddb0c3c0e840ba68c84fa",
    STEPS: "9b5e82102a7ee11f1c3f053a23e27300b2d668212fbe3f356a8d7bf743da4c25",
    SHAPE
    / "range"
    / "envelope.tsv": "4a51d8f2f76fe47d7d3803ac5f1c0461774af8deb986968ae39c79b46c23a1ba",
    SHAPE
    / "uniform"
    / "bounds.tsv": "2d519e482fe1adb3eaee042f58b90943c452034c84fda78463d226fca2432d5d",
    COUNTS: "a0dde6caf3af6cba47813bac14db91e5cd07df13dd88eaed98527f19e3bc99b6",
    COSTS: "aeb36b5e7202ff46b243fd769236d7cd44d589c788ec80517056826e9740f9ba",
    BOUNDS: "b334312c98e2084f41c29ed1b823c49269e963a9005dab87a67081568ac65fdf",
}
BORDERS = "9c72872c0f73abbe75eb9aba46aab4ce6d2de32d42938aa2ca50e4a105ea9ad2"
FORMS = "6a5d2ff62aefc60c7960f423533eb076451f1f6511b78e603d8e8316a71f4206"
SHIFT = "b3903480bd1e7748e88b93b8ccf6d66dbc57ac3d681927080d3ad4e862398938"


def check(path, sha):
    with path.open("rb") as f:
        require(file_digest(f, "sha256").hexdigest() == sha, "checksum", path)


def inspect():
    for path, digest in HASHES.items():
        check(path, digest)
    lo = hi = 0
    for i, line in zip(range(37), COUNTS.read_bytes().splitlines()[1:], strict=True):
        j, a, b = map(int, line.split())
        require(
            i == j and lo <= a <= 6108500 and hi <= b <= 22000000, "cumulative table", i
        )
        lo, hi = a, b
    lines = BOUNDS.read_bytes().splitlines()[1:]
    require(len(lines) == 73)
    even = []
    odd = []
    lower = []
    for i, row in enumerate(lines, 24):
        level, a, b, c, d, e, f = row.split()
        require(level == (b"96+" if i == 96 else str(i).encode()), i)
        x, y, w, g, h, z = map(int, [a, b, c, d, e, f])
        require(
            w >= 6109000
            and 0 < x <= y
            and g == x - w
            and h == 48 * x - 49 * w
            and z == 8 * y - 9 * w,
            i,
        )
        odd.append((z, i))
        if i >= 28:
            lower.append((g, i))
        if i >= 29:
            even.append((h, i))
    for use, c in [("even gap", lower), ("48 to 49", even), ("odd 8 to 9", odd)]:
        v, i = min(c)
        require(v > 0, use, i)
        print(use, "minimum slack in millionths", v, "on level", i)


def rebuild(dest, cache, bridge, sanitize):
    single = cache / "m8192.txt"
    check(single, BORDERS)
    check(bridge / "shift.txt", SHIFT)
    forms = dest / "forms.txt"
    with forms.open("wb") as out:
        run([executable, "-B", SHAPE / "window" / "forms.py"], check=True, stdout=out)
    check(forms, FORMS)
    flags = [
        "-std=c++20",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-D_GLIBCXX_ASSERTIONS",
        "-frounding-math",
        "-fno-fast-math",
        "-fno-associative-math",
        "-ffp-contract=off",
    ]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    for name, table, params in [
        ("Counts", COUNTS, (TOTAL, STEPS, single)),
        ("Compare", COSTS, (single, forms, bridge / "shift.txt")),
    ]:
        print("Regenerating", table.name, flush=True)
        exe = dest / name
        run(["g++", *flags, HERE / (name + ".cpp"), "-o", exe], check=True)
        data = run([exe, *params], cwd=bridge, check=True, stdout=PIPE).stdout
        require(data == table.read_bytes(), "mismatch", table)
        print(table.name, "matched.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--prices", action="store_true", help="recompute all comparisons"
    )
    parser.add_argument(
        "--run", action="store_true", help="also recompute both C++ tables"
    )
    parser.add_argument("--sanitize", action="store_true", help="full run with UBSan")
    parser.add_argument("--cache", type=Path, default=SHAPE / "work")
    parser.add_argument("--bridge", type=Path, default=SHAPE / "work" / "post")
    options = parser.parse_args()
    require(__debug__, "enable assertions")
    inspect()
    if options.run or options.sanitize:
        with TemporaryDirectory(prefix="period-quarter-") as name:
            rebuild(
                Path(name),
                options.cache.resolve(),
                options.bridge.resolve(),
                options.sanitize,
            )
    if options.prices or options.run or options.sanitize:
        require(render(solve(COSTS)) == BOUNDS.read_text(), "comparison table")
        print("All levels reproduced, including the bound beyond 2^96.")
