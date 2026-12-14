"""Recompute both compact-interval estimates and check the integer inputs."""

import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
M = 344
LAST = 3 * (M + 1) // 2
DIGESTS = {
    "base.tsv": "0223b4ed885e564fcf3a3001f4ffc038deac63b576ccd69e8159e92d5f2f8486",
    "marks.tsv": "f65b282b6baea46e33120316295e838538ddaf2a82a85545ee380842eec8e684",
    "cross.tsv": "15cc0e8ee2065d3c1b8b8075be5a5784c5a8d84d95b3da42b9579b5610803d2f",
}
CENSUS = "2fe7a61cd5fa9540135ede2fc27e01411bc18123e65c5a93b7a204f685479167"


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def sign(m):
    return 1 - 2 * (m % 2)


def read(path):
    with path.open() as f:
        for line in f:
            yield tuple(map(int, line.split()))


def check_inputs(path):
    for name, expected in DIGESTS.items():
        require(sha256((path / name).read_bytes()).hexdigest() == expected, name)
    ref = HERE.parent / "census.tsv"
    require(sha256(ref.read_bytes()).hexdigest() == CENSUS, ref)
    target = {}
    with ref.open() as f:
        next(f)
        for line in f:
            m, h, c, s, q, _ = map(int, line.split())
            if m > LAST:
                break
            a = sign(m)
            target[m, h] = [c, s + c * a, q + 2 * s * a + c]

    actual = defaultdict(lambda: [0, 0, 0])
    profiles = defaultdict(lambda: [0, 0, 0, 0])

    def extend(m, h, p, c, s, q):
        for k in range(1, (LAST - m) // p + 1):
            n = m + k * p
            d = k // 2 * sign(m) + (k + 1) // 2 * sign(m + p)
            v = actual[n, h + k]
            v[0] += c
            v[1] += s + d * c
            v[2] += q + 2 * d * s + d * d * c

    for m, h, c, s, q in read(path / "base.tsv"):
        actual[m, h] = [c, s, q]
        if h < 50:
            profiles[m, h] = [c, 2 * s - c, 0, 0]
        for p in range(max(m + 1, M + 1 - m), LAST + 1 - m):
            extend(m, h, p, c, s, q)

    total = 0
    for m, p, h, c, s, q in read(path / "cross.tsv"):
        total += c
        if h + 1 < 50:
            n = m + p
            a = h - m // p - int(m % p != 0)
            y = 2 * (s + sign(n) * c) - c
            v = profiles[n, h + 1]
            v[0] += c
            v[1] += y
            v[2] += a * c
            v[3] += a * y
        if m + p <= LAST:
            extend(m, h, p, c, s, q)
    # No additional run can fit before the length exceeds LAST.
    require(actual == target, "census mismatch")
    print(
        f"{total:,} prefix crossings. All {len(actual):,} count and charge rows "
        f"through length {LAST} agree with the independent census.",
        flush=True,
    )

    mass = defaultdict(lambda: [0] * 8)
    for m, h, j, c, u, v in read(path / "marks.tsv"):
        z = mass[m, h]
        if j == -1:
            z[:3] = [c, u, v]
        elif j < 16:
            z[3] += c
            z[4] += u
            z[5] += v
        else:
            z[6] += c
            z[7] += v - u
    require(mass.keys() == profiles.keys(), "profile support")
    for key, z in mass.items():
        c, u, v, n, left, right, a, b = z
        count = max(0, key[1] - 1)
        require([c, v - u, a, b] == profiles[key], "active", key)
        require((n, left, right) == (count * c, count * u, count * v), "proper", key)
    print(f"All {len(mass):,} marked profiles passed.", flush=True)


def run(work, tables=None, sanitize=False, extended=False):
    def execute(name, cwd):
        binary = work / name
        args = [
            "g++",
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Wshadow",
            "-ffp-contract=off",
            "-frounding-math",
            "-fno-fast-math",
            "-fno-associative-math",
        ]
        if sanitize:
            args.extend(
                [
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    "-D_GLIBCXX_ASSERTIONS",
                ]
            )
        if name == "Finite" and extended:
            args.append("-DPERIODS_LONG_MOMENTS")
        args.extend([str(HERE / f"{name}.cpp"), "-o", str(binary)])
        if name != "Initial":
            args.extend(["-lmpfr", "-lgmp"])
        print(f"Building and running {name}", flush=True)
        subprocess.run(args, cwd=work, check=True)
        subprocess.run([str(binary)], cwd=cwd, check=True)

    if tables is None:
        execute("Initial", work)
        tables = work
    check_inputs(tables)
    execute("Finite", tables)
    if not extended:
        execute("Tall", work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--tables",
        type=Path,
        help="reuse existing tables after checking all three digests",
    )
    parser.add_argument("--audit", type=Path, help="only check existing input tables")
    parser.add_argument("--sanitize", action="store_true", help="enable UBSan")
    parser.add_argument(
        "--extended",
        action="store_true",
        help="run the additional moment test down to 2^-124 alone",
    )
    options = parser.parse_args()
    if options.audit:
        check_inputs(options.audit)
    else:
        with tempfile.TemporaryDirectory(prefix="period-sign-") as temp:
            run(Path(temp), options.tables, options.sanitize, options.extended)
