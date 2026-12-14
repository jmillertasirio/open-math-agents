"""Check the prime sieve for the A255916 parity equation in a fresh Lean project."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = [
    (
        "FormalConjectures/OEIS/255916",
        ".oma/formal-conjectures/FormalConjectures/OEIS/255916.lean",
        "343e1a4e6bf541323e4a68acc5a5cde1723b4141765e42009a6f9bef736ace37",
    ),
    (
        "OMAReductions/R_OeisA255916_conjecture_1_R1",
        "reductions/OeisA255916.conjecture_1.R1.lean",
        "919396bcb7507b44fc9e812f9d700eb99e2f4696c15d398fbad4aa9e37da020f",
    ),
    (
        "OMAReductions/R_OeisA255916_conjecture_1_R1_H1_R2",
        "reductions/OeisA255916.conjecture_1.R1.H1.R2.lean",
        "bed3e03afd886d4bb1fc4da0d17c675b9c004a9813f464327e3230b74aef2170",
    ),
]


def names(module):
    namespace = []
    found = []
    for line in (HERE / (module + ".lean")).read_text().splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        elif line.startswith("end "):
            assert namespace.pop() == line.split()[1]
        elif line.startswith(("theorem ", "lemma ")):
            found.append(".".join(namespace + [line.split()[1]]))
    if module == "Packed" and not found:
        # This module only defines decoding functions.
        found = [
            "Oct.Shift.Lattice." + line.split()[1]
            for line in (HERE / "Packed.lean").read_text().splitlines()
            if line.startswith("def ")
        ]
    if namespace or not found:
        raise ValueError(f"Check namespaces in {module}")
    return " ".join(found)


COMMON = "Squarefree Vector Bridge Lattice SquareSeed Complement DetTwo Similarity Diagonal Binary Divisors Products Semiprimes Pairing Conic Mate Character Regular Composition Shapes Table Digits Twists Planes Rays Steps Branches Joins Terminus Packed Edges Secant First Ramified Zero23 Transport Descent Joint".split()
# Start the largest certificates first. Each column is independent.
LEVELS = {
    11: 5,
    31: 2,
    41: 2,
    43: 3,
    53: 2,
    59: 2,
    61: 2,
    67: 2,
    71: 2,
    73: 3,
    79: 3,
    89: 2,
    97: 3,
    103: 2,
    113: 2,
    127: 2,
    131: 2,
    137: 2,
    139: 2,
    149: 2,
    151: 1,
    157: 2,
    163: 2,
    167: 2,
    173: 2,
    179: 2,
    181: 2,
    191: 2,
    193: 2,
    197: 2,
    199: 2,
}
ORDER = [97, 73, 89, 163, 127, 199] + [
    p for p in LEVELS if p not in (97, 73, 89, 163, 127, 199)
]


# U modules give the transport lemmas common to each prime dividing d.
# The 115 C modules prove 615 theorems about simultaneous prime divisors.
CONICS = sorted(set(LEVELS).union({13, 17, 19, 29, 37, 47, 83, 101, 107, 109}))
GROUPS = [f"C{i:03}" for i in range(1, 116)]


def verify(repo, out, replay, jobs):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output(
            [lake, "env", *args], cwd=project, text=True
        ).strip()

    lean = lake_env("which", "lean")
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        MIMALLOC_PURGE_DELAY="0",
        LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"),
    )
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    total = 0

    def check(name, source, names=()):
        nonlocal total
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source + "".join(f"\n#print axioms {s}\n" for s in names))
        start = time.monotonic()
        print(f"Checking {name}", flush=True)
        cmd = [
            lean,
            "-j1",
            "-DElab.async=false",
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-R",
            str(out),
            "-o",
            str(src.with_suffix(".olean")),
            str(src),
        ]
        proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        if proc.returncode != 0:
            print(proc.stdout[-5000:], proc.stderr[-5000:])
            proc.check_returncode()
        for decl in names:
            hit = re.search(
                r"'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]",
                proc.stdout,
            )
            if f"'{decl}' does not depend on any axioms" in proc.stdout:
                total += 1
                continue
            if not hit or not {w.strip() for w in hit.group(1).split(",")}.issubset(
                ALLOWED
            ):
                raise ValueError(f"Unexpected axioms for {decl}\n{proc.stdout[-2500:]}")
            total += 1
        print(
            f"{name} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks",
            flush=True,
        )
        if names and replay:
            bindir = Path(lean).parent
            checker_env = dict(env, PATH=str(bindir) + os.pathsep + env["PATH"])
            subprocess.run(
                [str(bindir / "leanchecker"), "-v", name],
                cwd=project,
                env=checker_env,
                check=True,
            )

    for mod, filename, expected in SOURCES:
        src = (repo / filename).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != expected:
            raise ValueError(
                f"Different source for {filename}. Check the commit in README.md."
            )
        check(mod, src.decode())

    def local(module):
        check(module, (HERE / f"{module}.lean").read_text(), names(module).split())

    for module in COMMON:
        local(module)

    def column(p):
        for k in range(1, LEVELS[p] + 1):
            local(f"T{p}L{k}")
        local(f"T{p}End")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(column, ORDER))

    for module in (
        "All",
        "Density",
        "Negative",
        "Sieve",
        "Window",
        "Records",
        "Bands",
        "B1",
        "B79",
        "B109",
        "B121",
        "B151",
        "B169",
        "Interval",
        "Stronger",
        "Bounded",
        "Network",
        "Signatures",
        "FactorCount",
    ):
        local(module)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(local, [f"U{p}" for p in CONICS]))
        list(pool.map(local, GROUPS))

    for module in ["Columns", "Joined"]:
        local(module)
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Also run leanchecker after each local module.",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="Parallel prime and pair files after common lemmas.",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="octagonal-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay, args.jobs)
