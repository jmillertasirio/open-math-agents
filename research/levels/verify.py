"""Check Sun's explicit quadratic range and the optional billion-range extension."""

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
TABLES = HERE / "tables"
SOURCE = "FormalConjectures/OEIS/160324"
DIGEST = "d1d1e3c6e854d4b19ca24fac0a454a302abc668ec745cfba5cdf214c4a3e46b7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASE = "Strip Segments".split()
GEOMETRY = (
    "Reduction Spin Sectors Covers Central Inner OuterBand Shoulder LocalGap FarGap Separation Symmetry Thirds Limit "
    "Offsets DoubleArc DoubleLink DoubleRight DoubleCenter DoubleTop Bridges"
).split()
PARENT = "OMAReductions/R_OeisA160324_conjecture4_R1"
PARENT_PATH = "reductions/OeisA160324.conjecture4.R1.lean"
PARENT_DIGEST = "3fb702c290adb26d9248bbb602c7bfa505ae93dfca3a6769110d1b2371c53f25"
FINITE = "From0 From1 From2 From3 Higher".split()


def declarations(module, source):
    stack = []
    names = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                raise ValueError(f"Unmatched end in {module}")
        elif line.startswith(("theorem ", "lemma ")):
            names.append(".".join(stack + [line.split()[1]]))
    if stack or not names or len(names) != len(set(names)):
        raise ValueError(f"Check declarations in {module}")
    return names


def rows():
    # Read the imports to keep the partition identical to the one used by Lean.
    order = (TABLES / "Orders.lean").read_text()
    result = re.findall(r"^import (D[0-9]+)$", order, re.MULTILINE)
    if len(result) != len(set(result)) or not result or result[0] != "D3":
        raise ValueError("Check the order ranges")
    return ["D2", *result]


def inspect_axioms(decls, output):
    for symbol in decls:
        if f"'{symbol}' does not depend on any axioms" in output:
            continue
        hit = re.search(r"'" + re.escape(symbol) + r"' depends on axioms: \[([^\]]*)\]", output)
        if not hit or not {s.strip() for s in hit[1].split(",")} <= ALLOWED:
            raise ValueError(f"Unexpected or missing axiom report for {symbol}\n{output[-1500:]}")
    return len(decls)


def verify(repo, out, *, replay=False, jobs=1, quadratic=False):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = Path(lake_env("which", "lean"))
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        MIMALLOC_PURGE_DELAY="0",
        LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"),
        PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
    )
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    original = (project / f"{SOURCE}.lean").read_bytes().replace(b"\r\n", b"\n")
    if sha256(original).hexdigest() != DIGEST:
        raise ValueError(f"Different source for {SOURCE}.lean. Check the revision in README.md.")

    def check(name, source, decls=()):
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source + "".join(f"\n#print axioms {s}\n" for s in decls))
        print(f"Checking {name}", flush=True)
        start = time.monotonic()
        cmd = [
            lean,
            "-j1",
            "-DElab.async=false",
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-R",
            out,
            "-o",
            src.with_suffix(".olean"),
            src,
        ]
        proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        if proc.returncode:
            print(proc.stdout[:4000], proc.stderr[:4000])
            proc.check_returncode()
        if decls:
            for line in proc.stdout.splitlines():
                if "warning:" in line:
                    print(line, flush=True)
        count = inspect_axioms(decls, proc.stdout)
        if decls and replay:
            subprocess.run(
                [lean.parent / "leanchecker", "-v", name], cwd=project, env=env, check=True
            )
        print(
            f"{name} passed in {time.monotonic() - start:.1f} s with {count} axiom checks",
            flush=True,
        )
        return count

    def local(name):
        path = HERE / f"{name}.lean"
        if not path.exists():
            path = TABLES / path.name
        source = path.read_text()
        return check(name, source, declarations(name, source))

    check(SOURCE, original.decode())
    parent = (repo / PARENT_PATH).read_bytes().replace(b"\r\n", b"\n")
    if sha256(parent).hexdigest() != PARENT_DIGEST:
        raise ValueError(f"Different source for {PARENT_PATH}. Check the revision in README.md.")
    check(PARENT, parent.decode())
    total = sum(map(local, BASE))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # The rounded-sum lemmas are used in the final theorem and can be
        # checked independently of the geometry and the affine certificates.
        def sequential(group):
            return sum(map(local, group))

        groups = [GEOMETRY, ["Round", "Scaled", "Bundle"], *([m] for m in reversed(FINITE))]
        total += sum(pool.map(sequential, groups))
        total += local("Quadratic")
        total += local("TwiceRange")
        total += local("Improved")
        if not quadratic:
            total += sum(pool.map(local, rows()))
            total += local("Initial")
            total += local("Orders")
            total += local("Billion")
            total += local("Remaining")
            total += local("TwiceAll")
    print(f"All {total} axiom checks passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true", help="Replay local proofs in leanchecker.")
    parser.add_argument("--jobs", type=int, default=1, help="Number of parallel Lean workers.")
    parser.add_argument(
        "--quadratic", action="store_true", help="Stop after the quadratic theorem."
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="levels-") as tmp:
        verify(
            args.repo.resolve(),
            Path(tmp),
            replay=args.replay,
            jobs=args.jobs,
            quadratic=args.quadratic,
        )
