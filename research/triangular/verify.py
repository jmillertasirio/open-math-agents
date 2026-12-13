"""Verify all A240088 results against pinned parents in an empty Lean directory."""

import argparse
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
    ("FormalConjectures/OEIS/240088", ".oma/formal-conjectures/FormalConjectures/OEIS/240088.lean",
     "64a8ce1de605a37c85482ce06bc291c5e3815120baff574c2ee7a9520ecb8cbd"),
    ("OMAReductions/R_OeisA240088_conjecture_R3", "reductions/OeisA240088.conjecture.R3.lean",
     "a0f2e6289beb25de2ac19db8782a80bf65f7517e0255ebde7ace9656e8380fe3"),
]
PREFIX = "OMA.R_OeisA240088_conjecture_R3_H1_R1."
CHECKS = {
    "Reduction": PREFIX + "main " + " ".join(PREFIX + "Ordinary." + decl for decl in [
        "prime_rep", "strip", "cap", "binary", "primeCase", "positive", "conserve", "advance",
        "reading", "dead_end", "sweeping", "fixed_point", "exclude", "initial", "firstPoint",
        "root", "select", "solves", "primitive", "lower", "upper", "tests", "narrow",
        "band", "checked", "seed", "small", "sieved",
    ]),
    "Original": " ".join("Triangular." + decl for decl in [
        "rep_of_primeFactors", "insert", "billion", "prime", "binaryFamily", "allSplit",
        "squareRoot", "smallFactor", "sector", "necessary",
    ]),
}


def verify(repo, out):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = dict(os.environ, LEAN_NUM_THREADS="2", MIMALLOC_PURGE_DELAY="0",
               LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"))
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    total = 0

    def check(name, source, names=()):
        nonlocal total
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source + "".join(f"\n#print axioms {s}\n" for s in names))
        start = time.monotonic()
        print(f"Checking {name}", flush=True)
        cmd = [lean, "-j1", "-DElab.async=false", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-R", str(out), "-o", str(src.with_suffix(".olean")), str(src)]
        if name == "OMAReductions/R_OeisA240088_conjecture_R3":
            # On a single worker the upstream proof of dominant_from_three
            # needs more than the default 200k elaboration heartbeats.
            cmd.insert(1, "-DmaxHeartbeats=800000")
        proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        if proc.returncode != 0:
            print(proc.stdout[-5000:], proc.stderr[-5000:])
            proc.check_returncode()
        for decl in names:
            hit = re.search(r"'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]", proc.stdout)
            if not hit or not {w.strip() for w in hit.group(1).split(",")}.issubset(ALLOWED):
                raise ValueError(f"Unexpected axioms for {decl}\n{proc.stdout[-2500:]}")
            total += 1
        print(f"{name} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks", flush=True)

    for mod, filename, expected in SOURCES:
        src = (repo / filename).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != expected:
            raise ValueError(f"Different source for {filename}. Check the commit in README.md.")
        check(mod, src.decode())
    for name, decls in CHECKS.items():
        check(name, (HERE / f"{name}.lean").read_text(), decls.split())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="triangular-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
