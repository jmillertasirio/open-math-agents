"""Verify all A255916 results against pinned parents in an empty Lean directory."""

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
    ("FormalConjectures/OEIS/255916", ".oma/formal-conjectures/FormalConjectures/OEIS/255916.lean",
     "343e1a4e6bf541323e4a68acc5a5cde1723b4141765e42009a6f9bef736ace37"),
    ("OMAReductions/R_OeisA255916_conjecture_1_R1", "reductions/OeisA255916.conjecture_1.R1.lean",
     "919396bcb7507b44fc9e812f9d700eb99e2f4696c15d398fbad4aa9e37da020f"),
    ("OMAReductions/R_OeisA255916_conjecture_1_R1_H1_R2", "reductions/OeisA255916.conjecture_1.R1.H1.R2.lean",
     "bed3e03afd886d4bb1fc4da0d17c675b9c004a9813f464327e3230b74aef2170"),
]
PREFIX = "OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1."
CHECKS = {
    "SquareProof": " ".join([
        "OMA.solution", "Heptagonal.primeSquare", "Heptagonal.seed",
        "Heptagonal.pair", "Heptagonal.exclude11_17", "Heptagonal.auxiliary"
    ]),
    "Squarefree": " ".join(PREFIX + decl for decl in [
        "main", "singlePrime", "Heptagonal.early", "Heptagonal.seed", "Heptagonal.liftAtThree",
        "Heptagonal.impossible", "Heptagonal.settle", "Heptagonal.orient",
        "Wave.completed", "Wave.sweep", "Wave.G7", "Wave.P8", "Wave.P9", "Wave.sumOf", "Wave.billion",
        *(f"Heptagonal.single{q}" for q in (13, 17, 19, 23, 29, 37, 47, 83, 101, 107, 109)),
        *(f"Wave.run{a}{b}" for a in (1, 3) for b in (1, 3, 5)),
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
    with tempfile.TemporaryDirectory(prefix="heptagonal-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
