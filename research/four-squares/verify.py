"""Rebuild the complete Lean proof of A335624 in a fresh directory."""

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
ROOT = "oeis-a335624"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DIGEST = {
    "oeis-a335624": "2f90b2733a35b68ca91daf7d0f8790693287cea5fb9c157abc4594eaf78a7794",
    "oeis-a335624.R1": "48b57773583cc06d33d57c554b74a5fb30166370edcaaa2347b2e9523898fac3",
    "oeis-a335624.R1.H3": "9eff21fc6aaa4f5ac5ff277dec40835a9baf4129102089f013534d6865a16516",
    "oeis-a335624.R1.H4": "29f5bd37fc63428ca95ab28d787d3820ffe4f07733ce6e1bd72b62e7be5583a2",
    "oeis-a275678.R2.H1": "1e7f7902ec0f6ae89022b35b51e821f60dcaafa00ac21c89fc3fb6cb0c410931",
}


def pinned(path):
    source = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != DIGEST[path.stem]:
        raise ValueError(f"Unrecognized version of {path.name}. See commit pins in README.md.")
    return source.decode()


def verify(repo, out):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env["LEAN_PATH"] = str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH")
    env["MIMALLOC_PURGE_DELAY"] = "0"
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)

    def build(name, source):
        t = time.monotonic()
        src = out / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source)
        print(f"Checking {name}", flush=True)
        cmd = [lean, "-j1", "-DElab.async=false", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-R", str(out), "-o", str(src.with_suffix(".olean")), str(src)]
        proc = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
        if proc.returncode:
            print(proc.stdout[-8000:])
            print(proc.stderr[-4000:])
            proc.check_returncode()
        print(f"{name} passed in {time.monotonic()-t:.1f} s", flush=True)

    build("OMAStatements/S_oeis_a335624", pinned(repo / "statements" / (ROOT + ".lean")))
    build("OMAReductions/R_oeis_a335624_R1", pinned(repo / "reductions" / (ROOT + ".R1.lean")))
    for label in ("H3", "H4"):
        name = ROOT + ".R1." + label
        src = pinned(repo / "proofs" / (name + ".lean"))
        if src.count("theorem OMA.solution :") != 1:
            raise ValueError(f"Unexpected theorem in {name}")
        build(label, src.replace("theorem OMA.solution :", f"theorem OMA.solution{label} :"))
    # Dirichlet's proof, formalized by @northwind-forge in PR 210530.
    src = pinned(repo / "proofs" / "oeis-a275678.R2.H1.lean")
    start = src.index("namespace ThreeSquares")
    end = src.index("end ThreeSquares") + len("end ThreeSquares")
    build("Leg", "import Mathlib\n\n/-! Legendre's theorem by @northwind-forge. -/\n" + src[start:end] + "\n")
    for name in ("Transfer", "Windows", "Choice", "Cert1", "Cert2", "Complete"):
        build(name, (HERE / f"{name}.lean").read_text())
    names = ["ThreeSquares.three_squares", "OMA.solutionH3", "OMA.solutionH4"]
    names.extend("FourWindows." + name for name in (
        "table13", "transfer", "prescribed", "ordinary", "window", "finite1", "finite2",
        "largeOdd", "largeEven", "largeTwice", "step1", "step2", "complete", "explicit_result"
    ))
    audit = out / "Axioms.lean"
    audit.write_text("import Complete\n/-! Axiom audit. -/\n" + "".join(f"#print axioms {x}\n" for x in names))
    report = subprocess.check_output([lean, "-R", str(out), str(audit)], cwd=project, env=env, text=True)
    print(report.rstrip())
    for name in names:
        hit = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        if not hit or not set(hit.group(1).split(", ")).issubset(ALLOWED):
            raise ValueError(f"Unexpected axiom report for {name}")
    print(f"All {len(names)} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="four-squares-") as build_dir:
        verify(args.repo.resolve(), Path(build_dir).resolve())
