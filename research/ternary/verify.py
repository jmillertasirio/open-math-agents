"""Verify all A253187 results against pinned parents in an empty Lean directory."""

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
    ("FormalConjectures/OEIS/253187", ".oma/formal-conjectures/FormalConjectures/OEIS/253187.lean",
     "17993ac1614b23e560f17f1a76270921441b8696321eacbe2c2c6bfa95f80fbe"),
    ("OMAReductions/R_OeisA253187_conjecture_2_R2", "reductions/OeisA253187.conjecture_2.R2.lean",
     "8ccb5fd843e7944cc2d257b5e6ae913f05a787b825bdd7ec8689e8744bee326e"),
    ("OMAReductions/R_OeisA253187_conjecture_2_R2_H2_R1", "reductions/OeisA253187.conjecture_2.R2.H2.R1.lean",
     "4df8a94703885ab5daeef36d9362ffc04d8839865b4c048b44373775e1857b4d"),
]
# The two step proofs have the same public theorem name and are audited separately.
CHECKS = {
    "Seven": "SevenThree.case7 SevenThree.descent SevenThree.terminal OMA.solution",
    "Five": "ThreeFive.case3 ThreeFive.case5 ThreeFive.descent ThreeFive.terminal OMA.solution",
    "Seed": "ElevenThree.seed ElevenThree.terminal ElevenThree.construct ElevenThree.descent",
    "AlongSeven": "ElevenThree.primitiveAtSeven ElevenThree.choiceSeven ElevenThree.splitSeven",
    "Binary": "ElevenThree.binary ElevenThree.unimodular ElevenThree.chooseBasis",
    "Project": "ElevenThree.project",
    "Neighbor": "ElevenThree.binaryGram ElevenThree.neighbor",
    "Factor": "ElevenThree.primePrimitive ElevenThree.squareRep ElevenThree.repeated",
    "Wave": "PolygonCheck.sweep",
    **{f"Band{x}": f"PolygonCheck.pair{x}" for x in (513, 510, 57, 59, 65, 67, 75)},
    "Conversions": "PolygonCheck.countPositive PolygonCheck.finiteDiagonal",
    "ThroughBillion": "PolygonCheck.both",
    "Covered": "ElevenThree.diagonal",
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
            if not hit or not set(hit.group(1).split(", ")).issubset(ALLOWED):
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
    with tempfile.TemporaryDirectory(prefix="ternary-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
