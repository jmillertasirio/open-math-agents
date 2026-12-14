"""Verify all A377224 results against pinned parents in an empty Lean directory."""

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
    ("OMAStatements/S_oeis_a377224", "statements/oeis-a377224.lean",
     "2b99cc692a224c82185d02b548381a4184fc740239f4a00b0fe474a968f969f6"),
    ("OMAReductions/R_oeis_a377224_R2", "reductions/oeis-a377224.R2.lean",
     "4d394f59565e1fa9fe2de0a34f7212e2c9b22b14e4e7752683921b67df760454"),
]
PREFIX = "OMA.R_oeis_a377224_R2_H3_R1."
CHECKS = {
    "Reduction": PREFIX + "main " + " ".join(PREFIX + "Quinary." + decl for decl in [
        "Legendre.three_squares_of_squarefree", "Legendre.three_squares_squarefree",
        "w_spec", "form", "band", "checked", "transport", "preserve", "adjugate",
        "next_power", "roots", "secant", "initial", "Sound.move", "Sound.pair",
        "linked_next", "Carries.advance", "Carries.marked", "Point.permute", "undo_dot", "undo_multiple",
        "Swaps.rep", "Swaps.action", "N3.match_coord", "N3.match_dot", "N3.minor", "N3.match_row",
        "fresh3_correct", "linked_of_fast", "mem_chunks", "mem_selected", "unscale_det", "high_power", "parallel_mul",
        "same_norm", "tag_more", "playsSingle", "playsDouble", "forced", "exclude",
        "pair_test", "triple_test", "detected", "library_safe", "ram3", "ram7",
        "mixed3", "pair7", "exceptions", "upper", "from_exception",
    ]),
    "Square": "OMA.solution " + " ".join("FiveSquare." + decl for decl in [
        "Legendre.three_squares_squarefree", "choose", "quaternion", "row", "rotate", "divisible",
    ]),
    "Original": " ".join("FiveWays." + decl for decl in [
        "ordered", "billion", "nonsquarefree", "via_primes", "progression",
    ]),
    "Unique": " ".join("FiveCount." + decl for decl in [
        "sweep", "many", "strict", "many_not_once", "small_term", "mem",
        "length_once", "small_count", "small", "exactly_one",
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
            if f"'{decl}' does not depend on any axioms" in proc.stdout:
                total += 1
                continue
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
    with tempfile.TemporaryDirectory(prefix="quinary-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
