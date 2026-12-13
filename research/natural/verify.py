"""Replay the (4,5,6) reduction and its direct consequences in an empty Lean project."""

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
    ("FormalConjectures/OEIS/160324", ".oma/formal-conjectures/FormalConjectures/OEIS/160324.lean",
     "d1d1e3c6e854d4b19ca24fac0a454a302abc668ec745cfba5cdf214c4a3e46b7"),
    ("OMAReductions/R_OeisA160324_conjecture2_R1", "reductions/OeisA160324.conjecture2.R1.lean",
     "a0fbab4dd704276fbcac82a06998d0d6f66d05ea5a03b2af035d015523475534"),
    ("OMAReductions/R_OeisA160324_conjecture2_R1_H1_R1",
     "reductions/OeisA160324.conjecture2.R1.H1.R1.lean",
     "9a7a4665b9288aa37bb3759f98f83e8578960612655c0d302c4c93f251290377"),
]
PREFIX = "OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2."
CHECKS = {
    "Reduction": PREFIX + "main " + " ".join(PREFIX + "Ordinary456." + d for d in [
        "Legendre.three_squares_of_squarefree", "Legendre.dvd_of_dvd_sq_add", "Legendre.even_padicValNat_sq_add", "Legendre.form_is_two_squares", "Legendre.mink",
        "Legendre.three_squares_core", "Legendre.exists_sq_add_dvd", "Legendre.jacobi_eq_neg_one", "Legendre.exists_aux_one", "Legendre.exists_aux_two",
        "Legendre.exists_aux_three", "Legendre.three_squares_squarefree", "V.ext", "sqs", "ev_mul",
        "dot_row", "transpose", "dot_scale", "right_scale", "dot_add",
        "norm_scale", "ev_scale", "scale_ev", "ev_id", "similar",
        "of_sf", "permute", "split_prime", "quat_mul", "choose_quat",
        "primitive_image", "primitive_mul", "lift_all", "primitive_sphere", "poly",
        "counted", "squares", "even_sq", "sort_seed", "turn",
        "start", "red_dot", "red_ev", "red_self", "scale2",
        "red_right", "red_factor", "red_zero", "get_scale", "left_red",
        "red_norm", "add_red", "cancel_scale", "back", "forward",
        "unit_move", "unit_primitive", "Line.symm_map", "Line.trans", "Line.divisible",
        "Line.unscale", "move_p", "shapes", "sign_eq", "sign_res",
        "signs", "pulled", "foreign", "Forces.join", "witness_false",
        "conflict_false", "odd_row", "branch_forced", "alternatives", "covered",
        "cross_ev", "cross_scale", "mirror_ev", "cross_step", "mirror_zero",
        "orth_axis", "dual_sum", "pin", "pow_vanish", "parallel",
        "short", "rounds_mem", "mod3", "project", "has_link",
        "link_sound", "initial", "land", "on_road", "go3",
        "gop", "go", "compatible", "inspect", "cell_ok",
        "surviving", "active", "powers", "fromBook", "w_succ",
        "w_mono", "band", "glue", "part0", "part1",
        "part2", "part3", "part4", "part5", "part6",
        "part7", "part8", "part9", "part10", "part11",
        "part12", "part13", "part14", "part15", "part16",
        "part17", "part18", "part19", "part20", "part21",
        "billion", "ready5", "ready7", "paths5", "paths7",
        "splitStates", "check5_0", "check5_1", "check5_2", "check5",
        "check7_0", "check7_1", "check7_2", "check7_3", "check7",
        "hit5", "hit7", "classes", "of_sector", "sector_of",
        "residual",
    ]),
    "Original": " ".join("NaturalIndices." + d for d in [
        "counted_iff", "norm_iff", "on_classes", "initial", "residue_square",
        "consecutive", "conjecture1_cases", "four_square", "conjecture2_three", "conjecture4_three",
        "infinitely_many", "exact_remainder",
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
    with tempfile.TemporaryDirectory(prefix="ordinary-456-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
