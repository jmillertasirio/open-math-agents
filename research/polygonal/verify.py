"""Rebuild the complete Lean proof of A287616 in a fresh directory."""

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
ROOT = "OeisA287616.conjecture.R1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DIGEST = {
    ROOT: "62870df1cacadfd176e461da45c37755e789f73079994148090fbff03e795b33",
    ROOT + ".H2.R1": "752524384a79f23a66f226673ddeb4c563229925e7dd90d41ba5e4a977988e78",
    ROOT + ".H1": "d07f5202cd5f020c3e1bc7208a2142679d7f83fabcfcddaab4e55ac61bcba3ab",
    ROOT + ".H2.R1.H1": "7f585dbddc67af1d512cf4a0e0773abf04ed0f6726c6527601d6e51757ce3ce9",
    "287616": "0ba90245c221309a419e0b0bbba7889c715083a981a00d8894bcfefa0309c7c9",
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
    pinned(project / "FormalConjectures" / "OEIS" / "287616.lean")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    subprocess.run([lake, "build", "FormalConjectures.OEIS.«287616»"],
                   cwd=project, env=env, check=True)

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

    for name in (ROOT, ROOT + ".H2.R1"):
        build("OMAReductions/R_" + name.replace(".", "_"), pinned(repo / "reductions" / (name + ".lean")))
    for name, label in ((ROOT + ".H1", "Seed"), (ROOT + ".H2.R1.H1", "Mixed")):
        src = pinned(repo / "proofs" / (name + ".lean"))
        # The site gives every submission the same exported theorem name.
        if src.count("theorem OMA.solution :") != 1:
            raise ValueError(f"Unexpected theorem declaration in {name}")
        build(label, src.replace("theorem OMA.solution :", f"theorem OMA.solution{label} :"))
    build("OddCase", (HERE / "OddCase.lean").read_text())
    build("All", (HERE / "All.lean").read_text())
    names = ["OMA.solutionSeed", "OMA.solutionMixed", "OddOrbit.batch_sound",
             "OddOrbit.fixed_point", "OddOrbit.certified", "OMA.solution",
             "Polygonal.complete", "Polygonal.explicit_sum"]
    audit = out / "Axioms.lean"
    audit.write_text("import All\n" + "".join(f"#print axioms {x}\n" for x in names))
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
    with tempfile.TemporaryDirectory(prefix="polygonal-") as build_dir:
        verify(args.repo.resolve(), Path(build_dir).resolve())
