"""Rebuild the submitted four-row reduction and the expanded square tables with Lean."""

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
    ("OMAReductions/R_OeisA255916_conjecture_2_R1", "reductions/OeisA255916.conjecture_2.R1.lean",
     "d2b1994dd712b23f80381be662dbfd23724a8a331917e8ca32e940f5d3b5b0a8"),
    ("OMAReductions/R_OeisA255916_conjecture_2_R1_H1_R1",
     "reductions/OeisA255916.conjecture_2.R1.H1.R1.lean",
     "d76f75311edaee78aeb39fc9d7af71b7557ed6a4b34fd755465c0eb4362f2bbc"),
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
    if namespace or not found:
        raise ValueError(f"Check namespaces in {module}")
    return " ".join(found)


CHECKS = {
    module: names(module)
    for module in ("Reduction LiftCore AllSixth AllNinth "
                   "AllRare ExceptNine AllTableSix AllTableEight AllSigns Extended").split()
}


def verify(repo, out, replay):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1", MIMALLOC_PURGE_DELAY="0",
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
        if names and replay:
            bindir = Path(lean).parent
            checker_env = dict(env, PATH=str(bindir) + os.pathsep + env["PATH"])
            subprocess.run([str(bindir / "leanchecker"), "-v", name], cwd=project,
                           env=checker_env, check=True)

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
    parser.add_argument("--replay", action="store_true", help="Also run leanchecker after each local module.")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="four-rows-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay)
