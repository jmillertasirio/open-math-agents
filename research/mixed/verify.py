"""Check the sharp cutoffs and all 119 rows of A255916 in an empty Lean directory."""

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

from rows import generate

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = [
    ("FormalConjectures/OEIS/255916", ".oma/formal-conjectures/FormalConjectures/OEIS/255916.lean",
     "343e1a4e6bf541323e4a68acc5a5cde1723b4141765e42009a6f9bef736ace37"),
]
BANDS = ["w_succ", "w_mono", "band", "glue"]
END = ["size", "full", "listed", "extra", "obstruction", "plateau", "billion", "gap"]


def verify(repo, out, jobs, emit):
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
                continue
            if not hit or not {w.strip() for w in hit.group(1).split(",")}.issubset(ALLOWED):
                raise ValueError(f"Unexpected axioms for {decl}\n{proc.stdout[-2500:]}")
        print(f"{name} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks", flush=True)
        return len(names)

    for mod, filename, expected in SOURCES:
        src = (repo / filename).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != expected:
            raise ValueError(f"Different source for {filename}. Check the commit in README.md.")
        check(mod, src.decode())
    def module(name, names):
        return check(name, (HERE / f"{name}.lean").read_text(), ["Mixed." + d for d in names])

    total += module("ABand", BANDS)
    for m in (7, 5):
        total += module(f"Cut{m}", [f"Cut{m}.necessary", f"Cut{m}.sharp"])
    rows = list(generate())
    if len(rows) != 119:
        raise ValueError("Expected 119 rows")
    if emit:
        emit.mkdir(parents=True, exist_ok=True)
        for name, source in rows:
            (emit / f"{name}.lean").write_text(source)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(check, name, source, [f"Mixed.{name}.billion"])
                   for name, source in rows]
        for future in futures:
            total += future.result()
    total += module("All", [f"Cut{m}.{d}" for m in (7, 5) for d in END])
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--emit", type=Path, help="also save the generated row modules here")
    parser.add_argument("--jobs", type=int, default=1, help="parallel row checks")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mixed-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.jobs, args.emit)
