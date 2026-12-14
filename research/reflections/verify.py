"""Check the three-square reduction, constants and literature interface."""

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
SOURCE = "FormalConjectures/OEIS/240088"
DIGEST = "64a8ce1de605a37c85482ce06bc291c5e3815120baff574c2ee7a9520ecb8cbd"
PARENT = "OMAReductions/R_OeisA240088_conjecture_R3"
PARENT_PATH = "reductions/OeisA240088.conjecture.R3.lean"
PARENT_DIGEST = "a0f2e6289beb25de2ac19db8782a80bf65f7517e0255ebde7ace9656e8380fe3"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = (
    "Walk Cones Digits Box Words Marks Forms Forbid Tally Sphere "
    "Packed Rules Counts Growth Billion Lower Estimate Classes"
).split()

MORE = (
    "Ten Reps Small Rows Panel1 Panel2 Panel3 Panel4 Panel5 Panel6 "
    "Panel7 Panel8 Panel9 Panel10 Abundant Fit Prism Arrows Project "
    "Fiber Total Rates Conduct Effective Final"
).split()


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


def inspect_axioms(decls, output):
    for symbol in decls:
        if f"'{symbol}' does not depend on any axioms" in output:
            continue
        hit = re.search(
            r"'" + re.escape(symbol) + r"' depends on axioms: \[([^\]]*)\]", output
        )
        if not hit or not {s.strip() for s in hit[1].split(",")} <= ALLOWED:
            raise ValueError(
                f"Unexpected or missing axiom report for {symbol}\n{output[-1500:]}"
            )
    return len(decls)


def verify(repo, out, *, replay=False, more=False):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Please run tools/oma.sh setup in {repo} first.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output(
            [lake, "env", *args], cwd=project, text=True
        ).strip()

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
        raise ValueError(
            f"Different source for {SOURCE}.lean. Check the revision in README.md."
        )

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
        if name == PARENT:
            cmd.insert(1, "-DmaxHeartbeats=800000")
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
                [lean.parent / "leanchecker", "-v", name],
                cwd=project,
                env=env,
                check=True,
            )
        print(
            f"{name} passed in {time.monotonic() - start:.1f} s with {count} axiom checks",
            flush=True,
        )
        return count

    def local(name, folder=HERE):
        path = folder / f"{name}.lean"
        source = path.read_text()
        return check(name, source, declarations(name, source))

    check(SOURCE, original.decode())
    parent = (repo / PARENT_PATH).read_bytes().replace(b"\r\n", b"\n")
    if sha256(parent).hexdigest() != PARENT_DIGEST:
        raise ValueError(
            f"Different source for {PARENT_PATH}. Check the revision in README.md."
        )
    check(PARENT, parent.decode())
    total = sum(map(local, MODULES))
    if more:
        total += sum(local(name, HERE / "more") for name in MORE)
    print(f"All {total} axiom checks passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument(
        "--replay", action="store_true", help="Replay the modules with leanchecker."
    )
    parser.add_argument(
        "--more", action="store_true", help="Also verify the multiplicity results."
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="reflections-") as tmp:
        verify(args.repo.resolve(), Path(tmp), replay=args.replay, more=args.more)
