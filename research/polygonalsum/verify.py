"""Replay the A373421 results in a fresh directory with the pinned upstream sources."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
import time
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = [
    (
        "statements/oeis-a373421.lean",
        "OMAStatements/S_oeis_a373421",
        "2465e00a9de5e0d05b82a86c5a899b6e657e2b939be7e1de16239f04194cd7ad",
        [],
    ),
    (
        "reductions/oeis-a373421.R1.lean",
        "OMAReductions/R_oeis_a373421_R1",
        "ef2442def6ddac80c12d20c7de950e00e18ece9ca01f9082f295bf5bf0fbc8b0",
        [],
    ),
    (
        "reductions/oeis-a373421.R1.H2.R2.lean",
        "OMAReductions/R_oeis_a373421_R1_H2_R2",
        "8520b79a88f32da4a8ad18ca6b1e07724205bca604ffd9ce0b778d1103015ad0",
        ["OMA.R_oeis_a373421_R1_H2_R2.main"],
    ),
]
LOCAL = [
    "Seven",
    "Shifts",
    "Concentration",
    "Indices",
    "Capacity",
    "Screen",
    "Layers",
    "Separate",
    "Close",
    "Eventual",
    "TerminalGrid",
    "TerminalResidues",
    "TerminalCap",
    "TerminalBridge",
    "Spacing",
    "Explicit",
    "Factors",
    "FactorScreen",
    "FactorLayers",
    "FactorRoots",
    "Split",
    "FactorTerminal",
    "FactorBridge",
    "FactorHit",
    "Uniform",
    "TableData",
    "Table",
    "Product",
    "Eliminate",
    "Rich",
    "OneLayer",
    "Within",
    "AllLifts",
    "AllClasses",
    "Pigeon",
    "Reserve",
    "Effective",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(source):
    scope = []
    for line in source.splitlines():
        line = line.removeprefix("private ")
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end ") and scope.pop() != line.split()[1]:
            raise ValueError(f"Unbalanced namespace near {line}")
        if line.startswith(("theorem ", "lemma ")):
            yield ".".join(scope + [line.split()[1]])
    if scope:
        raise ValueError(f"Unbalanced namespaces {scope}")


def verify(repo, out, replay, witnesses=None):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit("Run tools/oma.sh setup at the repository root first.")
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
        PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
        LEAN_PATH=str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH"),
    )
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    total = 0

    def check(mod, source, upstream=False, external=()):
        nonlocal total
        names = list(external) if upstream else list(declarations(source))
        if not upstream and not names:
            raise ValueError(f"No theorem names found in {mod}")
        f = out / (mod + ".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(source + "".join(f"\n#print axioms {name}\n" for name in names))
        cmd = [
            lean,
            "-j1",
            "-DElab.async=false",
            "-R",
            out,
            "-o",
            f.with_suffix(".olean"),
        ]
        if not upstream:
            cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
        start = time.monotonic()
        proc = subprocess.run(
            cmd + [f], env=env, cwd=project, capture_output=True, text=True
        )
        if proc.returncode:
            print(proc.stdout, proc.stderr)
            proc.check_returncode()
        report = proc.stdout.replace(f"'_private.{mod}.0.", "'")
        for name in names:
            if f"'{name}' does not depend on any axioms" in report:
                continue
            hit = re.search(
                r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",
                report,
            )
            if not hit or not {x.strip() for x in hit.group(1).split(",")}.issubset(
                ALLOWED
            ):
                raise ValueError(
                    f"Bad or missing axiom report for {name}\n{proc.stdout}"
                )
        total += len(names)
        print(
            f"{mod} passed in {time.monotonic() - start:.1f} s with {len(names)} axiom checks",
            flush=True,
        )
        if replay and names:
            subprocess.run(
                [lean.parent / "leanchecker", "-v", mod.replace("/", ".")],
                cwd=project,
                env=env,
                check=True,
            )

    for file, mod, pin, names in PINS:
        src = (repo / file).read_bytes().replace(b"\r\n", b"\n")
        if sha256(src).hexdigest() != pin:
            raise ValueError(f"Different upstream source in {file}")
        check(mod, src.decode(), True, names)
    for mod in LOCAL:
        check(mod, (HERE / (mod + ".lean")).read_text())
    if witnesses:
        from sharp.lean_witnesses import modules

        done = 0
        for mod, source in modules(witnesses):
            check(mod, source)
            done += len(list(declarations(source)))
        print(f"Checked all 62,247 representations in {done} blocks.")
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true")
    parser.add_argument(
        "--witnesses",
        type=Path,
        help="also check the full output of sharp/finite.py --save",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="pentagonal-sum-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay, args.witnesses)
