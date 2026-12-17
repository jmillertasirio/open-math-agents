"""Replay the A373617 results in a fresh directory with the pinned upstream sources."""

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
        "statements/oeis-a373617.lean",
        "OMAStatements/S_oeis_a373617",
        "968134560023faa9e33846ec9993b70cf819a0b3ce620ccdc37074b8350a81a8",
        [],
    ),
    (
        "reductions/oeis-a373617.R1.lean",
        "OMAReductions/R_oeis_a373617_R1",
        "fa2773f9eaa6d6e713ea7b132546186b2005a203bd4698edf9bae324b12a9ca5",
        [],
    ),
    (
        "reductions/oeis-a373617.R1.H2.R1.lean",
        "OMAReductions/R_oeis_a373617_R1_H2_R1",
        "55183937b69dad09924bdefab7a0ac38ed1e674aa0051329e63601a44002bac1",
        ["OMA.R_oeis_a373617_R1_H2_R1.main"],
    ),
]
LOCAL = ["Reduction", "Evidence", "Listed", "Witness", "Samples"]
STEPS = [
    (
        "proofs/oeis-a373617.R1.H1.lean",
        "VerifiedPrefix",
        "d11e5910777ac372eb72c5b60e782757ac236bd6088eac2ed232dc5ab776666d",
        "prefix373617",
    ),
    (
        "proofs/oeis-a373617.R1.H2.R1.H1.lean",
        "VerifiedSplit",
        "65be4696af222c80f719be53acd888255e08aa2fe83f1db9b086ff6e15343639",
        "residues373617",
    ),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(source):
    scope = []
    # A comment can contain text that looks like a declaration.
    # These modules have no quoted tokens or nested block comments.
    code = re.sub(r"/-.*?-/", "", source, flags=re.S)
    if "/-" in code or "-/" in code or '"' in code:
        raise ValueError("Unexpected nested comment or quoted token")
    for line in code.splitlines():
        line = line.partition("--")[0]
        line = line.removeprefix("private ")
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end ") and scope.pop() != line.split()[1]:
            raise ValueError(f"Unbalanced namespace near {line}")
        if line.startswith(("theorem ", "lemma ")):
            yield ".".join(scope + [line.split()[1]])
    if scope:
        raise ValueError(f"Unbalanced namespaces {scope}")


def verify(repo, out, replay, full):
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
        if proc.returncode or (not upstream and "warning:" in proc.stdout):
            print(proc.stdout, proc.stderr)
            proc.check_returncode()
            raise ValueError(f"Unexpected warning in {mod}")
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
    if full:
        for path, mod, pin, final in STEPS:
            src = (repo / path).read_bytes().replace(b"\r\n", b"\n")
            if sha256(src).hexdigest() != pin:
                raise ValueError(f"Different upstream source in {path}")
            old = "theorem OMA.solution :"
            text = src.decode()
            if text.count(old) != 1:
                raise ValueError(f"Unexpected declaration in {path}")
            text = text.replace(old, "theorem OMA." + final + " :")
            check(mod, text, True, ["OMA." + final])
        check("Assembly", (HERE / "Assembly.lean").read_text())
    print(f"All {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--replay", action="store_true")
    parser.add_argument(
        "--full",
        action="store_true",
        help="include the two pinned earlier proofs and Assembly.lean",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="practical-fourteen-") as tmp:
        verify(args.repo.resolve(), Path(tmp), args.replay, args.full)
