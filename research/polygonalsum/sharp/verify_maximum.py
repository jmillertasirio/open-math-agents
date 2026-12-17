"""Check the exact maximum in A373421 with the external final proof by @damred.

The final input is proofs/oeis-a373421.R1.H2.R1.H2.R1.H2.lean in PR #304418
on lefttosolve2/open-math-agents, commit 97ca0ed553c714c376be6f4ac391135c586be35a.
Git blob 8cdd5c6c67e61fe67134a8f3868d612242ae89cf. See README.md for retrieval.
No network operations are made by this script.
"""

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
    [
        "statements/oeis-a373421.lean",
        "OMAStatements/S_oeis_a373421",
        "2465e00a9de5e0d05b82a86c5a899b6e657e2b939be7e1de16239f04194cd7ad",
        "",
    ],
    [
        "reductions/oeis-a373421.R1.lean",
        "OMAReductions/R_oeis_a373421_R1",
        "ef2442def6ddac80c12d20c7de950e00e18ece9ca01f9082f295bf5bf0fbc8b0",
        "OMA.R_oeis_a373421_R1.main",
    ],
    [
        "reductions/oeis-a373421.R1.H2.R1.lean",
        "OMAReductions/R_oeis_a373421_R1_H2_R1",
        "d489e513d8fda17970d1e10bdef7957ea6c5d6f6922bdba16ae33816edca50b7",
        "OMA.R_oeis_a373421_R1_H2_R1.main",
    ],
    [
        "reductions/oeis-a373421.R1.H2.R1.H2.R1.lean",
        "OMAReductions/R_oeis_a373421_R1_H2_R1_H2_R1",
        "a7226dcd2e3d3179bd906396ae7ee14b81c138c1848df27d7a00e36762dea1e7",
        "OMA.R_oeis_a373421_R1_H2_R1_H2_R1.main",
    ],
    [
        "proofs/oeis-a373421.R1.H1.lean",
        "Except",
        "a0dbdf47aad1c323cb3245f946932ca277379cb6c908efa68181dc71766a7315",
        "OMA.exception",
    ],
    [
        "proofs/oeis-a373421.R1.H2.R1.H1.lean",
        "First",
        "e0e7fd67862b05fd67696c6054c7c3a27236da988725a1f531713ac9607c0367",
        "OMA.initial",
    ],
    [
        "proofs/oeis-a373421.R1.H2.R1.H2.R1.H1.lean",
        "Five",
        "ead66fcb0ff10101ae80bad6ef0b2b06ca68cb661d5b18019b70ef2acc0fc4ae",
        "OMA.byfive",
    ],
    [
        "reductions/oeis-a373421.R1.H2.R2.lean",
        "OMAReductions/R_oeis_a373421_R1_H2_R2",
        "8520b79a88f32da4a8ad18ca6b1e07724205bca604ffd9ce0b778d1103015ad0",
        "OMA.R_oeis_a373421_R1_H2_R2.main",
    ],
]
LAST_SHA256 = "de383f6fee9510d54f0cffd26d4e0ddefb8f9519270d60c5f518f2d5e206955e"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inputs(repo, last):
    for file, mod, pin, final in PINS:
        raw = (repo / file).read_bytes().replace(b"\r\n", b"\n")
        if sha256(raw).hexdigest() != pin:
            raise ValueError(f"Unexpected upstream source {file}")
        text = raw.decode()
        if file.startswith("proofs/"):
            key = "theorem OMA.solution "
            if text.count(key) != 1:
                raise ValueError(f"Ambiguous final declaration in {file}")
            text = text.replace(key, "theorem " + final + " ")
        yield mod, text, final
    raw = last.read_bytes()
    if sha256(raw).hexdigest() != LAST_SHA256:
        raise ValueError(
            f"Expected @damred's pinned PR #304418 source, sha256 {LAST_SHA256}"
        )
    for mod, name in [
        ("Indices", "PentagonalTail.pentagonal_monotone"),
        ("TableData", "PentagonalTable.length"),
        ("Table", "PentagonalTable.complete"),
    ]:
        yield mod, (HERE.parent / f"{mod}.lean").read_text(), name
    yield "Last", raw.decode(), "OMA.solution"
    yield "Maximum", (HERE / "Maximum.lean").read_text(), "verify_maximum"
    yield (
        "Complete",
        (HERE / "Complete.lean").read_text(),
        "verify_table count_exceptions",
    )


def verify(repo, modules, out, replay):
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

    for mod, source, final in modules:
        names = final.split()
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
        if mod in ("Indices", "TableData", "Table", "Maximum", "Complete"):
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

    print(f"Combined maximum and full table verified, {total} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[2])
    parser.add_argument(
        "--last", type=Path, required=True, help="pinned Lean source from PR #304418"
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="also replay the compiled modules using leanchecker",
    )
    args = parser.parse_args()
    repo = args.repo.resolve()
    modules = list(inputs(repo, args.last))
    with tempfile.TemporaryDirectory(prefix="pentagonal-maximum-") as tmp:
        verify(repo, modules, Path(tmp), args.replay)
