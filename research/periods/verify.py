"""Rebuild and audit the binary period-set recurrence and a finite certificate."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from generate import generate

HERE = Path(__file__).resolve().parent
STATEMENT = "1389c5f47bb186ac07ed8b191a174835abb1f9574a8a3343a32ec71f6d18cb3a"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sharp_example(n, out):
    limit = n - 13
    extra = ""
    names = ["sharp"]
    if limit >= 267:
        extra = """
theorem at267 :
    gapAt 267 = 7890 ∧ quarter 267 = 7729 ∧ 48 * gapAt 267 + 1 = 49 * quarter 267 :=
  exceptional (sharp 267 (by decide) (by decide))

theorem tooLarge : ¬ (∀ n : ℕ, 1 ≤ n → 49 * quarter n ≤ 48 * gapAt n) := by
  intro h
  have x := h 267 (by decide)
  have y := at267.2.2
  omega
"""
        names += ["at267", "tooLarge"]
    name = f"Extrema{n}"
    text = f"""import Range{n}
import Sharp

namespace PeriodCertificate.Example{n}
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem sharp : ∀ n : ℕ, 1 ≤ n → n ≤ {limit} → sharpBounds n (gapAt n) (quarter n) :=
  sharp_sound weight_ok checked (by decide +kernel)
{extra}
end PeriodCertificate.Example{n}
"""
    (out / f"{name}.lean").write_text(text)
    return name, [f"PeriodCertificate.Example{n}.{s}" for s in names]


def verify(repo, out, limit, jobs, budget):
    project = repo / ".oma" / "formal-conjectures"
    if not (project / ".lake").is_dir():
        raise SystemExit(f"Missing prepared Lean project at {project}. See README.md.")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")

    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=project, text=True).strip()

    lean = lake_env("which", "lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + lake_env("printenv", "LEAN_PATH")
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env["MALLOC_MMAP_THRESHOLD_"] = "65536"
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)

    def build(name, strict=True):
        src = out / f"{name}.lean"
        opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if strict else []
        start = time.monotonic()
        # Each invocation runs the declarations sequentially. This keeps
        # independent kernel checks from holding temporary memory together.
        subprocess.run([lean, "-j1", "-DElab.async=false", *opts, "-R", str(out),
                        "-o", str(src.with_suffix(".olean")), str(src)],
                       cwd=project, env=env, check=True)
        print(f"{name} passed in {time.monotonic() - start:.1f} s", flush=True)

    data = (repo / "statements" / "oeis-a005434.lean").read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != STATEMENT:
        raise SystemExit("Unexpected statement revision. See the commit pin in README.md.")
    statement = "OMAStatements/S_oeis_a005434"
    (out / "OMAStatements").mkdir()
    (out / f"{statement}.lean").write_bytes(data)
    build(statement, strict=False)
    for name in ["Count", "Check", "Chunks", "Sound", "Bands", "Sharp"]:
        shutil.copyfile(HERE / f"{name}.lean", out / f"{name}.lean")
        build(name)

    names = ["OMA.MarkedBorders." + j for j in ("border_count", "grouped", "unique", "jump", "bands")]
    names += ["OMA.R_oeis_a005434_R2.main", "PeriodCertificate.count",
              "PeriodCertificate.verified", "PeriodCertificate.verifiedBands",
              "PeriodCertificate.sharp_sound", "PeriodCertificate.exceptional"]
    imports = ["Bands", "Sharp"]
    if limit:
        N = limit + 13
        groups = generate(N, out, target=budget)
        build(f"Data{N}")
        build(f"Margins{N}")
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(build, groups))
        build(f"Range{N}")
        example, new_names = sharp_example(N, out)
        build(example)
        imports = [example]
        names += new_names
        names += [f"PeriodCertificate.Example{N}." + j for j in ("result", "last", "both")]

    audit = out / "Audit.lean"
    audit.write_text("".join(f"import {x}\n" for x in imports) +
                     "".join(f"#print axioms {x}\n" for x in names))
    report = subprocess.check_output([lean, "-R", str(out), str(audit)],
                                     cwd=project, env=env, text=True)
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        if not match or not set(match[1].split(", ")).issubset(ALLOWED):
            raise SystemExit(f"Unexpected axiom report for {name}\n{report}")
    print(report.rstrip())
    print(f"All {len(names)} axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--limit", type=int, default=27,
                        help="Verify 1 ≤ n ≤ LIMIT. Use 0 for the general theorems alone.")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                        help="Simultaneous Lean batch files, each using one worker")
    parser.add_argument("--budget", type=int, default=5000,
                        help="Cost per check. Smaller values reduce peak memory for long rows.")
    args = parser.parse_args()
    if args.limit < 0 or args.budget < args.limit + 13:
        parser.error("use a nonnegative limit and a budget of at least limit + 13")
    with tempfile.TemporaryDirectory(prefix="periods-") as build:
        verify(args.repo.resolve(), Path(build).resolve(), args.limit, args.jobs, args.budget)
