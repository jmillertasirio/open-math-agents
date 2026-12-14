"""Rebuild the two pentagonal lifting tables and all exceptional cells."""

from audit import full_sources
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def tables(text):
    """Extract the complete definitions, including indices and reflection matrices."""
    return re.findall(r"^def (?:b\d+ |leaf\d+_\d+ |table |[zfg][ABCD] |discard\d |skip\d |final11 |large ).*?(?=\n(?:\n|def |theorem |end ))",
                      text.replace("private def ", "def "), re.M | re.S)


def regenerate(source, tmp):
    def run(*args, quiet=False):
        subprocess.run(args, cwd=tmp, check=True, stdout=subprocess.DEVNULL if quiet else None)

    for name in ("multi", "compress"):
        run("g++", "-O3", "-std=c++20", "-o", name, HERE / f"{name}.cpp")
    print("Rebuilding the regular and exceptional entries.", flush=True)
    run(sys.executable, "-B", HERE / "ptables.py", "6", "9", "rare", quiet=True)
    run("./multi", "9", "144", "11", quiet=True)
    run(sys.executable, "-B", HERE / "last.py", quiet=True)
    actual = source[source.index("namespace Lifts.Pent.Sixth\n"):source.index("theorem cut0 : directs")]
    definitions = []
    for name in ("Sixth", "Ninth", "Rare", "Details"):
        defs = tables((tmp / f"{name}.lean").read_text())
        print(f"{name} contains {len(defs)} definitions", flush=True)
        definitions.extend(defs)
    originals = tables(actual)
    if len(originals) != len(definitions) or len(originals) != 366:
        raise ValueError((len(definitions), len(originals)))
    for a, b in zip(definitions, originals, strict=True):
        if a != b:
            raise ValueError(f"Difference at {a[:70]}. Recheck the generated tables with Lean.")
    print(f"All {len(originals)} definitions match exactly.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="four-rows-") as tmp:
        regenerate(full_sources(), Path(tmp))
