"""Regenerate both square-divisor tables outside the source tree."""

from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent

with tempfile.TemporaryDirectory(prefix="square-divisors-") as tmp:
    for name in ("lift", "scale", "compress"):
        subprocess.run(["g++", "-std=c++20", "-O3", "-o", name, SOURCE / f"{name}.cpp"],
                       cwd=tmp, check=True)
    for index, name in ((6, "TableSix.lean"), (8, "TableEight.lean")):
        subprocess.run([sys.executable, SOURCE / "generate.py", str(index)], cwd=tmp, check=True)
        if (SOURCE / name).read_bytes() != (Path(tmp) / name).read_bytes():
            raise ValueError(f"Different {name}. Recheck the new certificates using Lean.")
        print(f"{name} is byte-identical.", flush=True)
