"""Replay the extended (4,5,6) theorem, including all imported proofs."""
import argparse
import re
import tempfile
from pathlib import Path

from verify import CHECKS, HERE, verify


def declarations(module, namespace):
    source = (HERE / (module + ".lean")).read_text()
    names = re.findall(r"^theorem\s+([^\s:(]+)", source, re.MULTILINE)
    if not names or len(set(names)) != len(names):
        raise ValueError(f"Check the declarations of {module}")
    return " ".join(f"{namespace}.{name}" for name in names)


def modules(only=None):
    """Use exactly the prime files imported by the two combination proofs."""
    def imports(module):
        return re.findall(r"^import (Prime\d+)$", (HERE / (module + ".lean")).read_text(), re.MULTILINE)

    primes = imports("Base455") + imports("Progress")
    if only:
        target = "Prime" + str(only)
        if target not in primes:
            raise ValueError(f"Expected a prime in {primes}")
        primes = [target]
    yield "OrbitCore", "Projective"
    if any((HERE / (m + ".lean")).read_text().startswith("import Lifted\n") for m in primes):
        yield "Lifted", "Projective.Lift"
    for m in primes:
        yield m, "Projective." + m
    if not only:
        yield "Criteria", "NaturalIndices"
        yield "Base455", "NaturalIndices"
        yield "Progress", "NaturalIndices"


def register(only=None):
    for module, ns in modules(only):
        CHECKS[module] = declarations(module, ns)
    if not only and "NaturalIndices.full_count" not in CHECKS["Progress"].split():
        raise ValueError("No counting theorem")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--only", type=int, help="check one prime and its dependencies")
    args = parser.parse_args()
    register(args.only)
    with tempfile.TemporaryDirectory(prefix="extended-456-") as tmp:
        verify(args.repo.resolve(), Path(tmp))
