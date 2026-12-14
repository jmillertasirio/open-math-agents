"""Assemble the single Lean file for the H2 reduction, with internal helpers private."""

from argparse import ArgumentParser
from pathlib import Path
import re
from verify import HERE, MODULES

ROOT = "OMA.R_OeisA240088_conjecture_R3_H2_R1"
HEADER = """import OMAReductions.R_OeisA240088_conjecture_R3

/-!
# Ordinary pentagonal numbers from lower bounds on three-square counts

The question is whether every n is a triangular number plus a square
and an ordinary pentagonal number. The parent reduction by @andrewleber
settles nonsquarefree arguments and supplies the final decoding.

This file reduces the composition step R3.H2 to two lower bounds on
the number r₃(N) of ordered, signed representations of N by three
squares. The same bounds also imply R3.H1 and the entire conjecture,
as shown by the theorem full. No composition hypothesis or assumption
about the angular distribution of the points is needed.

If n fails, normalize the points of norm N = 12n + 2 according to
their residues modulo three. The position of the even coordinate
forces each point into one of three open cones. A reversible walk
by denominator-three reflections gives a sequence of these positions.
Equal sequences of length 2k+1 force the middle points to be congruent
modulo 3^(k+1), then equal if N < 3·9^(k+1). Positive dependencies
between strict linear inequalities exclude 594 words. The resulting
counts and a concatenation bound imply

* r₃(N) ≤ 12·1907 if N < 3·9^15,
* 400(k+1) r₃(N) < 12·3^k if k ≥ 15 and N < 3·9^(k+1).

For n ≤ 10^9 the kernel checks a bitset computation from my PR #287155.
The projection at the start also builds on that work.

The two lower bounds remain hypotheses. The final section states
a second version using Gauss's three-square formula and the class
number estimates in Iwao Kimura, arXiv:2610.21511, Theorem 2 and
the proofs of Proposition 9 and Theorem 10. It verifies the passage
from those inputs, including the numerical constants. See the PR
for the mathematical argument and the status of these references.
-/
"""


def stripped(module):
    text = (HERE / (module + ".lean")).read_text()
    return re.sub(r"^import [^\n]*\n", "", text, flags=re.M).strip()


def internal(text):
    return re.sub(
        r"^(structure|inductive|abbrev|def) ", r"private \1 ", text, flags=re.M
    )


def assemble():
    text = HEADER + "\nnamespace " + ROOT + "\n\n"
    for name in MODULES:
        body = stripped(name).replace("/-!", "/-")
        if name == "Lower":
            prefix = body.split("namespace " + ROOT)[1].split("end " + ROOT)[0]
            content, tail = prefix.split("theorem main :", 1)
            text += content.strip() + "\n\n"
        else:
            text += internal(body) + "\n\n"
    return text + "theorem main :" + tail.rstrip() + "\n\nend " + ROOT + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    target = parser.parse_args().output
    target.write_text(assemble())
    print(target, target.stat().st_size, "bytes")
