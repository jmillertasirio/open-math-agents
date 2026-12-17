"""Turn the candidate list into elementary kernel checks of the representations.

This is called by ../verify.py --witnesses FILE. Only decimal natural numbers
are passed on to the Lean source. The candidate digest identifies the ordered
list used in the finite calculation. It does not prove completeness.
"""

from hashlib import sha256

EXPECTED = "15114daa93ade48552e569c8a90834a4e622a48ca737a7a8a39c37030c49a0db"
HEADER = """import Product

open OMA.S_oeis_a373421 PentagonalTable

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
"""
CHUNK = 256
GROUP = 16 * CHUNK


def data(rows, i):
    values = ",\n".join("    (" + ",".join(str(x) for x in row) + ")" for row in rows)
    return f"""
def chunk{i} : List Row := [
{values}]

theorem ok{i} : ∀ n ∈ chunk{i}.map Prod.fst, IsRepresentable n := by
  intro n hn
  exact of_rows (rows := chunk{i}) (by decide +kernel) hn
"""


def verified_input(path):
    previous = 2671
    digest = sha256()
    table = []
    with path.open(encoding="ascii") as source:
        for line in source:
            n, a, b, c, r, k = map(int, line.split())
            if n <= previous or min(a, b, c, r, k) < 0 or max(a, b) > 1601:
                raise ValueError("Unexpected witness data")
            table.append((n, a, b, c, r, k))
            previous = n
            digest.update(f"{n}\n".encode())
    if digest.hexdigest() != EXPECTED or len(table) != 62247:
        raise ValueError("Candidate list changed")
    return table


def modules(path):
    table = verified_input(path)
    for start in range(0, len(table), GROUP):
        end = min(len(table), start + GROUP)
        body = "".join(
            data(table[j : j + CHUNK], j // CHUNK) for j in range(start, end, CHUNK)
        )
        yield f"Witnesses{start // GROUP}", HEADER + body
