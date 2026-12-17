"""Find practical plus 11-gonal decompositions and optionally emit Lean certificates.

Search is sufficient. Failure to find a certificate alone proves nothing.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import isqrt


def polygonal(k):
    return k * (9 * k - 7) // 2


def check(n, proof):
    """Check the six integers against Witness.lean without searching."""
    a, b, c, e, q, k = proof
    if n < 1 or min(a, b, e, k) < 0 or min(c, q) < 1 or (a == 0 and b != 0):
        return False
    if a + b > n.bit_length() or (c > 1 and e > n.bit_length()) or q > n or k > n:
        return False
    z = 2**a * 3**b
    w = (2 ** (a + 1) - 1) * ((3 ** (b + 1) - 1) // 2)
    if c > w + 1:
        return False
    extra = c**e
    return q <= extra * w + 1 and z * extra * q + polygonal(k) == n


def lift(n, m, odd):
    """Solve U(2*x+odd)=n modulo a product of powers of 2 and 3."""
    x = 0
    for _ in range(m.bit_length().bit_length() + 2):
        residue = (polygonal(2 * x + odd) - n) % m
        if residue == 0:
            return x
        slope = 36 * x + 18 * odd - 7
        x = (x - residue * pow(slope, -1, m)) % m
    raise ArithmeticError("Root lifting failed")


@lru_cache(maxsize=256)
def roots(m):
    """Index residues for an odd extra factor, grouped by U modulo m."""
    table = [[] for _ in range(m)]
    for k in range(m):
        table[polygonal(k) % m].append(k)
    return table


def find(n, limit=97, depth=16):
    """Try both parities with m = 2^a 3^b c^e near the index bound.

    For small inputs use every scale occurring in the exact finite table.
    For very large inputs keep the number of dyadic levels at each b bounded.
    """
    if n < 1 or limit < 1 or depth < 1:
        raise ValueError("Positive integers required")
    largest = (isqrt(72 * (n - 1) + 49) + 7) // 18
    if polygonal(largest) == n - 1:
        return (0, 0, 1, 1, 1, largest)
    top = max(8 * (largest + 1), 1600)
    J = top.bit_length()
    both = [lift(n, 6**J, odd) for odd in range(2)]
    for c in range(1, min(limit, top // 2) + 1, 2):
        if c % 3 == 0:
            continue
        for e in (1, 2, 3) if c != 1 else (1,):
            extra = c**e
            if (e > 1 and extra > 1600) or 2 * extra > top:
                break
            rs = roots(extra)[n % extra]
            if not rs:
                continue
            t, b = 1, 0
            while 2 * extra * t <= top:
                last = (top // (t * extra)).bit_length() - 1
                for a in range(last, max(0, last - depth), -1):
                    z = t << a
                    w = ((2 << a) - 1) * ((3 * t - 1) // 2)
                    if c > w + 1:
                        break
                    m = z * extra
                    inv = pow(2 * z, -1, extra)
                    for odd, root in enumerate(both):
                        base = 2 * (root % z) + odd
                        for k0 in rs:
                            first = base + 2 * z * ((k0 - base) * inv % extra)
                            if first > largest:
                                continue
                            # The largest compatible k minimizes the positive quotient.
                            k = largest - (largest - first) % (2 * m)
                            q = (n - polygonal(k)) // m
                            if 0 < q <= w * extra + 1:
                                proof = (a, b, c, e, q, k)
                                if not check(n, proof):
                                    raise ArithmeticError("Bad witness")
                                return proof
                t *= 3
                b += 1
    return None


def render(n, proof, name):
    if not check(n, proof):
        raise ValueError("Unverified certificate")
    a, b, c, e, q, k = proof
    return f"""set_option maxRecDepth 8192 in
theorem {name} : OMA.S_oeis_a373615.IsRepresentable {n} :=
  HendecagonalTable.of_certificate _ {a} {b} {c} {e} {q} {k} (by decide +kernel)
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=int)
    parser.add_argument(
        "--limit", type=int, default=97, help="maximum auxiliary factor c"
    )
    parser.add_argument(
        "--depth", type=int, default=16, help="dyadic powers tried at each scale"
    )
    parser.add_argument(
        "--lean", action="store_true", help="write a Lean module to stdout"
    )
    args = parser.parse_args()
    outputs = []
    for i, n in enumerate(args.inputs, 1):
        proof = find(n, args.limit, args.depth)
        if proof is None:
            raise SystemExit(f"No witness found for {n} with these search limits.")
        if args.lean:
            outputs.append(render(n, proof, f"representation_{i}"))
        else:
            a, b, c, e, q, k = proof
            outputs.append(
                f"{n} = {n - polygonal(k)} + U({k})\n"
                f"practical summand = 2^{a} * 3^{b} * {c}^{e} * {q}\n"
            )
    if args.lean:
        print("import Witness\n")
    print("\n".join(outputs), end="")


if __name__ == "__main__":
    main()
