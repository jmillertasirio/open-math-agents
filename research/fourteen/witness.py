"""Find a practical plus 14-gonal decomposition and optionally emit its Lean certificate.

Search is sufficient. Failure to find a certificate alone proves nothing.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt


def polygonal(k):
    return k * (6 * k - 5)


@lru_cache(maxsize=4096)
def sigma(m):
    total = 0
    for i in range(1, isqrt(m) + 1):
        if m % i == 0:
            total += i
            if i * i != m:
                total += m // i
    return total


def check(n, proof):
    """Mirror the soundness lemma in Witness.lean."""
    a, b, c, q, k = proof
    if min(a, b, k) < 0 or min(c, q) < 1 or (a == 0 and b != 0):
        return False
    if a + b > n.bit_length() or c > n or q > n or k > n:
        return False
    z = 2**a * 3**b
    w = (2 ** (a + 1) - 1) * ((3 ** (b + 1) - 1) // 2)
    return (
        z * c * q + polygonal(k) == n
        and gcd(z, c) == 1
        and c <= w + 1
        and q <= w * sigma(c) + 1
    )


def lift(n, m):
    """Newton lift of the unique root of U modulo m = 2^a 3^b."""
    x = 0
    for _ in range(m.bit_length().bit_length() + 2):
        residue = (polygonal(x) - n) % m
        if residue == 0:
            return x
        x = (x - residue * pow(12 * x - 5, -1, m)) % m
    raise ArithmeticError("Root lifting failed")


def find(n, limit=97, depth=16):
    """Return (a,b,c,q,k) with p = 2^a 3^b c q and n = p + U(k).

    Try powers in a band around K. Small instances use all relevant
    exponents. When n-U(k)=1 is possible, that witness is tried first.
    """
    if n < 1 or limit < 1 or depth < 1:
        raise ValueError("Positive integers required")
    K = (isqrt(24 * (n - 1) + 25) + 5) // 12 + 1
    if polygonal(K - 1) == n - 1:
        return (0, 0, 1, 1, K - 1)
    top = max(8 * K, 1600)  # include every core used for the exact finite table
    J = top.bit_length()
    root = lift(n, 6**J)
    for c in range(1, limit + 1, 2):
        sn = n % c
        residues = [r for r in range(c) if polygonal(r) % c == sn]
        if not residues:
            continue
        sc = sigma(c)
        t = 1
        for b in range(J + 1):
            # t = 3^b. All useful smooth factors fit in 6^J.
            if 2 * c * t > top or (b and c % 3 == 0):
                break
            last = (top // (c * t)).bit_length() - 1
            for a in range(last, max(0, last - depth), -1):
                z = t << a
                w = ((2 << a) - 1) * ((3 * t - 1) // 2)
                if c > w + 1:
                    break
                k0 = root % z
                inv = pow(z, -1, c)
                m = c * z
                for r in residues:
                    base = k0 + z * ((r - k0) * inv % c)
                    if base >= K:
                        continue
                    k = K - 1 - (K - 1 - base) % m
                    q = (n - polygonal(k)) // m
                    if 0 < q <= w * sc + 1:
                        proof = (a, b, c, q, k)
                        if not check(n, proof):
                            raise ArithmeticError("Bad witness")
                        return proof
            t *= 3
    return None


def render(n, proof, name):
    if not check(n, proof):
        raise ValueError("Unverified certificate")
    a, b, c, q, k = proof
    return f"""set_option maxRecDepth 8192 in
theorem {name} : OMA.S_oeis_a373617.IsRepresentable {n} :=
  TetradecagonalTable.of_certificate _ {a} {b} {c} {q} {k} (by decide +kernel)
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
            a, b, c, q, k = proof
            outputs.append(
                f"{n} = {n - polygonal(k)} + U({k})\n"
                f"practical summand = 2^{a} * 3^{b} * {c} * {q}\n"
            )
    if args.lean:
        print("import Witness\n")
    print("\n".join(outputs), end="")


if __name__ == "__main__":
    main()
