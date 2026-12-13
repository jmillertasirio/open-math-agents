"""Find shortest-height four-cube representations of n ≡ ±4 modulo 9.

Uses only Python integers and the standard library. Each output is also
checked by direct evaluation before it is printed.
"""

import argparse


def solve(n: int, height: int = 1285) -> tuple[int, int, int, int] | None:
    """Return a solution minimizing max |base| up to the supplied limit.

    Cubes modulo 9 are 0 and ±1. To add up to ±4 all four residues
    have to be the same sign, fixing the four bases modulo 3. Insert
    all pairs involving the next admissible base, in order of increasing
    absolute value. The first matching pair of pairs is optimal.
    """
    if n % 9 not in (4, 5):
        raise ValueError(f"{n} must be 4 or 5 modulo 9")
    if height < 0:
        raise ValueError("height must be nonnegative")
    if abs(n) > 4 * height**3:
        return None
    residue = n % 3
    pairs: dict[int, tuple[int, int]] = {}
    bases: list[tuple[int, int]] = []
    for h in range(1, height + 1):
        if h % 3 == 0:
            continue
        x = h if h % 3 == residue else -h
        cube = x**3
        bases.append((x, cube))
        for y, other in bases:
            total = cube + other
            # Repeated bases and even two identical pairs are allowed.
            pairs.setdefault(total, (x, y))
            complement = pairs.get(n - total)
            if complement is not None:
                result = (x, y, *complement)
                if sum(z**3 for z in result) != n or max(map(abs, result)) != h:
                    raise ArithmeticError("internal verification failed")
                return result
    return None


def expression(bases: tuple[int, ...]) -> str:
    """Format a sum with the familiar mathematical sign convention."""
    a, *rest = bases
    result = f"{a}^3" if a > 0 else f"({a})^3"
    for b in rest:
        result += f" {'+' if b >= 0 else '-'} {abs(b)}^3"
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int, help="target integer(s)")
    parser.add_argument("--height", type=int, default=1285,
                        help="largest absolute base to test (default 1285)")
    args = parser.parse_args()
    if args.height < 0:
        parser.error("height must be nonnegative")
    for n in args.n:
        if n % 9 not in (4, 5):
            parser.error(f"{n} must be 4 or 5 modulo 9")
    status = 0
    for n in args.n:
        answer = solve(n, args.height)
        if answer is None:
            print(f"{n} has no solution with height at most {args.height}")
            status = 1
        else:
            print(f"{n} = {expression(answer)}  (minimum height {max(map(abs, answer))})")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
