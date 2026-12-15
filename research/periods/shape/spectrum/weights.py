"""Express each step using independent marks, then verify against ordered marks."""

import argparse
import sys
from collections import Counter
from pathlib import Path

SHAPE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SHAPE / "window"))
from forms import expand, placements  # noqa: E402


def independent(limit, *, unrestricted=False):
    """Return multiplicities indexed by decreasing tuples of weights.

    By default impose the forbidden equalities by inclusion and exclusion.
    With unrestricted=True keep a positive upper count of all choices.
    """
    result = [Counter() for _ in range(limit + 1)]

    def visit(d, gaps, weights, edges):
        # Each gap before P has a coefficient of P, coefficients of selected
        # prefixes, and a flag for a run created by reaching P.
        if d > 1:
            assert sum(weights) == d - 1 and 2 ** len(weights) <= d
            assert weights[0] * 2 >= d
            assert all(x >= 2**j for j, x in enumerate(reversed(weights)))
            # Edges forbid adjacent equal choices. Contract a subset of the
            # edges, adding the weights of all selections in each component.
            subset = edges
            while True:
                blocks = []
                total = 0
                for j, a in enumerate(weights):
                    total += a
                    if not (subset >> j) & 1:
                        blocks.append(total)
                        total = 0
                assert total == 0
                t = tuple(sorted(blocks, reverse=True))
                result[d][t] += (-1) ** subset.bit_count()
                if not subset:
                    break
                subset = (subset - 1) & edges

        if gaps:
            first = gaps[0][0]
            coefficient = 0
            for i, (p, _, _) in enumerate(gaps):
                coefficient += p
                if d + coefficient > limit:
                    break
                if i and coefficient % first == 0:
                    continue
                # Copy a prefix stopping strictly before P.
                new = tuple(
                    sum(row[j] if j < len(row) else 0 for _, row, _ in gaps[: i + 1])
                    for j in range(len(weights))
                )
                head = (coefficient, new, not i and gaps[0][2])
                visit(
                    d + coefficient,
                    (head, *gaps),
                    tuple(x + y for x, y in zip(weights, new, strict=True)),
                    edges,
                )
        if 2 * d <= limit:
            # Copy through P and choose one more old prefix (possibly zero).
            banned = edges
            if not unrestricted and gaps and gaps[0][2]:
                banned |= 1 << (len(weights) - 1)
            head = (d, (*weights, 1), True)
            visit(2 * d, (head, *gaps), (*(2 * x for x in weights), 1), banned)

    visit(1, (), (), 0)
    for row in result:
        for k in list(row):
            if not row[k]:
                del row[k]
    result[1][()] = 1
    return result


def check(limit=31):
    separate = independent(limit)
    ordered = [Counter() for _ in range(limit + 1)]
    for d, a, t, n in expand(1, (), 1, limit):
        assert a == d + 1 and len(t) <= 4 and 2 ** len(t) <= d and sum(t) < d
        for i in range(len(t)):
            assert sum(t[i:]) >= 2 ** (len(t) - i) - 1
        ordered[d][t] += n
    for d in range(1, limit + 1):
        test = Counter()
        for t, n in separate[d].items():
            for v in placements(t):
                test[v] += n
        assert ordered[d] == test, d
    return ordered, separate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--independent",
        action="store_true",
        help="emit signed rows with independent positions",
    )
    options = parser.parse_args()
    ordered, separate = check()
    for i, row in enumerate(separate if options.independent else ordered):
        for positions, n in sorted(row.items()):
            print(i, len(positions), n, *positions)


if __name__ == "__main__":
    main()
