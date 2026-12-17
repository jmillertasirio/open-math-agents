"""Independent comparisons against OEIS and checks of the count updates."""

from collections import Counter
from hashlib import sha256

# Canonical UTF-8 "index term\n" for 1 through 10000 in each OEIS b-file.
DIGESTS = {
    1: "46902babddbec32c4c66ac99a045b62a7a3ba02afb7b471c4f2c223f073f24e6",
    2: "a217dcd47d2588de304d3590a18f02c1bdccf3f6fe47296ffa951e1cde4b3c4f",
    3: "67d54557f04f49b3cb88fe9ca6d1a87ea13e496db62743442b286fb5b28ff89d",
    4: "76c5de315e8799f0d5cd289aa59915027980162b391587f63794da205f2cd53d",
    5: "f20bf8eb7ef835f48b2bf75798e2bdeffe1ffd196aac3d5e2d426acfb61c3ac5",
}


def literal(row):
    counts = Counter(row)
    return row + [u for x, count in counts.items() for u in (x, count)]


def advance(counts):
    hits = Counter(counts.values())
    return {
        x: counts.get(x, 0) + int(x in counts) + hits[x]
        for x in counts.keys() | hits.keys()
    }


def energy(counts):
    m = max(counts.values())
    return m + sum((m - 2 - x) * (m - c) for x, c in counts.items())


def check_sequences():
    for seed, digest in DIGESTS.items():
        name = f"A{55168 + 3 * seed:06}"
        terms = [seed]
        counts = {seed: 1}
        n = 0
        while len(terms) < 10000:
            terms = literal(terms)
            counts = advance(counts)
            n += 1
            assert counts == dict(Counter(terms))
            if n == 8:
                assert len(counts) >= 10 and seed < max(counts.values())
            if n == 16:
                assert len(counts) >= 28
        raw = "".join(f"{idx} {x}\n" for idx, x in enumerate(terms[:10000], 1))
        assert sha256(raw.encode("ascii")).hexdigest() == digest, name
        print(f"{name} first 10000 terms match through part of stage {n}")


def check_seeds():
    terms = [10, 10, 11, 11, 12, 12]
    for _ in range(10):
        terms = literal(terms)
    assert 1 not in terms and literal(terms).count(1) == 1
    data = {1: 4, 2: 1}
    for i in range(200):
        expected = {1: 2 * i + 4, 2 * i + 2: 1}
        expected.update({j: 2 * i + 2 - j for j in range(2, 2 * i + 1, 2)})
        assert data == expected
        data = advance(data)
    print("Both non-singleton examples checked")


def check_descent():
    # Exercise ties and zero increments of the surplus with many small
    # multisets. The infinite statement is proved separately in Lean.
    from itertools import product

    steps = 0
    for weights in product(range(6), repeat=5):
        data = {x: v for x, v in enumerate(weights, 1) if v}
        if 1 not in data:
            continue
        for _ in range(7):
            new = advance(data)
            m, n = max(data.values()), len(data)
            if m > max(data):
                assert energy(data) >= 0 and len(new) >= n + 1
                if len(new) == n + 1 and max(new.values()) == m + 1:
                    assert energy(data) - energy(new) == m - n
                    steps += 1
            data = new
    assert steps > 0
    print(f"Exact energy descent at {steps} unit-growth steps")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require Python assertions.")
    check_sequences()
    check_seeds()
    check_descent()
