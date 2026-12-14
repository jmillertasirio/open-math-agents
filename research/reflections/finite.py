"""Independent exact bitset check of all inputs through one billion.

Sweep upwards through the consecutive squares. The upper cutoff for the
triangular plus pentagonal remainder is independent of the Lean bands.
Using a subset of all possible pairs suffices for a positivity check.
"""

from math import isqrt
from time import monotonic


def pairs(limit):
    # In an integer mask, shifting by T adds T to all represented values.
    top = (1 << (limit + 1)) - 1
    mask = 0
    for k in range(1 + (isqrt(24 * limit + 1) + 1) // 6):
        mask |= 1 << (k * (3 * k - 1) // 2)
    cover = 0
    for i in range(1 + (isqrt(8 * limit + 1) - 1) // 2):
        cover |= mask << (i * (i + 1) // 2)
    return cover & top


def sweep(cap, limit):
    usable = pairs(limit)
    last = isqrt(cap)
    above = 0
    # For each j retain bits at offsets relative to j^2. The right shift
    # changes that origin to the next square.
    for j in range(last + 1):
        above = usable | above
        width = min(2 * j + 1, cap + 1 - j * j)
        need = (1 << width) - 1
        missing = need & ~above
        if missing:
            i = (missing & -missing).bit_length() - 1
            raise ValueError(f"Gap in the truncated search at {j * j + i}")
        above >>= width


if __name__ == "__main__":
    start = monotonic()
    sweep(10**9, 3600000)
    print(f"Verified every n from 0 to 1,000,000,000 in {monotonic() - start:.1f} s.")
