"""Recreate the A335624 masks by direct enumeration and check both finite ranges."""

from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CASES = ((1, 420000, 58, 170, 18600), (2, 720000, 47, 220, 29000))


def recreate(d, limit, max_root, count):
    """Enumerate x,y,z directly. Lean instead uses a quadratic progression."""
    bits = bytearray((limit + 7) // 8)
    for s in range(max_root + 1):
        for z in range(d * s * s // 4 + 1):
            h = d * s * s - 4 * z
            top = 3 * h // 10
            for y in range(max(0, top - count), top + 1):
                x = h - 3 * y
                b = x * x + y * y + z * z
                if b < limit:
                    bits[b // 8] |= 1 << (b % 8)
    return int.from_bytes(bits, "little")


def load(d):
    source = (HERE / f"Cert{d}.lean").read_text()
    first = source.split(f"def bits{d} : ℕ :=", 1)[1].split("set_option", 1)[0]
    chunks = re.findall(r"0x([0-9a-fA-F]+)", first)
    if first.count("<<< 16000") != len(chunks) - 1:
        raise ValueError("Unexpected format of the data in the Lean file")
    return sum(int(block, 16) << (16000 * i) for i, block in enumerate(chunks))


def scan(d, mask, stop):
    pattern = 254 if d == 1 else 68
    want = pattern * ((1 << (2 * stop + 16)) - 1) // 255
    misses = []
    front = 0
    for w in range(stop):
        front |= mask
        gap = 2 * w + 1
        missing = (want >> (w * w % 8)) & ~front & ((1 << gap) - 1)
        while missing:
            misses.append(w * w + (missing & -missing).bit_length() - 1)
            missing &= missing - 1
            if len(misses) > 4:
                raise ValueError(f"Too many misses for d={d}, starting at {misses[:5]}")
        front >>= gap
    return misses


def reflection():
    """Check the signed sum test over the field of 13 elements."""
    def signed(t, a, b, c):
        return any((u - 6 * t) % 13 == 0 or (u + 6 * t) % 13 == 0
                   for u in [a + b + c, -a + b + c, a - b + c, a + b - c])

    count = 0
    for t in range(13):
        for a in range(13):
            for b in range(13):
                for c in range(13):
                    if (t*t + a*a + b*b + c*c) % 13:
                        continue
                    r = 2 * pow(3, -1, 13) * (a + b + c)
                    if not (signed(t, a, b, c) or signed(t, a - r, b - r, c - r)):
                        raise ValueError((t, a, b, c))
                    count += 1
    print(f"Verified the signed sum test on {count:,} isotropic quadruples modulo 13.")


def exceptions():
    """Check the four small exceptions without dividing the coordinates by two."""
    for n in [8, 24, 40, 344]:
        for x in range(isqrt(n) + 1):
            for y in range(isqrt(n - x*x) + 1):
                for z in range(isqrt(n - x*x - y*y) + 1):
                    v = n - x*x - y*y - z*z
                    t = x + 3*y + 4*z
                    if isqrt(v)**2 == v and isqrt(t)**2 == t:
                        raise ValueError((n, x, y, z, isqrt(v)))
    print("Checked the four base exceptions directly.")


if __name__ == "__main__":
    reflection()
    for d, length, s, k, stop in CASES:
        mask = recreate(d, length, s, k)
        if mask != load(d):
            raise ValueError(f"Corrupt mask for d={d}")
        misses = scan(d, mask, stop)
        if misses != ([] if d == 1 else [2, 6, 10, 86]):
            raise ValueError(f"Unexpected missing targets for d={d} at {misses}")
        print(f"d={d}, {mask.bit_count():,} starting bits, checked to {stop**2-1:,}, misses {misses}")
    exceptions()
