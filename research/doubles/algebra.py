"""Exact integer arithmetic on rational rotations in three dimensions."""

from math import gcd


def unit(x):
    d = gcd(*x)
    return tuple(a // d for a in x)


def det(m):
    d, a, b, c, x, y, z, s, t, u = m
    return a * (y * u - t * z) - b * (x * u - z * s) + c * (x * t - y * s)


def mult(a, b):
    q, i, j, k, left, m, n, o, p, r = a
    d, u, v, w, x, y, z, c, f, g = b
    return unit(
        (
            q * d,
            i * u + j * x + k * c,
            i * v + j * y + k * f,
            i * w + j * z + k * g,
            left * u + m * x + n * c,
            left * v + m * y + n * f,
            left * w + m * z + n * g,
            o * u + p * x + r * c,
            o * v + p * y + r * f,
            o * w + p * z + r * g,
        )
    )


Id = (1, 1, 0, 0, 0, 1, 0, 0, 0, 1)


def infinite(m):
    return (m[1] + m[5] + m[9]) % m[0] and det(m) > 0


def axis(M):
    d, a, b, c, x, y, z, s, t, u = M
    a -= d
    y -= d
    u -= d
    for v in (
        (y * u - t * z, z * s - u * x, x * t - s * y),
        (c * t - b * u, a * u - s * c, b * s - t * a),
        (b * z - y * c, c * x - a * z, a * y - x * b),
    ):
        if any(v):
            return unit(v)
    raise AssertionError


def terminal(M):
    return M if det(M) > 0 else mult(M, M)


def good(M):
    B = terminal(M)
    return B[0] if infinite(B) else 0
