"""Rational interval checks for the numerical comparisons in the four proofs."""

from fractions import Fraction as Q


def rounded(a, b):
    # Dyadic outward rounding after transcendental operations.
    d = 1 << 150
    return Interval(Q((a * d).__floor__(), d), Q((b * d).__ceil__(), d))


class Interval:
    def __init__(self, a, b=None):
        if isinstance(a, Interval):
            self.lo = a.lo
            self.hi = a.hi
            return
        self.lo = Q(a)
        self.hi = Q(a if b is None else b)
        if self.lo > self.hi:
            raise ArithmeticError("endpoints")

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, x):
        x = Interval(x)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-Interval(x))

    def __rsub__(self, x):
        return Interval(x) + (-self)

    def __mul__(self, x):
        x = Interval(x)
        z = [a * b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return Interval(min(z), max(z))

    __rmul__ = __mul__

    def inv(self):
        if self.lo <= 0:
            raise ArithmeticError("nonpositive divisor")
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, x):
        return self * Interval(x).inv()

    def __rtruediv__(self, x):
        return Interval(x) * self.inv()

    def __pow__(self, j):
        if isinstance(j, int):
            if j < 0:
                return (self.inv()) ** (-j)
            values = [a**j for a in (self.lo, self.hi)]
            if j > 0 and not j % 2 and self.lo < 0 < self.hi:
                values.append(Q(0))
            return Interval(min(values), max(values))
        return exp(log(self) * Interval(j))


def series_log(x):
    # x in [1,2], using 2 atanh((x-1)/(x+1)).
    if not 1 <= x <= 2:
        raise ArithmeticError("log argument")
    z = (x - 1) / (x + 1)
    v = z
    s = Q(0)
    for k in range(1, 120, 2):
        s += 2 * v / k
        v *= z * z
    return rounded(s, s + 2 * v / (121 * (1 - z * z)))


log2 = series_log(Q(2))


def log_point(x):
    if x <= 0:
        raise ArithmeticError("nonpositive argument")
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Q(2) ** shift
    if y < 1:
        y *= 2
        shift -= 1
    return shift * log2 + series_log(y)


def log(x):
    a = Interval(x)
    return Interval(log_point(a.lo).lo, log_point(a.hi).hi)


def exp_point(x):
    if x < 0:
        return exp_point(-x).inv()
    j = 0
    while 2 * x > 1:
        x /= 2
        j += 1
    v = s = Q(1)
    for i in range(1, 41):
        v = v * x / i
        s += v
    z = rounded(s, s + 2 * v * x / 41)
    for _ in range(j):
        z = rounded(z.lo**2, z.hi**2)
    return z


def exp(x):
    a = Interval(x)
    return Interval(exp_point(a.lo).lo, exp_point(a.hi).hi)


def root(x):
    return Interval(x) ** Q(1, 2)


number = 0


def lt(a, b):
    global number
    number += 1
    if Interval(a).hi >= Interval(b).lo:
        raise ArithmeticError(number, float(Interval(a).hi), float(Interval(b).lo))


def ratio(v):
    a = Interval(v)
    d = 0
    while 2 ** (d + 1) <= a.lo:
        d += 1
    return Interval("1.001") * (2 ** (d * (d - 1) // 2)) * (a / (2**d)) ** d


def cumulative():
    t = Interval(2) ** -53
    lt(exp(31 * t), "1.001")
    lt(43000 * t ** ".42", ".01")
    lt(ratio(3), "2")
    lt(ratio(4), "3")
    lt(ratio(16), "65")
    lt(sum(range(2, 129)) * 5, 42000)
    lt(10**14 * 2**190 * t**17, 1)
    for x in (Interval(1), Interval("2.04")):
        z = exp(-x)
        lt(x / 2 + z / (1 - z) ** 2, "1.43")
    lt(exp(Interval("1.43") + t), "4.5")
    lt("1.39", root(Q(108, 55)))
    lt(exp(1) * Interval("4.5") / Interval("2.39"), 6)
    for j, p, a, b, m in [
        (60, ".58", ".0188", ".682", Interval(10**6)),
        (81, ".26", ".00042", ".844", 10**8 * Interval(2) ** "-24.32"),
    ]:

        def error(k):
            return (
                Interval("6.6") * root(k + 1) * m * ((k + 1) * Interval(2) ** (-k)) ** p
            )

        lt(error(j), a)
        lt(error(j + 1) / error(j), b)
    lt(
        Interval(".0188") / Interval(".318") + Interval(".00042") / Interval(".156"),
        ".062",
    )


def proper():
    lt(exp(".1"), "1.106")
    lt(exp(".4"), "1.492")
    ls = [Interval(3), Interval(3), Interval(5), Interval(8), Interval("6.5")]
    for j in range(5):
        a = min(j, 3) + 1
        d = Interval("1.6" if j < 2 else "3.6")
        lt((1 + Q(3, 19)) * (1 + Q(6, 19)) ** j, d)
        b = Interval(["1.58", "1.58", "2.32", "3", "2.70"][j])
        c = [2, 2, 5, 9, 7][j]
        lt(ratio(ls[j]), c)
        if j != 3:
            lt(b * log2, log(ls[j]))
        for x in (54, 76):
            if x == 54:
                v = 10 ** (6 if a <= 2 else 12)
                limit = [".054", ".054", "1e-6", "1e-6", "1e-6"][j]
            else:
                q = max(0, a - 2)
                v = 10**8 * (90 * 2 ** (x // 2) / root(ls[j])) ** q * exp(Q(q * q, 10))
                limit = [".001", ".001", "1e-6", "1e-6", ".025"][j]
            lt(6 * root(x + 1) * c * d * v * Interval(2) ** (-x * (b - 1)), limit)
    lt(10**12, 10**8 * 90**2 * exp(".4"))


def fourth():
    lt(Interval("52.67"), 76 * log2)
    x = Interval("52.67")
    t = Interval(2) ** -76
    lt(exp(Interval("2.5") * log(Interval(600) / 128) ** 2), 400)
    d = log(Interval(128) / 48)
    lt(48**2 * exp(Interval("2.5") * d**2) * Interval("12.5") ** (2 - 5 * d), 17)
    lt((1 + Q(1024, 600)) ** 4, 54)
    lt(400 * 8 * (10**12 + 8 * 1024**4) + 34 * 2**76 * Q("1e-8"), 6 * 10**16)
    lt(exp(300 * t ** ".08"), 85)
    lt(
        7 * 10**16,
        10**17 * Interval(2) ** "-.01" * exp(300 * (t ** ".08" - (2 * t) ** ".08")),
    )
    lt(t ** ".08", ".015")
    lt(
        Interval("1.0001") * (Interval(1025) / 1024) ** 4 * Interval(2) ** "-.01",
        ".9971",
    )
    lt(17, 300 * (Interval(2) ** ".08" - 1))
    lt(
        Interval("1.0001")
        * (Interval(1025) / 1024) ** 4
        * Interval("1.001")
        * 128
        * 6
        / 76,
        "10.2",
    )
    lt(
        Interval(".9971") * exp(-17 * Interval(".015"))
        + Interval("10.2") * Interval(".015"),
        ".9971",
    )
    lt(
        23
        * Interval("1.0001")
        * (Interval(1048) / 1024) ** 4
        * (2 * t ** ".58" + 256 * root(t)),
        "1e-6",
    )
    lt(ratio(13), 40)
    lt(Interval("3.7") * log2, log(13))
    lt(ratio(32), 1026)
    lt(
        2 * 81 * 128 / t * 10**29 * (103 * 40 * t ** "3.7" + 2 / t * 1026 * t**5),
        "1e-6",
    )
    lt(2 * 81 * 128 * 10**19 * 2**190 * t**19 * (1 + 64 / t), "1e-6")
    lt(75 * 1174**4 * 5 * 4 * t ** "1.32", "1e-6")
    lt(16 * 5 * 65 * root(t), "1e-6")
    for q in (0, 1):
        a = log(6) + x * q / 2
        b = Interval("2.5") * (x / 2 - log(80)) ** 2 if q == 0 else Interval(0)
        lt(
            b
            + Interval(".722") * a**2
            + a / 2
            + 5
            + log(80)
            + 6 * x
            - Interval(".721") * x**2
            - x / 2,
            -490,
        )
    ell = log(3 * x / 80)
    lt((Interval("2.5") * x + 5 * ell) / (3 * x), ".89")
    lt(24 * exp(".11") / Interval(".11") ** 5, 3 * 10**6)
    lt(
        log(80 * 3 * 10**6)
        + 9
        - Interval(".096") * x**2
        + 2 * x
        + Interval("2.5") * x * ell
        + Interval("2.5") * ell**2
        - 5 * ell,
        -45,
    )
    lt(-Interval(".192") * x + 2 + Interval("2.5") * (ell + 1) + (5 * ell - 5) / x, 0)


def effective():
    for p in range(3):
        j = 5 - p
        for d in range(1, 3 if p else 9):
            g = [2, 3, 5, 8, 13][:j] + [Q(4), Q("6.5"), Q("10.5")][j - 3 : j - 2]
            value = 0
            for index, b in enumerate(g):
                value += (
                    max(1, Q(d + 1) / b) ** 8 * 3**index * (Q(5, 3) if index < j else 1)
                )
            lt(value, 500 if d <= 2 else 10**6)
    for v, b in [(Q(9, 8), ".169"), (Q(31, 18), ".78"), (Q(3, 2), ".58")]:
        lt(Interval(b) * log2, log(v))
    lt(log(Q(8, 7)), Interval(".2") * log2)
    ell = Interval(768)
    lt(10 * ell ** ".78" * Interval(2) ** (-Interval(".03") * ell), 1)
    lt(
        2 * 10**28 * ell ** "2.659" * Interval(2) ** (-Interval(".159") * ell)
        + 3 * 10**28 * ell**3 * Interval(2) ** (-Interval(".22") * ell),
        ".2",
    )


if __name__ == "__main__":
    cumulative()
    proper()
    fourth()
    effective()
    print(f"{number} numerical inequalities passed with rational enclosures.")
