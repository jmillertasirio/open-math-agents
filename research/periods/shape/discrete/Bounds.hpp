// Bounds for sums over integer lengths. See README.md for the full induction.
#pragma once
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Compile with assertions and strict floating-point semantics.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace bounds {
using std::min, std::max, std::vector, std::array;
using R = long double;
using I = int64_t;
using Big = __int128_t;
static_assert(FLT_RADIX == 2 && LDBL_MANT_DIG >= 64 && LDBL_MAX_EXP >= 16000);
constexpr int B = 1024, Age = 7, Peel = 5, Width = 256;
constexpr int Exponent = 60, Base = 7680, Level = 104;
constexpr I End = I(1) << Exponent;
static_assert(Base >= 2 * B && Base <= B * 8 && Base % (8 * B / Width) == 0);
static_assert(B % Width == 0 && (Width & (Width - 1)) == 0 && Exponent <= 60);
constexpr int fib[] = {2, 3, 5, 8, 13, 21, 34, 55, 89};
struct Ratio {
    int p, q;
};
constexpr Ratio cut[] = {{0, 1}, {2, 34}, {2, 21}, {2, 13}, {2, 8},
                         {2, 5}, {1, 2},  {2, 3},  {1, 1}};
constexpr int Cuts = int(std::size(cut)) - 1;
inline R plus_lo(R x, R y) {
    return -((-x) + (-y));
}
inline R times_lo(R x, R y) {
    return -((-x) * y);
}
inline R ratio_lo(R x, R y) {
    assert(y > 0);
    return -((-x) / y);
}
inline R int_lo(Big a) {
    assert(a >= 0);
    R x = R(uint64_t(a >> 64)) * 0x1p64L;
    R y = R(uint64_t(a));
    return plus_lo(x, y);
}

inline void start_rounding() {
    assert(std::fesetround(FE_UPWARD) == 0);
    volatile R one = 1, delta = 0x1p-104L, three = 3;
    assert(one + delta > 1 && plus_lo(one, delta) == 1);
    assert(one / three > ratio_lo(one, three));
    assert(times_lo(one + delta, one + delta) < (one + delta) * (one + delta));
    assert(std::feclearexcept(FE_ALL_EXCEPT) == 0);
}
inline void check_rounding() {
    assert(std::fegetround() == FE_UPWARD);
    assert(!std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW | FE_UNDERFLOW));
}
inline R sqrt_hi(R x) {
    assert(x >= 0);
    R v = std::sqrt(x);
    while (times_lo(v, v) < x)
        v = std::nextafter(v, std::numeric_limits<R>::infinity());
    return v;
}
struct Interval {
    R lo, hi;
};
inline Interval price(I n) {
    // Phi(n+2), with the final term bounding the rest of the positive series.
    assert(0 <= n && n <= End);
    R x = R(n + 2), v = 1, w = 1, l = 1, h = 1;
    for (int j = 1; j <= 160; ++j) {
        v = ratio_lo(times_lo(v, x), R(j));
        w = w * x / j;
        l = plus_lo(l, v);
        h += w;
        x *= .5L;
    }
    assert(x < 1);
    return {l, h + w};
}

// Nonnegative upper bounds on the count and the two one-sided losses.
struct Mass {
    R a = 0, p = 0, q = 0;
    void add(const Mass &x, R w = 1) {
        a += w * x.a;
        p += w * x.p;
        q += w * x.q;
    }
    void step(R t) {
        p += a * t;
        q += a * t;
    }
    void cap(const Mass &x) {
        a = min(a, x.a);
        p = min(p, x.p);
        q = min(q, x.q);
    }
};
using Moments = vector<Mass>;
using Signs = array<R, 2>;
inline void add(Moments &v, const Moments &w, int j) {
    for (int l = 0; l <= j; l++)
        v[l].add(w[l]);
}
inline void shift(Moments &v, const Moments &w, int j, I k, R t, R loss) {
    // Multiplication by (1+z)^k, truncated after order j.
    R z[Level];
    z[0] = t;
    int last = int(min<I>(j, k));
    for (int l = 1; l <= last; l++)
        z[l] = z[l - 1] * R(k - l + 1) / l;
    for (int l = 0; l <= j; l++) {
        Mass x = w[l];
        x.step(loss);
        for (int r = 0; r <= min(last, j - l); r++)
            v[l + r].add(x, z[r]);
    }
}
inline void multiply(Moments &v, const Moments &w, int j, int r, R t) {
    // Multiply by residual height plus r before appending new gaps.
    for (int l = 0; l <= j; l++) {
        v[l].add(w[l], t * (l + r));
        v[l].add(w[l + 1], t * (l + 1));
    }
}

enum Sequence { Forced, All, Marked, BadForced, BadAll, Bins };
struct Row {
    I n = 0;
    int order = 3;
    Interval ph{};
    // total and freshSum use full height. All four arrays indexed by age
    // use height minus age. Active stores an extra factor for a future switch.
    Moments total, active, freshSum;
    array<Moments, Age + 1> tag, free, switches, prefix;
    Mass large;
    array<array<Mass, Peel + 1>, Bins + Cuts> layer{};
    Signs earned[2][Peel + 1]{};
    Signs cost{}, main{}, lower{};
    void init() {
        total.resize(order + 1);
        active.resize(order + 1);
        freshSum.resize(order + 1);
        for (auto *block : {&tag, &free, &switches, &prefix})
            for (auto &v : *block)
                v.resize(order + 1);
    }
};
inline vector<I> grid;
inline vector<Row> rows;
inline int pos(I n) {
    assert(n >= 0 && n <= grid.back());
    return int(std::lower_bound(grid.begin(), grid.end(), n) - grid.begin());
}
inline int at_fraction(I n, int q, int d, I k) {
    // Floor of n/(1+k*d/q).
    assert(q >= d && d > 0);
    return pos(I(Big(n) * q / (q + Big(k) * d)));
}
inline void make_grid() {
    for (I m = 0; m <= B; m++)
        grid.push_back(m);
    for (I t = B; t < End; t *= 2)
        for (int j = 1; j <= Width; j++)
            grid.push_back(t + j * (t / Width));
    assert(grid[pos(Base)] == Base && grid.back() == End);
    rows.resize(grid.size());
    for (int i = int(rows.size()) - 1; i >= 0; --i) {
        Row &v = rows[i];
        v.n = grid[i];
        v.ph = price(v.n);
        if (i)
            rows[i - 1].order = max(rows[i - 1].order, v.order);
        if (v.n > B) {
            Row &u = rows[pos(2 * v.n / 3)];
            assert(&u != &v);
            u.order = max(u.order, 1 + v.order);
        }
        assert(v.order < Level);
        v.init();
    }
}
} // namespace bounds
