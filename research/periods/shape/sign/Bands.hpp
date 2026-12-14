#pragma once
#include "Rounding.hpp"
#include <array>
namespace periods {
// Pairs of signed fields hold upper bounds on the negatives of the sums
// in the note. Ordinary and marked counts are positive upper bounds.
constexpr int B = 8, ranks = 24;
#ifdef PERIODS_LONG_MOMENTS
constexpr int horizon = 124, resolution = 128, maxOrder = 240, divisor = 160;
#else
constexpr int horizon = 76, resolution = 224, maxOrder = 150, divisor = 128;
#endif
constexpr int stop = (horizon + 1) * resolution;
constexpr R cap = 0x1p-210L;
struct Risk {
    R count = 0, l[2] = {};
    Risk raise(R c) const { return {count, {l[0] + count * c, l[1] + count * c}}; }
    void add(const Risk &x, R w = 1) {
        count += x.count * w;
        l[0] += x.l[0] * w;
        l[1] += x.l[1] * w;
    }
};
struct Labels {
    Risk all, proper[J], active[A], longRun, choices;
    void add(const Labels &x, R w = 1) {
        all.add(x.all, w);
        for (int i = 1; i < J; ++i)
            proper[i].add(x.proper[i], w);
        for (int i = 1; i < A; ++i)
            active[i].add(x.active[i], w);
        longRun.add(x.longRun, w);
        choices.add(x.choices, w);
    }
};
struct Minus {
    R p = 0, g = 0, a = 0, d = 0, v = 0;
    void add(const Minus &x, R w = 1) {
        p += x.p * w;
        g += x.g * w;
        a += x.a * w;
        d += x.d * w;
        v += x.v * w;
    }
    void add(const Minus &x, Box w) {
        p += scaled(x.p, w);
        g += scaled(x.g, w);
        a += scaled(x.a, w);
        d += scaled(x.d, w);
        v += scaled(x.v, w);
    }
    void cover(const Minus &x) {
        p = max(p, x.p);
        g = max(g, x.g);
        a = max(a, x.a);
        d = max(d, x.d);
        v = max(v, x.v);
    }
    Minus pos() const { return {max(0.L, p), max(0.L, g), max(0.L, a), max(0.L, d), max(0.L, v)}; }
    Minus neg() const { return {min(0.L, p), min(0.L, g), min(0.L, a), min(0.L, d), min(0.L, v)}; }
};
struct Row {
    Minus s[2];
    Labels u;
    void add(const Row &x, R w) {
        for (int l = 0; l < 2; l++)
            s[l].add(x.s[l], w);
        u.add(x.u, w);
    }
};
struct Boundary {
    Box t, expneg;
    Box price[B + 2], geom[B + 2], bias[B + 2];
};
vector<Boundary> edges(stop + 1);
vector<Box> scales(stop + 4 * resolution + 1);
vector<vector<Row>> table(stop + 1);
Box choose[M + B + 3][maxOrder + 1];
int stride, top;
inline int offset(R a) {
    assert(a >= 1);
    return int(std::upper_bound(scales.begin(), scales.end(), a,
                                [](R x, Box b) { return x < b.hi; }) -
               scales.begin()) -
           1;
}
inline void precompute() {
    for (int i = 0; i < int(scales.size()); ++i)
        scales[i] = dyadic(i, resolution);
    stride = offset(1.5L);
    top = 4 + stop / stride;
    assert(top + 4 <= maxOrder);
    assert(scales[1].hi <= addlo(1, divlo(1, divisor)));
    assert(scales[offset(5.5L)].hi <= 5.5L && offset(5.5L) >= 4 * stride);
    for (int i = 0; i <= stop; i++) {
        Boundary &c = edges[i];
        c.t = dyadic(resolution - i, resolution);
        c.expneg = decrease(c.t, mpfr_exp);
        for (int k = 1; k <= B + 1; k++) {
            Box z = product(c.t, enclosure(k));
            c.geom[k] = fgeom(z);
            c.bias[k] = mono(product(z, enclosure(.5L)), mpfr_tanh);
            c.price[k] =
                i < resolution ? normalizer(z) : product(c.geom[k], edges[i - resolution].price[k]);
        }
    }
    for (int i = 0; i < int(std::size(choose)); i++) {
        choose[i][0] = {1, 1};
        if (i)
            for (int j = 1; j <= maxOrder; j++)
                choose[i][j] = plus(choose[i - 1][j], choose[i - 1][j - 1]);
    }
    for (int i = 0; i <= B; i++)
        for (int j = 0; j <= i; j++)
            assert(choose[i][j].lo == choose[i][j].hi);
    // Table zero covers t >= 2 by a composition bound.
    Row z;
    for (auto &x : z.s)
        x = {cap, cap, cap, cap, cap};
    Risk r{cap, {cap, cap}};
    z.u.all = z.u.longRun = z.u.choices = r;
    for (auto &x : z.u.proper)
        x = r;
    for (auto &x : z.u.active)
        x = r;
    table[0].assign(top + 6, z);
    check_flags();
}

struct Cell {
    int i, q, s;
    const Boundary &left, &right;
    vector<Row> &out;
    explicit Cell(int index)
        : i(index), q(4 + (stop - index) / stride), s((stop - index) / resolution),
          left(edges[index]), right(edges[index - 1]), out(table[index]) {
        out.resize(q + 1);
    }
    // Ratio for a rounded dilation in the positive sums. The exponent
    // multiplier is at most B+1 here if the input lies entirely above 2.
    R weight(int d) const {
        if (d >= i) {
            assert(d <= offset(B + 1));
            return 0x1p25L;
        }
        return edges[i - d - 1].price[1].hi / right.price[1].lo;
    }
    const vector<Row> &input(int d, int needed) const {
        assert(d > 0 && i >= 1);
        auto &v = table[max(0, i - d)];
        assert(int(v.size()) > needed);
        return v;
    }
    Box nominal(int k) const {
        return {divlo(left.price[k].lo, left.price[1].hi), right.price[k].hi / right.price[1].lo};
    }
    R inverse_min() const {
        // R decreases up to t=1/2. The trivial R>=1 covers larger arguments.
        return right.t.hi <= .5L ? 1 / right.price[1].lo : 1;
    }
};
} // namespace periods
