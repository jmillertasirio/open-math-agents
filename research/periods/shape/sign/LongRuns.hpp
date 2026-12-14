#pragma once
#include "Bands.hpp"
#include <map>
#include <tuple>

namespace periods {
using Series = std::array<R, maxOrder + 6>;
// The two polynomials hold factorial moments of the count and of the
// number of active borders. The latter does not change under repetition.
struct Population {
    Series a{}, b{};
    void shift(R z, int q) {
        for (int j = 1; j <= q + 2; j++) {
            a[j] += z * a[j - 1];
            b[j] += z * b[j - 1];
        }
    }
    void bound(const Cell &c, R w, bool ones = false) const {
        for (int j = 0; j <= c.q; j++) {
            auto first = [&](const Series &v) { return (j * v[j] + (j + 1) * v[j + 1]) * w; };
            auto second = [&](const Series &v) {
                return (j * j * v[j] + (j + 1) * (2 * j + 1) * v[j + 1] +
                        (j + 1) * (j + 2) * v[j + 2]) *
                       w;
            };
            R u = w * a[j], h = first(a), hh = second(a);
            auto &out = c.out[j];
            if (ones) {
                // p=1 forces a constant gap list. Its charge is either 0 or 1.
                out.u.all.add({u, {.5L * u, .5L * u}});
                out.u.longRun.add({h, {.5L * h, .5L * h}});
                for (auto &s : out.s)
                    s.a += u;
                continue;
            }
            R g = w * b[j], gh = first(b), ghh = second(b);
            out.u.all.add({u, {h + 1.5L * u, h + 1.5L * u}});
            out.u.active[bucket(1, B + 1)].add({g, {gh + 1.5L * g, gh + 1.5L * g}});
            out.u.longRun.add({h, {hh + 1.5L * h, hh + 1.5L * h}});
            out.u.choices.add({gh, {ghh + 1.5L * gh, ghh + 1.5L * gh}});
            for (auto &s : out.s)
                s.add({h + 2 * u, gh + 2 * g, u, g, g});
        }
    }
};
struct LargeSeed {
    int n, p;
    bool fresh;
    Population seed;
};
vector<LargeSeed> large;
int lower_bucket(int v, int parts) {
    int step = max(1, int(std::bit_floor(unsigned(v))) / parts);
    return v / step * step;
}
void add_large(int m, int p, int h, R count, bool fresh) {
    static std::map<std::tuple<int, int, bool>, int> ids;
    int n = lower_bucket(m + (B + 1) * p, 64), q = lower_bucket(p, 2);
    assert((q == 1) == (p == 1));
    auto key = std::tuple(n, q, fresh);
    int idx = ids.emplace(key, large.size()).first->second;
    if (idx == int(large.size()))
        large.push_back({n, q, fresh, {}});
    Population &v = large[idx].seed;
    assert(h >= m / p);
    for (int j = 0; j <= min(top + 2, h + B); j++) {
        R a = count * choose[h + B][j].hi;
        v.a[j] += a;
        v.b[j] += (h - m / p) * a;
    }
}
// Initial crossings. The geometric series includes any further copies
// of the crossing gap. The binomial shift accounts for all their heights.
void long_seeds(const Cell &c, const vector<Box> &powers) {
    R inv = c.inverse_min();
    R factor[M + 2] = {};
    for (const auto &b : large) {
        R &z = factor[b.p];
        if (!z) {
            auto arg = product(c.left.t, enclosure(b.p));
            z = arg.lo < 1.L / 128 ? 1 / arg.lo : fgeom(arg).hi;
        }
        R w = powers[b.n].hi * inv;
        if (b.fresh)
            w *= 1 + c.left.geom[B + 1].hi;
        Population u = b.seed;
        u.shift(z, c.q);
        u.bound(c, w * (1 + z), b.p == 1);
    }
}

// Further runs over a list longer than M. Multiplicities from 9 onward
// are binned in groups of relative width at most one third.
void long_extensions(const Cell &c) {
    for (bool fresh : {false, true}) {
        R k = B + 1, width = 3;
        static_assert(B == 8);
        for (;;) {
            // k,width and k+width are exact dyadic integers. k+width-1 is
            // rounded upwards, as are all binomial coefficients computed from it.
            int d = offset(addlo(1, fresh ? k : k / 2));
            assert(d >= 4 * stride);
            bool last = d >= c.i;
            R weight = last ? c.inverse_min() : c.weight(d);
            R repeats = last ? 1 / mullo((M + 1) * .5L, c.left.t.lo) : 0;
            R lastK = last ? k : (k + width) - 1;
            weight *= last ? 1 + repeats : width;
            if (fresh)
                weight *= 1 / mullo(k, c.left.t.lo);
            const auto &v = c.input(d, c.q + 4);
            Series a{}, b{};
            for (int j = 0; j <= c.q + 2; ++j) {
                R x = v[j].u.all.count, y = v[j + 1].u.all.count, z = v[j + 2].u.all.count;
                a[j] = fresh ? x : j * x + (j + 1) * y;
                b[j] = fresh ? (j + 1) * (x + y)
                             : j * j * x + (2 * j + 1) * (j + 1) * y + (j + 1) * (j + 2) * z;
            }
            Population u;
            R coeff = 1;
            for (int r = 0; r <= c.q + 2 && r <= lastK; r++) {
                for (int j = r; j <= c.q + 2; j++) {
                    u.a[j] += coeff * a[j - r];
                    u.b[j] += coeff * b[j - r];
                }
                coeff = coeff * (lastK - r) / (r + 1);
            }
            if (last)
                u.shift(repeats, c.q);
            u.bound(c, weight);
            if (last)
                break;
            k += width;
            if (k == 12)
                width = 4;
            else if (k == 8 * width)
                width *= 2;
        }
    }
}
} // namespace periods
