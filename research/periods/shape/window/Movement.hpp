// The displacement  m -> m-v/q  of the cutoff, including the empty and full borders.
#pragma once
#include "Steps.hpp"
#include <fstream>
#include <numeric>
namespace movement {
using std::min, std::max, std::vector, std::array;
using R = long double;
using I = int64_t;
using Wide = __int128_t;
using counts::levels;
using steps::lookup;
constexpr int Top = 4096, Orders = 36;
using Vec = std::array<R, 3>;
struct Entry {
    Vec all{}, forced{};
    R mark[2]{}, stop[2]{};
};
Entry t[levels + 1];
using Series = array<R, levels + 1>;
Series wv[Orders], ex[11];
vector<vector<I>> single;
void read(const char *file) {
    std::ifstream f(file);
    Wide total = 0;
    for (int m = 0; m <= Top; m++) {
        int n;
        f >> n;
        assert(f && n == m);
        auto &r = single.emplace_back(m + 1);
        for (auto &v : r) {
            f >> v;
            assert(f && v >= 0);
            total += v;
        }
        assert(r.back() == r[0]);
    }
    f >> std::ws;
    assert(f.eof());
    // At most this many marks can enter any nonnegative partial sum.
    assert(total < (Wide(1) << 62));
}
Vec moments(R a, R b, R c) {
    return {a, b, b + 2 * c};
}
void init() {
    using counts::fib;
    using counts::rows;
    // Exact cumulative sums of v, on all lists and on forced lists only.
    vector<I> free(Top + 1);
    R v = 0, u = 0;
    for (int m = 0; m <= Top; m++) {
        if (m & 1)
            for (int j = 0; j <= m / 2; j++)
                free[j] += single[m / 2][j];
        for (int j = 1; j <= m; j++) {
            I a = single[m][j], b = a - free[j == m ? 0 : j];
            assert(b >= 0);
            v += R(j) * a;
            u += R(j) * b;
        }
        auto &r = t[lookup(m)];
        r.mark[0] = v;
        r.stop[0] = u;
    }
    R fresh[2] = {};
    for (int i = 0; i <= levels; i++) {
        auto &r = t[i];
        auto &z = rows[i];
        I n = z.n;
        r.all = moments(z.total[0], z.total[1], z.total[2]);
        r.forced = moments(steps::forced(i, 0), steps::forced(i, 1), steps::forced(i, 2));
        if (!i)
            continue;
        auto &x = t[lookup((n - 1) / 2)];
        for (int j = 0; j <= 1; j++) {
            // D = sum(v)/m. Bound D and hD using the initial runs.
            auto price = [&](Vec b, R a, R c) {
                return (b[0] + j * b[1]) * a + (b[1] + j * b[2]) * c;
            };
            R y =
                price(moments(steps::repeated(i, 0), steps::repeated(i, 1), steps::repeated(i, 2)),
                      .5L, .5L);
            for (int a = 1; a <= 7; a++) {
                R h = 0;
                for (int k = 0; k < a; k++)
                    h += 2.L / fib[k];
                auto &b = z.sw[a - 1];
                y += price(moments(b[0], b[1], b[2]), h - bounds::ratio_lo(a - 1, fib[a]),
                           1.L / fib[a]);
            }
            for (int a = 2; a <= 7; a++) {
                auto &b = z.large[a];
                Vec e = moments(b[0], b[1], b[2]);
                y += a == 7 ? price(e, .5L, .5L) : price(e, (a + 1) / 2.L, 1.L / (a + 2));
            }
            R f = x.mark[0] + n * x.all[0];
            if (j)
                f = x.mark[0] + x.mark[1] + n * (x.all[1] + x.all[0]);
            fresh[j] += (n - rows[i - 1].n) * f;
            if (n > Top || j) {
                r.stop[j] = n * min(y, price(r.forced, .5L, .5L));
                r.mark[j] = fresh[j] + r.stop[j];
            }
        }
    }
}
// Sweep entering and departing marks. For q>=4096 the i-th interval
// ends before the next group of marks, so its exact peak is unchanged.
void sweep() {
    for (int j = 0; j <= 10; j++) {
        int q = 4 << j;
        vector<I> a(Top * q + 1);
        for (int m = 1; m <= Top; m++)
            for (int v = 1; v <= m; v++) {
                I s = (v & 1) ? -single[m][v] : single[m][v];
                a[m * q - v] += s;
                a[m * q] -= s;
            }
        I peak = 0, x = 0;
        for (int i = 1, k = 0; counts::rows[i].n <= Top; i++) {
            for (; k <= counts::rows[i].n * q; k++) {
                x += a[k];
                peak = max(peak, std::abs(x));
            }
            ex[j][i] = peak;
        }
        assert(x == 0);
    }
}
R both(const Vec &x) {
    return x[0] + x[1];
}
R extras(I n, I m, I q) {
    const auto &z = t[lookup(m)];
    R w = R(n) / (q - 1);
    R hi = both(z.forced);
    const auto &a = t[lookup(m / 3)], &b = t[lookup(2 * m / 7)];
    // Step two. The new suffix of length 2b+y alternates.
    R odd = both(t[lookup(I(Wide(n) * q / (3 * q - 2)))].all);
    R single = min(a.all[1], b.all[1] + a.forced[1]);
    R full = (a.forced[0] + 1) * (1 + w / 2) + 2 * a.all[0] + (1 + w / 2) * single;
    auto &q4 = t[lookup(m / 4)];
    R price4 = (w / 2) * (q4.all[0] + wv[0][lookup(m / 4 + 1)]) + a.all[0] + single;
    full = min(full, price4);
    const auto &c = t[lookup(I(Wide(n) * q / (3 * q - 1)))],
               &e = t[lookup(I(2 * Wide(n) * q / (7 * q - 2)))];
    auto old = [](const Entry &c, const Entry &e, I div) {
        R one =
            both(c.all) + min(c.all[1] + c.all[2], e.all[1] + e.all[2] + c.forced[1] + c.forced[2]);
        R len = c.mark[0] + min(c.mark[1], e.mark[1] + c.stop[1]);
        return one + len / div;
    };
    R inherited = old(c, e, 2 * q);
    const auto &g = steps::result[lookup(m)];
    auto highCost = [&](int j) {
        R h = g.F[j][0] + g.F[j][1];
        return min(g.H[j][0] + g.H[j][1], h * (1 + w / (j + 2)));
    };
    R high = highCost(1);
    // Step three has two alternating new suffixes. Charge the third separately.
    auto &d = t[lookup(m / 4)], &h = t[lookup(m / 5)];
    R r3 = d.all[0] + min(d.all[1], h.all[1] + d.forced[1]);
    const auto &r = t[lookup(I(Wide(n) * q / (4 * q - 1)))],
               &s = t[lookup(I(Wide(n) * q / (5 * q - 1)))];
    R three = r3 * (3 + w / 4) + old(r, s, 3 * q);
    R other = highCost(2);
    R h4 = g.F[2][0], h41 = g.F[2][1];
    other = min(other, h4 + h41 + w * (h4 + (h4 + h41) / 40));
    high = min(high, three + other);
    R forced = min(hi, odd + full + inherited + high);
    return forced + t[lookup(m / 2)].all[0];
}
void build() {
    init();
    sweep();
    R sum[Orders] = {};
    for (int i = 1; i <= levels; i++) {
        I n = counts::rows[i].n, lo = counts::rows[i - 1].n;
        for (int p = 0; p < Orders; p++) {
            I q = 4LL << p, m = n + n / (q - 1);
            if (m > counts::endLength)
                continue;
            if (p + 1 < Orders)
                sum[p] += (n - lo) * wv[p + 1][lookup(n / 2)];
            R v;
            if (m <= Top)
                v = ex[min(p, 10)][i];
            else if (p == Orders - 1)
                v = both(t[lookup(m)].all);
            else {
                v = extras(n, m, q) + sum[p];
            }
            wv[p][i] = max(wv[p][i - 1], v);
        }
    }
    bounds::check_rounding();
}
} // namespace movement
