#pragma once
#include "Bounds.hpp"
#include <bit>

namespace bounds::cores {
// Cumulative moments for projected cores. A minimal free gap is exactly
// one greater than the length of the remaining list.
#ifdef ROWLAND_WINDOW
// The window calculation marks up to three positions in the output.
constexpr int Small = 512, Coarse = 32, Depth = 5, MaxOrder = 60, MaxFree = 36, FirstOrder = 3;
#else
constexpr int Small = 512, Coarse = 16, Depth = 5, MaxOrder = 46, MaxFree = 29, FirstOrder = 1;
#endif
constexpr I Limit = I(1) << MaxFree;
struct Count {
    I n = 0, active = 0;
};
using Histogram = array<array<array<Count, Depth + 1>, Small + 1>, 10>;
inline int gaps[Small + 1];
inline void visit(vector<Histogram> &base, int m = 0, int h = 0, int f = 0) {
    if (m) {
        int q = gaps[h - 1], r = 0;
        while (r < h && r < Depth && (r + 1 == h || gaps[h - r - 1] > gaps[h - r - 2]))
            ++r;
        assert(f > 0 && f <= 9 && h <= m && h >= m / q);
        Count &x = base[m][f][h][r];
        ++x.n;
        x.active += h - m / q;
        if (m + q <= Small) {
            gaps[h] = q;
            visit(base, m + q, h + 1, f);
        }
        int p = q;
        for (int j = h - 2; j >= 0; --j) {
            p += gaps[j];
            if (m + p > Small)
                break;
            if (p % q) {
                gaps[h] = p;
                visit(base, m + p, h + 1, f);
            }
        }
    }
    if (2 * m + 1 <= Small) {
        gaps[h] = m + 1;
        visit(base, 2 * m + 1, h + 1, f + 1);
    }
}
using Array = array<R, MaxOrder + 1>;
struct Core {
    Array value{}, active{};
    void shift_by(const Array &from, int j, I k, I num, bool fresh) {
        Array w{};
        w[0] = R(num);
        for (int s = 1; s <= min<I>(j, k); s++)
            w[s] = w[s - 1] * R(k + 1 - s) / s;
        for (int l = 0; l <= j; l++) {
            R a = from[l];
            R b = l < j ? (l + int(fresh)) * a + (l + 1) * from[l + 1] : 0;
            for (int s = 0; s <= min<I>(j - l, k); s++) {
                value[l + s] += w[s] * a;
                if (l + s < j)
                    active[l + s] += w[s] * b;
            }
        }
    }
};
struct Totals {
    R number = 0, height = 0;
};
struct Group {
    I m = 0;
    int order = FirstOrder, f = 0;
    vector<array<Core, Depth + 1>> by;
    array<Totals, MaxFree + 1> total{}, increment{};
    Totals twice{};
#ifdef ROWLAND_WINDOW
    array<array<R, 4>, MaxFree + 1> factors{}, mom{};
#endif
};
inline vector<Group> table;
inline int at(I m) {
    assert(0 <= m && m <= Limit);
    if (m <= Small)
        return int(m);
    return int(std::lower_bound(table.begin(), table.end(), m,
                                [](const Group &x, I n) { return x.m < n; }) -
               table.begin());
}
inline void initial() {
    vector<Histogram> base(Small + 1);
    visit(base);
    for (int m = 1; m <= Small; ++m) {
        Group &g = table[m];
        for (int r = 0; r <= Depth; r++)
            for (int f = 1; f <= g.f; f++) {
                auto &x = g.by[f][r];
                if (f <= table[m - 1].f)
                    x = table[m - 1].by[f][r];
                for (int h = 1; h <= m; h++) {
                    auto [n, b] = base[m][f][h][r];
                    if (!n)
                        continue;
                    R w = 1;
                    for (int l = 0; l <= min(g.order, h - 1); l++) {
                        x.value[l] += w * n;
                        x.active[l] += w * b;
                        w = w * (h - 1 - l) / (l + 1);
                    }
                }
            }
    }
}
inline void extend(Group &g) {
    const I m = g.m;
    const int j = g.order;
    // All-ones lists. The first gap is a singleton only at length one.
    R w = 1;
    for (int l = 0; l <= j; l++) {
        w = w * R(m - l) / (l + 1);
        g.by[1][0].value[l] = w - (l == 0 ? 1 : 0);
    }
    g.by[1][1].value[0] = 1;
    for (I k = 1; k <= m / 2;) {
        I last = min(m / 2, k < 12 ? k : k + k / 5), num = last - k + 1;
        const auto &x = table[at((m - k) / (k + 1))];
        assert(x.order >= j);
        for (int f = 1; f <= min(x.f, g.f - 1); f++)
            for (int r = 0; r <= Depth; r++) {
                int next = k > 1 ? 0 : min(r + 1, Depth);
                g.by[f + 1][next].shift_by(x.by[f][r].value, j, last, num, true);
            }
        // Integral bound from the rank of a switch, combined with the
        // number of available prefixes and the first singleton runs.
        const auto &top = table[at(2 * m / (k + 2))];
        assert(top.order > j);
        int p = k <= 4 ? 12 : k <= 10 ? 4 : 1;
        int samples[12] = {}, marks[Depth + 1] = {};
        for (int i = 0; i < p; i++)
            samples[i] = at(m * (2 * p - i) / ((k + 2) * p - i));
        for (int l = 2; l <= Depth; l++)
            marks[l] = at(m * fib[l] / (fib[l] + (fib[l] - 2) * k));
        R factor = 1.L / p;
        for (int f = 1; f <= top.f; f++)
            for (int r = 0; r <= Depth; r++) {
                Array t{};
                for (int b = 0; b < p; b++) {
                    const auto &a = table[samples[b]];
                    if (f > a.f)
                        continue;
                    const auto &z = a.by[f][r].value;
                    for (int l = 0; l <= j; l++)
                        t[l] += factor * (l * z[l] + (l + 1) * z[l + 1]);
                }
                for (int l = 0; l <= j; l++)
                    t[l] = min(t[l], top.by[f][r].active[l]);
                if (r >= 2) {
                    Array y{};
                    for (int b = 2; b <= r; b++) {
                        const auto &a = table[marks[b]];
                        if (f > a.f)
                            continue;
                        const auto &z = a.by[f][r].value;
                        for (int l = 0; l <= j; l++)
                            y[l] += z[l];
                        if (b == r)
                            for (int l = 0; l <= j; l++)
                                y[l] += l * z[l] + (l + 1) * z[l + 1];
                    }
                    for (int l = 0; l <= j; l++)
                        t[l] = min(t[l], y[l]);
                }
                int next = k > 1 ? 0 : min(r + 1, Depth);
                g.by[f][next].shift_by(t, j, last, num, false);
            }
        k = last + 1;
    }
}
inline void build() {
    table.resize(Small + 1);
    for (int i = 0; i <= Small; i++)
        table[i].m = i;
    for (I t = Small; t < Limit; t *= 2)
        for (int i = 1; i <= Coarse; i++) {
            Group g;
            g.m = t + t / Coarse * i;
            table.push_back(g);
        }
    for (int i = int(table.size()) - 1; i >= 1; --i) {
        auto &g = table[i];
        g.f = int(std::bit_width(uint64_t(g.m + 1))) - 1;
        assert(g.f <= MaxFree && g.order <= MaxOrder);
        g.by.resize(g.f + 1);
        table[i - 1].order = max(table[i - 1].order, g.order);
        if (g.m > Small) {
            auto &s = table[at(2 * g.m / 3)];
            assert(s.m < g.m);
            s.order = max(s.order, g.order + 1);
        }
    }
    initial();
    for (int i = 1; i < int(table.size()); i++) {
        auto &g = table[i];
        if (g.m > Small)
            extend(g);
        for (int f = 1; f <= g.f; f++) {
            auto &u = g.total[f];
            for (int r = 0; r <= Depth; r++) {
                auto &z = g.by[f][r].value;
                u.number += z[0];
                u.height += z[1];
#ifdef ROWLAND_WINDOW
                // From h-1 to h+1. The extra gap is the first free gap P.
                for (int k = 0; k <= 3; k++)
                    g.mom[f][k] += z[k] + (k ? 2 * z[k - 1] : 0) + (k >= 2 ? z[k - 2] : 0);
#endif
            }
#ifdef ROWLAND_WINDOW
            for (int k = 0; k <= 3; k++) {
                const auto x = table[i - 1].mom[f][k];
                g.mom[f][k] = max(g.mom[f][k], x);
                g.factors[f][k] = g.mom[f][k] - x;
            }
#endif
            const auto &prev = table[i - 1].total[f];
            u.number = max(u.number, prev.number);
            u.height = max(u.height, prev.height);
            g.increment[f] = {u.number - prev.number, u.height - prev.height};
            g.twice.number += u.number * (I(1) << f);
            g.twice.height += u.height * (I(1) << f);
        }
        check_rounding();
    }
    // Only the two low moments are needed from here on.
    for (auto &g : table)
        vector<array<Core, Depth + 1>>{}.swap(g.by);
}
using Powers = array<Mass, MaxFree + 1>;
inline vector<Powers> powers;
inline void power_row(int i) {
    const auto &v = rows[i];
    R w[MaxFree + 1] = {};
    w[0] = 1;
    for (int f = 1; f <= min(v.order, MaxFree); f++) {
        Mass &y = powers[i][f];
        for (int j = f; j >= 0; --j) {
            w[j] = (j + 1) * w[j] + (j ? j * w[j - 1] : 0);
            y.add(v.total[j], w[j]);
        }
        assert(y.a >= 1 && y.q >= .5L);
        y.a -= 1;
        y.q -= .5L; // Discard the empty list.
    }
}
inline Mass loss(I n) {
    assert(n <= 2 * Limit);
    Mass cost{};
    // Step d >= 16 and d <= (n-1)/3. Integrate the nonincreasing
    // residual weights against a dominating cumulative distribution.
    for (int i = 15; i < int(table.size()); i++) {
        I low = table[i - 1].m + 2;
        if (low > (n - 1) / 3)
            break;
        int k = pos((n - low) / (low + 1));
        const auto &g = table[i];
        assert(rows[k].order >= g.f);
        for (int f = 1; f <= g.f; f++) {
            const auto &y = powers[k][f];
            const auto &c = g.increment[f];
            cost.add(y, c.number);
            cost.p += c.height * y.a;
            cost.q += c.height * y.a;
        }
    }
    cost.step(.5L);
    // For a larger step and a nonempty tail the latter is [1] and P=2.
    // The final switch (if needed) has its size fixed by the output.
    R extra = 3.L * n * n;
    for (I k = 1; k <= n;) {
        I m = (2 * n / (k + 2) - 1) / 2 - 1;
        if (m <= 0)
            break;
        I last = k < 10 ? k : k + k / 3;
        const auto &x = table[at(m)].twice;
        extra += (last - k + 1) * (x.height + (last + 1) * x.number);
        k = last + 1;
    }
    cost.p += extra;
    cost.q += extra;
    return cost;
}
} // namespace bounds::cores
