// Recursions for the six one-mark kernels and the two multi-mark kernels.
#pragma once
#include "Prices.hpp"
namespace prices {
using Arr = vector<I>;
using Table = vector<R>;
constexpr int KS = 6, Base = movement::Top;
struct Rule {
    int w, c, num;
    vector<int> b;
    int peak, drift;
};
struct K {
    int d = 0, c = 0, r = 0, peak = 0;
    vector<pair<int, int>> seed;
    vector<Arr> direct;
    vector<Rule> rules[8];
    vector<R> cost;
    int get(int z) const {
        int y = 0;
        for (auto [j, v] : seed)
            if (z >= j && (z - j) % d == 0)
                y += v;
        return y;
    }
    // Upper bound for the loss after summing with step w.
    // The second coordinate is charged once per complete lcm(d,w).
    pair<int, int> summed(int w) const {
        int g = gcd(w, d);
        int top = seed.back().first;
        int a = 0, b = 0;
        // For the truncated mean there is at most one point before the periodic regime if w>=top.
        if (w < top) {
            int l = w * d / g;
            vector<int> p(top + 2 * l + 1);
            for (int j = w; j < int(p.size()); j++) {
                p[j] = p[j - w] + get(j - w);
                a = max(a, -p[j]);
                if (j >= l + top)
                    b = max(b, p[j - l] - p[j]);
            }
        } else {
            for (int t0 = 0; t0 < top + d; t0++) {
                int v = get(t0), s = 0;
                a = max(a, -v);
                for (int j = 1; j <= d / g; j++) {
                    int x = get(top + (t0 - top + (w % d) * j + 64 * d) % d);
                    v += x;
                    s += x;
                    a = max(a, -v);
                }
                b = max(b, -s);
            }
        }
        return {a, b};
    }
    void init(int u, ifstream &f) {
        int ds[] = {8, 7, 6, 6, 7, 5};
        d = ds[u];
        int cs[] = {12, 14, 12, 12, 14, 10}, rs[] = {1, 4, 2, 1, 2, 4};
        if (u < 2) {
            for (int j = 0; j < 12; j++)
                seed.emplace_back(d + 2 + j, j % 2 ? -1 : 1);
        } else if (u < 5) {
            int step = u == 2 ? 3 : 4;
            for (int j = step; j <= 12; j += step) {
                seed.emplace_back(d + j, 1);
                seed.emplace_back(d + j + 1, -1);
            }
        } else
            seed = {{5, 1}, {6, -1}, {17, -1}, {18, 1}};
        for (int i = 0; i <= 64; i++)
            peak = max(peak, -get(i));
        for (int p = 0; p < 8; p++) {
            int a, b, t, n;
            f >> a >> b >> t >> r >> n;
            assert(f && a == u && b == p && t == (cs[u] << p) && r == rs[u] && n > 0);
            c = t >> p;
            while (n--) {
                auto &z = rules[p].emplace_back();
                int j;
                f >> z.w >> z.c >> z.num >> j;
                assert(f && j >= 0 && j <= MaxS && z.num > 0 && z.w > 0 && z.c == t - r + z.w);
                z.b.resize(j);
                for (int &v : z.b)
                    f >> v;
                assert(f);
                tie(z.peak, z.drift) = summed(z.w);
            }
        }
    }
    // Include every phase through C*n in the maximum. All v[] sums are over subsets of the marks.
    void exact(int C) {
        int L = C * Base;
        auto &out = direct.emplace_back(Base + 1);
        vector<I> v(L + 1);
        for (int m = 0; m <= Base; m++) {
            const auto &b = movement::single[m];
            int z = C * m;
            for (int x = 0; x <= m; x++)
                v[z - r * x] += b[x];
        }
        I best = 0;
        for (int i = 0; i <= L; i++) {
            if (i >= d)
                v[i] += v[i - d];
            __int128_t y = 0;
            for (auto [t, x] : seed)
                if (i >= t)
                    y -= x * v[i - t];
            assert(y <= numeric_limits<I>::max());
            if (y > best)
                best = I(y);
            if (i % C == 0)
                out[i / C] = best;
        }
    }
    R forced(I C, I n, int p) {
        Cost z(n * C);
        I a = C - r;
        R raw = peak * tall(n * C / a, 1, 1);
        if (p >= 8)
            return raw;
        R y = peak * large(n * C / a, 7, 1);
        for (auto &s : rules[p]) {
            R w = s.peak * z.Mark(s.c, s.b);
            if (s.drift)
                w += s.drift * z.Mark(s.c, s.b, 1) / lcm(d, s.w);
            y += s.num * w;
        }
        return min(y, raw);
    }
    void price() {
        for (int t = c;; t *= 2) {
            exact(t);
            if (t > r * Base + 64) {
                assert(t % d == 0);
                break;
            }
        }
        int D = 34;
        Table a(Levels + 1), b = a;
        for (int p = D; p >= 0; p--) {
            I C = I(c) << p;
            // Above the last seed it suffices to keep the spacing modulo d.
            int w = C - r < 32 ? C - r : 64 * d + ((C - r) % d);
            auto [x, z] = summed(w);
            assert(!z);
            R fresh = 0;
            int stop = p >= Last - 10 ? 1024 : Levels - W * p;
            for (int i = 0; i <= stop; i++) {
                I n = grid[i], m = n * C / (C - r);
                if (m > grid[Levels])
                    break;
                if (i)
                    fresh += (n - grid[i - 1]) * a[at(n / 2)];
                R y = peak * tall(m, 0, 1);
                if (m <= Base)
                    y = direct[min<int>(p, direct.size() - 1)][n];
                else if (p < D) {
                    R h = forced(C, n, p);
                    R f = x * raw(m / 2, 0, 0);
                    y = min(y, fresh + f + h + peak);
                }
                b[i] = max(i ? b[i - 1] : R(0), y);
            }
            b.swap(a);
        }
        cost = a;
    }
    R operator()(I n) const {
        return cost[at((n + c - 1) / c)];
    }
};
K sk[KS];
void doK(ifstream &f) {
    for (int u = 0; u < KS; u++) {
        sk[u].init(u, f);
        sk[u].price();
        bounds::check_rounding();
    }
    f >> ws;
    assert(f.eof());
}

// For d=7 or 8 the marks have independent coefficients (2,4) or (1,2,4).
// Price the empty and free tails at p=0 and all tails at subsequent depths.
Table reson(int d) {
    const int s = d == 7 ? 2 : 3;
    K k;
    k.d = d;
    k.seed = {{d, 1}, {d + 1, -1}, {d + 12, -1}, {d + 13, 1}};
    const int D = 34;
    Table a(Levels + 1), b = a;
    for (int p = D; p >= 0; p--) {
        I C = I(2 * d) << p;
        int factor[8]{};
        for (int v = 1; v < d; v++) {
            if (d == 7 && (v & 1))
                continue;
            int w = C - v < 32 ? C - v : 64 * d + ((C - v) % d);
            auto [r, h] = k.summed(w);
            assert(!h);
            factor[v] = r;
        }
        R inherited = 0;
        int stop = p >= Last - 10 ? 1024 : Levels - W * p;
        for (int i = 0; i <= stop; i++) {
            I n = grid[i], x = n * C / (C - d + 1);
            if (x > grid[Levels])
                break;
            if (i)
                inherited += (n - grid[i - 1]) * a[at(n / 2)];
            R y = tall(x, 0, s);
            if (p < D) {
                R full = 0;
                for (int j = 1; j < d; j++)
                    if (factor[j]) {
                        I m = n * C / (C * 2 - j - d + 1);
                        full += factor[j] * tall(m, 0, s - popcount(unsigned(j)));
                    }
                R h = p ? tall(x, 1, s) : 0;
                if (p && p <= 7) {
                    Cost z(n * C);
                    R u = 0;
                    for (auto &q : rules.at({1, {}}).sub)
                        if (q.w == d) {
                            auto &v = q.b;
                            u += q.mu * z.Force(C + 1 - d, v.size(),
                                                accumulate(v.begin(), v.end(), 0),
                                                v.empty() ? 0 : v[0]);
                        }
                    h = min(h, u);
                }
                y = min(y, inherited + full + h + 1);
            }
            b[i] = i ? max(b[i - 1], y) : y;
        }
        b.swap(a);
    }
    bounds::check_rounding();
    return a;
}
} // namespace prices
