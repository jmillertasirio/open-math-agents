// Nonnegative prices for forms a*m + b[0]*u[0] + ... on ordered positive prefixes.
#pragma once
#include "Movement.hpp"
#include <map>
#include <utility>

namespace prices {
using namespace std;
using R = long double;
using I = int64_t;
constexpr int W = counts::Width, Last = counts::Last, Levels = counts::levels, J = 6, MaxS = 5;
I grid[Levels + 1];
int at(I n) {
    return steps::lookup(n);
}
// p[j] bounds the j-fold integral of the corresponding cumulative sum.
struct Prim {
    array<R, J + 1> p{};
    void add(const Prim &prev, I step) {
        for (int a = 1; a <= J; a++) {
            R y = prev.p[a], b = 1;
            for (int i = 1; i <= a; i++) {
                b = b * step / i;
                y += b * (i == a && step > 1 ? p[0] : prev.p[a - i]);
            }
            p[a] = y;
        }
    }
};
struct Entry {
    Prim cat[7][MaxS + 1]; // all, forced, switch-r4, switch-r1..3, k2, k3, others
};
Entry tab[Levels + 1];
void prep() {
    for (int i = 0; i <= Levels; i++) {
        const auto &x = counts::rows[i];
        I n = grid[i] = x.n;
        auto &a = tab[i];
        for (int j = 0; j <= MaxS; j++) {
            a.cat[0][j].p[0] = x.total[j];
            a.cat[1][j].p[0] = steps::forced(i, j);
            for (int l = 1; l <= 7; l++)
                a.cat[l >= 4 ? 2 : 3][j].p[0] += x.sw[l - 1][j];
            a.cat[4][j].p[0] = x.large[2][j];
            a.cat[5][j].p[0] = x.large[3][j];
            a.cat[6][j].p[0] = steps::other(i, j);
            if (i)
                for (int h = 0; h < 7; h++)
                    a.cat[h][j].add(tab[i - 1].cat[h][j], n - grid[i - 1]);
        }
    }
}
struct Pattern {
    int w, c, mu;
    vector<int> b;
    int minP = 0, d = 0;
};
struct Rules {
    int lo, hi;
    vector<Pattern> sub;
};
map<pair<int, vector<int>>, Rules> rules;
int loss(int d, int w) {
    // sign price for K_d after a second positive excess
    int g = gcd(d, w);
    if (12 % g)
        return 0;
    int l = d * w / g;
    vector<int> p(2 * l + 32);
    int y = 0;
    for (int i = d + w; i < (int)p.size(); i++) {
        p[i] = int((i - d) % w == 0) + p[i - d];
        y = max(y, p[i - 1] + (i >= 12 ? p[i - 12] : 0) - p[i] - (i >= 13 ? p[i - 13] : 0));
    }
    return y;
}
void read(ifstream &f) {
    int t;
    f >> t;
    assert(f && t > 0);
    while (t--) {
        int x, a, h;
        f >> x >> a >> h;
        assert(f && !x && a > 0 && h >= 0 && h <= MaxS);
        vector<int> b(h);
        for (int &v : b)
            f >> v;
        assert(!rules.contains(pair{a, b}));
        auto &r = rules[{a, b}];
        f >> r.lo >> r.hi;
        int n;
        f >> n;
        for (int k = 0; k < n; k++) {
            auto &s = r.sub.emplace_back();
            f >> s.d >> s.w >> s.c >> s.mu >> h;
            assert(f && s.d > 0 && s.w > 0 && s.c == a + s.w && s.mu > 0 && h >= 0 && h <= MaxS);
            s.b.resize(h);
            for (auto &v : s.b)
                f >> v;
            if (a >= 6 && a <= 13)
                s.minP = loss(a - 1, s.w);
        }
        assert(f);
    }
}
const int P[6][6] = {
    {1}, {1, 1}, {1, 3, 2}, {1, 7, 12, 6}, {1, 15, 50, 60, 24}, {1, 31, 180, 390, 360, 120}};
R raw(I n, int h, int s) {
    assert(h < 7 && s <= MaxS);
    return tab[at(n)].cat[h][s].p[0];
}
R tall(I n, int h, int s) {
    R y = 0;
    for (int i = 0; i <= s; i++)
        y += P[s][i] * raw(n, h, i);
    return y;
}
R many(I n, int D, int s, bool cum = false) {
    const auto &parts = steps::cut;
    int j = lower_bound(begin(parts), end(parts), D) - begin(parts);
    assert(s >= 0 && s <= 3 && j < steps::D && D == parts[j]);
    const auto &r = steps::result[at(n)];
    return (cum ? r.H : r.F)[j][s];
}
R large(I n, int D, int s) {
    R y = 0;
    for (int i = 0; i <= s; i++)
        y += P[s][i] * many(n, D, i, true);
    return y;
}
struct Cost {
    I N;
    Cost(I k) : N(k) {}
    // The argument is N*div/den. Include the factor (den/div)^p / 2^binom(p,2).
    R M(I den, int s, int p = 0, int h = 0, int div = 1) const {
        assert(p <= J && s >= 0 && s <= MaxS);
        if (!p)
            return raw(N * div / den, h, s);
        I m = (N * div + den - 1) / den;
        R v = tab[at(m)].cat[h][s].p[p];
        for (int i = 0; i < p; i++)
            v = v * den / (div << i);
        return v;
    }
    // Forced lists. Either the first gap is selected, or all selected prefixes start after it.
    R Force(I a, int s, int b, int x, int p = 0) const {
        R y = M(a, s, p, 1);
        if (!s)
            return y;
        R w = M(a, s, p, 6) + M(a * 5 + b, s, p, 5, 5);
        w += M(a * 2 + b, s, p, 4, 2) + M(a * 4 + 2 * b - x, s - 1, p, 4, 4);
        w += M(a * 2 + b, s, p, 3, 2) + M(a * 6 + 3 * b - x, s - 1, p, 3, 6);
        w += M(a * 5 + 3 * b, s, p, 2, 5) + M(a * 15 + 9 * b - 4 * x, s - 1, p, 2, 15);
        return min(w, y);
    }
    // On a free list strip one gap and integrate over the excess.
    R Mark(I a, int s, const int *b, int p = 0, int depth = 4) const {
        R y = M(a, s, p);
        if (!s || !depth || a > (80 << p))
            return y;
        I x = accumulate(b, b + s, I(0)), w = a + x;
        R u = Force(a, s, x, *b, p);
        if (u >= y)
            return y;
        R l = Mark(a + w, s, b, p + 1, depth - 1);
        R r = Mark(a + w, s - 1, b + 1, p + 1, depth - 1);
        return min(y, u + (1 << p) * (l + r) / w);
    }
    R Mark(I a, const vector<int> &b, int p = 0) const {
        return Mark(a, int(b.size()), b.data(), p);
    }
    // A bounded number of equations in an interval of length span.
    R fixed(int a, const vector<int> &b, int mult, int low, int high, int span = 12) const {
        const auto &R0 = rules.at({a, b});
        assert(R0.lo <= low && R0.hi >= high);
        R y = min(mult, 1 + (span - 1) / (a * (high + 1))) * many(N / a, high + 1, int(b.size()));
        for (auto &r : R0.sub) {
            if (r.d < low || r.d > high)
                continue;
            int k = min(mult, (span + r.w - 1) / r.w);
            y += k * r.mu * Mark(r.c, r.b);
        }
        return y;
    }
    R delta(int c) const {
        return 1 + fixed(2 * c, {}, 1, 2, 7) + M(c * 4, 0) +
               movement::wv[0][at((N + 4 * c - 1) / (4 * c))] + fixed(c, {}, 1, 3, 7);
    }
    // Two successive positive excesses, first of coefficient d. If omit, skip the free tail.
    R nondiv(int d, const vector<int> &b, bool omit = false) const {
        int a = d + 1;
        const auto &r = rules.at({a, b});
        int m = d == 11 ? 2 : 1;
        R e = m * (1 + many(N / a, r.hi + 1, int(b.size()), true));
        for (auto &s : r.sub) {
            if (omit && s.w < 2 * a)
                continue;
            int g = gcd(d, s.w);
            if (12 % g == 0)
                e += s.mu * s.minP * Mark(s.c, s.b);
            else {
                I w = d * s.w / g;
                e += (g == 11 ? 2 : 1) * s.mu * (Mark(s.c, s.b) + Mark(s.c, s.b, 1) / w);
            }
        }
        return e;
    }
};
} // namespace prices
