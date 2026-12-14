#pragma once
#include "Bands.hpp"
namespace periods {
// Nominal price for a switch is exp(-(k+1) t m).
// A separate, nonnegative premium accounts for the actual copied gap.
// All five signs are carried in both directions.
void nominal(const Cell &c, vector<Row> &v, int k) {
    int d = offset(k + 1);
    bool exact = (k & (k + 1)) == 0;
    assert(exact ? scales[d].lo == k + 1 : (scales[d].hi < k + 1 && scales[d + 1].lo > k + 1));
    const auto &x = c.input(d, c.s + 1);
    const auto &y = c.input(d + !exact, c.s + 1);
    Box cost = c.nominal(k + 1);
    Box fresh = k == 1 ? enclosure(1) : product(cost, {c.right.geom[k].lo, c.left.geom[k].hi});
    R bias = c.right.bias[k].hi;
    int d0 = k / 2, d1 = k - d0;
    for (int j = 0; j <= c.s + 1; j++) {
        Minus both[2] = {x[j].s[0], x[j].s[1]};
        for (int i = 0; i < 2; i++)
            both[i].cover(y[j].s[i]);
        R mass = max(x[j].u.all.count, y[j].u.all.count);
        R hm = 0;
        if (j <= c.s)
            hm = j * mass + (j + 1) * max(x[j + 1].u.all.count, y[j + 1].u.all.count);
        for (int i = 0; i < 2; i++) {
            Minus u = both[i], r = both[1 - i];
            R p = u.p + d0 * u.a + (i ? 0 : d1 * bias * mass);
            R a = k % 2 ? (i ? 0 : bias * mass) : u.a;
            R b = u.p + r.a + i * mass;
            R pp = u.g + d0 * u.d + d1 * u.v;
            R aa = k % 2 ? u.v : u.d;
            R bb = u.g + r.d + r.v + i * hm;
            Minus t;
            t.add({p, (j + 1) * p, a, (j + 1) * a, b}, fresh);
            t.add({pp, j * pp, aa, j * aa, bb}, cost);
            if (j <= c.s)
                v[j].s[i].add(t);
            if (j > 0) {
                v[j - 1].s[i].g += j * t.p;
                v[j - 1].s[i].d += j * t.a;
            }
        }
    }
}

void fresh_marks(const Cell &c, vector<Row> &v, int k) {
    int d = offset(k + 1);
    R w = k == 1 ? 1 : c.weight(d) * c.left.geom[k].hi;
    R change = k == 1 ? .25L + c.right.bias[k].hi : k;
    int mp[J], added[B + 1];
    for (int b = 1; b < J; b++) {
        mp[b] = bucket(grid[b], 64 * (k + 1));
        assert(mp[b] < A);
    }
    for (int l = 1; l <= k; ++l)
        added[l] = bucket(l, k + 1);
    const auto &input = c.input(d, c.q);
    for (int j = 0; j <= c.q; ++j) {
        auto &z = v[j].u;
        const auto &x = input[j].u;
        Risk a = x.all.raise(change);
        z.all.add(a, w);
        auto move = [&](int m, const Risk &old) {
            Risk t = old.raise(change);
            z.active[m].add(t, w);
            z.proper[m].add(t, w);
        };
        move(mp[J - 1], x.longRun);
        for (int b = 1; b < J; b++)
            move(mp[b], x.proper[b]);
        for (int l = 1; l <= k; l++)
            z.proper[added[l]].add(a, w);
    }
}

void copy_marks(const Cell &c, vector<Row> &v, int k) {
    // The new borders can be charged to the chosen active mark.
    // Charge a possible zero border once to each list.
    for (int b = 0; b < A; b++) {
        int p = 64 - grid[b], z = 64 + k * p;
        int d = offset(R(z) / 64);
        R w = c.weight(d);
        const auto &input = c.input(d, c.q);
        int mp[B];
        for (int l = 0; l < k; l++)
            mp[l] = bucket(64 + l * p, z);
        for (int j = 0; j <= c.q; j++) {
            auto &y = v[j].u;
            const auto &x = input[j].u;
            Risk t = (b ? x.active[b] : x.all).raise(k);
            y.all.add(t, w);
            for (int l = 0; l < k; l++)
                y.proper[mp[l]].add(t, w);
        }
    }
    // If the old run was long, the preceding estimates already include
    // the number of eligible choices in the 'choices' moment.
    {
        int n = B + 1 + k * B, d = offset(divlo(n, B + 1));
        const auto &input = c.input(d, c.q);
        int f = bucket(B + 1, n), a = bucket(1, k + 1);
        R w = c.weight(d);
        for (int j = 0; j <= c.q; j++) {
            auto t = input[j].u.choices.raise(k);
            v[j].u.proper[f].add(t, w);
            v[j].u.active[a].add(t, w);
        }
    }
    // For the other inherited labels integrate a lower bound on the
    // ranked eligible gaps over equal subintervals of [0,1].
    for (int i = 0; i < ranks; i++) {
        int den = 2 * ranks - i, num = den + k * ranks;
        int d = offset(divlo(num, den));
        R w = c.weight(d) / ranks;
        const auto &input = c.input(d, c.q + 1);
        int f[J], a[J];
        for (int b = 1; b < J; ++b) {
            f[b] = bucket(grid[b] * den, 64 * num);
            a[b] = min(f[b], bucket(1, k + 1));
            assert(a[b] < A);
        }
        for (int j = 1; j <= c.q + 1; j++) {
            R u = w * j;
            for (int b = 1; b < J; b++) {
                auto t = input[j].u.proper[b].raise(k);
                if (j <= c.q) {
                    v[j].u.proper[f[b]].add(t, u);
                    v[j].u.active[a[b]].add(t, u);
                }
                v[j - 1].u.proper[f[b]].add(t, u);
                v[j - 1].u.active[a[b]].add(t, u);
            }
        }
    }
}
struct Option {
    int d;
    R coeff;
};
vector<Option> options[B + 1][A];
void precompute_options() {
    for (int k = 1; k <= B; ++k)
        for (int b = 1; b < A; b++) {
            R x = k * grid[b] / 64.L, p = k + 1 - x;
            int d0 = offset(p);
            for (int shift : {0,  1,  2,  4,  6,  9,   12,  16,  20,  24,  28,  33,  38, 44,
                              51, 59, 69, 81, 96, 114, 137, 165, 200, 250, 320, 420, 560}) {
                int d = d0 - shift;
                if (d < offset(1.25L))
                    break;
                R beta = divlo(addlo(p, -scales[d].hi), x);
                assert(beta >= 0);
                R w = 1;
                if (beta > 0) {
                    R u = addlo(1, beta);
                    w = up(beta * up(beta / u, mpfr_log), mpfr_exp) / u;
                }
                options[k][b].push_back({d, w});
            }
            assert(!options[k][b].empty());
        }
}
void premium(const Cell &c, vector<Row> &v, int k) {
    for (int b = 1; b < A; b++) {
        struct Test {
            const Row *r;
            R weight;
        };
        Test cand[32];
        int n = 0;
        for (auto opt : options[k][b]) {
            assert(n < 32);
            cand[n++] = {c.input(opt.d, c.s + 1).data(), c.weight(opt.d) * opt.coeff};
        }
        for (int j = 0; j <= c.s + 1; j++) {
            constexpr R inf = std::numeric_limits<R>::max();
            R p[2] = {inf, inf}, a = inf, u[2] = {inf, inf};
            for (int i = 0; i < n; i++) {
                R w = cand[i].weight;
                const Risk &x = cand[i].r[j].u.active[b];
                a = min(a, w * x.count);
                for (int l = 0; l < 2; l++) {
                    p[l] = min(p[l], w * (x.l[l] + (k - .5L) * x.count));
                    u[l] = min(u[l], w * (x.l[l] + (1.5L + l) * x.count));
                }
            }
            for (int l = 0; l < 2; l++) {
                if (j <= c.s)
                    v[j].s[l].add({p[l], j * p[l], a, j * a, u[l]});
                if (j > 0) {
                    v[j - 1].s[l].g += j * p[l];
                    v[j - 1].s[l].d += j * a;
                }
            }
        }
    }
}
void advance(const Cell &c) {
    for (int k = 1; k <= B; k++) {
        vector<Row> v(c.q + 1);
        nominal(c, v, k);
        fresh_marks(c, v, k);
        copy_marks(c, v, k);
        premium(c, v, k);
        for (int j = 0; j <= c.q; j++)
            for (int l = 0; l <= min(j, k); l++)
                c.out[j].add(v[j - l], choose[k][l].hi);
    }
}
} // namespace periods
