#pragma once
#include "Inputs.hpp"
namespace bounds {
// The first free gaps before a mark can be peeled from a forced contribution.
// Compute upper primitives for each of the absolute losses. A positive part
// of the signed term uses a lower primitive instead.
inline void primitives(int i) {
    Row &v = rows[i];
    I n = v.n;
    auto &d = v.layer;
    d[All][0] = v.total[0];
    d[Marked][0] = v.total[1];
    d[Marked][0].step(.5L);
    for (int r = 0; r <= Age; r++) {
        auto &x = r ? v.switches[r] : v.tag[0];
        d[Forced][0].add(x[0]);
        for (int l = 0; l < Cuts; l++) {
            auto [p, q] = cut[l];
            auto &u = d[Bins + l][0];
            for (int j = 1; j <= r; j++)
                if (2 * q > p * fib[j])
                    u.add(x[0]);
            if (2 * q > p * fib[r])
                u.add(x[1]);
        }
    }
    Mass many = v.large;
    many.step(.5L);
    for (int l = 0; l < Cuts; l++) {
        auto &x = d[Bins + l][0];
        x.step(.5L);
        if (n > B && 2 * cut[l].p >= cut[l].q)
            x.cap(many);
    }
    for (int g = 0; g < 2; g++) {
        auto &b = d[BadForced + g][0];
        if (n > Base / 2)
            b = d[g ? Marked : Bins][0];
        b.p = max(6.L, b.p);
        b.q = max(6.L, b.q);
        for (int j = 0; j < 2; j++)
            v.earned[g][1][j] = int_lo(bonus[g][min(n, I(Base + 2))][j]);
    }
    if (!i)
        return;
    const Row &a = rows[i - 1];
    const auto &x = rows[pos((n - 1) / 2)];
    for (int l = 0; l < Bins + Cuts; l++)
        for (int t = 1; t <= Peel; t++) {
            d[l][t] = a.layer[l][t];
            d[l][t].add(x.layer[l][t - 1], R(n - a.n));
        }
    int k = pos(a.n / 2);
    if (grid[k] > a.n / 2)
        --k;
    for (int g = 0; g < 2; g++)
        for (int t = 2; t <= Peel; t++)
            for (int j = 0; j < 2; j++)
                v.earned[g][t][j] =
                    plus_lo(a.earned[g][t][j], times_lo(R(n - a.n), rows[k].earned[g][t - 1][j]));
}
// Integrate an upper bound on the increments over exactly the requested
// interval (a,b]. Each complete intermediate cell is covered by subtracting
// an earlier stored upper value from the later value built on top of it.
inline void interval(Mass &loss, int g, int t, I a, I b) {
    assert(0 <= a && a <= b && t > 0);
    int l = pos(a), r = pos(b);
    auto slope = [&](int j) { return rows[pos((grid[j] - 1) / 2)].layer[g][t - 1]; };
    if (l == r) {
        if (l > 0)
            loss.add(slope(l), R(b - a));
        return;
    }
    if (l > 0)
        loss.add(slope(l), R(grid[l] - a));
    const auto &to = rows[r - 1].layer[g][t];
    const auto &from = rows[l].layer[g][t];
    loss.p += to.p - from.p;
    loss.q += to.q - from.q;
    loss.add(slope(r), R(b - grid[r - 1]));
}
inline void cost(int i) {
    Row &v = rows[i];
    I n = v.n;
    if (n <= Base)
        return;
    Signs plus{};
    Mass loss{};
    for (int t = 1; t <= Peel; t++) {
        int s = 1 << t;
        auto point = [&](Ratio f) { return I(Big(n) * f.q * s / (2 * s * f.q - f.p)); };
        I m = point({1, 1});
        // After removing the coordinate with the alternating sign.
        const auto &b = rows[pos(I(Big(n - 2) * s / (4 * s - 2)))];
        if (t >= 2) {
            R full = b.layer[All][t - 1].a * (2 * s - 1) + rows[pos(m)].layer[Forced][t].a;
            loss.p += full;
            loss.q += full;
        }
        int g = int(t == Peel);
        R alt = b.layer[g ? Marked : Bins][t - 1].a * (s - 1);
        loss.p += alt;
        loss.q += alt;
        loss.add(rows[pos(n / 2)].layer[BadForced + g][t]);
        int k = pos(grid[i - 1] / 2);
        if (grid[k] > grid[i - 1] / 2)
            --k;
        for (int j = 0; j < 2; j++)
            plus[j] = plus_lo(plus[j], rows[k].earned[g][t][j]);
        if (g)
            interval(loss, Marked, t, n / 2 - 1, m);
        else
            for (int l = 0; l < Cuts; l++)
                interval(loss, Bins + l, t, point(cut[l]) - 1, point(cut[l + 1]));
    }
    v.cost[0] = max(0.L, (v.cost[0] + loss.p) - plus[0]);
    v.cost[1] = max(0.L, (v.cost[1] + loss.q) - plus[1]);
}
inline void lower(int i) {
    Row &v = rows[i];
    const Row &p = rows[max(i - 1, 0)];
    const I n = v.n, m = p.n;
    if (n <= 2 * Base) {
        v.lower.fill(std::numeric_limits<R>::max());
        for (I x = m + 1; x <= n; ++x) {
            R u = price(x).hi;
            for (int j = 0; j < 2; j++) {
                Big z = n <= Base ? known[x][j] : fresh[Base][j];
                if (n > Base) {
                    if (x == m + 1)
                        v.main[j] = p.main[j];
                    v.main[j] = plus_lo(v.main[j], int_lo(known[(x - 1) / 2][j]));
                }
                R d = n <= Base ? int_lo(z) : v.main[j];
                v.lower[j] = min(v.lower[j], ratio_lo(d, u));
            }
        }
        if (n <= Base) {
            if (!n)
                v.lower.fill(0);
            for (int j = 0; j < 2; j++)
                v.main[j] = int_lo(fresh[n][j]);
            return;
        }
    } else {
        int h = pos(n / 2);
        assert(grid[h - 1] == m / 2 && grid[h] == n / 2);
        for (int j = 0; j < 2; j++) {
            R y = min(rows[h].lower[j], rows[h - 1].lower[j]);
            assert(y >= 0);
            R step = plus_lo(v.ph.lo, -p.ph.hi);
            assert(step > 0);
            v.main[j] = plus_lo(p.main[j], times_lo(y, step));
            v.lower[j] = min(ratio_lo(p.main[j], p.ph.hi), ratio_lo(v.main[j], v.ph.hi));
        }
    }
    for (int j = 0; j < 2; j++) {
        R e = v.cost[j] / p.ph.lo;
        v.lower[j] = plus_lo(v.lower[j], -e);
        assert(v.lower[j] > 0);
    }
}
} // namespace bounds
