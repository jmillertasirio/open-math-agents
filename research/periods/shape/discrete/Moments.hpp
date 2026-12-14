#pragma once
#include "Bounds.hpp"
namespace bounds {
inline void next_age(Moments &v, const Moments &w, int j, int r) {
    if (r < Age)
        add(v, w, j);
    else
        shift(v, w, j, 1, 1, 0);
}
inline void long_run(Row &v, const Moments &x, int r, I k, R factor, Moments &scratch) {
    // The next switch can use at most h proper borders of the old list.
    int j = v.order;
    std::fill_n(scratch.begin(), j, Mass{});
    multiply(scratch, x, j - 1, r, 1);
    shift(v.active, scratch, j - 1, k + r, factor, R(k));
    shift(v.tag[0], x, j, k + r, factor, R(k));
    Mass u = x[0];
    u.step(R(k));
    v.large.add(u, factor * k);
}
inline void fresh_steps(int i) {
    Row &v = rows[i];
    int j = v.order;
    I n = v.n;
    const auto &prev = rows[i - 1];
    const auto &from = rows[pos((n - 1) / 2)];
    Moments z(j + 1);
    for (int r = 0; r <= Age; ++r) {
        for (int l = 0; l <= j; l++) {
            Mass x = from.tag[r][l], s = prev.prefix[r][l];
            x.step(.25L);
            s.add(x, R(n - prev.n));
            v.prefix[r][l] = s;
            s.p += .75L * x.a;
            s.q += .75L * x.a;
            z[l] = s;
        }
        if (n > B) {
            int next = min(Age, r + 1);
            next_age(v.tag[next], z, j, r);
            next_age(v.free[next], z, j, r);
        }
        shift(v.freshSum, v.prefix[r], j, r, 1, 0);
    }
    v.cost[0] = v.cost[1] = from.total[0].a;
}
inline void switch_terms(Row &v, int r, I k, I last, Moments &d, Moments &tmp) {
    const int j = v.order;
    const I n = v.n;
    std::fill(d.begin(), d.end(), Mass{});
    Mass extra;
    if (r <= 1) {
        int count = k <= 3 ? 28 : k <= 10 ? 3 : 1;
        R t = 1.L / count;
        for (int l = 0; l < count; l++) {
            const auto &u = rows[at_fraction(n, 2 * count - l, count, k)];
            assert(u.order >= j + 1);
            multiply(d, u.tag[r], j, 0, t);
            if (k == 1 && r == 1)
                extra.add(u.switches[1][1], t);
        }
        if (r == 0) {
            const auto &u = rows[at_fraction(n, 2, 1, k)];
            assert(u.order >= j + 1);
            for (int l = 0; l <= j; l++)
                d[l].cap(u.active[l]);
            extra = d[0];
        }
    } else {
        auto one = [&](int z, bool more) {
            // A free first gap and a switched first gap have different bounds
            // for the z-th largest proper border.
            const auto &f = rows[at_fraction(n, fib[z - 1], fib[z - 1] - 1, k)];
            const auto &s = rows[at_fraction(n, fib[z], fib[z] - 2, k)];
            assert(f.order >= j + 1 && s.order >= j + 1);
            if (k == 1)
                extra.add(s.switches[r][int(more)]);
            if (more) {
                multiply(d, f.free[r], j, 0, 1);
                multiply(d, s.switches[r], j, 0, 1);
            } else {
                add(d, f.free[r], j);
                add(d, s.switches[r], j);
            }
        };
        for (int l = 2; l <= r; l++)
            one(l, false);
        one(r, true);
    }
    if (k == 1) {
        // Nonfree predecessor. A free predecessor is costed separately.
        extra.step(.5L);
        v.cost[0] += extra.p;
        v.cost[1] += extra.q;
        for (auto &x : d)
            x.step(1);
        int next = min(Age, r + 1);
        next_age(v.tag[next], d, j, r);
        next_age(v.switches[next], d, j, r);
        v.large.add(d[0]);
    } else {
        I num = last - k + 1;
        long_run(v, d, r, last, R(num), tmp);
        Mass loss = d[0];
        loss.step(R(last) - .5L);
        v.cost[0] += num * loss.p;
        v.cost[1] += num * loss.q;
    }
}
inline void propagate(int i) {
    if (!i)
        return;
    Row &v = rows[i];
    int j = v.order;
    I n = v.n;
    fresh_steps(i);
    if (n <= B)
        return;
    add(v.tag[0], rows[B].tag[0], j);
    add(v.active, rows[B].active, j - 1);
    Moments d(j + 1), tmp(j + 1);
    for (I k = 1; k <= n;) {
        I last = min(n, k < 12 ? k : k + k / 3), num = last - k + 1;
        if (k >= 2) {
            const auto &u = rows[pos((2 * n + k) / (k + 1))];
            const R t = R(num) * R(k + 1) / R(2 * k);
            assert(u.order >= j);
            long_run(v, u.freshSum, 0, last, t, tmp);
            // Single extra alternating terms and the forced part of A.
            R e = rows[pos(n / (k + 1))].total[0].a * num * (last + last / 2);
            e += u.layer[Forced][1].a * t * (last / 2);
            v.cost[0] += e;
            v.cost[1] += e;
        }
        for (int r = 0; r <= Age; r++)
            switch_terms(v, r, k, last, d, tmp);
        k = last + 1;
    }
    for (int r = 0; r <= Age; r++)
        shift(v.total, v.tag[r], j, r, 1, 0);
}
} // namespace bounds
