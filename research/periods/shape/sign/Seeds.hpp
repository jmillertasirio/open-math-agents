#pragma once
#include "LongRuns.hpp"
#include <fstream>
#include <string>
namespace periods {
using I = long long;
using Wide = __int128_t;
constexpr int fine = 28;
constexpr int largest = (M + 1) * (B + 2) + M;
struct Seed : Row {
    Minus alt[2];
    // The integer coefficients passed here fit in the significand exactly.
    void record(R n, R f, R a, R v, int g, Box w, bool drop) {
        Minus x{-f, -g * f, -a, -g * a, -v}, y{f - n, g * (f - n), a, g * a, v};
        s[0].add(drop ? x.pos() : x, w);
        s[1].add(drop ? y.pos() : y, w);
    }
    void add_drop(const Seed &x) {
        u.add(x.u);
        for (int i = 0; i < 2; i++) {
            s[i].add(x.s[i].pos());
            alt[i].add(x.alt[i].pos());
        }
    }
};
struct Source {
    int n, k, start;
    vector<Seed> v;
};
vector<Source> precise, wide;
vector<Seed> remote[2];
// Stream 0 is for prefix copies, 1,...,B for the geometric sums.
// At large derivative orders we group lengths by rounding them down.
struct Slots {
    int p = -1, w = -1;
};
Slots where[B + 1][largest + 1];
struct Pack {
    vector<Seed> &small, &big;
    Pack(vector<Seed> &x, vector<Seed> &y) : small(x), big(y) {}
    Seed &at(int j) const { return j <= fine ? small[j] : big[j]; }
};
Pack dest(int k, int n) {
    assert(0 <= k && k <= B && n > M && n <= largest);
    int b = lower_bucket(n, 8);
    int &a = where[k][n].p, &c = where[k][b].w;
    if (a < 0) {
        a = precise.size();
        precise.push_back({n, k, 0, vector<Seed>(fine + 1)});
    }
    if (c < 0) {
        c = wide.size();
        wide.push_back({b, k, fine + 1, vector<Seed>(top + 1)});
    }
    return {precise[a].v, wide[c].v};
}
Risk cauchy(I n, I s, I sq, I d) {
    // Twice the centered variable is 2*sigma+2*d-1.
    I r = 2 * d - 1;
    Wide v = Wide(n) * (4 * Wide(sq) + 4 * Wide(r) * s + Wide(r) * r * n);
    assert(v >= 0 && v < (Wide(1) << 114));
    I root = I(std::sqrt(R(v))) + 1;
    while (Wide(root) * root < v)
        ++root;
    while (root > 0 && Wide(root - 1) * (root - 1) >= v)
        --root;
    assert(Wide(root) * root >= v);
    I a = 2 * s + r * n;
    assert(root >= std::abs(a));
    return {R(n), {(root - a) * .25L, (root + a) * .25L}};
}

struct Core {
    int m, h;
    R n, s, sq;
};
vector<Core> base;
void read_seeds() {
    std::ifstream in("marks.tsv"), rows("base.tsv"), copies("cross.tsv");
    assert(in && rows && copies);
    vector<vector<Labels>> marks(2 * M + 1, vector<Labels>(cutoff));
    int m, h;
    I n;
    {
        int i;
        I l, r;
        while (in >> m >> h >> i >> n >> l >> r) {
            assert(0 <= m && m <= 2 * M && h >= 0 && h < cutoff && n > 0 && l >= 0 && r >= 0);
            auto &x = marks[m][h];
            Risk a{R(n), {.5L * l, .5L * r}};
            if (i == -1)
                x.all = a;
            else if (0 < i && i < J)
                x.proper[i] = a;
            else {
                assert(i > J && i < J + A);
                x.active[i - J] = a;
            }
        }
        assert(in.eof());
    }
    for (int z = M + 1; z <= 2 * M; z++)
        for (int y = 1; y < cutoff; y++) {
            auto &x = marks[z][y];
            if (x.all.count == 0)
                continue;
            auto s = dest(0, z);
            for (int j = 0; j < y; j++)
                s.at(j).u.add(x, choose[y - 1][j].hi);
        }
    // Fresh crossing. x starts at x0. The average sign of x is
    // sign(x0)*tanh(kt/2), recorded in the separate alternating field.
    I s, q;
    while (rows >> m >> h >> n >> s >> q) {
        assert(0 <= h && h <= m && m <= M && n > 0 && n <= 1000000000000LL && q >= 0);
        base.push_back({m, h, R(n), R(s), R(q)});
        int x0 = max(1, M + 1 - 2 * m), p = m + x0;
        I a = sign(m) * n, w = sign(x0) * n;
        add_large(m, p, h, n, true);
        for (int k = 1; k <= B; k++) {
            int z = m + k * p;
            auto y = dest(k, z);
            I ap = (k % 2) ? 0 : a, aw = (k % 2) ? w : 0, d = (k + 1) / 2;
            Minus alt = {R(d * w), R(d * w * h), R(aw), R(h * aw), 0};
            Labels u;
            R change = k == 1 ? .25L : k;
            if (h < cutoff) {
                auto &old = marks[m][h];
                assert(old.all.count == n);
                u.all = old.all.raise(change);
                for (int b = 1; b < J; b++) {
                    int f = bucket(grid[b] * m, 64 * z);
                    assert(f < A);
                    auto t = old.proper[b].raise(change);
                    u.proper[f].add(t);
                    u.active[f].add(t);
                }
            } else {
                u.all = cauchy(n, s, q, 0).raise(change);
                int f = bucket(m, z);
                assert(f < A);
                u.proper[f].add(u.all, h - 1);
                u.active[f].add(u.all, h - 1);
            }
            for (int i = 0; i < k; i++)
                if (m + i * p > 0)
                    u.proper[bucket(m + i * p, z)].add(u.all);
            for (int j = 0; j <= min(top, h + k - 1); j++) {
                auto &v = y.at(j);
                Box bc = choose[h + k - 1][j];
                v.record(n, s + (k / 2) * a, ap, s - a, h, bc, j > fine);
                Minus opposite{-alt.p, -alt.g, -alt.a, -alt.d, 0};
                v.alt[0].add(j > fine ? opposite.pos() : opposite, bc);
                v.alt[1].add(j > fine ? alt.pos() : alt, bc);
                v.u.add(u, bc.hi);
            }
        }
    }
    assert(rows.eof() && base.size() == 30100);
    // Crossing by a copy. This can continue a run already present
    // when the list first passes M.
    int p;
    I processed = 0;
    while (copies >> m >> p >> h >> n >> s >> q) {
        assert(1 <= h && h <= m && m <= M && M + 1 - m <= p && p <= m);
        assert(n > 0 && n <= 1000000000000LL && q >= 0);
        processed++;
        add_large(m, p, h, n, false);
        I a = sign(m) * n, w = sign(m + p) * n;
        int prev = m / p, g = h - prev;
        I v = s - (prev / 2 + 1) * a - ((prev + 1) / 2) * w;
        for (int k = 1; k <= B; k++) {
            int z = m + k * p;
            auto y = dest(0, z);
            I d = (k / 2) * sign(m) + ((k + 1) / 2) * sign(m + p), next = s + d * n;
            I ap = k % 2 ? w : a;
            bool extra = k > 1 || h + 1 >= cutoff;
            Risk u{};
            int f = 0, b = 0, more[B];
            if (extra) {
                u = cauchy(n, s, q, d);
                f = bucket(m, z);
                b = bucket(p, z);
                assert(b < A);
                for (int l = 0; l < k; l++)
                    more[l] = bucket(m + l * p, z);
            }
            for (int j = 0; j <= min(top, h + k - 1); j++) {
                auto &r = y.at(j);
                Box bc = choose[h + k - 1][j];
                r.record(n, next, ap, v, g, bc, j > fine);
                if (extra) {
                    r.u.all.add(u, bc.hi);
                    r.u.proper[f].add(u, (h - 1) * bc.hi);
                    r.u.active[b].add(u, g * bc.hi);
                    for (int l = 0; l < k; l++)
                        r.u.proper[more[l]].add(u, bc.hi);
                }
            }
        }
    }
    assert(copies.eof() && processed == 2981320);
    for (auto &r : remote)
        r.resize(top + 1);
    for (auto *pool : {&precise, &wide})
        for (auto &e : *pool)
            for (int j = e.start; j < int(e.v.size()); j++)
                remote[e.k != 0][j].add_drop(e.v[j]);
    std::cout << base.size() << " lengths and heights, " << processed << " copy rows, "
              << precise.size() << " precise sources at " << seconds() << " s\n"
              << std::flush;
    check_flags();
}

inline void add_seed(Row &x, const Seed &v, Box w, Box alt, R change) {
    x.u.add(v.u, w.hi);
    for (int l = 0; l < 2; l++) {
        x.s[l].add(v.s[l], w);
        x.s[l].add(v.alt[l], alt);
    }
    if (change > 0) {
        R s = change * w.hi;
        auto extra = [&](Risk &z, const Risk &r) {
            z.l[0] += s * r.count;
            z.l[1] += s * r.count;
        };
        extra(x.u.all, v.u.all);
        for (int i = 1; i < J; i++)
            extra(x.u.proper[i], v.u.proper[i]);
        for (int i = 1; i < A; i++)
            extra(x.u.active[i], v.u.active[i]);
    }
}
void seed_cell(const Cell &c) {
    // Powers at the smaller endpoint, powers at the larger endpoint,
    // and bounds after normalizing. The 0.1 percent allowance is for
    // interpolation between endpoints, as justified in the note.
    static vector<Box> small(largest + 1), big(largest + 1), price(largest + 1);
    small[0] = big[0] = {1, 1};
    bool full = c.right.t.hi <= .25L && c.left.t.lo >= 0x1p-14L;
    for (int n = 1; n <= largest; n++) {
        small[n] = product(small[n - 1], c.left.expneg);
        if (!full)
            continue;
        big[n] = product(big[n - 1], c.right.expneg);
        Box x = divide(small[n], c.left.price[1]), y = divide(big[n], c.right.price[1]);
        price[n] = {min(x.lo, y.lo), max(x.hi, y.hi) * ratio(1001, 1000).hi};
    }
    long_seeds(c, small);
    if (!full) {
        R v = small[M + 1].hi * c.inverse_min();
        // Note that the remote table contains the actual sources summed
        // without prices, even when the high orders used coarser buckets.
        for (int k = 0; k <= 1; k++) {
            Box w = {0, k ? v * (1 + c.left.geom[1].hi) : v};
            for (int j = 0; j <= c.q; j++)
                add_seed(c.out[j], remote[k][j], w, w, k ? c.right.bias[1].hi : 0);
        }
        return;
    }
    for (auto *pool : {&precise, &wide})
        for (auto &e : *pool) {
            int k = e.k;
            Box w = price[e.n];
            // A coarse bucket only bounds the price from above.
            if (e.start)
                w.lo = 0;
            Box alt{};
            if (k) {
                w = product(w, {addlo(1, c.right.geom[k].lo), 1 + c.left.geom[k].hi});
                alt = product(w, {c.left.bias[k].lo, c.right.bias[k].hi});
            }
            int end = min(int(e.v.size()) - 1, c.q);
            R charge = k == 1 ? c.right.bias[1].hi : 0;
            for (int j = e.start; j <= end; ++j)
                add_seed(c.out[j], e.v[j], w, alt, charge);
        }
}
} // namespace periods
