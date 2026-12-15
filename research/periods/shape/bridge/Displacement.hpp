#pragma once
// Bounds on E_4 and E_8, including a sum of displacements at successive half-integers.
#include "Marked.hpp"
#include "Peaks.hpp"
namespace shift_bounds {
using namespace marker;
using bounds::Big;
#ifdef LONG_MOTION
constexpr int Power = 35;
#else
constexpr int Power = 23;
#endif
constexpr int Levels = 1024 + (Power - 10) * 256, Input = Levels + 256, Top = 4096;
constexpr auto &Fib = counts::fib;
using V = array<R, 3>;
struct Row {
    I n;
    V f, u, parts[14];  // powers of h for all, forced and by leading run
    R stop[2], mark[2]; // sums of V and H V
};
Row t[Input + 1];
V powers(const auto &v) {
    return {v[0], v[1], v[1] + 2 * v[2]};
}
void read() {
    assert(at(I(1) << Power) == Levels && at(I(2) << Power) == Input);
    for (int i = 0; i <= Input; i++) {
        Row &r = t[i];
        r.n = grid[i];
        const auto &v = counts::rows[i];
        r.f = powers(v.total);
        r.u = powers(v.extra);
        r.u[0] -= 1;
        r.parts[0] = powers(V{steps::repeated(i, 0), steps::repeated(i, 1), steps::repeated(i, 2)});
        for (int j = 1; j <= 7; j++)
            r.parts[j] = powers(v.sw[j - 1]);
        for (int j = 2; j <= 7; j++)
            r.parts[6 + j] = powers(v.large[j]);
    }
}
struct Mrow {
    int d, l, mu;
    vector<int> b;
};
vector<Mrow> mv[16][16];
void mread(const char *file) {
    ifstream f(file);
    int n;
    f >> n;
    assert(f && n > 0);
    while (n--) {
        int d, l, mu, s;
        f >> d >> l >> mu >> s;
        assert(f && d >= 2 && d <= 11 && l >= 0 && l <= d && s >= 0 && s <= 5 && mu > 0);
        int x[7], y[7];
        for (int j = 0; j < s; j++)
            f >> x[j] >> y[j];
        for (int a = 0; a < 14; a++) {
            int q = 4 << a;
            auto &r = mv[a][d].emplace_back();
            r.d = d;
            r.l = l;
            r.mu = mu;
            for (int j = 0; j < s; j++) {
                r.b.push_back(x[j] * q + y[j] - 128);
                assert(r.b.back() > 0);
            }
        }
        assert(f);
    }
}
R tail(I n, int q, int d) {
    I m = n + n / (q - 1);
    auto y = many(m, d, 0), z = y + many(m, d, 1);
    R w = R(n) / (q - 1);
    return min({many(m, d, 0, true) + many(m, d, 1, true), z * (1 + w / d),
                z + w * (y + z / (2 * d * (d + 1)))});
}
R priceForce(int p, I n, R other) {
    if (p >= 14)
        return other;
    int q = 4 << p;
    Cost z(n * q, 10000000);
    R w = R(n) / (q - 1), cost = 0;
    int D = 8;
    for (int d = 3; d < D; d++) {
        R sum = 0;
        for (auto &r : mv[p][d]) {
            int l = r.l;
            R scale = (l & 1) ? 1 : 1 + w * (l ? R(2 * l) / (d + l) : 1.L / (d + 1)) / d;
            R y = r.mu * scale * z.Mark(q * (d + 1) - 1 - l, r.b);
            sum += y;
        }
        cost += sum;

        other = min(other, cost + tail(n, q, d + 1));
    }

    return other;
}
vector<vector<I>> marks, force;
void one(const char *file) {
    ifstream f(file);
    vector<I> U(Top + 1);
    Big total = 0;
    R av = 0, uv = 0;
    for (int m = 0; m <= Top; m++) {
        auto &r = marks.emplace_back(m + 1);
        auto &z = force.emplace_back(m + 1);
        if (m & 1)
            for (int k = 0; k <= m / 2; k++)
                U[k] += marks[m / 2][k];
        I n;
        f >> n;
        assert(n == m);
        for (int k = 0; k <= m; k++) {
            f >> r[k];
            assert(f && r[k] >= 0);
            total += r[k];
            assert(total < (Big(1) << 62));
            z[k] = r[k] - U[k == m ? 0 : k];
            assert(z[k] >= 0);
            av += R(k) * r[k];
            uv += R(k) * z[k];
        }
        int i = at(m);
        t[i].mark[0] = av;
        t[i].stop[0] = uv;
    }
    // V on forced by age, H V on all via fresh
    R fr[2] = {};
    for (int i = 1; i <= Input; i++) {
        Row &r = t[i];
        I n = r.n, l = n - grid[i - 1];
        auto &x = t[at((n - 1) / 2)];
        for (int j = 0; j <= 1; j++) {
            R y = 0;
            auto price = [&](int k, R u, R v) {
                auto &b = r.parts[k];
                return (b[0] + j * b[1]) * u + (b[1] + j * b[2]) * v;
            };
            y += price(0, .5L, .5L);
            for (int a = 1; a <= 7; a++) {
                R total = 0;
                for (int k = 0; k < a; k++)
                    total += 2.L / Fib[k];
                R v = 1.L / Fib[a];
                y += price(a, total - bounds::ratio_lo(a - 1, Fib[a]), v);
            }
            for (int a = 2; a <= 6; a++)
                y += price(6 + a, (a + 1) / 2.L, 1.L / (a + 2));
            y += price(13, .5L, .5L);
            R anew = x.mark[0] + n * x.f[0];
            if (j)
                anew = x.mark[0] + x.mark[1] + n * (x.f[1] + 2 * x.f[0]);
            fr[j] += l * anew;
            if (n > (j ? 0 : Top))
                r.stop[j] = min(n * y, n * (r.u[0] + r.u[1] + j * (r.u[1] + r.u[2])) * .5L);
            if (n > (j ? 0 : Top))
                r.mark[j] = fr[j] + r.stop[j];
        }
    }
}
using Map = array<R, Levels + 1>;
Map fold(const Map &a) {
    Map b = {};
    for (int i = 1; i <= Levels; i++)
        b[i] = b[i - 1] + (grid[i] - grid[i - 1]) * a[at(grid[i] / 2)];
    return b;
}
constexpr int Orders = 24;
Map wv[Orders], summ[Orders], ex[14], fg[14];
void slots() {
    for (int j = 0; j <= 10; j++) {
        int q = 4 << j;
        vector<I> a(Top * q + 8), b = a;
        for (int m = 1; m <= Top; m++) {
            I x = 0, y = 0;
            for (int v = 1; v <= m; v++) {
                int r = m * q - v;
                I s = (v & 1) ? -marks[m][v] : marks[m][v];
                I t = (v & 1) ? -force[m][v] : force[m][v];
                a[r] += s;
                b[r] += t;
                x += s;
                y += t;
            }
            a[m * q] -= x;
            b[m * q] -= y;
        }
        I w = 0, z = 0, x = 0, y = 0;
        for (int i = 1, k = 0; grid[i] <= Top; i++) {
            for (; k <= grid[i] * q; k++) {
                x += a[k];
                y += b[k];
                w = max(w, abs(x));
                z = max(z, abs(y));
            }
            ex[j][i] = w;
            fg[j][i] = z;
        }
        assert(!x && !y);
    }
    // q>Top. A residual m=Top+1 may be active just before t=Top+1, not through t=Top.
}
R both(const Row &t, int g = 0) {
    auto &z = g ? t.u : t.f;
    return z[0] + z[1];
}
constexpr int JB[2] = {4096, 1024}, JQ = 7, JD = 24;
using sample::Peak;
vector<Peak> jpr[2];
void pairs() {
    ifstream f("movement.bin", ios::binary);
    for (int m = 0; m <= JB[0]; m++)
        for (int k = 0; k <= 1; k++)
            if (m <= JB[k]) {
                auto &p = jpr[k].emplace_back();
                f.read((char *)&p, sizeof p);
                assert(f);
            }
}
void exactCost(I a, int u, I q, Map *raw) {
    int p = __builtin_ctzll(q) - 2;
    if (p >= JQ)
        return;
    for (I m = 1; m <= JB[u]; m++) {
        auto &v = jpr[u][m];
        for (int r = 1; r <= JD; r++) {
            I C = a * q * JD;
            I n = (m * (C - (u * q + 1) * r) + 2 * q * JD + C - 1) / C;
            for (int z = 0; z < 2; z++)
                raw[z][at(n)] += v.rise[z][p][r];
        }
    }
    for (int b = 0; b <= 1; b++)
        partial_sum(raw[b].begin(), raw[b].end(), raw[b].begin());
}
const int Peel = 6;
Map oldVals[Orders];
template <int Step> R lowerOld(I n, I a, I q) {
    R z = 0;
    for (int r = 0; r < 14; r++) {
        int f = r >= 8 ? r - 6 : 0;
        int k = r && r <= 7 ? r : f && f <= 6 ? f : 0;
        auto cost = [&](int b, int z0, int mult, int count) {
            // b/z0 bounds w/m. The mark v is positive. U and V majorize sum of positive v/m as
            // U+V*h.
            int q0 = k ? (f ? f + 2 : Fib[1]) : 1, v0 = k ? (f ? f + 1 : 2) : 1;
            I num = a * q * z0 * n;
            I x = num / ((a * q - 1) * z0 - q * (Step - 1) * b);
            I u = num * q0 / ((a * z0 - (Step - 1) * b) * q * q0 - z0 * v0);
            auto &c = t[at(x)].parts[r], &e = t[at(u)].parts[r];
            R U = 0, V = 0.5L;
            if (k && f) {
                V = 1.L / (k + 2);
                U = R(k - 1) / 2;
            } else if (k) {
                V = 1.L / Fib[k];
                for (int j = 1; j < k; j++)
                    U += 2.L / Fib[j];
                U -= bounds::ratio_lo(k - 1, Fib[k]);
            }
            // v=m treated separately, v proper with width at most (V h + U)m.
            R full = (1 + x / (R(Step) * q)) * c[count];
            R prop = e[count + 1] + (U * e[count] + V * e[count + 1]) * u / (R(Step) * q);
            return (full + prop) / mult;
        };
        // W first k-1, then beta bound on j>=k.
        int steps = 12;
        if (k) {
            for (int j = 1; j < k; j++)
                z += cost(f ? k + 2 - j : 2, f ? k + 2 : Fib[j], 1, 0);
            // w_k possible, plus h-k weighted by integral at beta.
            z += cost(2, f ? k + 2 : Fib[k], 1, 0);
            for (int j = 0; j < steps; j++)
                z += cost(2 * (steps - j), steps * (f ? k + 2 : Fib[k]), steps, 1);
        } else
            for (int j = 0; j < steps; j++)
                z += cost(steps - j, steps, steps, 1);
    }
    return z;
}
template <int Step = 2> Map oldPrice(I a, int u, I q, int dep, bool freeOnly = false) {
    assert(!freeOnly || !u);
    // u=0 v any, u=1 both v,w any.
    Map z = {}, w = {}, ret = {}, pr[2] = {};
    if constexpr (Step == 2)
        exactCost(a, u, q, pr);
    if (dep)
        z = fold(oldPrice<Step>(2 * a, u, q, dep - 1));
    if (u && dep)
        w = oldPrice<Step>(a - (Step - 1), 0, q, dep - 1, true);
    for (int i = 1; i <= Levels; i++) {
        I n = grid[i];
        // t<=an. m=ab+Step*y-u*(Step-1)*w, width v/q.
        I x = I((__int128)n * a * q / ((a - (Step - 1) * u) * q - 1));
        I f = I((__int128)n * a * q * 2 / ((2 * a - (Step - 1) * u) * q - 2)); // w proper free
        assert(x <= grid[Input] && f <= grid[Input]);
        auto &b = t[at(x)];
        R raw = u ? b.f[0] + 2 * b.f[1] + b.f[2] + b.mark[1] / (Step * q)
                  : both(b) + b.mark[0] / (Step * q);
        bool ext = Step == 2 && q <= (4 << (JQ - 1)) && x <= JB[u];
        if (ext)
            raw = min(raw, pr[0][i] + (freeOnly ? pr[1][i] : 0));
        if (dep) {
            R ucost =
                u ? b.u[1] + b.u[2] + b.stop[1] / (Step * q) : both(b, 1) + b.stop[0] / (Step * q);
            if (ext)
                ucost = min(ucost, pr[1][i]);
            if (u && !ext && q <= 256 && n <= (1 << 23))
                ucost = min(ucost, lowerOld<Step>(n, a, q));
            if (freeOnly)
                ucost = 0;
            // free full
            const auto &s = t[at(f / 2)];
            R full = (!u ? s.f[0] : both(s)) * (1 + R(f) / (Step * q));
            if (Step == 2 && (a & 1))
                full = ((a + 1) / 2) * b.f[0]; // a>=3, b free, sum at fixed y
            R ch = 0;
            if (u) {
                I h = I((__int128)n * a / (a - (Step - 1)));
                if (h < grid[Levels])
                    ch = w[at(h + 1)];
                else
                    ch = raw;
            }
            raw = min(raw, ucost + full + z[i] + ch);
        }
        ret[i] = max(ret[i - 1], raw);
    }
    return ret;
}
void doOld() {
    for (int p = 0; p <= 16; p++) {
        I q = 4LL << p;
        oldVals[p] = oldPrice(4, 1, q, Peel);
    }
}
struct Orig {
    Big v = 0, u = 0;
};
Orig smallz[2][Top + 1][8];
void tiny() {
    for (int m = 0; m <= Top; m++)
        for (int g = 0; g <= 1; g++) {
            auto &x = g ? force[m] : marks[m];

            for (int r = 0; r < 8; r++) {
                Big y = 0, v = 0, z = 0;
                int old = (m + r) / 8;
                for (int j = m; j >= 0; j--) {
                    int a = (j + r) / 8;
                    if (a != old) {
                        v += y;
                        z = max(z, v < 0 ? -v : v);
                        old = a;
                    }
                    y += (j & 1) ? -Big(x[j]) : Big(x[j]);
                }
                smallz[g][m][r] = {v, z};
            }
        }
}
Map drop[2];
void dropped(int p) {
    I q = 4LL << p;
    for (int g = 0; g <= 1; g++) {
        Map &u = drop[g];
        Big a[8] = {};
        int b = 0;
        for (int i = 1; i <= Levels; i++) {
            I n = grid[i], m = min<I>(Top, n * q / (q - 1));
            assert(n * q / (q - 1) <= grid[Input]);
            int past = min<I>(Top, grid[i - 1]);
            for (; b <= past; b++)
                for (int r = 0; r < 8; r++)
                    a[r] += smallz[g][b][r].v;
            R high = 0;
            for (int r = 0; r < 8; r++) {
                Big v = a[r] < 0 ? -a[r] : a[r];
                for (int j = past + 1; j <= m; j++)
                    v += smallz[g][j][r].u;
                high = max(high, checkpoint::upper(v));
            }
            I last = n * q / (q - 1);
            u[i] = high + (last > Top ? (both(t[at(last)], g) +
                                         (g ? t[at(last)].stop : t[at(last)].mark)[0] / 8)
                                      : 0);
        }
    }
}
Map aux[Orders], forced[Orders];
void jet() {
    tiny();
    for (int p = 19; p >= 2; p--) {
        I q = 4LL << p;
        dropped(p);
        Map inherited = fold(aux[p + 1]);
        R sum = 0;
        for (int i = 1; i <= Levels; i++) {
            I n = grid[i], m = n + n / (q - 1);
            assert(m <= grid[Input]);
            R fresh = (1 + R(m) / 8) * t[at(m / 2)].f[0];
            R v = (n - grid[i - 1]) * R(q / 8);
            sum += v * forced[p][i];
            R arm = fresh + min(drop[1][i], sum) + inherited[i];
            if (p == 19)
                arm = drop[0][i];
            aux[p][i] = max(aux[p][i - 1], min(arm, drop[0][i]));
        }
    }
    for (int i = 1; i <= Levels; i++) {
        I n = grid[i];

        R g = wv[1][i];
        I m = n + n / 7;
        wv[1][i] = min(g, aux[2][at((n + 1) / 2)] + forced[1][i] + t[at(m / 2)].f[0]);
    }
}

R price(I n, int p) {
    I q = 4LL << p;
    I m = n + n / (q - 1);
    assert(m <= grid[Input]);
    auto &z = t[at(m)];
    R w = R(n) / (q - 1);
    R hi = both(z, 1);
    const auto &a = t[at(m / 3)], &b = t[at(2 * m / 7)];
    R odd = both(t[at(I((__int128)n * q / (3 * q - 2)))]);
    R lower = a.f[0] + min(a.f[1], b.f[1] + a.u[1]);
    R single = min(a.f[1], b.f[1] + a.u[1]);
    R full = (a.u[0] + 1) * (1 + w / 2) + 2 * a.f[0] + (1 + w / 2) * single;
    auto &q4 = t[at(m / 4)];
    R price4 = (w / 2) * (q4.f[0] + wv[0][at(m / 4 + 1)]) + lower;
    full = min(full, price4);
    const auto &c = t[at(I((__int128)n * q / (3 * q - 1)))],
               &e = t[at(I(2 * (__int128)n * q / (7 * q - 2)))];
    R one = c.f[0] + c.f[1] + min(c.f[1] + c.f[2], e.f[1] + e.f[2] + c.u[1] + c.u[2]);
    R len = c.mark[0] + min(c.mark[1], e.mark[1] + c.stop[1]);
    R old = one + len / (2 * q);
    if (p <= 16)
        old = min(old, oldVals[p][at((n + 3) / 4)]);

    R high = tail(n, q, 3);
    auto &d = t[at(m / 4)], &h = t[at(m / 5)];
    R r3 = d.f[0] + min(d.f[1], h.f[1] + d.u[1]);
    // v old
    const auto &r = t[at(I((__int128)n * q / (4 * q - 1)))],
               &s = t[at(I((__int128)n * q / (5 * q - 1)))];
    R x = r.f[0] + r.f[1] + min(r.f[1] + r.f[2], s.f[1] + s.f[2] + r.u[1] + r.u[2]);
    R y = r.mark[0] + min(r.mark[1], s.mark[1] + r.stop[1]);
    R three = r3 * (3 + w / 4) + x + y / (3 * q);
    R other = tail(n, q, 4);
    high = priceForce(p, n, min(high, three + other));
    R forced = min(hi, odd + full + old + high);
    R fresh = t[at(m / 2)].f[0];
    shift_bounds::forced[p][at(n)] = forced;
    return forced + fresh;
}
template <class CostAt> void compute(CostAt atCell) {
    pairs();
    doOld();
    for (int i = 1; i <= Levels; i++) {
        I n = grid[i], lo = grid[i - 1];
        for (int p = 0; p < Orders; p++) {
            I q = 4LL << p, m = n + n / (q - 1);
            assert(m <= grid[Input]);
            if (p + 1 < Orders)
                summ[p][i] = summ[p][i - 1] + (n - lo) * wv[p + 1][at(n / 2)];
            if (m <= Top) {
                wv[p][i] = ex[min(p, 10)][i];
                forced[p][i] = fg[min(p, 10)][i];
            } else if (p == Orders - 1) {
                wv[p][i] = both(t[at(m)]);
                forced[p][i] = both(t[at(m)], 1);
            } else
                wv[p][i] = atCell(n, p) + summ[p][i];
            wv[p][i] = max(wv[p][i], wv[p][i - 1]);
            forced[p][i] = max(forced[p][i], forced[p][i - 1]);
        }
    }
    jet();
}
} // namespace shift_bounds
