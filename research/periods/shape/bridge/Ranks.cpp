// Stronger bounds for fixed and cumulative questions about high steps.
#include "Tables.hpp"

namespace ranks {
using namespace std;
using bounds::Big;
using checkpoint::Core;
using steps::lookup, steps::I, steps::R, steps::Z;
constexpr int F = 20, W = 96, G = 6, age[] = {1, 0, 1, 2, 3, 0};
constexpr int stop = 1024 + 14 * 256, first = 1024 + 6 * 256, last = 1024 + 9 * 256;
static_assert(size(age) == G);
constexpr int cut[] = {2,     3,     4,      5,      6,      7,      8,    9,    10,
                       11,    12,    13,     14,     15,     16,     20,   24,   32,
                       64,    128,   256,    512,    1024,   2048,   4096, 8192, 16384,
                       32768, 65536, 131072, 262144, 524288, 1048576};
constexpr int D = size(cut), L = 4 * W + 1;
struct Factor {
    Z fixed{}, rate{};
};
using Block = array<Factor, stop + 1>;
struct Moments {
    Z v[G][F + 1]{};
};
Moments moment[stop + 1];
Factor weight[D][G][F + 1][L];
Block totals[D + 1];
vector<R> high(last + 1);
// Smaller arguments use a separate calculation through step 128.
constexpr int low = 1024 + 3 * 256, mid = 1024 + 8 * 256;
vector<R> tail(mid + 1);
vector<array<R, 5>> cap;
void prepare() {
    checkpoint::small();
    checkpoint::load("basic.bin", steps::result, counts::levels + 1);
    checkpoint::load("cap.bin", cap, stop + 1);
    assert(lookup(1 << 24) == stop && lookup(1 << 16) == first && lookup(1 << 19) == last);
    for (int i = 0; i < steps::D; i++)
        assert(cut[i] == steps::cut[i]);
    for (int g = 0; g <= 9; g++) {
        int t = g == 9 ? 5 : min(4, g);
        // The free class uses height h-1. Convert C(h,s) there by Pascal's identity.
        int r = t ? age[t] : 0;
        for (int s = 0; s <= 3; s++) {
            array<Big, F + 4> coeff{};
            coeff[s] = 1;
            if (!t && s)
                coeff[s - 1] = 1;
            for (int j = 0; j <= F; j++) {
                for (int l = 0; l <= j + s; l++) {
                    if (coeff[l] <= 0)
                        continue;
                    R w = checkpoint::upper(coeff[l]);
                    for (int i = 0; i <= stop; i++) {
                        const auto &x = counts::rows[i];
                        const auto &a = g == 0   ? x.fresh
                                        : g == 1 ? x.group[0]
                                        : g == 9 ? x.total
                                                 : x.sw[g - 2];
                        R y = a[l] - int(!l && (g == 1 || g == 9));
                        assert(y >= 0);
                        moment[i].v[t][j][s] += y * w;
                    }
                }
                if (j < F)
                    for (int l = j + s + 1; l >= 0; l--)
                        coeff[l] = (l - r) * coeff[l] + (l ? l * coeff[l - 1] : 0);
            }
        }
    }
}
using Vec = array<R, W + 1>;
struct Polys {
    Vec v[F + 1]{};
};
// Convolve with a uniform interval, rounding each normalized displacement down to a bin.
void uniform(Vec &out, const Vec &in, I c, I d, int t) {
    I p = t ? 2 : 1, q = counts::fib[age[t] - int(!t)];
    I lo = W * c * (q - p), hi = W * c * q, den = d * q;
    for (int k = lo / den; k <= (hi - 1) / den; k++) {
        I len = min(hi, (k + 1) * den) - max(lo, k * den);
        assert(len > 0);
        R w = R(len) / (hi - lo);
        for (int i = k; i <= W; i++)
            out[i] += w * in[i - k];
    }
}
void atoms(Vec &out, const Vec &in, I c, I d, int t) {
    out = in;
    for (int l = 1; l <= age[t]; l++) {
        I p = t ? 2 : 1, q = counts::fib[l - int(!t)];
        int k = W * c * (q - p) / (d * q);
        for (int i = k; i <= W; i++)
            out[i] += in[i - k];
    }
}
struct Term {
    int j, k;
    R raw, prior;
};
using Pivot = array<vector<Term>, G>;
// For 33 and above, one may solve for the last prefix modulo the step d.
void pivot(const Core &u, const Pivot &a, I ceiling) {
    const I d = u.d;
    I order = 1 + (I(1) << (u.f - 1)), two = (d <= 128 && d % 11) ? d : max(order, d / 11);
    for (int i = max(low, lookup(16 * d)); i <= last; i++) {
        I n = counts::rows[i].n;
        if (ceiling && n < (ceiling + 1) * d)
            continue;
        array<I, W + 1> multiplicity{};
        array<int, W + 1> row{};
        for (int k = 0; k <= W; k++) {
            I m = (n - d) * W / ((d + 1) * W + d * k);
            if (ceiling)
                m = min(m, (n - d * (ceiling + 1)) * W / (W + d * k));
            multiplicity[k] = max(2 + 2 * (m / two), 1 + m / order);
            row[k] = lookup(m);
        }
        R all = 0, removed = 0;
        for (int t = 0; t < G; t++) {
            R r = 0, p = 0;
            for (const auto &z : a[t]) {
                R w = moment[row[z.k]].v[t][z.j][0];
                r += w * z.raw;
                p += w * z.prior * multiplicity[z.k];
            }
            if (t == G - 1) {
                all = min(all, r);
                removed = min(removed, p);
            } else {
                all += r;
                removed += p;
            }
        }
        R price = min(all, removed) * u.weight[0];
        if (i >= first)
            high[i] += price;
        if (i <= mid && d >= 129)
            tail[i] += price;
    }
}
void charge(const Core &u, I ceiling = 0) {
    const int f = u.f;
    const I d = u.d;
    assert(1 <= f && f <= F && d >= (I(1) << f) && d <= cut[D - 1]);
    int a = upper_bound(cut, cut + D, d) - cut - 1;
    bool remove = d >= 33 && d <= (1 << 15);
    Pivot z;
    for (int t = 0; t < G; t++) {
        Polys w, prev;
        w.v[0][0] = 1;
        for (int i = 0; i < f; i++) {
            if (remove && i + 1 == f)
                prev = w;
            I c = f == 1 ? d - 1 : i == 0 ? (d + 1) / 2 : I(1) << (f - i - 1);
            for (int j = i + 1; j >= 0; j--) {
                Vec y;
                atoms(y, w.v[j], c, d, t);
                if (j)
                    uniform(y, w.v[j - 1], c, d, t);
                w.v[j] = y;
            }
        }
        for (int j = 0; j <= f; j++)
            for (int k = 0; k <= W; k++) {
                R x = w.v[j][k];
                if (remove && (x || prev.v[j][k]))
                    z[t].push_back({j, k, x, prev.v[j][k]});
                if (!x)
                    continue;
                int l = ((d + 1) * W + d * k) / cut[a];
                assert(W <= l && l < L);
                auto &b = weight[a][t][j][l];
                for (int s = 0; s <= 3; s++) {
                    R y = x * u.weight[s];
                    b.fixed[s] += y;
                    b.rate[s] += y / d;
                }
            }
    }
    if (remove)
        pivot(u, z, ceiling);
}
// Convolution with the number of choices for up to three output positions.
void add(Z &x, const Z &b, const Z &r) {
    for (int j = 0; j <= 3; j++)
        for (int l = 0; l <= j; l++)
            x[j] += b[l] * r[j - l];
}
void evaluate(int a) {
    const I d = cut[a];
    vector<Block> pr(2);
    for (int t = 0; t < G; t++)
        for (int j = 0; j <= F; j++)
            for (int l = W; l < L; l++) {
                const auto &v = weight[a][t][j][l];
                if (v.fixed == Z{})
                    continue;
                for (int i = lookup(16 * d); i <= stop; i++) {
                    auto &x = pr[t == G - 1][i];
                    I m = counts::rows[i].n * W / (d * l);
                    const auto &b = moment[lookup(m)].v[t][j];
                    add(x.fixed, b, v.fixed);
                    add(x.rate, b, v.rate);
                }
            }
    Z integral{};
    for (int i = 1; i <= stop; i++) {
        const auto &x = pr[0][i];
        const auto &y = pr[1][i];
        I delta = counts::rows[i].n - counts::rows[i - 1].n;
        for (int j = 0; j <= 3; j++) {
            integral[j] += delta * min(x.rate[j], y.rate[j]);
            totals[a][i].rate[j] = integral[j];
            totals[a][i].fixed[j] = min(x.fixed[j], y.fixed[j]);
        }
    }
}
void combine() {
    for (int i = 0; i <= stop; i++) {
        I n = counts::rows[i].n;
        R b = 1;
        for (int s = 0; s <= 3; s++) {
            if (s)
                b = b * max<I>(0, n + 1 - s) / s;
            R emptyFixed = b * (n + 1) / (s + 1);
            R emptySum = s ? b * n / s : R(n) * (1 + int(bit_width(uint64_t(n))));
            R sum = cap[i][s] + emptySum, fixed = cap[i][s] + emptyFixed;
            for (int a = D - 1; a >= 0; a--) {
                fixed += totals[a][i].fixed[s];
                sum += totals[a][i].rate[s];
                if (a >= steps::D)
                    continue;
                auto &r = steps::result[i];
                r.F[a][s] = min(r.F[a][s], fixed);
                r.H[a][s] = min(r.H[a][s], sum);
            }
        }
        if (low <= i && i <= mid)
            tail[i] += 2 * cap[i][4] + n + 1;
        if (first <= i && i <= last) {
            // At most two equations when peeling the first run of a small-P list.
            high[i] += 2 * cap[i][4] + n + 1;
            if (i % 256 == 0)
                cout << "step >= 33, " << n << " : " << high[i] / counts::phi(n / 8).lo
                     << " Phi(n/8)\n";
        }
    }
    checkpoint::save("tight.bin", steps::result);
    checkpoint::save("high.bin", high);
    checkpoint::save("t129.bin", tail);
}
void run() {
    prepare();
    ifstream f("profiles.bin", ios::binary);
    int n;
    checkpoint::get(f, &n, 1);
    assert(n > 0 && n < 100000);
    vector<Core> projections(n);
    checkpoint::get(f, projections.data(), n);
    assert(f.peek() == char_traits<char>::eof());
    for (const Core &g : projections)
        charge(g);
#pragma omp parallel
    {
        bounds::start_rounding();
#pragma omp for schedule(dynamic)
        for (int i = 0; i < D; i++)
            evaluate(i);
        bounds::check_rounding();
    }
    combine();
}
} // namespace ranks
#ifndef IMPORT_TALL
int main() {
    bounds::start_rounding();
    ranks::run();
    bounds::check_rounding();
}
#endif
