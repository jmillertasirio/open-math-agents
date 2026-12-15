#include <numeric>
// Stronger bounds for fixed and cumulative questions about high steps.
#include "Families.hpp"

#include <map>
namespace ranks {
using namespace std;
using bounds::Big;
using estimates::Families, estimates::Profile;
using steps::lookup, steps::I, steps::R;
constexpr int F = 7, W = 96, G = 10, age[] = {1, 0, 1, 2, 3, 4, 5, 6, 7, 0};
constexpr int stop = 1024 + 14 * 256, first = 1024 + 3 * 256, last = 1024 + 8 * 256;
static_assert(size(age) == G);
struct Moments {
    R v[G][F + 1]{};
};
Moments moment[stop + 1];
vector<R> high(last + 1);

void prepare() {
    checkpoint::small();
    assert(lookup(1 << 24) == stop && lookup(1 << 13) == first && lookup(1 << 18) == last);
    for (int g = 0; g <= 9; g++) {
        int t = g;
        // The free class already uses height h-1.
        int r = t ? age[t] : 0;
        {
            array<Big, F + 4> coeff{};
            coeff[0] = 1;
            for (int j = 0; j <= F; j++) {
                for (int l = 0; l <= j; l++) {
                    if (coeff[l] <= 0)
                        continue;
                    R w = checkpoint::upper(coeff[l]);
                    for (int i = 0; i <= stop; i++) {
                        const auto &x = counts::rows[i];
                        const auto &a = g == 0   ? x.fresh
                                        : g == 1 ? x.group[0]
                                        : g == 9 ? x.total
                                                 : x.sw[g - 2];
                        // Include the empty list in both bounds, even when
                        // a different profile uses the subset calculation.
                        R y = a[l];
                        assert(y >= 0);
                        moment[i].v[t][j] += y * w;
                    }
                }
                if (j < F)
                    for (int l = j + 1; l >= 0; l--)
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

using Metric = array<R, last + 1>;
Families jobs[2];
Metric full[2][256];
struct Term {
    int j, k;
    R w;
};
using Rows = array<vector<Term>, G>;
void solve(int d, int mode, int ceiling = 0, int end = last) {
    assert(ceiling >= 0 && first <= end && end <= last && (!ceiling || mode == 0));
    auto &out = full[mode][d];
    for (auto &r : jobs[mode].part[d])
        if (!r.pre.empty()) {
            for (int i = first; i <= last; i++) {
                out[i] += r.price(d, counts::rows[i].n);
            }
        }
    for (int f = 1; f <= 7; f++) {
        map<pair<int, int>, vector<Profile *>> groups;
        for (auto &r : jobs[mode].part[d])
            if (r.weights.size() == unsigned(f) && r.pre.empty()) {
                int g = gcd(r.weights.back(), d);
                groups[{d / g, (r.coeff > 0 ? 11 : 13) % g ? 1 : 2}].push_back(&r);
            }
        for (auto &[key, batch] : groups) {
            auto [o, l] = key;
            Rows direct, prior;
            for (int t = 0; t < G; t++) {
                Polys a{}, b{};
                for (auto *entry : batch) {
                    Polys w{};
                    w.v[0][0] = abs(entry->coeff);
                    for (int i = 0; i < f; i++) {
                        if (i + 1 == f) {
                            for (int j = 0; j <= i; j++)
                                for (int k = 0; k <= W; k++)
                                    b.v[j][k] += w.v[j][k];
                        }
                        I c = entry->weights[i];
                        for (int j = i + 1; j >= 0; j--) {
                            Vec y;
                            atoms(y, w.v[j], c, d, t);
                            if (j)
                                uniform(y, w.v[j - 1], c, d, t);
                            w.v[j] = y;
                        }
                    }
                    for (int j = 0; j <= f; j++)
                        for (int k = 0; k <= W; k++)
                            a.v[j][k] += w.v[j][k];
                }
                for (int j = 0; j <= f; j++)
                    for (int k = 0; k <= W; k++) {
                        if (a.v[j][k])
                            direct[t].push_back({j, k, a.v[j][k]});
                        if (b.v[j][k])
                            prior[t].push_back({j, k, b.v[j][k]});
                    }
            }
            for (int i = first; i <= end; i++) {
                I n = counts::rows[i].n;
                if (n < d * (ceiling + 1))
                    continue;
                R all = 0, removed = 0;
                int m[W + 1], row[W + 1];
                for (int k = 0; k <= W; k++) {
                    m[k] = (n - d) * W / ((d + 1) * W + d * k);
                    // An optional lower bound P > ceiling for unsigned rows.
                    if (ceiling) {
                        I q = (n - d * (ceiling + 1)) * W / (W + d * k);
                        m[k] = min<I>(m[k], q);
                    }
                    row[k] = lookup(m[k]);
                }
                for (int t = 0; t < G; t++) {
                    R v = 0, u = 0;
                    int r = age[t], q = counts::fib[r - int(!t)], p = t ? 2 : 1;
                    for (auto &[j, k, c] : direct[t])
                        v += moment[row[k]].v[t][j] * c;
                    for (auto &[j, k, c] : prior[t]) {
                        int cap = min(l * (1 + m[k] / o), r + l * (1 + m[k] * p / (q * o)));
                        u += moment[row[k]].v[t][j] * c * cap;
                    }
                    if (t == G - 1) {
                        all = min(all, v);
                        removed = min(removed, u);
                    } else {
                        all += v;
                        removed += u;
                    }
                }
                out[i] += min(all, removed);
            }
        }
    }
}
void driver() {
    prepare();
    jobs[0].read(32, 128, true);
    jobs[1].read(32, 64);
    checkpoint::load("t129.bin", high, last + 1);
    for (int d = 32; d <= 128; d++) {
        solve(d, 0);
        if (d <= 64)
            solve(d, 1);
        for (int i = first; i <= last; i++) {
            R v = full[0][d][i];
            if (d <= 64)
                v = min(v, full[1][d][i]);
            if (i == lookup(1 << 17))
                cout << d << " " << v / counts::phi(1 << 14).lo << " "
                     << full[0][d][i] / counts::phi(1 << 14).lo << " "
                     << full[1][d][i] / counts::phi(1 << 14).lo << endl;
            high[i] += v;
        }
    }
    for (int i = first; i <= last; i += 256)
        cerr << counts::rows[i].n << " " << high[i] / counts::phi(counts::rows[i].n / 8).lo << endl;
    checkpoint::save("tuned.bin", high);
}
} // namespace ranks
#ifndef IMPORT_RANKS
int main() {
    bounds::start_rounding();
    ranks::driver();
    bounds::check_rounding();
}
#endif
