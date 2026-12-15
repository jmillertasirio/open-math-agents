// Coefficient upper bounds used when leaving a series unevaluated.
// All numerical estimates are nonnegative and rounded towards plus infinity.
#pragma once
#include "../bridge/Marked.hpp"
#include <iomanip>
namespace forest {
using namespace marker;
using Big = __int128_t;
constexpr int slots = 7, bins = 64, groups = 10, mixed = 9;
constexpr int maxN = 131072;
using Height = array<R, slots + 1>;
using Classes = array<Height, groups>;
vector<Classes> powers;
int initial(int g) {
    return g == 0 ? 1 : g == mixed ? 0 : g - 1;
}
void prepare() {
    prep();
    for (int i = 0; i <= at(maxN); i++) {
        const auto &v = counts::rows[i];
        Classes row{};
        // Binomial moments use h-1 for free lists, h otherwise.
        for (int g = 0; g < groups; g++) {
            auto &src = g == 0 ? v.fresh : g == 1 ? v.group[0] : g == mixed ? v.total : v.sw[g - 2];
            int r = g ? initial(g) : 0;
            array<I, slots + 1> coeff{1};
            for (int s = 0; s <= slots; s++) {
                for (int l = 0; l <= s; l++)
                    if (coeff[l] > 0)
                        row[g][s] += src[l] * coeff[l];
                for (int l = min(s + 1, slots); l >= 0; l--)
                    coeff[l] = (l - r) * coeff[l] + (l ? l * coeff[l - 1] : 0);
            }
        }
        powers.push_back(row);
    }
}
struct Job {
    vector<int> d, b;
    int coef, cut;
};
struct Term {
    int g, j;
    I den;
    R val;
};
using Poly = array<array<R, bins + 1>, slots + 1>;
struct Rank {
    vector<Term> terms;
    Rank(const vector<int> &b, int C, bool detailed) {
        I w = accumulate(b.begin(), b.end(), 0);
        assert(2 * w < C && b.size() <= slots);
        for (int g = detailed ? 0 : mixed; g < groups; g++) {
            int r = initial(g);
            Poly p{};
            p[0][0] = 1;
            int h = 0;
            for (I v : b) {
                Poly t{};
                // Prefix zero and r exact ranks before the uniform part.
                auto add = [&](int k, int extra, R x) {
                    assert(k >= 0 && k <= bins);
                    for (int j = 0; j <= h; j++)
                        for (int a = 0; a + k <= bins; a++)
                            t[j + extra][a + k] += p[j][a] * x;
                };
                add(0, 0, 1);
                I m = g ? 2 : 1;
                for (int l = 1; l <= r; l++) {
                    I q = counts::fib[l - int(!g)];
                    add(bins * v * (q - m) / (w * q), 0, 1);
                }
                I q = counts::fib[r - int(!g)];
                I lo = bins * v * (q - m), hi = bins * v * q, scale = w * q;
                for (I k = lo / scale; k * scale < hi; k++)
                    add(k, 1, R(min(hi, (k + 1) * scale) - max(lo, k * scale)) / (hi - lo));
                p = t;
                h++;
            }
            for (int j = 0; j <= h; j++)
                for (int k = 0; k <= bins; k++)
                    if (p[j][k] > 0)
                        terms.push_back({g, j, bins * (C - w) + k * w, p[j][k]});
        }
    }
};
// A step restriction applies only to nonempty lists.
// The high-step tables use binomial moments through degree three.
inline R high(int m, int cut, int j, int mult) {
    assert(j <= 3);
    constexpr int h[4][4] = {{1}, {0, 1}, {0, 1, 2}, {0, 1, 6, 6}};
    R cost = 0;
    for (int k = 0; k <= j; k++)
        if (h[j][k])
            cost += h[j][k] * min(many(m, cut, k, true), many(m, cut, k) * mult);
    return cost;
}
struct Bump {
    int i;
    R weight;
};
struct Bound {
    vector<Bump> bumps;
    int mult = 1, cut = 0;
    Rank marks;
    bool use;
    Bound(const Job &a, int N, int width, bool detailed)
        : cut(a.cut), marks(a.b, 2 * a.d.back(), detailed && !a.cut), use(detailed && !a.cut) {
        assert(!a.d.empty() && N >= 14 && N <= maxN && width >= 1 && width <= 512);
        int sub = accumulate(a.d.begin(), a.d.end(), 0);
        if (sub > N)
            return;
        vector<I> x(N - sub + 1);
        x[0] = 1;
        if (N - sub >= 1)
            x[1] = -1;
        if (N - sub >= 12)
            x[12] = -1;
        if (N - sub >= 13)
            x[13] = 1;
        for (int v : a.d) {
            assert(v >= 1);
            for (int j = v; j <= N - sub; j++)
                assert(!__builtin_add_overflow(x[j], x[j - v], &x[j]));
        }
        int end = 0;
        I peak = 0;
        for (int p = 0; p < width; p++) {
            int lo = I(N - sub + 1) * p * p / (width * width);
            int hi = I(N - sub + 1) * (p + 1) * (p + 1) / (width * width);
            I prior = peak;
            int first = lo;
            for (int j = lo; j < hi; j++) {
                I v;
                assert(!__builtin_mul_overflow(-I(a.coef), x[j], &v));
                if (v > 0)
                    end = j;
                if (peak == prior && v > peak)
                    first = j;
                peak = max(peak, v);
            }
            if (peak > prior)
                bumps.push_back({sub + first, R(peak - prior)});
        }
        int L = 2 * a.d.back() - accumulate(a.b.begin(), a.b.end(), 0);
        if (cut)
            mult += end / (L * cut);
    }
    R value(int N) const {
        R sum = 0;
        for (auto [pos, y] : bumps) {
            if (pos > N)
                break;
            I n = (N - pos) * bins;
            R single = 0, split = 0;
            for (auto [g, j, den, val] : marks.terms) {
                int m = int(n / den);
                R cost = cut ? high(m, cut, j, mult) : powers[at(m)][g][j];
                if (g == mixed)
                    single += val * cost;
                else
                    split += val * cost;
            }
            sum += y * (use ? min(single, split) : single);
        }
        return sum;
    }
};
} // namespace forest
