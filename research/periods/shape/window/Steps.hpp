// Upper bounds for large steps under one fixed equation or a cutoff.
// See Counts.md for the use of marks and the interpolation between grid points.
#pragma once
#include "Counts.hpp"
#define ROWLAND_WINDOW
#include "../discrete/Cores.hpp"
#undef ROWLAND_WINDOW
#include <bit>
namespace steps {
using R = long double;
using I = int64_t;
using Z = std::array<R, 4>;
using std::bit_width;
using std::min;
using std::vector;
constexpr int DepthMask = 7;
struct Stats {
    Z B[37];               // (h+1)^f binomial(h,j)
    Z A[3][DepthMask + 1]; // h^f binomial(h,j)
};
vector<Stats> A;
R forced(int i, int j) {
    return counts::rows[i].extra[j] - int(!j);
}
R repeated(int i, int j) {
    return i <= counts::Base ? counts::rows[i].group[0][j] - int(!j) : 0;
}
R other(int i, int j) {
    const auto &x = counts::rows[i];
    R v = repeated(i, j);
    for (int k = 4; k <= 7; k++)
        v += x.large[k][j];
    return v;
}
void prepare() {
    A.resize(counts::levels + 1);
    for (int i = 0; i <= counts::levels; i++) {
        const auto &x = counts::rows[i];
        auto &r = A[i];
        // First tabulate (h+1)^f for the generic projection.
        R y[41];
        for (int j = 0; j <= 40; j++)
            y[j] = x.total[j] - int(!j);
        for (int f = 0; f <= 36; f++) {
            for (int j = 0; j <= 3; j++)
                r.B[f][j] = y[j];
            for (int j = 0; j < 40 - f; j++)
                y[j] = (j + 1) * (y[j] + y[j + 1]);
        }
        // For steps through 127, split by the subset of nonzero choices.
        for (int t = 0; t < 3; t++) {
            R v[DepthMask + 4];
            for (int j = 0; j <= DepthMask + 3; j++) {
                v[j] = !t ? x.total[j] - int(!j) : t == 1 || j >= 8 ? forced(i, j) : other(i, j);
                assert(v[j] >= 0);
            }
            for (int f = 0; f <= DepthMask; f++) {
                for (int j = 0; j <= 3; j++)
                    r.A[t][f][j] = v[j];
                for (int j = 0; j < DepthMask + 3 - f; j++)
                    v[j] = j * v[j] + (j + 1) * v[j + 1];
            }
        }
    }
}
int lookup(I n) {
    assert(0 <= n && n <= counts::endLength);
    if (n <= 1024)
        return n;
    int q = int(bit_width(uint64_t(n))) - 9;
    return 1024 + (q - 3) * 256 + ((n - 1) >> q) + 1;
}
constexpr int cut[] = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 32};
constexpr int D = std::size(cut);
struct Out {
    Z F[D]{}, H[D]{};
};
vector<Out> result;
void build() {
    using namespace bounds::cores;
    prepare();
    for (int i = 0; i <= counts::levels; i++)
        assert(lookup(counts::rows[i].n) == i);
    bounds::cores::build();
    result.resize(A.size());
    for (int i = 0; i <= counts::levels; i++) {
        I n = counts::rows[i].n;
        auto &r = result[i];
        int w = 0;
        for (int u = 1; u < int(table.size()); u++) {
            I d = table[u - 1].m + 2;
            if (d > n)
                break;

            while (w < D - 1 && cut[w + 1] <= d)
                w++;
            const auto &g = table[u];
            Z z{}, y{};
            for (int f = 1; f <= g.f; f++) {
                const auto &alpha = g.factors[f];
                if (alpha[3] == 0 && alpha[0] == 0 && alpha[1] == 0 && alpha[2] == 0)
                    continue;
                auto &a0 = A[lookup((n - d) / (d + 1))].B[f];
                auto &a1 = A[lookup(n / (d + 1))].B[f];
                Z b = a0, c = a1;
                if (d <= 127 && f <= DepthMask) {
                    assert(d == g.m + 1);
                    Z v{}, u1{};
                    for (int t = 0; t < 3; t++) {
                        int scale = t == 0 ? 2 : t == 1 ? 5 : 1;
                        for (int bit = 0; bit < (t == 2 ? 1 : 1 << f); bit++) {
                            int k = std::popcount(unsigned(bit));
                            I coeff = scale * (d + 1) + (bit + 1 == (1 << f) ? d - 1 : bit);
                            // All occupied slots contribute the sum d-1.
                            int r0 = lookup((n - d) * scale / coeff),
                                r1 = lookup(n * scale / coeff);
                            const Z &x = A[r0].A[t][k];
                            const Z &y = A[r1].A[t][k];
                            for (int j = 0; j <= 3; j++) {
                                v[j] += x[j];
                                u1[j] += y[j];
                            }
                            if (t == 2) {
                                // All h+1 choices with no rank saving
                                R coeff = f;
                                for (k = 1; k <= f; k++) {
                                    for (int j = 0; j <= 3; ++j) {
                                        v[j] += coeff * A[r0].A[t][k][j];
                                        u1[j] += coeff * A[r1].A[t][k][j];
                                    }
                                    coeff *= R(f - k) / (k + 1);
                                }
                            }
                        }
                    }
                    for (int j = 0; j <= 3; j++) {
                        b[j] = min(b[j], v[j]);
                        c[j] = min(c[j], u1[j]);
                    }
                }
                for (int j = 0; j <= 3; j++)
                    for (int l = 0; l <= j; l++) {
                        z[j] += b[l] * alpha[j - l];
                        y[j] += c[l] * alpha[j - l];
                    }
            }
            for (int j = 0; j <= 3; j++) {
                r.F[w][j] += z[j];
                r.H[w][j] += y[j] / d;
            }
        }
        for (int j = 0; j <= 3; j++)
            for (int t = D - 2; t >= 0; t--) {
                r.F[t][j] += r.F[t + 1][j];
                r.H[t][j] += r.H[t + 1][j];
            }

        // Integrate the relaxed constraint for nonempty tails. Count m=0 separately.
        R bin = 1;
        for (int j = 0; j <= 3; j++) {
            if (j)
                bin *= R(std::max<I>(0, n + 1 - j)) / j;
            for (int d = 0; d < D; d++) {
                if (i)
                    r.H[d][j] = result[i - 1].H[d][j] + r.H[d][j] * (n - counts::rows[i - 1].n);
                r.F[d][j] += bin * (n + 1) / (j + 1);
            }
        }
        bounds::check_rounding();
    }
    for (int i = 0; i <= counts::levels; i++) {
        I n = counts::rows[i].n;
        R bin = 1;
        for (int j = 0; j <= 3; j++) {
            if (j)
                bin *= R(std::max<I>(0, n + 1 - j)) / j;
            R extra = j ? n * bin / j : R(n) * (1 + int(bit_width(uint64_t(n))));
            for (int d = 0; d < D; d++)
                result[i].H[d][j] += extra;
        }
    }
    vector<Stats>().swap(A);
    bounds::check_rounding();
}
} // namespace steps
