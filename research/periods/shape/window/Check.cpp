// Integer cross-checks. The windows use prefix summation after applying every signed
// impulse, reversing the order of the two operations in the calculation.
#include "Kernels.hpp"
#include <iostream>
#include <set>
namespace audit {
using namespace prices;
using Wide = __int128_t;
int Kd(int d, int z) {
    auto t = [&](int i) { return int(i >= d && i % d == 0); };
    return t(z) - t(z - 1) - t(z - 12) + t(z - 13);
}
I tests = 0;
void two() {
    set<pair<int, int>> used;
    for (auto &[key, rs] : rules) {
        int d = key.first - 1;
        if (d < 5 || d > 12)
            continue;
        for (auto &s : rs.sub) {
            int w = s.w, g = gcd(d, w);
            if (12 % g || !used.emplace(d, w).second)
                continue;
            int end = 4 * lcm(d, w) + 64;
            vector<int> p(end + 1);
            for (int x = d; x <= end; x += d)
                for (int i = x + w; i <= end; i += w)
                    p[i]++;
            int mx = 0;
            for (int i = 13; i <= end; i++) {
                mx = max(mx, p[i - 1] + p[i - 12] - p[i] - p[i - 13]);
                tests++;
            }
            assert(mx == s.minP);
        }
    }
}
// An initial offset r and a sequence r,r+w,... represent a whole
// convolution with one positive excess. Test the claimed price directly.
void peak(K &k, int w) {
    int l = lcm(k.d, w), top = k.seed.back().first;
    auto [a, b] = k.summed(w);
    for (int r = 0; r < min(w, top + k.d); r++) {
        int value = 0;
        for (int z = r + w; z <= 4 * l + top + w; z += w) {
            value -= k.get(z - w);
            assert(I(value) * l <= I(a) * l + I(b) * z);
            tests++;
        }
    }
}
void kernels(ifstream &file) {
    for (int d : {7, 8}) {
        K k;
        k.d = d;
        k.seed = {{d, 1}, {d + 1, -1}, {d + 12, -1}, {d + 13, 1}};
        for (int w = d; w <= 20 * d; w++)
            peak(k, w);
    }
    for (int u = 0; u < KS; u++) {
        K k;
        k.init(u, file);
        set<int> spacings;
        for (auto &layer : k.rules)
            for (auto &v : layer)
                spacings.insert(v.w);
        for (int j = 0; j <= 10; j++)
            spacings.insert((k.c << j) - k.r);
        for (int w : spacings)
            peak(k, w);
        for (int i = 0; i <= 500; i++) {
            int y = 0;
            if (u == 5)
                y = Kd(5, i);
            else
                for (int j = k.d; j <= i; j += k.d)
                    y += Kd(u < 2 ? 2 : u == 2 ? 3 : 4, i - j);
            assert(k.get(i) == y);
        }
        const int cutoff = 512;
        for (int C = k.c;; C *= 2) {
            k.exact(C);
            int limit = C * cutoff;
            vector<I> p(limit + 1);
            for (int m = 0; m <= limit / (C - k.r); m++) {
                for (auto [x, t] : k.seed)
                    for (int v = 0; v <= m; v++) {
                        int z = C * m - k.r * v + x;
                        if (z <= limit)
                            p[z] -= t * movement::single[m][v];
                    }
            }
            I mx = 0;
            for (int i = 0; i <= limit; i++) {
                if (i >= k.d)
                    p[i] += p[i - k.d];
                mx = max(mx, p[i]);
                if (i % C == 0) {
                    assert(mx == k.direct.back()[i / C]);
                    tests++;
                }
            }
            if (C > k.r * Base + 64)
                break;
        }
    }
}
void sweep() {
    movement::sweep();
    for (int j = 0; j <= 10; j++) {
        int q = 4 << j;
        vector<I> x(q * Base + 1);
        for (int m = 1; m <= Base; m++) {
            I v = 0;
            for (int a = m; a >= 1; a--) {
                I n = movement::single[m][a];
                v += (a & 1) ? -n : n;
                x[m * q - a] += v;
            }
        }
        I best = 0;
        for (int i = 0, k = 0; counts::rows[i].n <= Base; i++) {
            for (; k <= counts::rows[i].n * q; k++)
                best = max(best, std::abs(x[k]));
            assert(best == movement::ex[j][i]);
            tests++;
        }
    }
}
void small() {
    // Check the grid upper bounds using actual cumulative sums of 1, h, and the border lengths.
    Wide all = 0, height = 0, v = 0;
    for (int m = 0; m <= Base; m++) {
        auto &z = movement::single[m];
        all += z[0];
        for (int b = 0; b <= m; b++) {
            if (b < m)
                height += z[b];
            v += I(b) * z[b];
        }
        auto &a = movement::t[at(m)];
        assert(bounds::int_lo(all) <= a.all[0]);
        assert(bounds::int_lo(height) <= a.all[1]);
        assert(bounds::int_lo(v) <= a.mark[0]);
        tests += 3;
    }
}
} // namespace audit
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Usage: Check census.tsv ages.tsv borders.txt forms.txt\n";
        return 2;
    }
    bounds::start_rounding();
    counts::prepare(argv[1], argv[2]);
    movement::read(argv[3]);
    movement::init();
    std::ifstream forms(argv[4]);
    prices::read(forms);
    audit::small();
    audit::sweep();
    audit::two();
    audit::kernels(forms);
    bounds::check_rounding();
    std::cout << "Passed " << audit::tests << " comparisons.\n";
}
