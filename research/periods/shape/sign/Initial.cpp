// Generate the three exact inputs to the real-variable calculation.
// Run in a scratch directory. See ../README.md for the combinatorial rule.
#include "Sizes.hpp"
#include <fstream>
#include <iostream>
#include <vector>
namespace periods {
using I = long long;
struct Moments {
    I n = 0, s = 0, q = 0;
    void add(int a) {
        ++n;
        s += a;
        q += a * a;
    }
    void emit(std::ostream &f) const { f << ' ' << n << ' ' << s << ' ' << q << '\n'; }
};
struct Mass {
    I n = 0, l = 0, r = 0;
    void add(int a) {
        ++n;
        l += std::max(0, 1 - 2 * a);
        r += std::max(0, 2 * a - 1);
    }
};
struct Profile {
    Mass all, proper[J], active[A];
};
int b[M + 1], idx[2 * M + 1][M + 1];
I total = 0, overshoots = 0;
Profile hist[2 * M + 1][cutoff];
Moments small[M + 1][M + 1];
std::vector<Moments> cross[M + 1][M + 1];

// b[0..h] lists border lengths in increasing order, ending at m.
// s is the sum of their signs. Each increment contributes at most
// (M+1)*(2*M+3) to any counter, so the visit guards also rule out overflow.
void visit(int m, int h, int s) {
    assert(++total <= 1000000000000LL);
    assert(h <= m && -h <= s && s <= h + 1);
    small[m][h].add(s);
    if (h < cutoff) {
        auto &u = hist[m][h];
        u.all.add(s);
        for (int j = 0; j < h; j++)
            u.proper[idx[m][b[j]]].add(s);
    }
    b[h] = m;
    const int q = h ? m - b[h - 1] : 0;
    for (int j = h - 1; j >= 0; j--) {
        int p = m - b[j];
        if (p != q && p % q == 0)
            continue;
        int n = m + p, z = s + sign(n);
        if (n <= M) {
            visit(n, h + 1, z);
            continue;
        }
        assert(++overshoots <= 1000000000000LL);
        cross[m][p][h].add(s);
        if (h + 1 >= cutoff)
            continue;
        Profile &u = hist[n][h + 1];
        u.all.add(z);
        u.proper[idx[n][m]].add(z);
        for (int i = 0; i < h; ++i) {
            int a = idx[n][b[i]];
            u.proper[a].add(z);
            if ((m - b[i]) % p) {
                assert(a < A);
                u.active[a].add(z);
            }
        }
    }
    for (int n = 2 * m + 1; n <= M; ++n)
        visit(n, h + 1, s + sign(n));
}

void generate() {
    for (int n = 1; n <= 2 * M; n++)
        for (int j = 0; j <= std::min(n, M); j++)
            idx[n][j] = bucket(j, n);
    for (int m = 1; m <= M; m++)
        for (int p = M + 1 - m; p <= m; p++)
            cross[m][p].resize(m + 1);
    visit(0, 0, 1);
    std::ofstream core("base.tsv"), forced("cross.tsv"), marks("marks.tsv");
    assert(core && forced && marks);
    for (int m = 0; m <= M; ++m) {
        for (int h = 0; h <= m; h++)
            if (small[m][h].n) {
                core << m << ' ' << h;
                small[m][h].emit(core);
            }
        for (int p = M + 1 - m; p <= m; p++)
            for (int h = 1; h <= m; ++h)
                if (cross[m][p][h].n) {
                    forced << m << ' ' << p << ' ' << h;
                    cross[m][p][h].emit(forced);
                }
    }
    for (int m = 0; m <= 2 * M; ++m)
        for (int h = 0; h < cutoff; h++) {
            auto emit = [&](int i, Mass a) {
                if (a.n)
                    marks << m << ' ' << h << ' ' << i << ' ' << a.n << ' ' << a.l << ' ' << a.r
                          << '\n';
            };
            auto &u = hist[m][h];
            emit(-1, u.all);
            for (int i = 1; i < J; i++)
                emit(i, u.proper[i]);
            for (int i = 1; i < A; i++)
                emit(i + J, u.active[i]);
        }
    core.close();
    forced.close();
    marks.close();
    assert(core && forced && marks);
    std::cout << total << " base lists, " << overshoots << " first crossings by prefix copies\n";
}
} // namespace periods
int main() {
    periods::generate();
}
