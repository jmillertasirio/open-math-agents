#pragma once
// Six one-border kernels. Include the free both-full part of step four in step five.
#include "Pulse.hpp"
#include "Peaks.hpp"
namespace single_kernel {
using namespace marker;
using bounds::Big;
using movement::single;
using prices::Levels;
using Arr = vector<I>;
using Table = vector<R>;
constexpr int KS = 6, Base = 4096;
struct Rule {
    int w, c, num;
    vector<int> b;
    int peak, drift;
};
using namespace sample::fifth;
static Rank lhs[Max + 1], rhs[1025];
static void loadRanks() {
    ifstream f("fifth.bin", ios::binary);
    checkpoint::get(f, rhs, 1025);
    assert(f.peek() == char_traits<char>::eof());
    for (int m = 0; m <= 4096; m++) {
        auto b = single[m];
        b.resize(m + 4);
        Big count = 0;
        for (I x : b)
            count += x;
        assert(8 * count < INT64_MAX);
        lhs[m].one(m, 0, b.data());
    }
}
Table binned(I a, I b) {
    Table x(Levels + 1);
    int lim = b ? 1024 : 4096;
    auto *z = b ? rhs : lhs;
    for (int m = 0; m <= lim; m++)
        for (int u = 0; u <= (b ? 16 : 0); u++)
            for (int v = 0; v <= 16; v++) {
                I k = z[m].price[u][v];
                if (k)
                    x[at(((16 * a - u * b - v * 4) * m + 16 * a - 1) / (16 * a))] += k;
            }
    partial_sum(x.begin(), x.end(), x.begin());
    return x;
}
struct Single : Pulse {
    Table square[8];
    Table get2(I A, I b, int t) {
        // loss through A*n
        Table g(Levels + 1), h = g;
        for (int j = t; j >= 0; j--) {
            I a = A << j;
            int top = at(1 << ((b ? 22 : 23) - j));
            auto v = binned(a, b);
            auto d = b && j < t ? get2(a - b, 0, 3) : Table{};
            R u = 0;
            auto [k, z0] = summed(a - 4 >= 64 ? 64 * 5 + int((a - 4) % 5) : int(a - 4));
            assert(z0 == 0);
            for (int i = 0; i <= top; i++) {
                I n = grid[i], w = n * a / (a - b - 4);
                R y;
                if (w <= (b ? 1024 : 4096))
                    y = v[i];
                else
                    y = tall(w, 0, 1 + (b > 0)) + tall(n * a / (a - b), 0, b > 0);
                if (i && j < t)
                    u += R(n - grid[i - 1]) * g[at(n / 2)];
                if (w > (b ? 1024 : 4096) && j < t) {
                    R p = k * tall(n * a / (2 * a - 8 - b), 0, b > 0);
                    Cost z(n * a);
                    R x;
                    if (!b) {
                        x = 2 + raw(w, 1, 0) + z.Force(a - 4, 1, 4, 4) + raw(n, 1, 0);
                    } else {
                        int where = at((a * n + (a - b) - 1) / (a - b));
                        assert(where <= at(1 << 23));
                        x = d[where];
                        x += z.Force(a - b - 4, 1, b, b) + z.Force(a - b - 4, 1, b + 4, b + 4);
                        x += z.Force(a - b - 4, 2, b + 4, 4) + z.Force(a - b - 4, 2, b + 4, b);
                        x += z.Force(a - b, 1, b, b);
                    }
                    y = min(y, u + x + p);
                }
                h[i] = max(y, i ? h[i - 1] : R(0));
            }
            swap(h, g);
        }
        return g;
    }
    void priceSquare() {
        loadRanks();
        for (int p = 0; p < 8; p++) {
            I C = 10 << p;
            auto x = get2(4 * C, C, 7);
            auto &r = square[p];
            r.resize(Levels + 1);
            for (int i = 1; i <= at(1 << 22); i++) {
                // sum over y=1..2n, X1((4Cn-2Cy)/4C)
                r[i] = r[i - 1] + 2 * (grid[i] - grid[i - 1]) * x[i];
            }
        }
    }

    vector<Arr> direct[2];
    vector<Rule> rules[8];
    vector<R> cost[2];
    void init(int u, ifstream &f) {
        int ds[] = {8, 7, 6, 6, 7, 5};
        d = ds[u];
        if (u < 2) {
            for (int j = 0; j < 12; j++)
                seed.emplace_back(d + 2 + j, j % 2 ? -1 : 1);
        } else if (u < 5) {
            int step = u == 2 ? 3 : 4;
            for (int j = step; j <= 12; j += step) {
                seed.emplace_back(d + j, 1);
                seed.emplace_back(d + j + 1, -1);
            }
        } else
            seed = {{5, 1}, {6, -1}, {17, -1}, {18, 1}};
        for (int i = 0; i <= 64; i++)
            peak = max(peak, -get(i));
        for (int p = 0; p < 8; p++) {
            int a, b, t, n;
            f >> a >> b >> t >> r >> n;
            assert(a == u && b == p);
            c = t >> p;
            assert(c > r && r > 0 && n > 0);
            while (n--) {
                auto &z = rules[p].emplace_back();
                int j;
                f >> z.w >> z.c >> z.num >> j;
                assert(f && z.w > 0 && z.c == t - r + z.w && z.num > 0 && 0 <= j && j <= 5);
                z.b.resize(j);
                for (int &v : z.b)
                    f >> v;
                assert(f);
                tie(z.peak, z.drift) = summed(z.w);
            }
        }
    }
    void exact(int C) {
        int L = C * Base;
        for (auto &v : direct)
            v.emplace_back(Base + 1);
        vector<I> v(L + 1);
        for (int m = 0; m <= Base; m++) {
            const auto &b = single[m];
            int z = C * m;
            for (int x = 0; x <= m; x++)
                v[z - r * x] += b[x];
        }

        Pulse b5;
        b5.d = 5;
        b5.seed = {{9, 1}, {10, -1}, {13, 1}, {14, -1}, {17, 1}, {18, -1}};
        I best[2] = {};
        Big part[5] = {};
        for (int i = 0; i <= L; i++) {
            if (i >= d)
                v[i] += v[i - d];
            __int128 y = 0;
            for (auto [t, x] : seed)
                if (i >= t)
                    y -= x * v[i - t];
            if (c == 10) {
                for (auto [t, x] : b5.seed)
                    if (i >= t && (i - t) % C == 0)
                        part[i % 5] += x * single[(i - t) / C][0];
                y -= part[i % 5];
            }
            assert(INT64_MIN < y && y < INT64_MAX);
            if (y > best[i % 2])
                best[i % 2] = I(y);
            if (i % C == 0)
                for (int k = 0; k < 2; k++)
                    direct[k].back()[i / C] = best[k];
        }
    }
    R priceLarge(I n, I C, int step) {
        int parts = 32;
        R old = 0;
        for (int j = 0; j < parts; j++) {
            I m = n * C * parts / ((C - r) * parts + r * j);
            old += many(m, step, 1, true) / parts;
        }
        I M = n * C / (C - r);
        R y = old + many(M, step, 0, true);
        return peak * min(large(M, step, 1), y);
    }
};
} // namespace single_kernel
