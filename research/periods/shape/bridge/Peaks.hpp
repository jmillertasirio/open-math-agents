// Exact finite peaks and conditional signed counts for use by the other checks.
#pragma once
#include "Tables.hpp"
namespace sample {
using namespace std;
using I = int64_t;
constexpr int S = 1024, B = 4096, Q = 7, D = 24;
struct Value {
    I a, s;
};
static_assert(sizeof(Value) == 16);
struct Peak {
    I rise[2][Q][D + 1] = {};
    void run(int m, int d, int index, int q, int w, vector<I> &delta) {
        int p = d ? q + 1 : 1;
        I best = 0;
        for (int i = p * m; i > 0; i--) {
            I v = delta[i] + (i + 2 * q <= p * m ? delta[i + 2 * q] : 0);
            delta[i] = v;
            if (abs(v) > best) {
                int j = (D * i + p * m - 1) / (p * m);
                rise[w][index][j] += abs(v) - best;
                best = abs(v);
            }
        }
    }
};

namespace fifth {
constexpr int D = 16, Max = 4096;
struct Rank {
    I price[D + 1][D + 1] = {};
    void one(int m, int u, const I *f) {
        I part[5] = {}, peak = 0;
        auto add = [&](int t, I a) { part[(t + 5 * Max) % 5] += a; };
        int l = m ? (u * D + m - 1) / m : 0;
        for (int v = m; v >= 0; v--) {
            I a = f[v], b = f[v + 3];
            int t = 5 - 4 * v;
            // positive K5 pulse from v, negative from v+3
            add(t, b - a);
            add(t + 1, a - b);
            I y = max({peak, part[(t + 5 * Max) % 5], part[(t + 1 + 5 * Max) % 5]});
            price[l][m ? (v * D + m - 1) / m : 0] += y - peak;
            peak = y;
        }
        for (int j = 1; j <= 3; j++) {
            int t = 5 + 4 * j;
            I a = f[0] - f[3 - j];
            add(t, -a);
            add(t + 1, a);
            I y = max({peak, part[t % 5], part[(t + 1) % 5]});
            price[l][0] += y - peak;
            peak = y;
        }
    }
};

} // namespace fifth
} // namespace sample
