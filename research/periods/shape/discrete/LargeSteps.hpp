#pragma once
#include "Bounds.hpp"
namespace bounds::large {
// The first four switched runs, stopping early on reaching a fresh run.
constexpr int denominator[] = {3, 12, 72, 432, 1296};
constexpr int twice_growth[] = {6, 6, 10, 16, 13};
struct Entry {
    int index;
    R count;
};
inline vector<Entry> entries[5];
inline void setup() {
    for (int j = 0; j <= 4; ++j) {
        int end = 4 * denominator[j];
        vector<int> count(end);
        auto visit = [&](auto &&self, int i, int u) -> void {
            if (i == min(3, j) + 1) {
                count[u]++;
                return;
            }
            int b = j == 4 || i ? 6 : j == 0 ? 3 : 2;
            for (int k = b; k * u < end; ++k)
                self(self, i + 1, k * u);
        };
        visit(visit, 0, 1);
        for (int x = 0; x < end; ++x)
            if (count[x])
                entries[j].push_back({x, R(count[x])});
    }
}
inline R loss(I n) {
    R result = 0;
    for (int j = 0; j <= 4; j++) {
        int b = denominator[j], lambda = twice_growth[j], p = min(j, 3);
        // Coefficients of (h+6)^p in the binomial basis.
        R w[4] = {1};
        for (int l = 0; l < p; l++)
            for (int a = l + 1; a >= 0; --a)
                w[a] = (a + 6) * w[a] + (a ? a * w[a - 1] : 0);
        auto charge = [&](I m, R c, R z) {
            const auto &v = rows[pos(m)];
            Mass u{};
            for (int i = 0; i <= p; i++)
                u.add(v.total[i], w[i]);
            R x = c;
            for (int i = 0; i <= p; i++)
                x *= z;
            result += x * (max(u.p, u.q) + 6 * u.a);
        };
        for (auto [a, c] : entries[j])
            charge(I(Big(2 * n) * b / (lambda * a)), c, R(a) / b);
        for (I z = 4; z <= n; z *= 2) {
            R c = b;
            for (int i = 0; i <= p; ++i)
                c *= R(2 * z);
            charge(2 * n / lambda / z, c, R(2 * z));
        }
    }
    return result;
}
} // namespace bounds::large
