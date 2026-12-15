#pragma once
#include "Cores.hpp"

namespace bounds::small {
// Coefficients of P and of at most three distinct positive prefixes.
// These profiles only serve the steps through 15.
using Form = array<int, 4>;
struct Pattern {
    Form coeff;
    int slots, length;
};
inline vector<Pattern> patterns;
inline Form sum(Form a, const Form &b) {
    for (int i = 0; i < 4; i++)
        a[i] += b[i];
    return a;
}
inline void generate(int h, const vector<Form> &prefix) {
    const Form y = prefix.back();
    bool full = true;
    for (int j = 1; j <= h; j++)
        if (!y[j])
            full = false;
    if (full && y[0] >= 2)
        patterns.push_back({y, h, int(prefix.size())});
    auto value = [&](const Form &x) {
        int t = (h + 1) * x[0];
        for (int i = 1; i <= h; i++)
            t += i * x[i];
        return t;
    };
    const int head = value(prefix.front());
    auto try_step = [&](const Form &x) {
        if (y[0] + x[0] > 15)
            return;
        if (value(x) != head && value(x) % head == 0)
            return;
        vector<Form> p{x};
        for (auto &t : prefix)
            p.push_back(sum(t, x));
        generate(h, p);
    };
    for (const Form &x : prefix)
        try_step(x);
    for (int i = 1; i <= h; i++) {
        Form x = y;
        ++x[i];
        try_step(x);
    }
}
constexpr I Unit = I(2) * 3 * 5 * 8 * 13 * 21 * 34 * 55;
inline I saved(int r, bool free) {
    if (!r)
        return 0;
    if (free)
        return Unit - Unit / fib[r - 1];
    return Unit - 2 * Unit / fib[r];
}
// A separate sign calculation can cover the proper marks on free tails of step two.
inline Mass pattern(I n, const Pattern &t, bool forcedTail = false) {
    int d = t.coeff[0], j = t.slots;
    assert(!forcedTail || (d == 2 && j == 1));
    Mass cost{};
    for (int r = 0; r <= Age; r++)
        for (int mode = 0; mode <= (r ? 1 : 0); mode++) {
            const bool free = mode != 0;
            if (d == 2 && (j == 0 || forcedTail) && free)
                continue;
            auto use = [&](int l, I denominator) {
                int b = pos(I(Big(n - d) * Unit / denominator));
                const auto &v = rows[b];
                const auto &w = r == 0 ? v.tag[0] : free ? v.free[r] : v.switches[r];
                Mass c = w[l];
                c.step(t.length - 1.5L);
                if (d == 2 && j == 1 && r == 0) {
                    // Split at v=m/2 in the age-zero family.
                    const auto &z = rows[pos(2 * (n - d) / 7)];
                    Mass u = z.tag[0][1];
                    u.step(.5L);
                    assert(v.n > B && l == 1);
                    Mass y = v.large;
                    y.step(.5L);
                    u.add(y);
                    c.cap(u);
                }
                cost.add(c);
            };
            auto select = [&](auto &&self, int i, int next, I base) -> void {
                if (i == j) {
                    use(0, base);
                    return;
                }
                I z = base;
                for (int s = i; s < j; s++)
                    z += t.coeff[1 + s] * saved(r, free);
                use(j - i, z);
                for (int u = next; u <= r; u++)
                    self(self, i + 1, u + 1, base + t.coeff[1 + i] * saved(u, free));
            };
            select(select, 0, 1, (d + 1) * Unit);
        }
    if (d == 2 && j == 0) {
        const auto &v = rows[pos((n - d) / 3)];
        R x = .5L * v.freshSum[0].a + 1.5L * rows[pos((n - d) / 6)].total[0].a;
        cost.p += x;
        cost.q += x;
    }
    return cost;
}
constexpr int Direct = 3 * Base / 2;
inline Signs two[Direct + 1];
inline void prepare(const char *file) {
    for (int i = 0; i <= 3; i++)
        generate(i, {Form{1, 0, 0, 0}});
    assert(patterns.size() == 256);
    std::ifstream in(file);
    std::string line;
    assert(std::getline(in, line));
    for (int i = 0; i <= Direct; i++) {
        I a, b, h;
        assert(in >> a >> b >> h);
        assert(a == i && b >= 0);
        two[i] = {max(0.L, -R(h)), max(0.L, R(h) - R(b))};
    }
    assert(!(in >> line));
    cores::build();
    cores::powers.resize(pos(min(End, 2 * cores::Limit / 17)) + 1);
}
inline Mass loss(I lo, I n) {
    Mass cost = cores::loss(n);
    if (n <= Direct) {
        Signs e{};
        for (I i = lo + 1; i <= n; i++)
            for (int j = 0; j < 2; j++)
                e[j] = max(e[j], two[i][j]);
        cost.p += e[0];
        cost.q += e[1];
    }
    for (const Pattern &t : patterns)
        if (t.coeff[0] > 2 || n > Direct)
            cost.add(pattern(n, t));
    return cost;
}
} // namespace bounds::small
