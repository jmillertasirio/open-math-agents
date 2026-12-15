// Prices for the first 31 steps. Include the last column separately.
#pragma once
#include "Kernels.hpp"
namespace prices {
Table A[9];
struct Profile {
    R motion{}, odd{}, full{}, proper{}, d[33]{};
};
Profile first(I n) {
    Cost z(n);
    Profile r;
    // Remaining odd-index cost from step one, then the full and forced marks at step two.
    r.odd = z.fixed(2, {}, 1, 4, 11);
    r.full = 2 * z.delta(3);
    r.proper = z.fixed(3, {1}, 12, 3, 7) + sk[0](n) + sk[1](n);
    r.proper += 2 * (z.Mark(11, {4}) + z.Mark(11, {5}) + z.Mark(11, {1, 4}) + z.Mark(11, {4, 1}));
    r.d[3] = sk[2](n);
    r.d[4] = sk[3](n) + sk[4](n);
    r.d[5] = sk[5](n);
    const auto &full = rules.at({1, {}});
    for (auto &q : full.sub) {
        I d = q.w, a = q.c;
        const auto &b = q.b;
        if (d < 3)
            continue;
        R y;
        if (d == 5)
            continue;
        if (d == 3 && !b.size())
            y = 2 * z.delta(4);
        else if (d == 4 && !b.size())
            y = 1 + z.fixed(5, {}, 1, 1, 7);
        else if (d == 3)
            y = z.fixed(a, b, 4, 2, 6);
        else if (d == 4) {
            y = z.fixed(a, b, 3, 2, 6);
            if (b.size() > 1 || b[0] == 3)
                for (auto &s : rules.at({a, b}).sub) {
                    if (s.d == 1)
                        y += 2 * s.mu * z.Mark(s.c, s.b);
                }
        } else if (d == 6)
            y = z.fixed(a, b, 2, 1, 5);

        else if (d == 7 || d == 8)
            y = min(z.nondiv(d, b, true),
                    R(1) + z.Force(a, b.size(), accumulate(b.begin(), b.end(), 0),
                                   b.empty() ? 0 : b[0]));
        else if (d <= 12)
            y = min(z.nondiv(d, b), z.Mark(a, b) * (d == 11 ? 2 : 1));
        else
            y = z.Mark(a, b);
        r.d[d] += y * q.mu;
    }
    for (int d = 7; d <= 8; d++) {
        r.d[d] += A[d][at((n + 2 * d - 1) / (2 * d))];
    }
    r.motion = 3 * movement::wv[1][at(n / 8)] + 6 * counts::phi(n / 16).hi;
    return r;
}
} // namespace prices
