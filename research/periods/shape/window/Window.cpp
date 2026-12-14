// Directed upper bounds for costs, in millionths of Phi(k/8).
#include "Kernels.hpp"
#include <iostream>
namespace prices {
Table A[9];
struct Profile {
    R motion{}, odd{}, full{}, proper{}, d[33]{};
};
Profile calc(I n) {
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
    // The negatives are eleven units apart. One excess can realize at most one.
    r.d[32] = many(n, 32, 0);
    for (int d = 7; d <= 8; d++) {
        r.d[d] += A[d][at((n + 2 * d - 1) / (2 * d))];
    }
    r.motion = 3 * movement::wv[1][at(n / 8)] + 6 * counts::phi(n / 16).hi;
    return r;
}

void report() {
    cout << "power\tmotion\tfull\tforced\tstep3\tstep4\tstep5\tstep6\tstep7\tstep8\tstep9to31\thigh"
            "er\todd_extra\teven_total\todd_total\n";
    for (int l = 24; l < 36; l++) {
        int left = at(I(1) << l);
        array<R, 14> upper{};
        for (int i = left + 1; i <= left + W; i++) {
            Profile v = calc(grid[i]);
            R low = counts::phi(grid[i - 1] / 8).lo;
            R mid = 0;
            for (int j = 9; j <= 31; j++)
                mid += v.d[j];
            array<R, 14> f = {v.motion, v.full, v.proper, v.d[3], v.d[4],  v.d[5],
                              v.d[6],   v.d[7], v.d[8],   mid,    v.d[32], v.odd};
            for (int j = 0; j <= 10; j++)
                f[12] += f[j];
            f[13] = f[12] + v.odd;
            for (int j = 0; j < 14; j++) {
                assert(f[j] >= 0);
                upper[j] = max(upper[j], f[j] / low);
            }
            assert(upper[12] * 10 < 33 && upper[13] < 6);
        }
        cout << l;
        for (R v : upper)
            cout << '\t' << I(ceil(v * 1000000));
        cout << endl;
        bounds::check_rounding();
    }
}
} // namespace prices
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Usage: Window census.tsv ages.tsv borders.txt forms.txt\n";
        return 2;
    }
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    bounds::start_rounding();
    counts::prepare(argv[1], argv[2]);
    steps::build();
    movement::read(argv[3]);
    movement::build();
    prices::prep();
    std::ifstream forms(argv[4]);
    prices::read(forms);
    prices::doK(forms);
    for (int d = 7; d <= 8; d++)
        prices::A[d] = prices::reson(d);
    prices::report();
    bounds::check_rounding();
}
