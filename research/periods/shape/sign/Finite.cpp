// Finite certificate for the real series in the sign argument.
#include "Seeds.hpp"
#include "Transitions.hpp"

namespace periods {
struct Report {
    R count = 0, second = 0, fourth = 0, neg[2] = {-1e8L, -1e8L};
    void take(const Report &r) {
        count = max(count, r.count);
        second = max(second, r.second);
        fourth = max(fourth, r.fourth);
        for (int i = 0; i < 2; i++)
            neg[i] = max(neg[i], r.neg[i]);
    }
};
R power(const Cell &c, int d) {
    // Coefficients of (h+32)^d in binom(h-1,j).
    R a[5] = {1};
    for (int l = 1; l <= d; l++)
        for (int j = l; j >= 0; j--)
            a[j] = a[j] * (j + 33) + (j ? j * a[j - 1] : 0);
    R sum = 0;
    for (int j = 0; j <= d; j++)
        sum += a[j] * c.out[j].u.all.count;
    return sum;
}
struct CoreSums {
    R a = 0, b = 0, d = 0;
};
CoreSums small[M + 1];
Report report(const Cell &c) {
    R inv = c.inverse_min(), a = 0, b = 0, d = 0, e = 1;
    for (auto &x : small) {
        a += x.a * e;
        b += x.b * e;
        d += x.d * e;
        e *= c.left.expneg.hi;
    }
    a *= inv;
    b *= inv;
    d *= inv;
    auto &z = c.out[0];
    return {a + z.u.all.count, b + power(c, 2), d + power(c, 4), {b + z.s[0].p, b + z.s[1].p}};
}
void verify() {
    setup();
    precompute();
    precompute_options();
    read_seeds();
    for (auto x : base) {
        auto &u = small[x.m];
        R d = (x.h + 32) * (x.h + 32);
        u.a += x.n;
        u.b += x.n * d;
        u.d += x.n * d * d;
    }
    Report octave, all, near;
    std::cout << "Upper bounds by octave. S and Z-S columns give lower bounds.\n"
              << "depth\tcount\tsecond\tfourth\tS\tZ-S\tcpu_s\n";
    for (int i = 1; i <= stop; ++i) {
        Cell c(i);
        seed_cell(c);
        long_extensions(c);
        advance(c);
        Report r = report(c);
        check_flags();
        if (i > resolution)
            all.take(r);
        if (i > 71 * resolution)
            near.take(r);
        octave.take(r);
        if (i % resolution == 0) {
            std::cout << std::setprecision(7) << i / resolution - 1 << '\t' << octave.count << '\t'
                      << octave.second << '\t' << octave.fourth << '\t' << -octave.neg[0] << '\t'
                      << -octave.neg[1] << '\t' << std::fixed << std::setprecision(1) << seconds()
                      << std::defaultfloat << std::endl;
            if (i < stop)
                octave = {};
        }
    }
    // Assertions are on the internal bounds, not the rounded display.
#ifdef PERIODS_LONG_MOMENTS
    assert(all.count <= 10 && all.second <= 3e5L && all.fourth <= 5e10L);
    assert(near.second <= 3e5L && near.fourth <= 5e10L);
#else
    assert(all.count <= 8 && all.second <= 1e6L && all.fourth <= 1e12L);
    assert(near.second <= 1e6L && near.fourth <= 1e12L);
    assert(10 * octave.neg[0] <= -3 && 10 * octave.neg[1] <= -13);
#endif
    check_flags();
    std::cout << "All finite bounds passed.\n";
}
} // namespace periods
int main() {
    periods::verify();
}
