// Finite calculation for the height tail Y. See Tail.md for the induction.
#include "Rounding.hpp"

namespace periods {
constexpr R D = 48, H = 600;
constexpr int L = 4, N = 76 * L;
R Y[N + 1];
Box t[N + 1], r[N + 1];
vector<Box> pow2;
int floor_grid(R a) {
    return int(std::upper_bound(pow2.begin(), pow2.end(), a, [](R x, Box b) { return x < b.hi; }) -
               pow2.begin()) -
           1;
}
int ceil_grid(R a) {
    return int(std::lower_bound(pow2.begin(), pow2.end(), a, [](Box b, R x) { return b.lo < x; }) -
               pow2.begin());
}
struct Level {
    int i;
    R lo, hi, root_lo, root_hi, inv;
    explicit Level(int n)
        : i(n), lo(t[n].lo), hi(t[n - 1].hi), root_lo(down(lo, mpfr_sqrt)),
          root_hi(up(hi, mpfr_sqrt)), inv(hi <= .5L ? 1 / r[n - 1].lo : 1) {}
    // Upper bound on Y(lambda*t)*R(lambda*t)/R(t), a<=lambda<=b.
    R pull(R a, R b) const {
        int u = floor_grid(a), v = ceil_grid(b);
        assert(0 < u && u <= v && v < int(pow2.size()));
        R w = 0;
        if (i > u) {
            for (int j = max(1, i - v); j <= i - u; j++)
                w = max(w, Y[j]);
            // Convexity with respect to lambda, monotonicity of the ratio
            // with respect to t. Include both endpoints of the lambda range.
            R x = normalizer(product(enclosure(a), t[i - 1])).hi;
            R z = a == b ? x : normalizer(product(enclosure(b), t[i - 1])).hi;
            w = w * max(x, z) / r[i - 1].lo;
        }
        if (i <= v) {
            R arg = max(1.L, mullo(a, lo));
            w = max(w, 5000 * inv * up(-72 + (-arg) / 20, mpfr_exp));
        }
        return w;
    }
    // Upper bound on Z((1+k/d)*t)/R(t) for a whole group p<=k<=q.
    R ordinary(R p, R q, R d) const {
        R z = 3 * inv;
        R x = mullo(addlo(1, divlo(p, d)), lo);
        if (x <= 1) {
            R y = min(1.L, (1 + q / d) * hi);
            z = max(z, 16 * normalizer({x, y}).hi * inv);
        }
        return z;
    }
    // Contribution from h<=k/2 when k>=25.
    R direct_term(R p, R q) const {
        if (1.5L * q * root_hi <= H)
            return 0;
        R x = mullo(p, lo), y = 1.5L * q;
        R ln = up(y * root_hi / D, mpfr_log);
        assert(ln >= 0);
        R cost = up(2.5L * ln * ln - x, mpfr_exp);
        R fresh = (1 + 1 / x) * ordinary(p, q, 1);
        R copy = (6 / down(1, mpfr_exp) / x) * ordinary(p, q, 6);
        return y * y * cost * (fresh + copy);
    }
    // Ratios of weighted heights, with eta=1 for a copy.
    R factor(R a, R q, bool small, int eta) const {
        R m = 3, x = divlo(H, D), amt = 0, extra = 1;
        if (small) {
            R cut = addlo(H, -(q * root_hi));
            m = H / cut;
            x = divlo(cut, D);
            amt = 5 / down(1, mpfr_exp) * q * root_hi / D;
        } else {
            a = divlo(a, 9);
            extra = 3;
        }
        R loga = down(a, mpfr_log);
        R power = eta + (-2.5L) * loga;
        assert(loga > 0 && power < 0 && x > 1);
        R z = amt + (-.625L) * loga * loga + power * down(x, mpfr_log);
        return m * m * up(z, mpfr_exp) * (eta ? D / mullo(extra, root_lo) : 1);
    }
    R group(R p, R q) const {
        bool small = q <= 24;
        assert(small || p >= 25);
        R sum = small ? 0 : direct_term(p, q);
        for (int eta = 0; eta < 2; eta++) {
            int intervals = (p == 1 && eta) ? 96 : 1;
            for (int j = 0; j < intervals; j++) {
                Box v = eta ? ratio(intervals, 2 * intervals - j) : enclosure(1);
                R a = addlo(1, mullo(p, v.lo)), b = 1 + q * v.hi;
                R fee = 1;
                if (!eta) {
                    R x = mullo(p, lo);
                    fee = up(-x, mpfr_exp) / (-up(-x, mpfr_expm1));
                }
                sum += pull(a, b) * factor(a, q, small, eta) * fee / intervals;
            }
        }
        return sum;
    }
    void calculate() const {
        R w = 0x1p-1024L;
        for (int k = 1; k < 64; k++)
            w += group(k, k);
        // k=p,...,p+width-1, with width a power of two. The upper
        // endpoint q is allowed to round outwards for large integers.
        R width = 1;
        for (R p = 64; mullo(p, lo) < 65536;) {
            R q = p + width - 1;
            w += width * group(p, q);
            p += width;
            if (p == 128 * width)
                width *= 2;
        }
        Y[i] = w;
    }
};
void verify() {
    setup();
    for (int i = 0; i <= N; i++) {
        t[i] = dyadic(-i, L);
        r[i] = normalizer(t[i]);
    }
    for (int i = 0; i <= N + 20 * L; i++)
        pow2.push_back(dyadic(i, L));
    R peak = 0, late = 0;
    std::cout << "depth\tY at last cell\tmaximum so far\tcpu_s\n";
    for (int i = 1; i <= N; i++) {
        Level(i).calculate();
        check_flags();
        peak = max(peak, Y[i]);
        if (i > 70 * L)
            late = max(late, Y[i]);
        if (i % L == 0)
            std::cout << i / L << '\t' << Y[i] << '\t' << peak << '\t' << seconds() << std::endl;
    }
    assert(peak <= 1e19L && late <= 1e-8L);
    std::cout << "Height tail bounds passed.\n";
}
} // namespace periods
int main() {
    periods::verify();
}
