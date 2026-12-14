#pragma once
#include "Bounds.hpp"
namespace bounds {
struct Stat {
    I n = 0, s = 0, q = 0;
    void plus(Stat y) {
        n += y.n;
        s += y.s;
        q += y.q;
    }
    void minus(Stat y) {
        n -= y.n;
        s -= y.s;
        q -= y.q;
    }
    void append(int e) {
        q += 2 * e * s + n;
        s += e * n;
    }
    Mass estimate() const {
        assert(n >= 0 && q >= 0 && Big(n) * q >= Big(s) * s);
        if (!n) {
            assert(!s && !q);
            return {};
        }
        R t = sqrt_hi(R(n) * R(4 * q - 4 * s + n));
        R u = R(2 * s - n);
        assert(t >= std::abs(u));
        return {R(n), (t - u) * .25L, (t + u) * .25L};
    }
};
using Exact = array<Big, 2>;
inline Exact known[Base + 1], fresh[Base + 1], bonus[2][Base + 3];

inline Signs proper[Base + 1];
inline void data(const char *path) {
    std::ifstream in(path);
    std::string line;
    assert(std::getline(in, line));
    Big length = 0, signs = 0, freeHeight = 0, freePart = 0;
    Big marked = 0, forced = 0, mh = 0, fh = 0;
    I height[Base / 2 + 1] = {}, hs[Base / 2 + 1] = {};
    vector<I> counts(Base + 1), charges(Base + 1);
    for (int m = 0; m <= Base; ++m) {
        int i;
        I a, s, p;
        assert(in >> i >> a >> s >> p);
        int e = 1 - 2 * (m % 2);
        assert(i == m && a > 0 && p == s - e * a);
        if (m >= 2) {
            assert(0 < p && p < a);
            proper[m] = {R(p), R(a - p)};
        }
        length += a;
        signs += s;
        counts[m] = a;
        charges[m] = s;
        known[m] = {signs, length - signs};
        assert(known[m][0] >= 0 && known[m][1] >= 0);
        if (m)
            for (int l = 0; l < 2; l++)
                fresh[m][l] = fresh[m - 1][l] + known[(m - 1) / 2][l];
        if (2 * m <= Base) {
            I sq;
            assert(in >> height[m] >> hs[m] >> sq);
            if (m % 2) {
                int j = m / 2;
                freeHeight += Big(height[j]) + counts[j];
                freePart += Big(hs[j]) + 2 * Big(charges[j]);
            }
            Big y = Big(hs[m]) + s - e * Big(a);
            marked += y;
            mh += height[m];
            forced += y - freePart - e * freeHeight;
            fh += height[m] - freeHeight;
            Exact v[2] = {{forced, fh - forced}, {marked, mh - marked}};
            for (int g = 0; g < 2; g++)
                for (int j = 0; j < 2; j++) {
                    assert(v[g][j] >= -6);
                    for (int b = 1; b <= 2; b++) {
                        int k = 2 * m + b;
                        bonus[g][k][j] = bonus[g][k - 1][j] + max(Big(0), v[g][j]);
                    }
                }
        } else {
            std::string q1, q2, q3;
            assert(in >> q1 >> q2 >> q3);
            assert(q1 == "-" && q2 == "-" && q3 == "-");
        }
    }
    assert(!(in >> line));
}
inline void height_data(const char *path) {
    std::ifstream in(path);
    std::string line;
    assert(std::getline(in, line));
    using Table = vector<vector<Stat>>;
    Table src(B + 1, vector<Stat>(B + 1)), dest = src;
    Stat total[B + 1] = {};
    int m, h;
    I c, s, q, u;
    while (in >> m >> h >> c >> s >> q >> u) {
        assert(0 <= h && h <= m && m <= B && c > 0 && c <= I(1) << 36);
        auto &y = src[m][h];
        assert(!y.n);
        y = {c, s, q};
        y.append(1 - 2 * (m % 2));
        total[m].plus(y);
    }
    assert(in.eof());
    for (int i = 0; i <= B; i++) {
        auto &v = rows[i];
        for (int j = 0; j < 2; ++j) {
            Big value = known[i][j] - (i == 0 ? 0 : known[i - 1][j]);
            assert(value == (j ? total[i].n - total[i].s : total[i].s));
        }
        for (int l = 0; l <= i; ++l) {
            Stat y = src[i][l];
            if (!y.n)
                continue;
            Mass x = y.estimate();
            R w = 1;
            for (int j = 0; j <= min(l, v.order); ++j) {
                v.total[j].add(x, w);
                w = w * (l - j) / (j + 1);
            }
        }
        if (i)
            add(v.total, rows[i - 1].total, v.order);
    }
    // For small lengths, age is precisely the number of initial free gaps,
    // capped at Age. Subtract the next layer using exact moments.
    for (int r = 0; r <= Age; ++r) {
        vector<Stat> rolling(B + 1);
        for (int i = 0; i <= B; i++) {
            auto &v = rows[i];
            if (r < Age && i % 2)
                for (int j = 0; j <= i / 2; j++)
                    rolling[j + 1].plus(src[i / 2][j]);
            for (int j = 0; j <= i; j++) {
                Stat x = rolling[j];
                x.append(1 - 2 * (i % 2));
                dest[i][j] = x;
                Stat rem = src[i][j];
                rem.minus(x);
                Mass d = rem.estimate();
                if (!rem.n)
                    continue;
                assert(j >= r);
                R w = 1;
                for (int l = 0; l <= min(v.order, j - r); ++l) {
                    v.tag[r][l].add(d, w);
                    w = w * (j - r - l) / (l + 1);
                }
            }
            if (i)
                add(v.tag[r], rows[i - 1].tag[r], v.order);
            if (r == 0)
                multiply(v.active, v.tag[0], v.order - 1, 0, 1);
            else
                v.free[r] = v.tag[r];
        }
        src.swap(dest);
    }
}
} // namespace bounds
