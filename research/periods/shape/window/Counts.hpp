// Unsigned cumulative moments, split by the first run and initial singletons.
// The input arrays through 1024 are integer counts. See Counts.md.
#pragma once
#include "../discrete/Bounds.hpp"
namespace counts {
using std::min, std::max, std::array, std::vector;
using R = long double;
using I = int64_t;
using bounds::check_rounding;
using bounds::Interval;
constexpr int Base = 1024, Width = 256, Last = 36, Orders = 96, Age = 7, Parts = 64;
constexpr int fib[] = {2, 3, 5, 8, 13, 21, 34, 55};
constexpr I endLength = I(1) << Last;
constexpr int levels = Base + (Last - 10) * Width;
using Vec = array<R, Orders>;
Interval phi(I n) {
    assert(n >= 0 && n <= endLength);
    if (!n)
        return {1, 1};
    if (n == 1)
        return {2, 3};
    return bounds::price(n - 2);
}
struct Row {
    I n = 0;
    int depth = 40;
    Interval scale{};
    Vec total{}, fresh{}, norm{}, extra{}, active{};
    Vec group[Age + 1]{}, single[Age]{}, sw[Age]{};
    array<array<R, 8>, 8> large{};
};
vector<Row> rows;

int pos(I n) {
    assert(n >= 0 && n <= endLength);
    int l = 0, r = int(rows.size());
    while (l < r) {
        int i = (l + r) / 2;
        if (rows[i].n < n)
            l = i + 1;
        else
            r = i;
    }
    return l;
}
void grid() {
    rows.resize(Base + 1 + (Last - 10) * Width);
    int z = 0;
    for (int i = 0; i <= Base; i++)
        rows[z++].n = i;
    for (I n = Base; n < endLength; n *= 2)
        for (int j = 1; j <= Width; j++)
            rows[z++].n = n + j * (n / Width);
    assert(z == int(rows.size()) && rows.back().n == endLength);
    for (int j = z - 1; j >= 0; j--) {
        Row &v = rows[j];
        v.scale = phi(v.n);
        assert(v.depth >= 40 && v.depth < Orders - 1 && v.scale.lo > 0);
        if (j)
            rows[j - 1].depth = max(rows[j - 1].depth, v.depth);
        if (j > Base) {
            int i = pos(2 * v.n / 3);
            assert(i < j);
            rows[i].depth = max(rows[i].depth, v.depth + 1);
        }
    }
    check_rounding();
}

// Binomial moments of the height after adding k gaps.
void shift(Vec &out, const Vec &v, int m, I k, R t) {
    Vec z;
    z[0] = t;
    int top = int(min<I>(k, m));
    for (int i = 1; i <= top; i++)
        z[i] = z[i - 1] * R(k - i + 1) / i;
    for (int j = 0; j <= m; j++)
        for (int i = 0; i <= min(top, m - j); i++)
            out[j + i] += v[j] * z[i];
}
void multiply(Vec &out, const Vec &v, int m, int r, R divisor) {
    // Weight by at most h-r (only used on nonnegative weights).
    for (int j = 0; j <= m; j++)
        out[j] += (max(j - r, 0) * v[j] + (j + 1) * v[j + 1]) / divisor;
}
void data(const char *file, const char *ages) {
    std::ifstream f(file);
    std::string line;
    assert(std::getline(f, line));
    int n, h;
    int64_t a, b, c, d;
    using Counts = array<int64_t, Base + 1>;
    vector<Counts> at(Base + 1);
    while (f >> n >> h >> a >> b >> c >> d) {
        assert(n >= 0 && n <= Base && 0 <= h && h <= n && a > 0 && a < 1000000000000LL);
        assert(!at[n][h]);
        at[n][h] = a;
    }
    assert(f.eof() && at[0][0] == 1);
    int m = rows[0].depth;
    vector<Vec> bin(Base + 1);
    for (int i = 0; i <= Base; i++) {
        bin[i][0] = 1;
        for (int j = 1; j <= min(i, m); j++)
            bin[i][j] = bin[i - 1][j] + bin[i - 1][j - 1];
    }
    Counts prev{};
    std::ifstream gates(ages);
    assert(std::getline(gates, line));
    for (n = 0; n <= Base; n++) {
        if (n % 2)
            for (int j = 0; j <= (n - 1) / 2; j++)
                prev[j + 1] += at[(n - 1) / 2][j];
        Row &v = rows[n];
        if (n) {
            v.total = rows[n - 1].total;
            v.group[0] = rows[n - 1].group[0];
            v.active = rows[n - 1].active;
            v.extra = rows[n - 1].extra;
            for (int r = 0; r < Age; r++)
                v.sw[r] = rows[n - 1].sw[r];
        }
        for (h = 0; h <= n; h++) {
            int64_t all = at[n][h], forced = all - prev[h];
            assert(forced >= 0);
            int64_t coeff[8] = {}, active = 0;
            if (!n)
                coeff[0] = 1;
            if (n && forced) {
                int x, y;
                gates >> x >> y >> active;
                assert(x == n && y == h);
                int64_t sum = 0;
                for (auto &ax : coeff) {
                    gates >> ax;
                    assert(gates && 0 <= ax && ax <= forced);
                    sum += ax;
                }
                assert(sum == forced && active >= 0 && active <= h * coeff[0]);
            }
            for (int j = 0; j <= min(h, m); j++) {
                v.total[j] += all * bin[h][j];
                v.group[0][j] += coeff[0] * bin[h][j];
                v.extra[j] += forced * bin[h][j];
                for (int r = 0; r < Age; r++)
                    v.sw[r][j] += coeff[r + 1] * bin[h][j];
                v.active[j] += active * bin[h][j];
            }
        }
    }
    gates >> std::ws;
    assert(gates.eof());
    rows[0].norm[0] = 1;
    check_rounding();
}

void free_extension(int i) {
    Row &v = rows[i];
    const Row &u = rows[pos((v.n - 1) / 2)], &p = rows[i - 1];
    int m = v.depth;
    R size = R(v.n - p.n);
    for (int j = 0; j <= m; j++)
        v.fresh[j] = min(p.fresh[j] + size * u.total[j], u.norm[j] * v.scale.hi);
    for (int r = 0; r < Age; r++) {
        auto source = [&](int j) {
            if (j < 0)
                return 0.L;
            if (r == Age - 1)
                return min(u.total[j], u.group[r][j] + u.group[Age][j]);
            return u.group[r][j];
        };
        for (int j = 0; j <= m; j++) {
            R a = p.single[r][j] + size * (source(j) + source(j - 1));
            R b = v.fresh[j] + (j ? v.fresh[j - 1] : 0);
            v.single[r][j] = min(a, b);
            v.group[r + 1][j] = v.single[r][j] + v.sw[r][j];
        }
    }
}
void switches(Row &v, I k, Vec &mid) {
    const I n = v.n;
    const int m = v.depth, parts = k <= 2 ? Parts : k <= 8 ? 8 : 1;
    const Row &x = rows[pos(2 * n / (k + 2))];
    assert(x.depth >= m + 1);
    Vec t;
    for (int r = 0; r <= Age; r++) {
        std::fill_n(t.begin(), m + 1, 0);
        if (!r) {
            // Repeated run. In this table even the small lists are split by age.
            for (int l = 0; l < parts; l++) {
                I w = 2 * parts - l;
                const Row &z = rows[pos(n * w / (w + k * parts))];
                assert(z.depth >= m + 1);
                multiply(t, z.group[r], m, 1, parts);
            }
            int y = pos(3 * n / (3 + 2 * k));
            for (int j = 0; j <= m; j++)
                t[j] = min(t[j], min(x.active[j], rows[y].active[j]));
        } else {
            // Distinguish switched and fresh singletons, then use the suffix rank bound.
            for (int f = 0; f <= 1; f++) {
                for (int l = 2; l <= r; l++) {
                    I w = f ? fib[l - 1] : fib[l], c = f ? 1 : 2;
                    const Row &z = rows[pos(n * w / (w + (w - c) * k))];
                    const Vec &a = f ? z.single[r - 1] : z.sw[r - 1];
                    for (int j = 0; j <= m; j++)
                        t[j] += a[j];
                }
                int steps = k == 1 ? 32 : k <= 3 ? 8 : 2;
                for (int l = 0; l < steps; l++) {
                    I w = (f ? fib[r - 1] : fib[r]) * steps, c = (f ? 1 : 2) * (steps - l);
                    // max(rank, age lower bound)
                    int z1 = pos(n * w / (w + (w - c) * k));
                    I q = 2 * steps - l;
                    if (!f && r == 1)
                        z1 = min(z1, pos(n * q / (q + steps * k)));
                    const Row &z = rows[z1];
                    assert(z.depth > m);
                    multiply(t, f ? z.single[r - 1] : z.sw[r - 1], m, r, steps);
                }
            }
        }
        if (k == 1)
            shift(v.sw[min(Age, r + 1) - 1], t, m, 1, 1);
        if (k == 1)
            shift(v.group[min(Age, r + 1)], t, m, 1, 1);
        for (int j = 0; j <= m; j++)
            mid[j] += t[j];
    }
}
void step(int i) {
    Row &v = rows[i];
    const Row &u = rows[pos((v.n - 1) / 2)], &p = rows[i - 1];
    I n = v.n;
    int m = v.depth;
    free_extension(i);
    if (i > Base) {
        Vec forced{}, tmp;
        forced[0] = 1;
        v.group[0][0] = 1;
        for (I k = 1; k <= n;) {
            I last = k < 16 ? k : min(n, k + k / 4);
            R num = R(last - k + 1);
            Vec mid{};
            if (k >= 2) {
                const Row &x = rows[pos((2 * n + k) / (k + 1))];
                assert(x.depth >= m);
                R factor = R(k + 1) / R(2 * k);
                for (int j = 0; j <= m; j++)
                    mid[j] = x.fresh[j] * factor;
            }
            switches(v, k, mid);
            shift(forced, mid, m, last, num);
            if (k >= 2) {
                Vec a{};
                shift(a, mid, 7, last, num);
                for (int j = 0; j <= 7; j++)
                    v.large[min<I>(7, k)][j] += a[j];
                shift(v.group[0], mid, m, last, num);
                std::fill_n(tmp.begin(), m, 0);
                multiply(tmp, mid, m - 1, 0, 1);
                shift(v.active, tmp, m - 1, last, num);
            }
            k = last + 1;
        }
        for (int j = 0; j <= m; j++) {
            v.extra[j] = forced[j];
            v.total[j] = v.fresh[j] + (j ? v.fresh[j - 1] : 0) + forced[j];
            v.norm[j] = min(v.total[j] / p.scale.lo,
                            u.norm[j] + (j ? u.norm[j - 1] : 0) + forced[j] / p.scale.lo);
        }
    } else {
        for (int j = 0; j <= m; j++)
            v.norm[j] = v.total[j] / v.scale.lo;
    }
    for (int j = 0; j <= m; j++)
        v.norm[j] = max(p.norm[j], v.norm[j]);
    check_rounding();
}

void prepare(const char *census, const char *ages) {
    grid();
    data(census, ages);
    for (int i = 1; i <= levels; i++)
        step(i);
}
} // namespace counts
