// Uniform upper bounds through 2^96. See Envelope.md for the induction.
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Use strict arithmetic and enable assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
namespace envelope {
using std::min, std::max, std::array, std::vector;
using R = long double;
using I = __int128_t;
constexpr int Base = 1024, Width = 256, Last = 96, Orders = 176, Age = 7, Parts = 64;
constexpr int fib[] = {2, 3, 5, 8, 13, 21, 34, 55};
constexpr I end = I(1) << Last;
static_assert(LDBL_MANT_DIG >= 64 && LDBL_MAX_EXP >= 16000 && FLT_RADIX == 2);
static_assert(Last <= 110 && Base % Width == 0);
using Vec = array<R, Orders>;

void start() {
    assert(std::fesetround(FE_UPWARD) == 0);
    volatile R one = 1, tiny = 0x1p-110L, three = 3;
    assert(one + tiny > one && -((-one) - tiny) == one && one / three > -((-one) / three));
    assert(std::feclearexcept(FE_ALL_EXCEPT) == 0);
}
void check() {
    assert(std::fegetround() == FE_UPWARD);
    assert(!std::fetestexcept(FE_INVALID | FE_UNDERFLOW | FE_OVERFLOW | FE_DIVBYZERO));
}
R upper(I n) {
    assert(n >= 0);
    return R(uint64_t(n >> 64)) * 0x1p64L + R(uint64_t(n));
}
R lower(I n) {
    assert(n >= 0);
    return -((-R(uint64_t(n >> 64))) * 0x1p64L - R(uint64_t(n)));
}
struct Interval {
    R lo, hi;
};
Interval phi(I n) {
    // Phi(n), using the last positive term again to bound the remainder.
    R x = upper(n), y = lower(n), u = 1, v = -1, a = 1, b = -1;
    if (!n)
        return {1, 1};
    for (int i = 1; i <= 160; i++) {
        u = u * x / i;
        v = v * y / i;
        a += u;
        b += v;
        x *= .5L;
        y *= .5L;
    }
    assert(x < 1);
    return {-b, a + u};
}
struct Row {
    I n = 0;
    int depth = 8;
    Interval scale{};
    array<R, 5> borders{};
    // Full cumulative moments, one fresh extension at the old height,
    // maximum normalized moments, and possible switches at age zero.
    Vec total{}, fresh{}, norm{}, active{};
    Vec group[Age + 1]{}, single[Age]{};
};
vector<Row> rows;

int pos(I n) {
    assert(n >= 0 && n <= end);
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
    for (I n = Base; n < end; n *= 2)
        for (int j = 1; j <= Width; j++)
            rows[z++].n = n + j * (n / Width);
    assert(z == int(rows.size()) && rows.back().n == end);
    for (int j = z - 1; j >= 0; j--) {
        Row &v = rows[j];
        v.scale = phi(v.n);
        assert(v.depth < Orders - 1 && v.scale.lo > 0);
        if (j)
            rows[j - 1].depth = max(rows[j - 1].depth, v.depth);
        if (j > Base) {
            int i = pos(2 * v.n / 3);
            assert(i < j);
            rows[i].depth = max(rows[i].depth, v.depth + 1);
        }
    }
    check();
}

// Binomial moments of the height after adding k gaps.
void shift(Vec &out, const Vec &v, int m, I k, R t) {
    Vec z;
    z[0] = t;
    int top = int(min<I>(k, m));
    for (int i = 1; i <= top; i++)
        z[i] = z[i - 1] * upper(k - i + 1) / i;
    for (int j = 0; j <= m; j++)
        for (int i = 0; i <= min(top, m - j); i++)
            out[j + i] += v[j] * z[i];
}
void multiply(Vec &out, const Vec &v, int m, int r, R divisor) {
    // Weight by at most h-r (only used on nonnegative weights).
    for (int j = 0; j <= m; j++)
        out[j] += (max(j - r, 0) * v[j] + (j + 1) * v[j + 1]) / divisor;
}
void data(const char *file) {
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
    for (n = 0; n <= Base; n++) {
        if (n % 2)
            for (int j = 0; j <= (n - 1) / 2; j++)
                prev[j + 1] += at[(n - 1) / 2][j];
        Row &v = rows[n];
        if (n) {
            v.total = rows[n - 1].total;
            v.group[0] = rows[n - 1].group[0];
            v.active = rows[n - 1].active;
        }
        for (h = 0; h <= n; h++) {
            int64_t all = at[n][h], forced = all - prev[h];
            assert(forced >= 0);
            for (int j = 0; j <= min(h, m); j++) {
                v.total[j] += all * bin[h][j];
                v.group[0][j] += forced * bin[h][j];
                v.active[j] += forced * bin[h][j] * max(0, h - 1);
            }
        }
    }
    rows[0].norm[0] = 1;
    check();
}

void free_extension(int i) {
    Row &v = rows[i];
    const Row &u = rows[pos((v.n - 1) / 2)], &p = rows[i - 1];
    int m = v.depth;
    R size = upper(v.n - p.n);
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
            v.group[r + 1][j] = v.single[r][j] = min(a, b);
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
        if (r <= 1) {
            for (int l = 0; l < parts; l++) {
                I w = 2 * parts - l;
                const Row &z = rows[pos(n * w / (w + k * parts))];
                assert(z.depth >= m + 1);
                multiply(t, z.group[r], m, 1, parts);
            }
            if (!r) {
                // Small forced inputs plus outputs with two or more equal leading gaps.
                int y = max(Base, pos(3 * n / (3 + 2 * k)));
                assert(y == Base || rows[y].depth >= m + 1);
                for (int j = 0; j <= m; j++)
                    t[j] = min(t[j], min(x.active[j], rows[y].active[j]));
            }
        } else {
            for (int l = 2; l <= r; l++) {
                I w = fib[l];
                const Row &z = rows[pos(n * w / (w + (w - 2) * k))];
                assert(z.depth >= m + 1);
                for (int j = 0; j <= m; j++)
                    t[j] += z.group[r][j];
                if (l == r)
                    multiply(t, z.group[r], m, r, 1);
            }
        }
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
        v.active = rows[Base].active;
        v.group[0] = rows[Base].group[0];
        for (I k = 1; k <= n;) {
            I last = k < 16 ? k : min(n, k + k / 4);
            R num = upper(last - k + 1);
            Vec mid{};
            if (k >= 2) {
                const Row &x = rows[pos((2 * n + k) / (k + 1))];
                assert(x.depth >= m);
                R factor = upper(k + 1) / lower(2 * k);
                for (int j = 0; j <= m; j++)
                    mid[j] = x.fresh[j] * factor;
            }
            switches(v, k, mid);
            shift(forced, mid, m, last, num);
            if (k >= 2) {
                shift(v.group[0], mid, m, last, num);
                std::fill_n(tmp.begin(), m, 0);
                multiply(tmp, mid, m - 1, 0, 1);
                shift(v.active, tmp, m - 1, last, num);
            }
            k = last + 1;
        }
        for (int j = 0; j <= m; j++) {
            v.total[j] = v.fresh[j] + (j ? v.fresh[j - 1] : 0) + forced[j];
            v.norm[j] = min(v.total[j] / p.scale.lo,
                            u.norm[j] + (j ? u.norm[j - 1] : 0) + forced[j] / p.scale.lo);
        }
        for (int j = 0; j <= 4; j++) {
            R extra = (j * forced[j] + (j + 1) * forced[j + 1]) / p.scale.lo;
            v.borders[j] = v.norm[j] + (u.borders[j] + (j ? u.borders[j - 1] : 0)) / 2 + extra;
        }
    } else {
        for (int j = 0; j <= m; j++)
            v.norm[j] = v.total[j] / v.scale.lo;
        for (int j = 0; j <= 4; j++)
            v.borders[j] = (j + 1) * (v.norm[j] + v.norm[j + 1]);
    }
    for (int j = 0; j <= m; j++)
        v.norm[j] = max(p.norm[j], v.norm[j]);
    for (int j = 0; j <= 4; j++)
        v.borders[j] = max(v.borders[j], p.borders[j]);
    check();
}

void report(int i, int exponent) {
    const Row &v = rows[i];
    auto emit = [](R a) {
        assert(a >= 0 && a < 0x1p110L);
        I z = I(std::ceil(a));
        std::string s;
        do {
            s += char('0' + int(z % 10));
            z /= 10;
        } while (z);
        std::reverse(s.begin(), s.end());
        std::cout << '\t' << s;
    };
    std::cout << exponent;
    emit(v.borders[0]);
    for (int j = 0; j <= 8; j++)
        emit(v.norm[j]);
    // Convert to (h+9)^j by successive multiplication.
    Vec val = v.norm;
    for (int j = 1; j <= 8; j++) {
        for (int l = 0; l <= 8 - j; l++)
            val[l] = (l + 9) * val[l] + (l + 1) * val[l + 1];
        emit(val[0]);
    }
    for (int j = 1; j <= 4; j++)
        emit(v.borders[j]);
    std::cout << std::endl;
    check();
}
} // namespace envelope
int main(int argc, char **argv) {
    using namespace envelope;
    if (argc != 2) {
        std::cerr << "Usage: Envelope census.tsv\n";
        return 2;
    }
    start();
    grid();
    data(argv[1]);
    std::cout << "power\tborders";
    for (int j = 0; j <= 8; j++)
        std::cout << "\tchoose" << j;
    for (int j = 1; j <= 8; j++)
        std::cout << "\tshifted" << j;
    for (int j = 1; j <= 4; j++)
        std::cout << "\tborders" << j;
    std::cout << std::endl;
    int exponent = 0;
    for (int i = 1; i < int(rows.size()); i++) {
        step(i);
        if (rows[i].n == (I(1) << exponent))
            report(i, exponent++);
    }
    assert(exponent == Last + 1);
}
