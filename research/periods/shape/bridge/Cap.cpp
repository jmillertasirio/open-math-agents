// Lists with first free gap P <= 16. Reuse the window switch estimate.
#include "Tables.hpp"

namespace small_gap {
using namespace counts;
constexpr int small = 2048, cap = 16, last = 24, top = small + (last - 11) * Width;
struct Cell {
    I repeated = 0, active = 0;
    I singles[Age]{};
};
int gap[small + 1];
vector<vector<Cell>> cells;
void visit(int n, int h, int age) {
    int p = gap[h - 1], space = small - n;
    assert(p <= space && h <= n && h >= n / p);
    auto &r = cells[n + p][h + 1];
    ++r.repeated;
    r.active += h - n / p;
    if (2 * p <= space) {
        gap[h] = p;
        visit(n + p, h + 1, 0);
    }
    int next = min(age + 1, Age);
    auto singleton = [&](int y) {
        cells[n + y][h + 1].singles[next - 1]++;
        if (2 * y <= space) {
            gap[h] = y;
            visit(n + y, h + 1, next);
        }
    };
    int y = p;
    for (int j = h - 2; j >= 0; j--) {
        y += gap[j];
        if (y > space)
            break;
        if (y % p)
            singleton(y);
    }
    for (y = n + 1; y <= cap; y++)
        singleton(y);
}
void base() {
    rows.resize(top + 1);
    for (int i = 0; i <= top; i++) {
        Row &v = rows[i];
        v.n = i <= small ? i : I(Width + i % Width) << (3 + (i - small) / Width);
        v.depth = 4;
    }
    assert(rows.back().n == I(1) << last);
    for (int i = top; i >= 1; i--) {
        Row &v = rows[i];
        assert(pos(v.n) == i && v.depth < Orders - 1);
        rows[i - 1].depth = max(rows[i - 1].depth, v.depth);
        if (i > small) {
            Row &x = rows[pos(2 * v.n / 3)];
            x.depth = max(x.depth, v.depth + 1);
        }
    }
    cells.resize(small + 1);
    for (int n = 1; n <= small; n++)
        cells[n].resize(n + 1);
    for (int p = 1; p <= cap; p++) {
        cells[p][1].singles[0]++;
        gap[0] = p;
        visit(p, 1, 1);
    }
    int d = rows[0].depth;
    vector<Vec> choose(small + 1);
    choose[0][0] = 1;
    for (int n = 1; n <= small; n++) {
        choose[n][0] = 1;
        for (int j = 1; j <= d; j++)
            choose[n][j] = choose[n - 1][j - 1] + choose[n - 1][j];
        Row &v = rows[n];
        const Row &w = rows[n - 1];
        v.total = w.total;
        v.active = w.active;
        v.group[0] = w.group[0];
        for (int j = 0; j < Age; j++)
            v.sw[j] = w.sw[j];
        for (int h = 1; h <= n; h++) {
            const auto &x = cells[n][h];
            I t = x.repeated;
            for (I c : x.singles)
                t += c;
            if (!t)
                continue;
            assert(t > 0 && 0 <= x.active && x.active <= h * x.repeated);
            for (int j = 0; j <= min(d, h); j++) {
                R b = choose[h][j];
                v.total[j] += t * b;
                v.active[j] += x.active * b;
                v.group[0][j] += x.repeated * b;
                // Use the weaker singleton inequalities even for a free first gap.
                for (int l = 0; l < Age; l++)
                    v.sw[l][j] += x.singles[l] * b;
            }
        }
        for (int l = 1; l <= Age; l++)
            v.group[l] = v.sw[l - 1];
    }
    cells.clear();
    assert(rows[small].total[0] == 8020353515LL);
}
void extend(int i, const Vec *all) {
    Row &v = rows[i];
    I n = v.n;
    int m = v.depth;
    for (I k = 1; k <= n;) {
        I K = min(n, k < 24 ? k : k + k / 12), num = K - k + 1;
        Vec z{}, t{};
        if (k <= n / 2) {
            switches(v, k, t);
            shift(v.total, t, m, K, num);
            if (k > 1) {
                shift(v.group[0], t, m, K, num);
                multiply(z, t, m - 1, 1, 1);
                shift(v.active, z, m - 1, K, num);
            }
        }
        // Free run over a tail of length b < 16. Its multiplicity in P is exact at k.
        Vec a{};
        for (I b = 0; b < cap; b++) {
            I w = min<I>(cap, (n - b) / k) - b;
            if (w <= 0)
                break;
            for (int j = 0; j <= m; j++)
                a[j] += w * all[b][j];
        }
        shift(v.total, a, m, K, num);
        if (k == 1) {
            shift(v.sw[0], a, m, 1, 1);
            shift(v.group[1], a, m, 1, 1);
        } else {
            Vec b{};
            multiply(b, a, m - 1, 0, 1);
            shift(v.group[0], a, m, K, num);
            shift(v.active, b, m - 1, K, num);
        }
        k = K + 1;
    }
}
// A single equation on the length. The leading run size k and residual list determine p.
R fixed(I n, const Vec *all) {
    R y = 0;
    for (I b = 0; b < cap; b++)
        if (b < n)
            y += all[b][0] * ((n - b) / (b + 1));
    for (I k = 1; k <= n / 2;) {
        I K = k < 24 ? k : k + k / 12;
        for (int r = 0; r <= Age; r++) {
            I a = r >= 2 ? 5 : r ? 2 : 3, b = r >= 2 ? 3 : r ? 1 : 2;
            y += (K - k + 1) * rows[pos(n * a / (a + b * k))].group[r][0];
        }
        k = K + 1;
    }
    return y;
}
void run() {
    // Through length 15 the restriction is automatic. Difference of counts is exact.
    checkpoint::small();
    Vec all[cap]{};
    for (int n = 0; n < cap; n++) {
        for (int j = 0; j <= n; j++) {
            all[n][j] = rows[n].total[j] - (n ? rows[n - 1].total[j] : 0);
            assert(0 <= all[n][j] && all[n][j] < 0x1p40L);
        }
    }
    vector<I> grid;
    for (const Row &v : rows)
        if (v.n <= I(1) << last)
            grid.push_back(v.n);
    vector<Row>().swap(rows);
    base();
    for (int i = small + 1; i <= top; i++)
        extend(i, all);
    vector<std::array<R, 5>> values;
    for (I n : grid) {
        const Row &v = rows[pos(n)];
        assert(v.n == n);
        values.push_back({v.total[0], v.total[1], v.total[2], v.total[3], fixed(n, all)});
    }
#ifdef HIGH_POWERS
    std::vector<std::array<R, 6>> extra;
    for (I n : grid) {
        if (n > 8192)
            break;
        const Row &v = rows[pos(n)];
        assert(v.n == n && v.depth >= 5);
        std::array<R, 6> entry;
        std::copy_n(v.total.begin(), 6, entry.begin());
        extra.push_back(entry);
    }
    checkpoint::save("powers.bin", extra);
#else
    checkpoint::save("cap.bin", values);
#endif
    std::cout << values.size() << " cutoffs, " << I(rows[small].total[0]) << " lists through "
              << small << "\n";
}
} // namespace small_gap
int main() {
    bounds::start_rounding();
    small_gap::run();
    bounds::check_rounding();
}
