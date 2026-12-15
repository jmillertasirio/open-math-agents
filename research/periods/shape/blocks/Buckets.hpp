// Histograms for independent marks, recording an exact residue and a
// sum of rounded exponents. Arithmetic in the histogram is modulo 2^64.
#pragma once
#include "MarkDAG.hpp"
#include <bit>
#include <climits>
#include <fstream>
#include <memory>
#include <string>
namespace blocks {
using namespace arcs;
using Z = uint64_t;
using U = __uint128_t;
using I = int64_t;
constexpr int sizeLimit = 6;
template <int S> struct Shape {
    static constexpr int masks = 1 << S, F = masks - 1;
    using Vec = array<int, masks>;
    int d, B, C, L, K, n;
    array<int, S> a;
    Vec g, period;
    vector<Vec> indices;
    vector<int> powers, shifts;
    struct Layout {
        Vec length;
        Vec start;
        int m, total;
    };
    Shape(int k, int c, int mod, int bucket, array<int, S> marks, const vector<Node> &rows)
        : d(mod), B(bucket), C(c), K(k), a(marks) {
        static_assert(S >= 1 && S <= sizeLimit);
        L = C - accumulate(a.begin(), a.end(), 0);
        n = K / L;
        assert(d >= 2 && d <= 256 && B >= 1 && B <= 16384 && *min_element(a.begin(), a.end()) > 0 &&
               C > 0 && C <= 1024 && L * 2 > C);
        assert(n >= 1 && n <= 2048);
        assert(K <= 65536);
        g[0] = d;
        period[0] = 1;
        for (int j = 1; j < masks; j++) {
            int h = j & (j - 1);
            g[j] = gcd(g[h], a[countr_zero(unsigned(j))]);
            period[j] = d / g[j];
        }
        indices.resize(n + 1);
        for (int i = 0; i <= n; i++) {
            auto &v = indices[i];
            for (int j = 1; j < masks; j++) {
                int u = countr_zero(unsigned(j));
                v[j] = v[j & (j - 1)] + (i * a[u]) / B;
            }
        }
        powers.push_back(1);
        shifts.push_back(0);
        for (unsigned i = 1; i < rows.size(); i++) {
            auto &r = rows[i];
            powers.push_back(2 * powers[r.tail]);
            shifts.push_back(shifts[r.tail] + r.a * powers[r.tail]);
        }
    }
    void layout(int m, int id, Layout &p, bool all = false) const {
        p.m = m;
        p.total = 0;
        int u = powers[id] * m - shifts[id];
        assert(m <= u && u <= n);
        int h = (K - L * u) / B + S;
        for (int j = 0; j < masks; j++) {
            int hi = indices[m][j];
            int t = all ? hi : min(hi, h - indices[u][j] + hi);
            p.length[j] = max(0, t + 1);
            p.start[j] = p.total;
            p.total += period[j] * p.length[j];
        }
        assert(0 < p.total && p.total < (1 << 25));
    }
};
struct Packed {
    unique_ptr<uint8_t[]> p;
    uint32_t length = 0;
    int w = 0;
    size_t store(const Z *v, int n) {
        Z y = 0;
        for (int i = 0; i < n; i++)
            y |= v[i];
        length = n;
        w = y <= UINT8_MAX ? 1 : y <= UINT16_MAX ? 2 : y <= UINT32_MAX ? 4 : 8;
        size_t bytes = size_t(n) * w;
        p = make_unique_for_overwrite<uint8_t[]>(bytes);
        auto save = [&]<class T>() {
            auto *dst = reinterpret_cast<T *>(p.get());
            for (int j = 0; j < n; j++)
                dst[j] = T(v[j]);
        };
        switch (w) {
        case 1:
            save.template operator()<uint8_t>();
            break;
        case 2:
            save.template operator()<uint16_t>();
            break;
        case 4:
            save.template operator()<uint32_t>();
            break;
        default:
            save.template operator()<Z>();
        }
        return bytes;
    }
};
template <int S> struct Work {
    using H = Shape<S>;
    using Layout = typename H::Layout;
    const H &s;
    vector<Z> sum, temp;
    Layout to{};
    int next[limit + 1];
    Work(const H &h) : s(h) {}
    void reset(int m, int id, bool all = false) {
        s.layout(m, id, to, all);
        sum.assign(to.total, 0);
        if (int(temp.size()) < to.total)
            temp.resize(to.total);
    }
    template <class T, bool put> void merge(const T *from, const Layout &l, bool plus) {
        int m = l.m;
        if (!put)
            fill_n(temp.data(), to.total, 0);
        for (int q = 0; q < H::masks; q++) {
            if (!to.length[q])
                continue;
            int shift = s.indices[to.m][q] - s.indices[m][q];
            int k = to.length[q] - shift;
            if (k <= 0)
                continue;
            int count = min(l.length[q], k) * s.period[q];
            // If there are fewer child bins than requested, all larger
            // displacements must be outside the possible range.
            assert(count == min(k, s.indices[m][q] + 1) * s.period[q]);
            int j = to.start[q] + s.period[q] * shift;
            const T *x = from + l.start[q];
            Z *y = (put ? sum : temp).data() + j;
            if constexpr (put) {
                if (plus)
                    for (int i = 0; i < count; i++)
                        y[i] += x[i];
                else
                    for (int i = 0; i < count; i++)
                        y[i] -= x[i];
            } else
                for (int i = 0; i < count; i++)
                    y[i] = x[i];
        }
    }
    // Extend by a disjoint set of explicitly known borders.
    void extend(Z *p, const int *a, int cnt) {
        for (int r = 0; r < S; r++) {
            int flag = 1 << r, V = s.a[r];
            for (int mask = flag; mask < H::masks; mask++)
                if ((mask & flag) && to.length[mask]) {
                    int rem = mask - flag, len = to.length[rem], hi = to.length[mask],
                        g = s.g[mask], P = s.period[mask];
                    assert(len > 0);
                    const Z *src = p + to.start[rem];
                    Z *dst = p + to.start[mask];
                    int step = s.g[rem] / g, n = s.period[rem];
                    int maximum = V * to.m / s.B;
                    for (int i = 0; i < cnt; i++) {
                        int y = V * a[i], off = maximum - y / s.B;
                        if (off >= hi)
                            continue;
                        int z = y / g % P, t = min(len, hi - off);
                        if (step == 1) {
                            for (int j = 0; j < t; j++) {
                                auto *x = src + j * n;
                                auto *f = dst + (off + j) * P;
                                for (int u = 0; u < n - z; u++)
                                    f[z + u] += x[u];
                                for (int u = n - z; u < n; u++)
                                    f[u - (n - z)] += x[u];
                            }
                        } else if (n == 1) {
                            for (int j = 0; j < t; j++)
                                dst[(off + j) * P + z] += src[j];
                        } else {
                            int split = (P - z + step - 1) / step;
                            for (int j = 0; j < t; j++) {
                                auto *x = src + j * n;
                                auto *f = dst + (off + j) * P;
                                for (int u = 0; u < split; u++)
                                    f[z + step * u] += x[u];
                                for (int u = split; u < n; u++)
                                    f[z + step * u - P] += x[u];
                            }
                        }
                    }
                }
        }
    }
    void push(int m, int id, const Packed &v, const Graph::Stack &z, int h, bool pos) {
        int cnt = 0;
        // The full border is added in one pass after summation.
        for (int l = 0; l < h; l++)
            for (int r = z[l].m; r > z[l].start; r -= z[l].p)
                if (r != to.m)
                    next[cnt++] = r;
        Layout l;
        s.layout(m, id, l);
        assert(v.p && v.length == unsigned(l.total));
        auto send = [&]<class T>() {
            auto *q = reinterpret_cast<const T *>(v.p.get());
            if (!cnt)
                merge<T, true>(q, l, pos);
            else
                merge<T, false>(q, l, pos);
        };
        switch (v.w) {
        case 1:
            send.template operator()<uint8_t>();
            break;
        case 2:
            send.template operator()<uint16_t>();
            break;
        case 4:
            send.template operator()<uint32_t>();
            break;
        default:
            send.template operator()<Z>();
        }
        if (cnt) {
            extend(temp.data(), next, cnt);
            if (pos)
                for (int i = 0; i < to.total; i++)
                    sum[i] += temp[i];
            else
                for (int i = 0; i < to.total; i++)
                    sum[i] -= temp[i];
        }
    }
    void finish() {
        extend(sum.data(), &to.m, 1);
    }
};
template <int S> struct Calc : Graph {
    using H = Shape<S>;
    using Lay = typename H::Layout;
    H u;
    vector<vector<Packed>> table;
    using Row = vector<Z>;
    vector<Row> constant;
    Packed &node(int m, int j) {
        auto h = m - 2 * rows[j].a - 1;
        assert(0 <= h && h < int(table[j].size()));
        return table[j][h];
    }
    Calc(int K, int c, int d, int b, array<int, S> a)
        : Graph(K / (c - accumulate(a.begin(), a.end(), 0))), u(K, c, d, b, a, rows),
          table(rows.size()), constant(N + 1) {
        for (Id j = 0; j < Id(rows.size()); j++)
            table[j].resize(rows[j].max_n - 2 * rows[j].a);
        Work<S> w(u);
        for (int i = 0; i <= N; i++) {
            auto l = w.to;
            w.reset(i, 0, true);
            if (i)
                w.template merge<Z, true>(constant[i - 1].data(), l, true);
            else
                w.sum[0] = 1;
            w.finish();
            constant[i] = w.sum;
        }
    }
    void run() {
        vector<Work<S>> work;
        for (int i = 0; i < omp_get_max_threads(); i++)
            work.emplace_back(u);
        double t = omp_get_wtime();
        uint64_t bulk = 0;
        for (int l = 1; l <= N;) {
            int hi = min(3 * l / 2, N);
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : bulk)
            for (Id h = 0; h < Id(rows.size()); h++) {
                auto &r = rows[h];
                Work<S> &w = work[omp_get_thread_num()];
                int start = max(l, 2 * r.a + 1), end = min(r.max_n, hi);
                if (start > end)
                    continue;
                Row prefix;
                Lay last{};
                int first = r.a;
                for (int m = start; m <= end; m++) {
                    w.reset(m, h);
                    auto add = [&](int z, Id child, const Stack &a, int k, bool pos) {
                        w.push(z, child, node(z, child), a, k, pos);
                    };
                    if (m > 1) {
                        if (!prefix.empty())
                            w.template merge<Z, true>(prefix.data(), last, true);
                        for (int j = first; 2 * j < m; j++) {
                            Lay p;
                            u.layout(j, 0, p, true);
                            w.template merge<Z, true>(constant[j].data(), p, true);
                            free_child(j, h, add);
                        }
                        first = (m + 1) / 2;
                        if (m < end) {
                            prefix = w.sum;
                            last = w.to;
                        }
                        forced(m, h, add);
                        w.finish();
                    }
                    bulk += node(m, h).store(w.sum.data(), w.to.total);
                }
            }
            cerr << hi << "  " << bulk * 1.e-6 << " MB, " << omp_get_wtime() - t << " sec" << endl;
            l = hi + 1;
        }
    }
    template <class Add> void output(Add add) {
        Work<S> w(u);
        for (int m = 0; m <= N; m++) {
            w.reset(m, 0);
            Lay full;
            u.layout(m, 0, full, true);
            w.template merge<Z, true>(constant[m].data(), full, true);
            if (m > 0) {
                Stack t{};
                w.push(m, 0, node(m, 0), t, 0, true);
            }
            constexpr int F = H::F;
            int per = u.period[F];
            for (int j = 0; j < w.to.length[F]; j++) {
                int group = u.indices[m][F] - j;
                for (int i = 0; i < per; i++) {
                    Z val = w.sum[w.to.start[F] + per * j + i];
                    if (val)
                        add(m, group, i * u.g[F], val);
                }
            }
        }
    }
};
} // namespace blocks
