// Independent border placements and two additional sums of short kernels.
#include "Pulse.hpp"
#include "Multiple.hpp"
#include "Weights.hpp"

namespace multiple {
using namespace marker;
using bounds::Big;
using movement::single;
using Arr = vector<I>;
using Two = array<R, 2>;
using Table = vector<Two>;
using Exact = vector<array<I, 2>>;
constexpr int long_table = levels + 256;
struct FSpec {
    int d, l, k;
    vector<pair<int, int>> v;
};
struct Family {
    int idx, d, coefficient, s, weight, flag, high;
    int w[4]{};
    vector<FSpec> sub;
    void load(ifstream &f, int u) {
        f >> idx >> d >> coefficient >> s;
        assert(f && idx == u && coefficient && s >= 1 && s <= 3 && 4 <= d && d <= 14);
        weight = 0;
        for (int i = 0; i < s; i++) {
            f >> w[i];
            weight += w[i];
        }
        int n;
        f >> flag >> high >> n;
        assert(f && high >= 2 && high <= 8 && flag == (u == 18 || u == 19) && n > 0);
        for (int i = 0; i < n; i++) {
            auto &r = sub.emplace_back();
            int j;
            f >> r.d >> r.l >> r.k >> j;
            assert(f && r.d >= 2 && r.d <= high && r.k > 0 && j >= 0 && j <= 5);
            for (int i = 0; i < j; i++) {
                int p, q;
                f >> p >> q;
                r.v.emplace_back(p, q - 128);
            }
        }
        assert(f);
    }
};
Family families[22];
const char *hist;
constexpr int sparse = 2, full = 4;
R uBound(I C, I n, Family &g, bool useMany, int D) {
    // up to s=3, all independent. Pre-chosen last proper if flag
    int h = g.weight;
    I x = n * C / (C - h);
    R y = useMany ? large(x, D, g.s) : tall(x, 1, g.s);
    if (g.s == 1)
        return y;
    for (int pos = 0; pos < g.s; pos++) {
        int r = g.w[pos], s = g.s;
        R z = 0;
        int K = 16;
        for (int j = 0; j < K; j++) {
            I m = n * C * K / ((C - h) * K + j * r);
            if (useMany)
                z += large(m, D, s) / K;
            else
                z += tall(m, 1, s) / K;
        }
        if (useMany)
            z += large(x, D, s - 1);
        else
            z += tall(x, 1, s - 1);
        y = min(z, y);
    }
    return y;
}
struct Job {
    Family *g;
    Pulse ker;
    int B;
    vector<Arr> rows;
    map<int, Exact> known;
    void open(int u) {
        g = &families[u];
        ker.c = 2 * g->d;
        ker.d = g->d;
        ker.r = g->weight;
        int h = ker.r, d = ker.d, sign = g->coefficient > 0 ? 1 : -1;
        if (u == 18 || u == 19) {
            int x = u == 18 ? 2 : 4;
            for (int i = x; i <= 12; i += x) {
                ker.seed.emplace_back(d + i, 1);
                ker.seed.emplace_back(d + i + 1, -1);
            }
        } else if (u == 20)
            ker.seed = {{4, 1}, {10, -1}};
        else
            ker.seed = {{d, sign}, {d + 1, -sign}, {d + 12, -sign}, {d + 13, sign}};
        for (int i = 0; i < 60; i++)
            ker.peak = max(ker.peak, -ker.get(i));
        assert(ker.peak && h < ker.c);
        B = g->s == 1 ? 4096 : g->s == 2 ? 1344 : 672;
        if (g->s == 1)
            return;
        rows.resize(B + 1);
        ifstream f(hist, ios::binary);
        Big count = 0;
        for (int m = 0; m <= B; m++) {
            auto &v = rows[m];
            auto take = [&](const auto &list) {
                for (const auto &w : list) {
                    int size = std::accumulate(begin(w), end(w), 0) * m + 1;
                    if (int(std::size(w)) == g->s && equal(begin(w), end(w), g->w)) {
                        assert(v.empty());
                        v.resize(size);
                        checkpoint::get(f, v.data(), v.size());
                    } else
                        f.seekg(I(size) * sizeof(I), ios::cur);
                    assert(f);
                }
            };
            take(histograms::pairs);
            if (m <= 672)
                take(histograms::triples);
            assert(int(v.size()) == h * m + 1 && v[0] == single[m][0] && v.back() == v[0]);
            for (auto a : v) {
                assert(a >= 0);
                count += a;
            }
        }
        assert(count < (Big(1) << 62));
    }
    int scale(I c) const {
        int m = ker.r * B + 64;
        int p = lcm(2, ker.d);
        return c < m ? int(c) : int(m + (c - m) % p);
    }
    const Exact &exact(I den) {
        int c = scale(den);
        assert(c > ker.r && !(c & 1));
        if (known.contains(c))
            return known.at(c);
        int L = c * B;
        vector<I> x(L + 1);
        for (int m = 0; m <= B; m++) {
            const auto &v = g->s == 1 ? single[m] : rows[m];
            int step = g->s == 1 ? ker.r : 1;
            I *z = x.data() + c * m;
            for (int j = 0; j < (int)v.size(); j++)
                z[-step * j] += v[j];
        }
        auto &r = known[c];
        r.resize(B + 1);
        array<I, 2> best{};
        for (int i = 0; i <= L; i++) {
            if (i >= ker.d)
                x[i] += x[i - ker.d];
            Big y = 0;
            for (auto [u, v] : ker.seed)
                if (i >= u)
                    y -= Big(x[i - u]) * v;
            assert(y <= INT64_MAX);
            if (y > best[i % 2])
                best[i % 2] = I(y);
            if (i % c == 0)
                r[i / c] = best;
        }
        return r;
    }
    struct Costed {
        int inner, w, a, z[6], n, m, k;
        R drift;
    };
    vector<Costed> init(int a) {
        vector<Costed> r;
        for (auto &x : g->sub) {
            int w = x.d * a - x.l;
            auto &y = r.emplace_back();
            y.inner = x.d;
            y.w = w;
            y.a = a + w - g->weight;
            y.n = x.v.size();
            assert(y.n < 6);
            for (int i = 0; i < y.n; i++) {
                auto [p, q] = x.v[i];
                y.z[i] = p * a + q;
                assert(y.z[i] > 0);
            }
            auto [m, t] = ker.summed(w);
            y.k = x.k;
            y.m = m;
            y.drift = R(t) / lcm(ker.d, w);
        }
        return r;
    }
    R forced(I a, I n, const vector<Costed> &v) {
        R y = ker.peak * uBound(a, n, *g, false, 0);
        if (v.empty())
            return y;
        Cost z(a * n, 1024);
        R cost[11] = {};
        for (auto &r : v) {
            R x = r.k * r.m * z.Mark(r.a, r.n, r.z, 0, full);
            R u = r.drift ? r.k * r.drift * z.Mark(r.a, r.n, r.z, 1, full) : 0;
            cost[r.inner] += x + u;
        }
        R val = y, sum = 0;
        for (int d = 2; d <= g->high; d++) {
            sum += cost[d];
            R big = ker.peak * uBound(a, n, *g, true, d + 1);
            val = min(val, sum + big);
        }
        return val;
    }

    map<int, Exact> cached;
    Table one(int a) {
        Job q;
        q.B = 4096;
        q.ker = ker;
        q.ker.r = 1;
        q.g = &families[21];
        q.known.swap(cached);
        assert(q.g->s == 1 && q.g->weight == 1);
        Table v(long_table + 1), y = v;
        for (int p = 12; p >= 0; p--) {
            I C = I(a) << p;
            auto [f, d] = ker.summed(C < 64 ? C - 1 : 127 + C % 8);
            assert(!d);
            auto z = p <= 4 ? q.init(C) : vector<Costed>{};
            const auto &cost = q.exact(C);
            Two u{};
            R h = 0;
            int tag = 0;
            for (int i = 0; i <= long_table; i++) {
                I n = grid[i], m = n * C / (C - 1);
                if (m > 4096 && p < 12) {
                    int j = min(long_table, ((i - 1) / 8 + 1) * 8);
                    if (j != tag) {
                        h = q.forced(C, grid[j], z);
                        tag = j;
                    }
                }
                for (int k = 0; k <= 1; k++) {
                    if (i)
                        u[k] += (n - grid[i - 1]) * v[at(n / 2)][k];
                    R w = ker.peak * tall(m, 0, 1);
                    if (m <= 4096)
                        w = cost[n][k];
                    else if (p < 12)
                        w = min(w, ker.peak + u[k] + f * raw(m / 2, 0, 0) + h);
                    y[i][k] = max(w, i ? y[i - 1][k] : R(0));
                }
            }
            swap(y, v);
        }
        q.known.swap(cached);
        return v;
    }
    Table run() {
        Table y(levels + 1), a = y;
        vector<Fine> fine(levels + 1);
        int t = ker.c, r = ker.r, d = ker.d;
        for (int p = depth; p >= 0; p--) {
            int C = t << p;
            const auto &e = exact(C);
            auto v = p <= 5 ? init(C) : vector<Costed>{};
            int stop = at(max<I>(1024, (1LL << 21) >> p));
            int den = C - g->w[g->s - 1];
            auto q = g->flag && grid[stop] * C / (C - r) > B ? one(den) : Table{};
            Two sum{};
            int masks = 1 << (g->s - g->flag);
            int tag = -1;
            R h = 0;
            for (int i = 0; i <= stop; i++) {
                I n = grid[i], x = n * C / (C - r);
                R f = 0;
                Two u{};
                if (x > B && p < depth) {
                    int j = min(stop, ((i - 1) / sparse + 1) * sparse);
                    if (j != tag) {
                        h = forced(C, grid[j], v);
                        tag = j;
                    }
                    if (g->flag)
                        u = q.at(at((C * n + den - 1) / den));
                    for (int m = 1; m < masks; m++) {
                        int l = 0;
                        for (int j = 0; j < g->s; j++)
                            if (m >> j & 1)
                                l += g->w[j];
                        auto [k, num] = ker.summed(C - l);
                        I M = n * C / (2 * C - l - r);
                        int w = g->s - popcount((unsigned)m);
                        R z = k * tall(M, 0, w);
                        if (num) {
                            R extra = 0;
                            Cost b(n * C);
                            for (int s = 0; s <= w; s++)
                                extra += P[w][s] * b.M(2 * C - l - r, s, 1);
                            z += num * extra / lcm(d, C - l);
                        }
                        f += z;
                    }
                }
                for (int k = 0; k <= 1; k++) {
                    if (i)
                        sum[k] += (n - grid[i - 1]) * a[at(n / 2)][k];
                    R price = ker.peak * tall(x, 0, g->s);
                    if (x <= B)
                        price = e[n][k];
                    else if (p < depth)
                        price = min(price, sum[k] + f + h + u[k] + (g->flag ? 0 : ker.peak));
                    y[i][k] = max(price, i ? y[i - 1][k] : R(0));
                }
                fine[i][p] = {max(y[i][0], y[i][1]), x <= B ? 0 : h, x <= B ? 0 : f};
            }
            swap(y, a);
        }
        if (g->idx == 3 || g->idx == 4)
            checkpoint::save(d == 7 ? "seven.bin" : "eight.bin", fine);
        return a;
    }
};
void solve(char **argv) {
    prep();
    movement::read(argv[1]);
    hist = argv[2];
    ifstream f(argv[3]);
    int n;
    f >> n;
    assert(n == 22);
    for (int i = 0; i < n; i++)
        families[i].load(f, i);
    f >> ws;
    assert(f.eof());
    vector<Costs> output(levels + 1);
    for (int i = 0; i < 21; i++) {
        Job job;
        job.open(i);
        const auto &g = families[i];
        int column = i == 18 ? old : i == 19 ? proper : i == 20 ? odd : g.d;
        auto a = job.run();
        for (int j = 0; j <= levels; j++)
            for (int k = 0; k <= 1; k++)
                output[j][column][k] += a[j][k] * abs(g.coefficient);
        cout << "job " << i << " column " << column << " at 262144";
        for (int k = 0; k <= 1; k++)
            cout << " " << a[at((262144 + 2 * g.d - 1) / (2 * g.d))][k] / counts::phi(32768).lo;
        cout << endl;
        bounds::check_rounding();
    }
    checkpoint::save("multiple.bin", output);
}
} // namespace multiple
int main(int argc, char **argv) {
    assert(argc == 4);
    bounds::start_rounding();
    multiple::solve(argv);
    bounds::check_rounding();
}
