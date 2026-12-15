// Prices on the fine cells C(n-1) < z <= Cn.
#include "Index.hpp"
#include "../bridge/Pulse.hpp"
#include "../bridge/Weights.hpp"
#include <numeric>

namespace layers {
using bounds::Big;
using movement::single;
using Arr = vector<I>;
using Table = vector<Pair>;
using Exact = vector<array<I, 2>>;
struct FSpec {
    int d, l, k;
    vector<pair<int, int>> v;
};
struct Family {
    Key key{};
    int coefficient = 1, s = 0, r = 0, high = 0;
    array<int, 3> weights{};
    vector<FSpec> sub;
    bool flagged() const {
        return key.role == Designated;
    }
    bool project() const {
        return flagged() || key.role == Odd;
    }
    void read(ifstream &f) {
        int n;
        f >> high >> n;
        assert(f && high >= 2 && high <= 8 && n > 0);
        for (int i = 0; i < n; i++) {
            auto &p = sub.emplace_back();
            int j;
            f >> p.d >> p.l >> p.k >> j;
            assert(f && p.d >= 2 && p.d <= high && p.k > 0 && j >= 0 && j <= 5);
            for (int i = 0; i < j; i++) {
                int x, y;
                f >> x >> y;
                p.v.emplace_back(x, y - 128);
            }
        }
    }
    void load(ifstream &f, int idx) {
        int tag;
        f >> tag >> key.role >> key.d >> key.e >> key.w >> coefficient >> s;
        assert(f && tag == idx && coefficient && s >= 1 && s <= 3 && 2 <= key.d && key.d <= 16 &&
               3 <= key.w && key.w <= 120);
        for (int i = 0; i < s; i++) {
            f >> weights[i];
            r += weights[i];
        }
        assert(r < key.w);
        if (key.role == Free)
            key.weight = weights;
        read(f);
    }
};
Family singleton;
const char *hist;
struct Kernel : Pulse {
    bool delayed = false;
    vector<int> values;
    map<int, pair<int, int>> cache;
    void prepare(const Family &g) {
        auto [role, D, e, w, weights] = g.key;
        int sign = g.coefficient > 0 ? 1 : -1;
        c = 2 * w;
        r = g.r;
        bool twice = role == Free || role == Inner || role == Designated;
        delayed = twice && 12 % gcd(w, D) != 0;
        bool sum = twice && !delayed;
        d = sum ? (12 % D ? lcm(w, D) : w) : D;
        // If the extra sum has drift, form the first kernel only.
        auto f = [D](int z) { return int(z >= D && z % D == 0); };
        values.resize(5 * d + 2 * w + 64);
        for (int i = 0; i < int(values.size()); i++) {
            int j = sum ? i - w : i;
            int a = f(j) - f(j - 1) - f(j - 12) + f(j - 13);
            if (role == Delta)
                a = f(j) - f(j - 1);
            if (role == Odd)
                a = f(j) - f(j - 6);
            values[i] = a * sign + (sum && i >= w ? values[i - w] : 0);
            int v = values[i] - (i >= d ? values[i - d] : 0);
            if (v)
                seed.emplace_back(i, v);
            peak = max(peak, -values[i]);
        }
        assert(!seed.empty() && peak >= 1 && seed.back().first <= 2 * d + w + 16);
    }
    int val(int i) const {
        int top = seed.back().first;
        return values[i < top ? i : top + (i - top) % d];
    }
    pair<int, int> summed(int w) {
        int top = seed.back().first;
        // Only the two constants are reduced. The drift denominator in
        // their application always uses the original stride.
        if (w >= top + d)
            w = top + d + (w - top) % d;
        if (cache.contains(w))
            return cache.at(w);
        int l = lcm(w, d), a = 0, b = 0;
        vector<int> v(top + 2 * l + 1);
        for (int j = w; j <= top + 2 * l; j++) {
            v[j] = v[j - w] + val(j - w);
            a = max(a, -v[j]);
            if (j >= l + top)
                b = max(b, v[j - l] - v[j]);
        }
        return cache[w] = {a, b};
    }
};
R uBound(I C, I n, const Family &g, bool useMany, int D) {
    // up to s=3, all independent. Pre-chosen last proper if flag
    int h = g.r;
    I x = n * C / (C - h);
    R y = useMany ? large(x, D, g.s) : tall(x, 1, g.s);
    if (g.s == 1)
        return y;
    for (int pos = 0; pos < g.s; pos++) {
        int r = g.weights[pos], s = g.s;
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
    const Family &g;
    Kernel ker;
    int B = 4096, factor = 1;
    vector<Arr> rows;
    map<int, Exact> known;
    explicit Job(const Family &group) : g(group) {}
    void open() {
        ker.prepare(g);
        if (g.s == 1) {
            factor = g.r;
            return;
        }
        B = g.s == 2 ? 1344 : 672;
        rows.resize(B + 1);
        ifstream f(hist, ios::binary);
        Big count = 0;
        int common = 0;
        for (int x : g.weights)
            common = gcd(common, x);
        for (int m = 0; m <= B; m++) {
            auto &v = rows[m];
            auto take = [&](const auto &list) {
                for (const auto &w : list) {
                    int len = accumulate(begin(w), end(w), 0) * m + 1;
                    bool ok = int(size(w)) == g.s;
                    for (int i = 0; ok && i < g.s; i++)
                        if (w[i] * common != g.weights[i])
                            ok = false;
                    if (ok) {
                        assert(v.empty());
                        factor = common;
                        v.resize(len);
                        checkpoint::get(f, v.data(), v.size());
                    } else
                        f.seekg(I(len) * sizeof(I), ios::cur);
                    assert(f);
                }
            };
            take(histograms::pairs);
            if (m <= 672)
                take(histograms::triples);
            assert(int(v.size()) == g.r / common * m + 1 && v[0] == single[m][0] &&
                   v.back() == v[0]);
            for (auto a : v) {
                assert(a >= 0);
                count += a;
            }
        }
        assert(count < (Big(1) << 62));
    }
    // Only compute as far as needed by the exact cells.
    const Exact &exact(int c, int end) {
        assert(c > ker.r && !(c & 1));
        int stop = min(end, ((B + 1) * (c - ker.r) - 1) / c);
        auto &u = known[c];
        if ((int)u.size() > stop)
            return u;
        u.assign(stop + 1, {});
        int L = c * stop;
        vector<I> x(L + 1);
        Big total = 0;
        for (int m = 0; m <= L / (c - ker.r); m++) {
            const auto &v = g.s == 1 ? single[m] : rows[m];
            for (int j = max(0, (c * m - L + factor - 1) / factor); j < (int)v.size(); j++) {
                total += v[j];
                assert(total < (Big(1) << 62));
                x[c * m - factor * j] += v[j];
            }
        }
        array<I, 2> best{};
        for (int i = 0; i <= L; i++) {
            if (i >= ker.d)
                x[i] += x[i - ker.d];
            Big y = 0;
            for (auto [u, v] : ker.seed)
                if (i >= u)
                    y -= Big(x[i - u]) * v;
            assert(y < INT64_MAX && y > INT64_MIN);
            best[i % 2] = max(best[i % 2], I(y));
            if (i % c == 0) {
                u[i / c] = best;
                best.fill(INT64_MIN);
            }
        }
        return u;
    }

    struct Costed {
        int inner, w, a, z[6], n, m, k;
        R drift;
    };
    vector<Costed> init(int a) {
        vector<Costed> r;
        for (auto &x : g.sub) {
            int w = x.d * a - x.l;
            auto &y = r.emplace_back();
            y.inner = x.d;
            y.w = w;
            y.a = a + w - g.r;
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

    // Direct bound and a bound that always expands step two first.
    Pair forced(I a, I n, const vector<Costed> &v) {
        R direct = ker.peak * uBound(a, n, g, false, 0);
        Cost z(a * n, 2048);
        R cost[11] = {};
        for (auto &r : v) {
            R x = r.k * r.m * z.Mark(r.a, r.n, r.z, 0, 4);
            R u = r.drift ? r.k * r.drift * z.Mark(r.a, r.n, r.z, 1, 4) : 0;
            cost[r.inner] += x + u;
        }
        R bound = numeric_limits<R>::infinity(), sum = 0;
        for (int d = 2; d <= g.high; d++) {
            sum += cost[d];
            bound = min(bound, sum + ker.peak * uBound(a, n, g, true, d + 1));
        }
        return {direct, bound};
    }

    // On step two replace part of the price on absolute counts by a direct sum.
    Table savings(int c, int col, int stop) {
        int P = 768;
        int r = col == 0 ? 3 : 5;
        const int U = 4 * P + 1;
        int V = r * P + 1;
        std::ifstream f("axes.bin", ios::binary);
        if (col >= 1)
            f.seekg(I(U) * (3 * P + 1) * 8, ios::cur);
        assert(col == 0 || col == 1);
        vector<I> b(V);
        vector<Big> x(c * stop + 1), y = x;
        for (int i = 0; i < U; i++) {
            checkpoint::get(f, b.data(), V);
            for (int t = 0; t < V; t++)
                if (b[t]) {
                    int z = c * i - t;
                    assert(z >= 0);
                    if (z <= c * stop)
                        x[z] += b[t];
                }
        }
        auto [m, num] = ker.summed(2 * c);
        Big all = 0, l = 0, best[2] = {};
        Table saving(stop + 1);
        for (int j = 0; j <= c * stop; j++) {
            l += all;
            all += x[j];
            if (j >= ker.d)
                x[j] += x[j - ker.d];
            if (j >= 2 * c)
                y[j] = y[j - 2 * c];
            for (auto [a, t] : ker.seed)
                if (j >= 2 * c + a)
                    y[j] -= t * x[j - 2 * c - a];
            if (!j)
                continue;
            int k = j % 2;
            if (j % c == 1 || j % c == 2 || (c == 2 && j % 2 == 0))
                best[k] = y[j];
            else
                best[k] = max(best[k], y[j]);
            if (j % c == 0) {
                for (int p = 0; p <= 1; p++) {
                    Big sum = (m * all - best[p]) * lcm(ker.d, 2 * c) + l * num;
                    assert(sum >= 0);
                    saving[j / c][p] = -(-checkpoint::lower(sum) / lcm(ker.d, 2 * c));
                }
            }
        }
        return saving;
    }

    Table calculate(int start, int top, int depth = 6) {
        Table a(top + 1), y = a;
        Job child(singleton);
        child.ker = ker;
        child.ker.r = 1;
        int r = g.r;
        for (int p = depth; p >= 0; p--) {
            int C = start << p;
            int stop = (top + (1 << p) - 1) >> p;
            if (p && 2 * stop * (C / 2) / (C / 2 - r) <= B)
                continue;
            const auto &e = exact(C, stop);
            Table proper, sav;
            int den = C - g.weights[g.s - 1];
            if (stop * C / (C - r) > B && p < depth) {
                if (g.flagged()) {
                    proper = child.calculate(den, (C * stop + den - 1) / den);
                }
                if (g.project())
                    sav = savings(C, int(g.r == 5), stop);
            }
            int masks = 1 << (g.s - int(g.flagged()));
            Pair u{}, h{};
            vector<Costed> v;
            int tag = -1;
            for (int n = 1; n <= stop; n++) {
                int x = n * C / (C - r);
                for (int k = 0; k <= 1; k++)
                    u[k] += a[n / 2][k];
                if (x <= B) {
                    for (int k = 0; k <= 1; k++)
                        y[n][k] = e[n][k];
                    continue;
                }
                R direct = ker.peak * tall(x, 0, g.s);
                if (p == depth) {
                    y[n].fill(direct);
                    continue;
                }
                int j = (at(n) + 1) / 2 * 2;
                if (j != tag) {
                    if (v.empty())
                        v = init(C);
                    h = forced(C, grid[j], v);
                    tag = j;
                }
                Pair designated{};
                if (g.flagged()) {
                    int lo = ((n - 1) * C) / den + 1, hi = (n * C + den - 1) / den;
                    designated = proper.at(lo);
                    for (int b = lo + 1; b <= hi; b++)
                        for (int k = 0; k <= 1; k++)
                            designated[k] = max(designated[k], proper.at(b)[k]);
                    if (!p && g.key.d == 2 && C * n <= Max) {
                        static vector<array<R, 12>> one;
                        if (one.empty())
                            checkpoint::load("single.bin", one, last + 1);
                        for (int k = 0; k <= 1; k++)
                            designated[k] = min(designated[k], one.at(at(C * n))[k]);
                    }
                }
                R free = g.flagged() ? 0 : ker.peak;
                for (int m = 1; m < masks; m++) {
                    int l = 0;
                    for (int j = 0; j < g.s; j++)
                        if (m >> j & 1)
                            l += g.weights[j];
                    auto [k, num] = ker.summed(C - l);
                    int A = 2 * C - l - r;
                    int w = g.s - popcount((unsigned)m);
                    free += k * tall(n * C / A, 0, w);
                    if (num) {
                        R z = 0;
                        Cost b(I(n) * C);
                        for (int s = 0; s <= w; s++)
                            z += P[w][s] * b.M(A, s, 1);
                        free += num * z / lcm(ker.d, C - l);
                    }
                }
                for (int k = 0; k <= 1; k++) {
                    R forced = min(h[0], h[1] - (sav.empty() ? 0 : sav[n][k]));
                    y[n][k] = min(direct, u[k] + free + forced + designated[k]);
                }
            }
            swap(y, a);
        }
        return a;
    }

    vector<Pair> price() {
        open();
        int w = g.key.w;
        int limit = g.key.role == Delta ? (Max + 2) / 3 : g.key.role == Odd ? Max / 2 : Max;
        int top = (limit + 2 * w - 1) / (2 * w);
        auto a = calculate(2 * w, top);
        Pair profile{}, best{};
        vector<Pair> out(last + 1);
        int mi = 0;
        for (int j = 1, z = 1; j <= last; j++) {
            int stop = min<int>(limit, grid[j]);
            for (; z <= stop; z++) {
                int n = (z + 2 * w - 1) / (2 * w);
                Pair y = a[n];
                if (ker.delayed) {
                    int m = (z - 1) / w;
                    if (m > mi) {
                        assert(m == mi + 1);
                        mi = m;
                        for (int k = 0; k <= 1; k++)
                            profile[k] += a[(m + 1) / 2][(m * w + k) % 2];
                    }
                    for (int k = 0; k <= 1; k++)
                        y[k] = profile[((m + 1) * w + k) % 2];
                }
                for (int k = 0; k <= 1; k++)
                    best[k] = max(best[k], y[k]);
            }
            out[j] = best;
        }
        return out;
    }
};
void solve(const char *file, int low, int high) {
    prep();
    movement::read(file);
    ifstream f("layers.txt");
    int n;
    f >> n;
    assert(f && n > 0);
    vector<Family> jobs(n);
    for (int i = 0; i < n; i++)
        jobs[i].load(f, i);
    singleton.r = 1;
    singleton.s = 1;
    singleton.weights[0] = 1;
    singleton.read(f);
    f >> ws;
    assert(f.eof());
    Index result;
    for (int i = 0; i < n; i++) {
        const auto &g = jobs[i];
        if (g.key.role < low || g.key.role > high)
            continue;
        Job job(g);
        auto a = job.price();
        auto &v = result.rows[g.key];
        v.resize(last + 1);
        for (int j = 1; j <= last; j++)
            for (int k = 0; k <= 1; k++)
                v[j][k] += abs(g.coefficient) * a[j][k];
        cout << i << " " << g.key.role << " " << g.key.d << " " << g.key.w << " " << g.key.e;
        for (int j = 13; j <= 18; j++) {
            int n = 1 << j;
            int m = g.key.role == Delta ? (n + 2) / 3 : g.key.role == Odd ? n / 2 : n;
            cout << " " << a[at(m)][0] / counts::phi(n / 8).lo;
        }
        cout << endl;
        bounds::check_rounding();
    }
    for (int role = low; role <= high; role++) {
        Index tmp;
        for (auto &[key, v] : result.rows)
            if (key.role == role)
                tmp.rows.emplace(key, move(v));
        assert(!tmp.rows.empty());
        tmp.write("layer" + to_string(role) + ".bin");
    }
}
} // namespace layers
int main(int argc, char **argv) {
    assert(argc == 5);
    bounds::start_rounding();
    layers::hist = argv[2];
    layers::solve(argv[1], std::stoi(argv[3]), std::stoi(argv[4]));
    bounds::check_rounding();
}
