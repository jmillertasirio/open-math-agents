// Lower bounds for both cumulative signs. The auxiliary cutoffs are real.
#include "Tables.hpp"
#include "../discrete/Moments.hpp"
#include "../discrete/Signs.hpp"
#include <map>
#include <numeric>

namespace auxiliary {
using namespace bounds;
using std::cout;
using std::endl;
using std::ifstream;
constexpr int depth = 8, top = 1 << 21;
struct Mark {
    I a, s;
};
struct Atom {
    Exact base[2]{}, loss[2]{};
    Signs v{}, sum{};
};
struct Task {
    I c, p, r, w;
    // r >0 for pair, weights r : 1, scale p. Single has sign multiplier w.
    int limit;
    int deeper, small[2], split[3];
    vector<Atom> data;
    I weight() const {
        return p * (r + 1);
    }
    void init(I c0, I p0, I r0, I w0) {
        I d = std::gcd(c0, p0);
        c = c0 / d;
        p = p0 / d;
        r = r0;
        w = w0;
        assert(0 < p && weight() < c && c <= (1 << 24) && (!r || (2 <= r && r <= 4 && w == 1)));
        limit = r ? 1024 : Base / 2;
        data.resize(grid.size());
        deeper = -1;
        small[0] = small[1] = -1;
        split[0] = split[1] = split[2] = -1;
    }
    void add(int m, int v, const Mark &t, int g) {
        if (!t.a)
            return;
        I y = m - p * v / c;
        int i = steps::lookup(y);
        auto &u = data[i];
        Big z = r ? t.s : t.s + Big(w) * (1 - 2 * (v % 2)) * t.a;
        u.base[g][0] += z;
        u.base[g][1] += t.a - z;
        if ((m - grid[i]) * c < p * v) {
            u.loss[g][0] += min(Big(0), z);
            u.loss[g][1] += min(Big(0), t.a - z);
        }
    }
};
std::map<std::array<I, 4>, int> directory;
std::vector<Task> jobs;
int call(I c, I p, I r, int w, int l = depth, bool split = false) {
    I d = std::gcd(c, p);
    c /= d;
    p /= d;
    std::array<I, 4> key{c, p, r, w};
    if (directory.count(key))
        return directory.at(key);
    int j = jobs.size();
    directory[key] = j;
    jobs.emplace_back().init(c, p, r, w);
    if (l > 0) {
        int k = call(2 * c, p, r, w, l - 1, false);
        jobs[j].deeper = k;
        if (r) {
            int a = call(2 * (c - r * p), p, 0, 1, 3);
            int b = call(2 * (c - p), r * p, 0, 1, 3);
            jobs[j].small[0] = a;
            jobs[j].small[1] = b;
        }
    }
    if (split) {
        int a = call(4, 1, 0, 2);
        int b = call(2 * (2 * c - p), c, 0, 1);
        int v = call(4 * c, p, c / p, 1);
        jobs[j].split[0] = a;
        jobs[j].split[1] = b;
        jobs[j].split[2] = v;
    }
    return j;
}
struct Acc {
    R many = 0;
    std::array<R, 3> m3{};
};
vector<Acc> rem;
int shape[3];
int ix(I n) {
    return pos(n + 1) - 1;
}
void marks(const char *file) {
    shape[0] = call(4, 1, 0, 1, depth, true);
    shape[1] = call(3, 1, 0, 1, depth, true);
    shape[2] = call(8, 1, 2, 1, depth, false);
    std::cerr << jobs.size() << " signed cutoff functions\n";
    vector<Task *> single, pair[5];
    for (auto &q : jobs) {
        if (q.r)
            pair[q.r].push_back(&q);
        else
            single.push_back(&q);
    }
    ifstream f(file);
    vector<Mark> a(Base / 2 + 1);
    vector<vector<Mark>> keep;
    for (I m = 0; m <= Base / 2; m++) {
        I t;
        f >> t;
        assert(m == t);
        keep.emplace_back(m + 1);
        if (m & 1)
            for (int i = 0; i <= m / 2; i++) {
                a[i].a += keep[m / 2][i].a;
                a[i].s += keep[m / 2][i].s;
            }
        for (int v = 0; v <= m; v++) {
            auto &z = keep.back()[v];
            f >> z.a >> z.s;
            assert(f);
            Mark u = a[v == m ? 0 : v];
            Mark h{z.a - u.a, z.s - u.s - (1 - 2 * (m % 2)) * u.a};
            assert(h.a >= 0);
            for (auto *q : single) {
                q->add(m, v, z, 0);
                q->add(m, v, h, 1);
            }
        }
    }
    ifstream g("signed.bin", std::ios::binary);
    for (int m = 0; m <= 1024; m++) {
        for (int r = 2; r <= 4; r++) {
            vector<Mark> z((r + 1) * m + 1);
            for (int h = 0; h <= 1; h++) {
                g.read((char *)z.data(), sizeof(Mark) * z.size());
                assert(g);
                for (auto *q : pair[r])
                    for (int i = 0; i < (int)z.size(); i++)
                        q->add(m, i, z[i], h);
            }
        }
    }
    for (auto &q : jobs)
        for (int i = 1; i < (int)grid.size(); i++)
            for (int g = 0; g < 2; g++)
                for (int j = 0; j < 2; j++) {
                    q.data[i].base[g][j] += q.data[i - 1].base[g][j];
                }
    assert(g.peek() == std::char_traits<char>::eof());
    checkpoint::load("tight.bin", steps::result, counts::levels + 1);
    rem.resize(grid.size());
    for (int i = 0; i < (int)grid.size(); i++) {
        assert(steps::lookup(grid[i]) == i);
        const auto &table = steps::result[i];
        static_assert(steps::cut[1] == 3 && steps::cut[7] == 9);
        for (int s = 0; s < 3; s++)
            rem[i].m3[s] = table.H[1][s];
        rem[i].many = table.H[7][1];
    }
}
Mass wild(I n, const Task &q, bool all) {
    Mass x{};
    const int parts = q.r ? 6 : 20;
    for (int r = 0; r <= Age; r++) {
        struct Rat {
            I v, b;
            int atom;
        };
        Rat l[40];
        int h = 0;
        for (int k = 0; k <= r; k++)
            l[h++] = {2, fib[k], 0};
        for (int k = 0; k < parts; k++)
            l[h++] = {2 * (parts - k), fib[r] * parts, 1};
        for (int i = 0; i < h; i++)
            for (int j = 0; j < (q.r ? h : 1); j++) {
                auto [a, b, atom] = l[i];
                if (q.r) {
                    auto [t, u, s] = l[j];
                    a = q.r * a * u + t * b;
                    b *= u;
                    atom += s;
                }
                I m = n * b * q.c / (b * q.c - a * q.p);
                if (m <= q.limit)
                    continue;
                auto &v = rows[pos(m)];
                auto &f = r ? v.switches[r] : v.tag[0];
                auto y = f[min(1, atom)];
                if (all && r)
                    y.add(v.free[r][min(1, atom)]);
                if (atom == 2) {
                    y.add(f[2], 2);
                    if (all && r)
                        y.add(v.free[r][2], 2);
                }
                y.step(q.w - .5L + (q.r ? 1 : 0));
                x.add(y, 1.L / (atom == 2 ? parts * parts : atom ? parts : 1));
            }
    }
    return x;
}
int complete = 0;
R integral(int tag, I lo, I hi, int j) {
    assert(0 <= tag && lo <= hi && pos(hi) <= complete);
    auto &v = jobs[tag];
    R y = std::numeric_limits<R>::max();
    for (int t = ix(lo), u = pos(hi); t <= u; t++)
        y = min(y, v.data[t].sum[j]);
    return y;
}
R more(I N, const Task &q) {
    I y = N * q.c / (q.c - q.p);
    const auto &v = rem[pos(y)].m3;
    R loss = 2 * v[0] + 4 * v[1] + 2 * v[2];

    R alt = 2 * v[0] + v[1];
    int g = 16;
    for (int i = 0; i < g; i++) {
        I m = N * q.c * g / (g * (q.c - q.p) + q.p * i);
        const auto &w = rem[pos(m)].m3;
        alt += (3 * w[1] + 2 * w[2]) / g;
    }
    return min(loss, alt);
}
R priceCount(I m, int s) {
    auto &v = rows[pos(m)].total;
    return s == 0 ? v[0].a : s == 1 ? v[0].a + v[1].a : v[0].a + 3 * v[1].a + 2 * v[2].a;
}
void prepare_lower(int i) {
    I m = grid[i], n = grid[i + 1];
    // Extend the lower primitive only through doubled points for already priced cells.
    while (complete + 1 < int(grid.size()) && grid[complete + 1] <= 2 * m) {
        int l = ix(grid[complete] / 2), u = ix((grid[complete + 1] - 1) / 2);
        assert(u < i);
        for (auto &q : jobs)
            for (int j = 0; j < 2; j++) {
                R slope = q.data[l].v[j];
                for (int h = l + 1; h <= u; h++)
                    slope = min(slope, q.data[h].v[j]);
                R step = times_lo(R(grid[complete + 1] - grid[complete]), slope);
                q.data[complete + 1].sum[j] = plus_lo(q.data[complete].sum[j], step);
            }
        ++complete;
    }
    for (auto &q : jobs) {
        auto &z = q.data[i], &p = q.data[i + 1];
        I c = q.c, r = q.r, a = q.p, w = q.weight();
        I high = (n * c) / (c - w);
        bool small = high <= q.limit;
        int g = !small && q.deeper >= 0;
        auto X = small ? Mass{} : wild(n, q, !g);
        for (int j = 0; j < 2; j++) {
            // Work with upper bounds on the negation to keep every sum rounded up.
            R loss = checkpoint::upper(-z.base[g][j] - p.loss[g][j]) + (j ? X.q : X.p);
            if (g) {
                if (q.split[0] >= 0) {
                    assert(!r && q.w == 1);
                    R e = priceCount(n * c / (3 * (c - a)), 1) -
                          integral(q.split[0], m * c / (2 * (c - a)), n * c / (2 * (c - a)), j);
                    e += 2 * priceCount(n * c / (3 * c - 2 * a), 1) -
                         integral(q.split[1], m * c / (2 * c - a), n * c / (2 * c - a), j);
                    e += priceCount(n * c / (3 * c - a), 2) - integral(q.split[2], m / 2, n / 2, j);
                    e += more(n, q) + j; // Empty forced list contributes -1 on the minus side.
                    loss = min(loss, e);
                }
                assert(ix(m * c / (c - w)) <= pos(2 * m));
                loss += (q.w + 1 + (r ? 1 : 0)) * priceCount(high / 2, 0) -
                        rows[ix(m * c / (c - w))].main[j];
                loss += priceCount(n * c / (2 * c - w), r ? 2 : 1) - integral(q.deeper, m, n, j);
                if (r) {
                    for (int k = 0; k < 2; k++) {
                        I b = k ? a : a * r;
                        loss += 2 * priceCount(n * c / (2 * c - b - w), 1) -
                                integral(q.small[k], m * c / (c - b), n * c / (c - b), j);
                    }
                }
            }
            z.v[j] = -loss;
        }
    }
}
struct Rule {
    int tail, r, f, z, mult;
    I t, n;
};
vector<Rule> test;
using Out = array<array<array<Mass, 4>, Age + 1>, 2>;
vector<Out> basis;
void make_rules(const char *file, int dmax) {
    basis.resize(rows.size());
    std::ifstream f(file);
    int c = 0;
    for (int d = 1; d <= dmax; d++)
        for (int s = 0; s <= 5; s++) {
            int n;
            f >> n;
            assert(f);
            if (!n)
                continue;
            assert(s <= 3);
            for (int u = 0; u < n; u++) {
                int b[4] = {};
                for (int i = 0; i < s; i++)
                    f >> b[i];
                if (d < 5)
                    continue;
                assert(f && std::accumulate(b, b + s, 0) <= d - 1 &&
                       std::all_of(b, b + s, [](int k) { return k > 0; }));
                c++;
                for (int j = 0; j <= 1; j++)
                    for (int r = int(j != 0); r <= Age; r++) {
                        int dep = min(3, r);
                        for (int bits = 0; bits < (1 << dep); bits++) {
                            int k = __builtin_popcount(bits);
                            if (k > s)
                                continue;
                            // when using truncated r, the remaining positions have h-dep choices.
                            I a = 1, t = d + 1;
                            int q = 0;
                            for (int i = 1; i <= dep; i++)
                                if (bits >> (i - 1) & 1) {
                                    int den = j ? fib[i - 1] : fib[i], z = den - (j ? 1 : 2);
                                    t = t * den + a * z * b[q++];
                                    a *= den;
                                }
                            for (; q < s; q++) {
                                int den = dep ? (j ? fib[dep - 1] : fib[dep]) : 1;
                                int z = dep ? den - (j ? 1 : 2) : 0;
                                t = t * den + a * z * b[q];
                                a *= den;
                            }
                            int m = 1;
                            for (int i = 0; i <= min(r - dep, s - k); i++) {
                                test.push_back({d, r, j, s - k - i, m, t, a});
                                m = m * (r - dep - i) / (i + 1);
                            }
                        }
                    }
            }
        }
    std::cerr << "rules " << c << " " << test.size() << std::endl;
}
void step_basis(int i) {
    if (!i)
        return;
    auto &u = basis[i];
    u = basis[i - 1];
    auto &v = rows[i];
    R delta = grid[i] - grid[i - 1];
    for (int f = 0; f <= 1; f++)
        for (int r = f; r <= Age; r++)
            for (int j = 0; j <= 3; j++) {
                auto &L = f ? v.free[r] : r ? v.switches[r] : v.tag[0];

                u[f][r][j].add(L[j], delta);
            }
}
Mass varcost(I n) {
    Mass q{};
    for (auto x : test) {
        I y = n * x.n / x.t;
        int l = pos(y);
        auto a = basis[l][x.f][x.r][x.z];
        a.step(x.tail - .5L);
        if (y * x.t < n * x.n) {
            const auto &r = rows[pos(y + 1)];
            auto b = (x.f ? r.free[x.r] : x.r ? r.switches[x.r] : r.tag[0])[x.z];
            b.step(x.tail - .5L);
            a.add(b, R(n * x.n - y * x.t) / x.t);
        }
        q.add(a, x.mult * R(x.t) / (x.n * x.tail));
    }
    return q;
}

Signs improvement{};
void adapt(int i) {
    I n = grid[i], m = grid[i - 1];
    auto &v = rows[i];
    auto r = varcost(n);
    R y = priceCount(n / 2, 0);
    for (int d = 2; d <= 3; d++)
        y += (d - 1) * priceCount(n / (d + 1), 1);
    y += priceCount(n / 5, 2) + priceCount(n / 5, 1);

    for (int j = 0; j < 2; j++) {
        R cost = y + rem[i].many + (j ? r.q : r.p);
        for (int d = 2; d <= 4; d++) {
            R f = integral(shape[d - 2], m / d, n / d, j);
            cost -= f;
        }
        v.cost[j] = min(v.cost[j], max(0.L, cost));
        improvement[j] = ratio_lo(max(0.L, -cost), v.ph.hi);
    }
}
} // namespace auxiliary
int main(int argc, char **argv) {
    using namespace auxiliary;
    assert(argc == 5);
    start_rounding();
    make_grid();
    int size = pos(top) + 1;
    grid.resize(size);
    rows.resize(size);
    data(argv[2]);
    height_data(argv[1]);
    marks(argv[3]);
    make_rules(argv[4], 8);
    int h = 0;
    cout << "left_exclusive\tright_inclusive\tplus_floor_1e6\tminus_floor_1e6\n";
    I endpoint = Base;
    Signs lowest{100, 100};
    for (int i = 0; i < size; i++) {
        auto &v = rows[i];
        auto n = v.n;
        propagate(i);
        primitives(i);
        cost(i);
        step_basis(i);
        while (2 * grid[h] <= n)
            prepare_lower(h++);
        if (n > Base)
            adapt(i);
        lower(i);
        if (n > Base)
            for (int j = 0; j < 2; j++)
                v.lower[j] = plus_lo(v.lower[j], improvement[j]);
        check_rounding();
        if (n <= Base)
            continue;
        for (int j = 0; j < 2; j++)
            lowest[j] = min(lowest[j], v.lower[j]);
        if (!(n & (n - 1))) {
            cout << endpoint << '\t' << n << '\t' << I(times_lo(lowest[0], 1e6L)) << '\t'
                 << I(times_lo(lowest[1], 1e6L)) << '\n';
            endpoint = n;
            lowest.fill(100);
        }
    }
}
