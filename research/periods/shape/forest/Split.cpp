// Two consecutive progressions at steps seven and eight.
#include "../near/Index.hpp"
#define SHORT_RANGE
#include "../bridge/Subsets.hpp"
#include "../bridge/RunBounds.hpp"
#include <map>
namespace split {
using namespace subsets;
static_assert(D == 7 || D == 8 || D == 16 || D == 32);
constexpr bool power = D >= 16;
constexpr int small = power ? 8 : 16, cols = 48, degree = power ? Flags + 2 : 6,
              families = 2 * Age + 1;
constexpr int highN = power ? 65536 : 131072, lastP = power ? 0 : 2;
constexpr int minN = power ? 8192 : 1024, bins = power ? 32 : 128,
              points = 1 + (power ? 3 : 7) * bins;
using Costs = array<R, points>;
using Moment = array<R, degree + 1>;
using Group = array<Moment, families>;
using Grid = array<int, points>;
Grid grid;
Costs pricesByP[lastP + 1];
void initgrid() {
    int idx = 0;
    for (int base = minN; base < highN; base *= 2) {
        for (int i = 0; i < bins; i++)
            grid[idx++] = base + i * (base / bins);
    }
    grid[idx++] = highN;
    assert(idx == points);
}
struct Slot {
    int t;
    array<int, degree> coeff{};
};
struct Case {
    int e, f;
    vector<Slot> v;
};
struct Query {
    int a, w, r;
    array<int, degree> c;
    auto operator<=>(const Query &) const = default;
};
vector<Case> plans;
void read() {
    ifstream in("steps16");
    int e, f, j;
    while (in >> e >> f >> j) {
        assert(e >= 2 && e <= 16 && f >= 1 && f <= 4 && j >= 1 && j <= e);
        auto &q = plans.emplace_back();
        q.e = e;
        q.f = f;
        q.v.resize(j);
        for (auto &v : q.v) {
            in >> v.t;
            for (int i = 0; i < f; i++)
                in >> v.coeff[i];
            assert(in && v.t > 0 && v.t <= e &&
                   accumulate(v.coeff.begin(), v.coeff.end(), 0) == v.t - 1);
        }
        assert(q.v.back().t == e);
    }
    assert(in.eof() && plans.size() == 62);
}
using Keys = map<Query, int>;
Keys expand(int C, bool reserve) {
    assert(!reserve || (D == 8 && C == 16));
    Keys states;
    for (const auto &g : plans)
        if (g.e < small && !(reserve && g.e == 2)) {
            Query origin{};
            origin.w = g.e * C;
            origin.c = g.v.back().coeff;
            for (auto &l : origin.c)
                l *= C;
            auto run = [&](auto &&go, int mask, Query q) -> void {
                if (!mask) {
                    q.a = q.w + C - V[S - 1 - q.r];
                    assert(q.w >= g.e * (C - V[S - 1 - q.r]));
                    assert(accumulate(q.c.begin(), q.c.end(), 0) == q.w - C + V[S - 1 - q.r]);
                    assert(*min_element(q.c.begin(), q.c.end()) >= 0);
                    sort(q.c.begin(), q.c.end());
                    states[q]++;
                    return;
                }
                int x = mask & -mask;
                for (auto &v : g.v) {
                    auto h = q;
                    h.w -= V[x] * v.t;
                    for (int i = 0; i < g.f; i++)
                        h.c[i] -= V[x] * v.coeff[i];
                    go(go, mask - x, h);
                }
                q.r += x;
                go(go, mask - x, q);
            };
            run(run, S - 1, origin);
        }
    return states;
}
using Poly = array<array<R, cols + 1>, degree + 1>;
Poly convolve(int kind, const Query &a, int total) {
    int u = kind > Age, r = u ? kind - Age : kind;
    Poly p{};
    p[0][0] = 1;
    int h = 0;
    for (int c : a.c)
        if (c > 0) {
            Poly t{};
            auto add = [&](int k, int l, R coeff) {
                for (int i = 0; i <= h; i++)
                    for (int j = 0; j + k <= cols; j++)
                        t[i + l][j + k] += coeff * p[i][j];
            };
            add(0, 0, 1);
            int z = u ? 1 : 2;
            for (int i = 1; i <= r; i++) {
                int q = Fib[i - u];
                add((q - z) * c * cols / (q * total), 0, 1);
            }
            int q = Fib[r - u];
            int lo = (q - z) * c * cols, hi = q * c * cols, scale = q * total;
            for (int k = lo / scale; k * scale < hi; k++) {
                int len = min(hi, (k + 1) * scale) - max(lo, k * scale);
                add(k, 1, R(len) / (hi - lo));
            }
            ++h;
            p = t;
        }
    return p;
}
struct Price {
    int rem, a;
    auto operator<=>(const Price &) const = default;
};
using Prices = map<Price, Group>;
Prices compress(int C, bool reserve) {
    Prices result;
    for (auto &[s, mu] : expand(C, reserve)) {
        Query a = s;
        int r = a.r;

        R factor;
        if (12 % gcd(D, a.w) == 0) {
            factor = mu * sumcap(a.w);
            if (!factor)
                continue;
            for (int k = 1; k < S; k *= 2)
                if (k & r) {
                    auto it = find(a.c.begin(), a.c.end(), 0);
                    assert(it != a.c.end());
                    *it = V[k];
                }
            r = -1;
        } else
            factor = R(mu) / a.w;
        int sum = accumulate(a.c.begin(), a.c.end(), 0);
        int base = (a.a - V[a.r]) * cols;
        array<Group *, cols + 1> row;
        for (int k = 0; k <= cols; k++) {
            int v = base + k * sum;
            int scale = max(1, int(bit_floor(unsigned(v))) / 128);
            row[k] = &result[{r, (v / scale) * scale}];
        }
        for (int b = 0; b < families; b++) {
            auto poly = convolve(b, a, sum);
            for (int j = 0; j <= degree; j++)
                for (int k = 0; k <= cols; k++)
                    if (poly[j][k])
                        (*row[k])[b][j] += factor * poly[j][k];
        }
    }
    return result;
}
// Prefix sums and integrated prefix sums of the activation masses.
struct Sum {
    Group heights{}, integrals{};
};
vector<vector<Sum>> cum;
void census() {
    constexpr int stop = power ? 2048 : 8192;
    cum.resize(idx(stop) + 1);
    for (int i = 0; i <= idx(stop); i++) {
        auto &row = cum[i];
        row.resize(Size);
        for (int j = 0; j < Size; j++) {
            auto &z = row[j];
            for (int b = 0; b < families; b++) {
                const auto &h = t[i].kind[b].b[j];
                for (int k = 0; k <= degree; k++) {
                    R v = k <= t[i].dep + Flags - bits[j] ? weight(h, 0, k, 0) : -1;
                    z.heights[b][k] = v;
                    if (i && v >= 0) {
                        const auto &p = cum[i - 1][j];
                        int span = t[i].n - t[i - 1].n;
                        R base = span == 1 ? p.heights[b][k] : v;
                        assert(base >= 0);
                        z.integrals[b][k] = p.integrals[b][k] + span * base;
                    }
                }
            }
        }
    }
}
struct Coefficient {
    int family, k;
    R val;
};
Costs low(int C, bool reserve = false) {
    Costs out{};
    auto data = compress(C, reserve);
    cerr << "small groups " << data.size() << endl;
    for (auto &[key, q] : data) {
        auto [r, a] = key;
        vector<Coefficient> use;
        for (int b = 0; b < families; b++)
            for (int k = 0; k <= degree; k++)
                if (q[b][k])
                    use.push_back({b, k, q[b][k]});
        if (r < 0) {
            for (int h = 0; h < points; h++) {
                int j = idx(grid[h] * cols / a);
                const auto &z = cum.at(j)[0].heights;
                R y = 0;
                for (auto [b, k, v] : use) {
                    assert(z[b][k] >= 0);
                    y += v * z[b][k];
                }
                out[h] += y;
            }
        } else {
            for (int i = 0; i <= V[r] * H; i++) {
                I den = H * a + cols * (H * V[r] - i), u = at(r) + i;
                for (int h = 0; h < points; h++) {
                    int j = idx((I(grid[h]) * cols * H + den - 1) / den);
                    const auto &z = cum.at(j)[u];
                    R y = 0;
                    for (auto [b, k, v] : use) {
                        assert(z.heights[b][k] >= 0);
                        y += v * z.integrals[b][k];
                    }
                    out[h] += y * den / (cols * H);
                }
            }
        }
    }
    return out;
}
// The inner step is at least 'small'. Sum over projected lists with
// f choices using the number of new suffixes through P.
constexpr int top = power ? highN / (small * (D + 1)) : 1024,
              orders = power ? (D == 16 ? 7 : 6) : 9, subdivision = 32;
using Lengths = array<array<R, orders + 1>, Size>;
vector<Lengths> all, mass;
using Key = pair<int, int>;
using Height = array<R, Flags + 1>;
map<Key, Height> totals;
vector<array<R, 5>> cap;
vector<array<R, 6>> extra;
void project() {
    all.resize(top + 1);
    mass.resize(top + 1);
    for (int n = 0; n <= top; n++) {
        const auto &v = t[idx(n)];
        for (int i = 0; i < Size; i++)
            for (int j = 0; j <= orders; j++) {
                if (j > v.dep + Flags - bits[i]) {
                    all[n][i][j] = -1;
                    continue;
                }
                R a = weight(v.all.b[i], 0, j, 0);
                if (!j)
                    a -= t[0].all.b[i][0];
                assert(a >= 0 && (!n ? a == 0 : true));
                all[n][i][j] = a;
                if (n) {
                    assert(all[n - 1][i][j] >= 0);
                    mass[n][i][j] = mass[n - 1][i][j] + all[n - 1][i][j];
                }
            }
    }
    for (int b = 0; b < S; b++)
        assert(t[0].all.b[at(b)][0] == 1);
    if constexpr (power) {
        ifstream src("heights.txt");
        int e, f, j, n;
        while (src >> e >> f >> j >> n) {
            assert(e >= small && f >= 1 && j >= 4 && j <= e && n > 0);
            if (e * 17 * (D + 1) > highN)
                continue;
            assert(f <= orders);
            auto &v = totals[{e, f}];
            R t = n;
            for (R &z : v) {
                z += t;
                t *= j;
            }
        }
        assert(src.eof() && !totals.empty());
        checkpoint::load("powers.bin", extra, steps::lookup(8192) + 1);
        return;
    }
    ifstream file("profiles.bin", ios::binary);
    int n;
    checkpoint::get(file, &n, 1);
    for (int i = 0; i < n; i++) {
        checkpoint::Core v;
        checkpoint::get(file, &v, 1);
        if (v.d < small || v.d * 17 * (D + 1) > highN)
            continue;
        int div = max(1, int(bit_floor(unsigned(v.d))) / 16);
        int e = v.d / div * div;
        assert(e >= small && v.f >= 1 && v.f <= orders && (1 << v.f) <= e);
        auto &s = totals[{e, v.f}];
        auto z = v.weight;
        s[0] += z[0];
        s[1] += z[1];
        s[2] += z[1] + 2 * z[2];
        if constexpr (Flags >= 3)
            s[3] += z[1] + 6 * z[2] + 6 * z[3];
    }
    assert(file.peek() == char_traits<char>::eof());
    checkpoint::load("cap.bin", cap, steps::lookup(1 << 24) + 1);
}
struct Point {
    int j, k;
    R val;
};
vector<Point> distribution(int e, int f) {
    array<array<R, subdivision + 1>, orders + 1> u{};
    u[0][0] = 1;
    for (int i = 0; i < f; i++) {
        int c = f == 1 ? e - 1 : !i ? (e + 1) / 2 : 1 << (f - i - 1);
        for (int j = i + 1; j > 0; j--) {
            for (int l = 0; l < subdivision * c; l += e) {
                int h = min(e, subdivision * c - l);
                R w = R(h) / (subdivision * c);
                for (int k = 0; k + l / e <= subdivision; k++)
                    u[j][k + l / e] += w * u[j - 1][k];
            }
        }
    }
    vector<Point> v;
    for (int j = 0; j <= f; j++)
        for (int k = 0; k <= subdivision; k++)
            if (u[j][k])
                v.push_back({j, k, u[j][k]});
    return v;
}
// Uniform nonzero ranks on the old list can be integrated directly.
// On the new part through P, choose a uniformly random rank, including
// the full one. Its convex decreasing price is largest at the least possible number of ranks.
template <int parts> auto distribution(int mask) {
    array<int, parts *(D - 1) + 1> v{};
    v[0] = 1;
    int used = 0;
    for (int j = 1; j < S; j *= 2)
        if (j & mask) {
            for (int x = used; x >= 0; x--)
                for (int i = 1; i < parts; i++)
                    v[x + i * V[j]] += v[x];
            used += (parts - 1) * V[j];
        }
    return v;
}
Costs high(int C) {
    Costs out{};
    constexpr int parts = power ? 4 : 5;
    for (const auto &[key, h] : totals) {
        auto [e, f] = key;
        auto u = distribution(e, f);
        for (int mask = 0; mask < S; mask++) {
            int r = S - 1 - mask;
            int y = C - V[mask];
            if (17 * e * y > highN)
                continue;
            int size = popcount(unsigned(mask));
            R basecount = h[size];
            for (int i = 0; i < size; i++)
                basecount /= parts;
            constexpr I L = H * subdivision;
            auto dist = distribution<parts>(mask);
            int from = lower_bound(grid.begin(), grid.end(), 17 * e * y) - grid.begin();
            for (int l = 0; l < int(dist.size()); l++)
                if (dist[l]) {
                    I w = e * (parts * y + l);
                    R num = basecount * dist[l];
                    for (auto [j, k, v] : u) {
                        I base = L * (w + parts * y) + H * k * w;
                        for (int i = 0; i <= V[r] * H; i++) {
                            I b = base - subdivision * parts * i;
                            int row = at(r) + i;
                            for (int z = from; z < points; z++) {
                                I a = grid[z] * L * parts;
                                int m = a / b;
                                assert(m <= top);
                                if (!m)
                                    continue;
                                R s = all[m][row][j];
                                assert(s >= 0);
                                out[z] +=
                                    (mass[m][row][j] * b + s * (a - m * b)) * num * v / (L * w);
                            }
                        }
                    }
                }
        }
    }
    // The first free gap is at most 16, or a constant run has gap >=17.
    constexpr int bins = 16;
    for (int mask = 0; mask < S; mask++) {
        auto dist = distribution<bins>(mask);
        int power = popcount(unsigned(mask));
        for (int l = 0; l < int(dist.size()); l++)
            if (dist[l]) {
                int den = (C - V[S - 1]) * bins + l;
                R factor = R(dist[l]) / (1 << (4 * power));
                for (int i = 0; i < points; i++) {
                    int n = grid[i] * bins / den;
                    R a = 0;
                    if constexpr (D >= 16) {
                        constexpr int h[6][6] = {{1},
                                                 {0, 1},
                                                 {0, 1, 2},
                                                 {0, 1, 6, 6},
                                                 {0, 1, 14, 36, 24},
                                                 {0, 1, 30, 150, 240, 120}};
                        auto &v = extra.at(steps::lookup(n));
                        for (int i = 0; i <= power; i++)
                            a += v[i] * h[power][i];
                    } else {
                        auto &v = cap.at(steps::lookup(n));
                        a = !power       ? v[0]
                            : power == 1 ? v[1]
                            : power == 2 ? v[1] + 2 * v[2]
                                         : v[1] + 6 * v[2] + 6 * v[3];
                    }
                    for (int e = small; 17 * e <= n; e++) {
                        R m = n / e - 16;
                        for (int j = 0; j < power; j++)
                            m *= e;
                        a += m;
                    }
                    out[i] += a * factor;
                }
            }
    }
    return out;
}
Costs reserved;
string upper(R x) {
    assert(x >= 0 && isfinite(x) && x < 0x1p116L);
    __int128_t y = __int128_t(ceil(x));
    string s;
    do {
        s += char('0' + y % 10);
        y /= 10;
    } while (y);
    reverse(s.begin(), s.end());
    return s;
}
template <class Table> void series(const string &file, const Table &t) {
    ofstream out(file);
    out.exceptions(ios::badbit | ios::failbit);
    for (const auto &v : t)
        out << 2 * D * v.n << "\t" << upper(v.value) << "\n";
    out.close();
}
void save() {
    ofstream f("forced" + to_string(D) + ".tsv");
    f.exceptions(ios::badbit | ios::failbit);
    for (int i = 0; i < points; i++) {
        f << grid[i] << "\t" << upper(pricesByP[0][i]);
        if (D == 8)
            f << "\t" << upper(reserved[i]);
        f << "\n";
    }
    f.close();
}
void build() {
    read();
    initgrid();
    census();
    project();
    for (int p = 0; p <= lastP; p++) {
        int C = (2 * D) << p;
        auto a = low(C), b = high(C);
        if (!p && D == 8) {
            reserved = low(C, true);
            for (int i = 0; i < points; i++)
                reserved[i] += b[i];
        }
        for (int i = 0; i < points; i++) {
            pricesByP[p][i] = a[i] + b[i];
            if (has_single_bit(unsigned(grid[i]))) {
                R scale = counts::phi(grid[i] / 8).lo;
                cerr << "forced " << p << " " << grid[i] << " " << a[i] / scale << " "
                     << b[i] / scale << endl;
            }
        }
        bounds::check_rounding();
    }
    save();
    cum.clear();
}
R forced(int p, I n, R current) {
    if (p > lastP)
        return current;
    I z = (I(2 * D) << p) * n;
    if (z > highN)
        return current;
    int i = lower_bound(grid.begin(), grid.end(), z) - grid.begin();
    return min(current, pricesByP[p][i]);
}
void run(int depth, int lineDepth, int stride) {
    layers::Index feed;
    feed.open("layer4.bin");
    string key = "A" + to_string(Sign * D);
    for (int j = 1; j < S; j *= 2)
        key += "_" + to_string(V[j]);
    ifstream f(key + ".peak");
    assert(f);
    array<vector<I>, 19> direct;
    for (auto &row : direct) {
        int m;
        f >> m;
        assert(f && m >= 0 && m <= 1537);
        row.resize(m + 1);
        for (auto &x : row)
            f >> x;
        assert(f && row[0] == 0 && is_sorted(row.begin(), row.end()));
    }
    f >> ws;
    assert(f.eof());
    auto full = [&](int mask, I C, I n, R current) {
        if (Sign < 0 || mask == S - 1 || popcount(unsigned(S - 1 - mask)) > 3)
            return current;
        array<int, 3> a{};
        int b = 0;
        for (int j = 1; j < S; j *= 2)
            if (!(j & mask))
                a[b++] = V[j];
        return feed.free_upper(D, C, n, a, current);
    };
    auto prefix = [&](int p, I n, R current) {
        const auto &row = direct.at(p);
        if (n >= I(row.size()))
            return current;
        return min(current, R(row[n]));
    };
    prepare();
    build();
    auto table = subsets::prices(depth, lineDepth, stride, full, prefix, forced);
    assert(table.back().n * 2 * D >= layers::Max);
    checkpoint::save(("rank" + to_string(D) + ".bin").c_str(), table);
    series("rank" + to_string(D) + ".tsv", table);
    if (D == 8) {
        pricesByP[0] = reserved;
        auto rest = subsets::prices(depth, lineDepth, stride, full, prefix, forced);
        checkpoint::save("without8.bin", rest);
        series("without8.tsv", rest);
    }
}
} // namespace split

int main() {
    bounds::start_rounding();
    if constexpr (subsets::D <= 8)
        split::run(18, 3, 1);
    else {
        subsets::prepare();
        split::build();
    }
    bounds::check_rounding();
}
