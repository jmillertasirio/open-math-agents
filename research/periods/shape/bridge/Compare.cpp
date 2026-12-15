// Comparison of the main terms and the possible losses in each cell.
#include "Marked.hpp"
#include "Multiple.hpp"
namespace compare {
using namespace marker;
using prices::rules;
using Table = array<R, 2>;
constexpr int start = 18, endPower = 24;
constexpr int initial = 1024 + (start - 10) * 256, last = 1024 + (endPower - 10) * 256;
constexpr int D = 33;
vector<array<R, 12>> kernels;
vector<Table> motion;
vector<multiple::Costs> prices2;
vector<R> high;
struct Entry {
    I n;
    R value;
};
vector<Entry> bins[D];
vector<pair<vector<int>, int>> remainder32;
struct Estimate : Cost {
    Estimate(I n) : Cost(n, 512) {}
    // A bounded number of equations in an interval of length span.
    R fixed(int a, const vector<int> &b, int mult, int low, int high, int span = 12) const {
        const auto &R0 = rules.at({a, b});
        assert(R0.lo <= low && R0.hi >= high);
        R y = min(mult, 1 + (span - 1) / (a * (high + 1))) * many(N / a, high + 1, int(b.size()));
        for (auto &r : R0.sub) {
            if (r.d < low || r.d > high)
                continue;
            int k = min(mult, (span + r.w - 1) / r.w);
            y += k * r.mu * Mark(r.c, r.b);
        }
        return y;
    }
    R delta(int c) const {
        return 1 + fixed(2 * c, {}, 1, 2, 7) + M(c * 4, 0) +
               motion.at(at((N + 4 * c - 1) / (4 * c)))[0] + fixed(c, {}, 1, 3, 7);
    }
    // Two successive positive excesses, first of coefficient d. If omit, skip the free tail.
    R nondiv(int d, const vector<int> &b, bool omit = false) const {
        int a = d + 1;
        const auto &r = rules.at({a, b});
        int m = d == 11 ? 2 : 1;
        R e = m * (1 + many(N / a, r.hi + 1, int(b.size()), true));
        for (auto &s : r.sub) {
            if (omit && s.w < 2 * a)
                continue;
            int g = gcd(d, s.w);
            if (12 % g == 0)
                e += s.mu * s.minP * Mark(s.c, s.b);
            else {
                I w = d * s.w / g;
                e += (g == 11 ? 2 : 1) * s.mu * (Mark(s.c, s.b) + Mark(s.c, s.b, 1) / w);
            }
        }
        return e;
    }
};

void load() {
    prep();
    ifstream f("ordered.txt");
    prices::read(f);
    f >> ws;
    assert(f.eof());
    checkpoint::load("kernels.bin", kernels, last + 1);
    checkpoint::load("shift.bin", motion, 1024 + 13 * 256 + 1);
    checkpoint::load("multiple.bin", prices2, multiple::levels + 1);
    checkpoint::load("high.bin", high, at(1 << 19) + 1);
    for (int d : {7, 8, 16, 32}) {
        int b = d < 16 ? 256 : d == 16 ? 128 : 64;
        int e = d == 7 ? 16 : d == 8 ? 17 : d == 16 ? 15 : 13;
        int size = b * (e - int(bit_width(unsigned(b))) + 2) + 1;
        checkpoint::load(("subset" + to_string(d) + ".bin").c_str(), bins[d], size);
        assert(bins[d].back().n == (1 << e));
        for (int i = 1; i < size; i++)
            assert(bins[d][i - 1].n < bins[d][i].n && bins[d][i - 1].value <= bins[d][i].value);
    }
    ifstream q("step32.txt");
    int m, s;
    while (q >> m >> s) {
        assert(m > 0 && 0 <= s && s <= 4);
        vector<int> b(s);
        for (auto &x : b)
            q >> x;
        assert(q);
        remainder32.emplace_back(b, m);
    }
    assert(q.eof() && remainder32.size() == 194);
}
R bound(int d, I n, R other) {
    auto &v = bins[d];
    I t = (n + 2 * d - 1) / (2 * d);
    auto it = lower_bound(v.begin(), v.end(), t, [](const Entry &v, I x) { return v.n < x; });
    if (it != v.end())
        other = min(other, it->value);
    return other;
}
using Costs = array<R, 14>;
using Result = array<Costs, 2>;
Result loss(int i) {
    I n = grid[i];
    Estimate z(n);
    R step[D]{};
    R empty = 1 + z.fixed(5, {}, 1, 2, 7);
    R free4 = 0, rest16 = 0;
    for (auto &r : rules.at({1, {}}).sub) {
        int d = r.w, a = r.c;
        const auto &b = r.b;
        R y = 0;
        if (d < 3 || d == 5 || d == 7 || d == 8)
            continue;
        assert(3 <= d && d <= 31 && a == d + 1);
        if (d == 3) {
            if (b.empty())
                y = 2 * z.delta(4);
            else
                y = z.fixed(a, b, 4, 2, 6);
        } else if (d == 4) {
            if (b.empty())
                y = empty;
            else {
                y = z.fixed(a, b, 3, 2, 6);
                if (b.size() > 1 || b[0] == 3)
                    for (auto &v : rules.at({a, b}).sub)
                        if (v.d == 1)
                            free4 += 2 * r.mu * v.mu * z.Mark(v.c, v.b);
            }
        } else if (d == 6)
            y = z.fixed(a, b, 2, 1, 5);
        else if (d == 12)
            y = z.fixed(13, b, 1, 1, 5);
        else if (d <= 12)
            y = min(z.nondiv(d, b), z.Mark(a, b) * (d == 11 ? 2 : 1));
        else {
            y = z.Mark(a, b);
            if (d == 16) {
                int k = 0, agree = 1;
                for (int x : b) {
                    if (x & k)
                        agree = 0;
                    k |= x;
                }
                assert(k < 16 && r.mu >= agree);
                rest16 += (r.mu - agree) * y;
            }
        }
        step[d] += y * r.mu;
    }
    step[16] = min(step[16], rest16 + bound(16, n, step[16]));
    step[32] = many(n, 32, 0);
    if (n <= 1 << 19) {
        R rest = high.at(i);
        for (const auto &[b, m] : remainder32)
            rest += m * z.Mark(33, b);
        step[32] = min(step[32], rest + bound(32, n, step[32]));
    }
    R side = z.fixed(2, {}, 1, 5, 11);
    R full = 2 * z.delta(3);
    R force = z.fixed(3, {1}, 12, 3, 7);
    R old = 2 * (z.Mark(11, {4}) + z.Mark(11, {5}) + z.Mark(11, {1, 4}) + z.Mark(11, {4, 1}));
    R shift = 3 * motion.at(at(n / 8))[1] + 10 * counts::phi(n / 16).hi;
    Result out{};
    for (int j = 0; j <= 1; j++) {
        auto &v = out[j];
        auto k = [&](int index) { return kernels.at(i)[2 * index + j]; };
        I w = at((n + 15) / 16);
        auto &x = prices2.at(w);
        if (j)
            v[0] = side + max(x[multiple::odd][0], x[multiple::odd][1]);
        v[1] = full;
        v[2] = force + k(1) + min(k(0) + old, x[multiple::old][j]);
        v[3] = shift;
        v[4] = k(2) + step[3];
        v[5] = k(3) + k(4) + step[4] + min(free4, x[multiple::proper][j]);
        v[6] = k(5);
        for (int d = 6; d <= 31; d++) {
            R y = step[d];
            if (d == 6 || d == 7 || d == 8 || d == 9 || d == 10 || d == 11 || d == 14) {
                R p = prices2.at(at((n + 2 * d - 1) / (2 * d)))[d][j];
                y = (d == 7 || d == 8) ? bound(d, n, p) : min(y, p);
            }
            if (d <= 8)
                v[d + 1] = y;
            else if (d == 16)
                v[11] = y;
            else
                v[10] += y;
        }
        v[12] = step[32];
        v[13] = accumulate(v.begin(), v.end() - 1, R(0));
    }
    return out;
}
void solve() {
    load();
    cout << "power\tparity\todd\tfull\tproper\tshift\td3\td4\td5\td6\td7\td8\tother\td16\td32up\tto"
            "tal\tleft\n";
    for (int l = start; l < endPower; l++) {
        Result peak{};
        I where[2]{};
        int a = at(I(1) << l);
        for (int i = a + 1; i <= a + 256; i++) {
            I m = grid[i - 1];
            R scale = counts::phi(m / 8).lo;
            auto r = loss(i);
            for (int j = 0; j < 2; j++) {
                if (r[j].back() / scale > peak[j].back())
                    where[j] = m;
                for (int k = 0; k < 14; k++) {
                    assert(r[j][k] >= 0 && isfinite(r[j][k]));
                    peak[j][k] = max(peak[j][k], r[j][k] / scale);
                }
            }
        }
        for (int j = 0; j < 2; j++) {
            cout << l << '\t' << j;
            for (R v : peak[j])
                cout << '\t' << I(ceil(v * 1e6L));
            cout << '\t' << where[j] << endl;
        }
        bounds::check_rounding();
    }
}
} // namespace compare
int main() {
    bounds::start_rounding();
    compare::solve();
    bounds::check_rounding();
}
