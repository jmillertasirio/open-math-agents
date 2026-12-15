// Price every loss in a closed cell of integer arguments.
#include "Families.hpp"
#include "../bridge/Multiple.hpp"
namespace compare {
using namespace marker;
using prices::rules;
using Table = layers::Pair;
using layers::Delta, layers::Inner, layers::Designated, layers::Odd;
using layers::Index, layers::Key;
constexpr int start = 17, endPower = 18;
vector<array<R, 12>> kernels;
vector<Table> motion;
vector<multiple::Costs> prices2;
estimates::Families profiles;
Index extra;
vector<R> high, charge;

void load() {
    prep();
    ifstream f("ordered.txt");
    prices::read(f);
    f >> ws;
    assert(f.eof());
    checkpoint::load("kernels.bin", kernels, at(1 << 24) + 1);
    decltype(kernels) single;
    checkpoint::load("single.bin", single, layers::last + 1);
    for (int i = 1; i <= layers::last; i++)
        for (int j = 0; j < 12; j++)
            kernels[i][j] = min(kernels[i][j], single[i][j]);
    checkpoint::load("motion.bin", motion, at(32768) + 1);
    checkpoint::load("multiple.bin", prices2, multiple::levels + 1);
    checkpoint::load("tuned.bin", high, layers::last + 1);
    for (int i = 0; i <= 3; i++)
        extra.open("layer" + to_string(i) + ".bin");
    profiles.read(7, 31);
    charge.resize(at(32768) + 1);
    for (int i = 0; i < (int)charge.size(); i++) {
        charge[i] = raw(grid[i], 0, 0);
        if (grid[i] > 7680)
            charge[i] -= bounds::times_lo(2.25L, counts::phi(grid[i - 1]).lo);
        if (i)
            charge[i] = max(charge[i - 1], charge[i]);
    }
}
struct Estimate : Cost {
    R ge(I a, const vector<int> &b, int D) const {
        const int s = b.size();
        R h = many(N / a, D, s);
        if (!s)
            return h;
        constexpr int bins = 96;
        assert(s <= 3);
        I p[4] = {};
        for (int j = s - 1; j >= 0; j--)
            p[j] = p[j + 1] + b[j];
        assert(p[0] <= 11);
        I L = 1, M = 1;
        for (int i = 0; i < s; i++) {
            for (int j = i + 1; j <= s; j++)
                L *= p[i] - p[j];
            M *= bins;
        }
        R z = 0;
        I previous = 0;
        for (int j = 0; j < bins; j++) {
            I num = 0;
            for (int i = 0; i <= s; i++) {
                I x = max<I>(0, p[0] * (j + 1) - bins * p[i]);
                I w = 1;
                for (int l = 0; l <= s; l++)
                    if (l != i)
                        w *= p[l] - p[i];
                assert(L % w == 0);
                I t = L / w;
                for (int h = 0; h < s; h++)
                    t *= x;
                num += t;
            }
            assert(previous <= num && num <= L * M);
            I y = N * bins / (bins * a + p[0] * j);
            R q = many(y, D, 1);
            if (s >= 2) {
                R b = many(y, D, 2);
                q += 2 * b;
                if (s == 3)
                    q += 4 * b + 6 * many(y, D, 3);
            }
            z += q * (num - previous) / (L * M * (s == 3 ? 6 : s == 2 ? 2 : 1));
            previous = num;
        }
        assert(previous == L * M);
        return min(z, h);
    }
    explicit Estimate(I n) : Cost(n, 512) {}
    R fixed(int a, const vector<int> &b, int mult, int low, int high) const {
        const auto &R0 = rules.at({a, b});
        assert(R0.lo <= low && R0.hi >= high);
        R y = min(mult, 1 + 11 / (a * (high + 1))) * ge(a, b, high + 1);
        for (auto &r : R0.sub) {
            if (r.d < low || r.d > high)
                continue;
            int k = min(mult, 1 + 11 / r.w);
            y += k * r.mu * Mark(r.c, r.b);
        }
        return y;
    }
    R delta(int c) const {
        R best = 0;
        int idx = at((N + c - 1) / c);
        for (int sign : {-1, 1})
            for (int k : {0, 1}) {
                R y = 0;
                for (int d = 3; d <= 8; d++)
                    y += extra.rows.at({Delta, d, sign, d})[idx][k];
                best = max(best, y);
            }
        R q = min(fixed(c, {}, 1, 3, 7), best + many(N / c, 9, 0));
        R z = min(M(c * 4, 0), charge.at(at(N / (4 * c))));
        return 1 + fixed(2 * c, {}, 1, 2, 7) + z + motion.at(at((N + 4 * c - 1) / (4 * c)))[0] + q;
    }
    // Group all the prescribed ordered rows before using a signed price.
    Table group(int d, int low, int high, int mult) const {
        int a = d + 1;
        R direct = 0;
        map<Key, R> rows;
        for (auto &r : rules.at({1, {}}).sub) {
            if (r.w != d || (d != 6 && r.b.empty()))
                continue;
            assert(r.c == a);
            auto &rv = rules.at({a, r.b});
            assert(rv.lo <= low && rv.hi >= high);
            direct += r.mu * min(mult, 1 + 11 / (a * (high + 1))) * ge(a, r.b, high + 1);
            for (auto &s : rv.sub)
                if (low <= s.d && s.d <= high) {
                    rows[{Inner, d, s.d, s.w}] +=
                        r.mu * s.mu * min(mult, 1 + 11 / s.w) * Mark(s.c, s.b);
                }
        }
        Table out{direct, direct};
        for (auto &[key, price] : rows) {
            auto it = extra.rows.find(key);
            for (int k = 0; k <= 1; k++)
                out[k] += it == extra.rows.end() ? price : min(price, it->second.at(at(N))[k]);
        }
        return out;
    }
    // Use two different free excesses.
    R nondiv(int d, const vector<int> &b) const {
        int a = d + 1;
        const auto &r = rules.at({a, b});
        int m = d == 11 ? 2 : 1;
        R e = m * (1 + many(N / a, r.hi + 1, int(b.size()), true));
        for (auto &s : r.sub) {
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

using Costs = array<R, 14>;
using Result = array<Costs, 2>;
Result loss(int i) {
    I n = grid[i];
    assert(n >= 8192 && n <= layers::Max && n % 16 == 0);
    Estimate z(n);
    auto force = z.group(2, 3, 7, 12), three = z.group(3, 2, 6, 4), four = z.group(4, 2, 6, 3),
         six = z.group(6, 1, 5, 2);
    R side = z.fixed(2, {}, 1, 5, 11);
    R full = 2 * z.delta(3);
    R previous = 2 * (z.Mark(11, {4}) + z.Mark(11, {5}) + z.Mark(11, {1, 4}) + z.Mark(11, {4, 1}));
    R shift = 3 * motion.at(at(n / 8))[1] + 10 * counts::phi(n / 16).hi;
    R d3 = 2 * z.delta(4);
    R empty = 1 + z.fixed(5, {}, 1, 2, 7);
    R step[32]{}, free4 = 0;
    for (auto &r : rules.at({1, {}}).sub) {
        int d = r.w, a = r.c;
        const auto &b = r.b;
        if (d == 4 && !b.empty() && (b.size() > 1 || b[0] == 3)) {
            for (auto &s : rules.at({a, b}).sub)
                if (s.d == 1)
                    free4 += 2 * r.mu * s.mu * z.Mark(s.c, s.b);
        }
        if (d < 9)
            continue;
        assert(d <= 31 && a == d + 1);
        R y;
        if (d == 12)
            y = z.fixed(13, b, 1, 1, 5);
        else {
            y = z.Mark(a, b) * (1 + (d == 11));
            if (d <= 11)
                y = min(y, z.nondiv(d, b));
        }
        step[d] += y * r.mu;
    }
    for (int d = 7; d <= 31; d++) {
        R y = profiles.value(d, n);
        step[d] = d <= 8 ? y : min(y, step[d]);
    }
    Result out{};
    for (int j = 0; j <= 1; j++) {
        auto &v = out[j];
        auto k = [&](int index) { return kernels.at(i)[2 * index + j]; };
        auto &x = prices2.at(at(n / 16));
        if (j) {
            const auto &b = extra.rows.at({Odd, 4, 0, 4}).at(at(n / 2));
            v[0] = side + max(min(x[multiple::odd][0], b[0]), min(x[multiple::odd][1], b[1]));
        }
        v[1] = full;
        v[2] =
            force[j] + k(1) +
            min({k(0) + previous, x[multiple::old][j], extra.rows.at({Designated, 2, 2, 8})[i][j]});
        v[3] = shift;
        v[4] = k(2) + d3 + three[j];
        v[5] = k(3) + k(4) + empty + four[j] +
               min({free4, x[multiple::proper][j], extra.rows.at({Designated, 4, 2, 8})[i][j]});
        v[6] = k(5);
        for (int d = 6; d <= 31; d++) {
            R y = d == 6 ? six[j] : step[d];
            if (d <= 11 || d == 14)
                y = min(y, prices2.at(at((n + 2 * d - 1) / (2 * d)))[d][j]);
            if (d <= 8)
                v[d + 1] = y;
            else if (d == 16)
                v[11] = y;
            else
                v[10] += y;
        }
        v[12] = min(high.at(i), many(n, 32, 0));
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
#ifndef IMPORT_NEAR_ESTIMATES
int main() {
    bounds::start_rounding();
    compare::solve();
    bounds::check_rounding();
}
#endif
