// Combine integer coefficients with upper bounds at cell right endpoints.
#define IMPORT_NEAR_ESTIMATES
#include "../near/Compare.cpp"
#undef IMPORT_NEAR_ESTIMATES
#include "Plan.hpp"
namespace forest {
using compare::profiles, compare::prices2;
void load() {
    prep();
    ifstream f("ordered.txt");
    prices::read(f);
    f >> ws;
    assert(f.eof());
    checkpoint::load("multiple.bin", prices2, multiple::levels + 1);
    checkpoint::load("tuned.bin", compare::high, layers::last + 1);
    profiles.read(7, 31);
    for (int d : {7, 8}) {
        assert(profiles.part[d].size() == 1);
        auto &v = profiles.part[d].front().pre;
        string path = "rank" + to_string(d) + ".bin";
        ifstream f(path, ios::binary);
        for (auto &x : v) {
            estimates::Entry y;
            checkpoint::get(f, &y, 1);
            assert(y.n == x.n && isfinite(y.value) && y.value >= 0);
            x.value = min(y.value, x.value);
        }
        assert(f.peek() == char_traits<char>::eof());
    }
}
using Costs = array<R, 6>;
using Pair = array<Costs, 2>;
Pair other(int i) {
    Pair out{};
    I n = grid[i];
    assert(n >= 8192 && n <= maxN);
    compare::Estimate z(n);
    R step[32]{};
    for (const auto &r : prices::rules.at({1, {}}).sub) {
        int d = r.w;
        if (d < 12)
            continue;
        assert(d <= 31 && r.c == d + 1);
        R x = d == 12 ? z.fixed(13, r.b, 1, 1, 5) : z.Mark(r.c, r.b);
        step[d] += r.mu * x;
    }
    for (int d = 7; d <= 31; d++) {
        if (9 <= d && d <= 11)
            continue;
        R q = profiles.value(d, n);
        if (d >= 12)
            q = min(q, step[d]);
        for (int j = 0; j < 2; j++) {
            R y = q;
            if (d <= 8 || d == 14)
                y = min(y, prices2.at(at((n + 2 * d - 1) / (2 * d)))[d][j]);
            int col = d == 7 ? 1 : d == 8 ? 2 : d == 16 ? 4 : 3;
            out[j][col] += y;
        }
    }
    for (auto &v : out)
        v[5] = min(compare::high.at(i), many(n, 32, 0));
    return out;
}
I units(R x, R scale) {
    assert(isfinite(x) && isfinite(scale) && scale > 0 && abs(x) < 1e9L * scale);
    return I(ceil(x * 1000000 / scale));
}
void solve(const Plan &p) {
    vector<Big> sum(p.hi + 1), row(sum.size());
    ifstream f("known" + to_string(p.hi) + ".bin", ios::binary);
    for (int d = 1; d <= lastRoot; d++) {
        checkpoint::get(f, row.data(), row.size());
        for (int k = 0; k <= p.hi; k++) {
            if (d == 7 || d == 8)
                assert(!row[k]);
            assert(!__builtin_add_overflow(sum[k], row[k], &sum[k]));
        }
    }
    assert(f.peek() == char_traits<char>::eof());
    vector<Roots> errors;
    checkpoint::load(("error" + to_string(p.hi) + ".bin").c_str(), errors, p.b - p.a);
    for (int i = p.a + 1; i <= p.b; i++) {
        auto c = other(i);
        I a = grid[i - 1], n = grid[i];
        R scale = counts::phi(a / 8).lo;
        for (int j = 0; j < 2; j++) {
            auto &v = c[j];
            auto &e = errors.at(i - p.a - 1);
            for (int d = j ? 1 : 2; d <= lastRoot; d++) {
                assert(e[d] >= 0 && isfinite(e[d]));
                v[0] += e[d];
            }
            int where = a + 1 + ((a + 1 + j) % 2);
            for (int k = where + 2; k <= n; k += 2)
                if (sum[k] < sum[where])
                    where = k;
            assert(where > a && where <= n && where % 2 == j);
            I gain = -units(checkpoint::upper(-sum[where]), scale);
            cout << a + 1 << "\t" << n << "\t" << j << "\t" << where << "\t" << gain;
            for (R x : v) {
                assert(x >= 0);
                cout << "\t" << units(x, scale);
            }
            I cost = units(accumulate(v.begin(), v.end(), R(0)), scale);
            cout << "\t" << cost << "\t" << gain - cost << "\n";
        }
    }
    cout.flush();
}
} // namespace forest
int main(int argc, char **argv) {
    assert(argc >= 2);
    bounds::start_rounding();
    forest::load();
    std::cout
        << "first\tlast\tparity\targmin\tgain\tresidual\td7\td8\tother\td16\td32up\ttotal\tslack\n";
    for (int i = 1; i < argc; i++)
        forest::solve(forest::Plan(std::stoi(argv[i])));
    bounds::check_rounding();
}
