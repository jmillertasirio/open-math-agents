#include "MarkDAG.hpp"
#include <string>
namespace sizes {
using namespace arcs;
using Z = __int128_t;
constexpr int H = 3;
struct Value {
    array<Z, H + 1> v{};
    void plus(const Value &b, Z num, bool pos) {
        Z x = pos ? 1 : -1;
        assert(num >= 0 && num <= 2048);
        v[0] += x * b.v[0];
        if (H >= 1)
            v[1] += x * (b.v[1] + num * b.v[0]);
        if (H >= 2)
            v[2] += x * (b.v[2] + num * (2 * b.v[1] + num * b.v[0]));
        if (H >= 3)
            v[3] += x * (b.v[3] + num * (3 * b.v[2] + num * (3 * b.v[1] + num * b.v[0])));
    }
    static Value constant(Z m) {
        m++;
        return Value{{1, m, m * m, m * m * m}};
    }
};
struct Solve : Graph {
    vector<vector<Value>> tab;
    vector<Value> pending;
    vector<int> first;
    Value &seen(int m, Id h) {
        assert(m > 2 * rows[h].a && m <= rows[h].max_n);
        return tab[h][m - 2 * rows[h].a - 1];
    }
    Solve(int n) : Graph(n), tab(rows.size()), pending(rows.size()), first(rows.size()) {
        for (Id id = 0; id < Id(rows.size()); id++) {
            auto &r = rows[id];
            first[id] = r.a;
            tab[id].resize(r.max_n - 2 * r.a);
        }
    }
    void fill(int n, int cap) {
        double t0 = omp_get_wtime();
        for (int l = 1; l <= n;) {
            int hi = min(3 * l / 2, n);
#pragma omp parallel for schedule(dynamic, 2)
            for (Id h = 0; h < Id(rows.size()); h++) {
                auto &r = rows[h];
                int64_t visits = 0;
                for (int m = max(l, 2 * r.a + 1); m <= min(r.max_n, hi); m++) {

                    Value u;
                    auto append = [&](int z, Id j, const Stack &a, int k, bool pos) {
                        int num = 0;
                        for (int w = 0; w < k; w++)
                            num += (a[w].m - a[w].start) / a[w].p;
                        assert(++visits < (int64_t(1) << 32));
                        u.plus(seen(z, j), num, pos);
                    };
                    auto change = [&](int x, bool add) {
                        u = {};
                        free_child(x, h, append);
                        u.plus(Value::constant(x), 0, true);
                        pending[h].plus(u, 0, add);
                    };
                    int head = first[h];
                    while (2 * head < m) {
                        if (!cap || m - head <= cap)
                            change(head, true);
                        head++;
                    }
                    first[h] = head;
                    if (cap && m - cap - 1 >= r.a && 2 * (m - cap - 1) < m - 1)
                        change(m - cap - 1, false);
                    if (m == 1)
                        continue;
                    u = {};
                    u.plus(pending[h], 1, true);
                    forced(m, h, append);
                    for (int j = 0; j <= H; j++)
                        assert(u.v[j] >= 0 && u.v[j] < min(Z(1) << 62, Z(1) << (41 + 11 * j)));
                    seen(m, h) = u;
                }
            }
            l = hi + 1;
        }
        cerr << n << " height table in " << omp_get_wtime() - t0 << endl;
        for (int m = 1; m <= n; m++) {
            auto y = seen(m, 0);
            y.plus(Value::constant(m), 0, true);
            cout << m;
            for (auto v : y.v) {
                assert(v >= 0 && v < (Z(1) << 63));
                cout << " " << int64_t(v);
            }
            cout << "\n";
        }
    }
};
} // namespace sizes
int main(int argc, char **argv) {
    assert(argc == 3);
    int n = std::stoi(argv[1]), cap = std::stoi(argv[2]);
    assert(n >= 1 && n <= 2048 && cap >= 0 && cap <= n);
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    sizes::Solve h(n);
    h.fill(n, cap);
    std::cout.flush();
}
