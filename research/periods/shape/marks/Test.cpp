// Compare the archive with all admissible small marked queries in the dense table.
#define main original
#include "../../compact/compact.cpp"
#undef main
#include "Deep.hpp"
#include <random>
int main(int argc, char **argv) {
    assert(argc == 3);
    n = target = stoi(argv[1]);
    assert(n <= 768 && n >= 16);
    marked::Deep a(argv[2], n);
    init();
    build_dir();
    for (int lo = 1; lo <= n;) {
        int hi = min(n, 3 * lo / 2);
        for (Id j : base_order)
            apply<false>(j, lo, hi);
        lo = hi + 1;
    }
    // The generic calls below include redundant marks well beyond m/2.
    stride = n + 1;
    gc.resize(stride * stride);
    for (int i = 0; i <= n; i++)
        for (int j = 0; j <= n; j++)
            gc[stride * i + j] = gcd(i, j);
    // Exercise every deeper row at every admissible length.
    size_t checked = 0;
    for (Id id = 0; id < dir.size(); id++) {
        const auto &v = dir[id];
        if (v.level < 4)
            continue;
        marked::Deep::Marks z{};
        int k = 0;
        for (Id i = id; i; i = dir[i].tail)
            z[k++] = dir[i].b;
        for (int m = 2 * v.b + 1; m <= v.end; m++) {
            auto x = lookup(id, m);
            assert(a.exact(m, k, z) == x && a.many(m, k, z) == x);
            checked++;
        }
    }
    cout << checked << " canonical entries from order 4 upward\n";
    // Random noncanonical requirements. The cost is evaluated before deletion
    // of redundant marks, in decreasing order.
    mt19937 gen(813);
    int hits[9]{};
    for (int i = 0; i < 500000; i++) {
        marked::Deep::Marks z{};
        int k = 4 + gen() % 5, m = gen() % (1 + (n >> (k - 2)));
        Code s = 0;
        for (int j = 0; j < k; j++) {
            z[j] = gen() % (m + 1);
            s = push(s, z[j]);
            int v = z[j], u = j;
            while (u && z[u - 1] < v) {
                z[u] = z[u - 1];
                u--;
            }
            z[u] = v;
        }
        int p = m;
        for (int j = k - 1; j >= 0; j--)
            p += ((m - z[j]) << (k - 1 - j));
        if (p > n)
            continue;
        assert(a.many(m, k, z) == query(m, s));
        hits[k]++;
    }
    for (int k = 4; k <= 8; k++) {
        assert(hits[k] > 0);
        cout << k << " marks " << hits[k] << " random queries\n";
    }
    uint64_t seen[4]{};
    auto test = [&](int k, int m, int b, int c, int d) {
        auto x = query(m, push(push(b, c), d)), y = a.any(m, d, b, c);
        assert(x > 0 && x == y);
        seen[k]++;
    };
    for (int m = 0; m <= n; m++) {
        test(0, m, 0, 0, 0);
        for (int b = max(0, 2 * m - n); b <= m; b++) {
            test(1, m, b, 0, 0);
            for (int c = max(0, 4 * m - 2 * b - n); c <= b; c++) {
                test(2, m, b, c, 0);
                for (int d = max(0, 8 * m - 4 * b - 2 * c - n); d <= c; d++)
                    test(3, m, b, c, d);
            }
        }
    }
    for (int i = 0; i <= 3; i++)
        cout << i << " marks " << seen[i] << " queries\n";
}
