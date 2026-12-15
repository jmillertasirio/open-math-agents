// Decomposition by the least period, with all added borders explicit.
// Exclude the constant set in the recursive states.
#pragma once
#ifdef NDEBUG
#error Enable runtime checks
#endif
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <numeric>
#include <omp.h>
namespace arcs {
using namespace std;
using Id = int;
constexpr int limit = 8192;
using Trace = array<int, 16>;
struct Node {
    int a, b; // largest two marks
    int max_n;
    Id tail; // index of row with the head removed
    Id link; // prepend r at link+r
};
struct Graph {
    vector<Node> rows;
    vector<vector<int>> divisors;
    vector<int16_t> gd;
    int N;
    Id attach(int a, Id tail) const {
        assert(a > rows[tail].a);
        while (rows[tail].b && a <= rows[tail].a + rows[tail].b) {
            int p = a - rows[tail].a;
            tail = rows[tail].tail;
            do {
                p = gd[p * (N + 1) + (a - rows[tail].a)];
                tail = rows[tail].tail;
            } while (rows[tail].a >= p);
            assert(p > 0);
            tail = rows[tail].link + (a - p);
            assert(tail > 0 && tail < int(rows.size()) && rows[tail].a == a - p);
        }
        Id idx = rows[tail].link + a;
        assert(idx >= 1 && idx < int(rows.size()) && rows[idx].a == a && rows[idx].tail == tail);
        return idx;
    }
    Graph(int n) : divisors(n + 1), gd((n + 1) * (n + 1)), N(n) {
        assert(1 <= n && n <= limit);
        for (int i = 2; i <= n; i++)
            for (int j = i; j <= n; j += i)
                divisors[j].push_back(i);
        for (int i = 1; i <= N; i++)
            for (int j = 0; j <= i; j++)
                gd[i * (n + 1) + j] = gd[j * (n + 1) + i] = gcd(i, j);
        rows.push_back({0, 0, n, 0, 0});
        for (Id i = 0; i < Id(rows.size()); i++) {
            auto [a, b, u, head, where] = rows[i];
            int lo = a + b + 1;
            rows[i].link = Id(rows.size()) - lo;
            for (int j = lo; 3 * j + 2 <= u; j++)
                rows.push_back({j, a, (u + j) / 2, i, 0});
        }
    }
    Id drop(Id id, int p, int n) const {
        while (rows[id].a >= p) {
            if ((n - rows[id].a) % p)
                return -1;
            id = rows[id].tail;
        }
        return id;
    }
    struct Part {
        int m, p, start;
    };
    using Stack = array<Part, 16>;
    // A state with length m, marks a[0..k), excluding least divisors
    // of p.  Here p>m/2, and m-p is one of the required borders or zero.
    template <class Apply>
    void descend(int m, int k, Trace a, int p, int level, Stack &z, bool pos, Apply &apply) const {
        assert(level < 16 && m >= 1 && k < 16);
        int b = k ? a[0] : 0;
        if (!b || 2 * b < m) {
            Id child = 0;
            for (int i = k - 1; i >= 0; i--)
                child = attach(a[i], child);
            assert(m <= rows[child].max_n);
            if (m > 1)
                apply(m, child, z, level, pos);
            if (!p)
                return;
            pos = !pos;
        }
        int start = (2 * b >= m) ? m - b : p;
        for (int v : divisors[start]) {
            if (v * 2 > m || ((2 * b >= m) && p && p % v == 0))
                continue;
            int u = 0;
            while (u < k && a[u] >= v && (m - a[u]) % v == 0)
                u++;
            if (u < k && a[u] >= v)
                continue;
            go(m, k - u, &a[u], v, level, z, pos, apply);
        }
    }
    template <class Apply>
    void go(int m, int cnt, const int *a, int p, int level, Stack &z, bool pos,
            Apply &apply) const {
        int x = m % p, y = p + x;
        assert(y < m && level < 16 && p >= 2 && m >= 2 * p);
        z[level] = {m, p, y};
        Trace t{};
        int i = 0, k = 0;
        assert(cnt < 15);
        while (i < cnt && a[i] > x)
            t[k++] = a[i++];
        if (x && (i == cnt || a[i] != x))
            t[k++] = x;
        while (i < cnt)
            t[k++] = a[i++];
        descend(y, k, t, p, level + 1, z, pos, apply);
    }
    template <class Apply> void forced(int m, Id id, Apply &apply) const {
        int b = rows[id].a;
        Stack z{};
        assert(m > 2 * b && m <= rows[id].max_n);
        auto use = [&](int p, Id h) {
            Trace t{};
            int cnt = 0;
            while (h) {
                t[cnt++] = rows[h].a;
                h = rows[h].tail;
            }
            go(m, cnt, t.data(), p, 0, z, true, apply);
        };
        for (int p : divisors[m - b]) {
            if (p > b)
                break;
            int j = drop(id, p, m);
            if (j >= 0)
                use(p, j);
        }
        for (int p = max(b + 1, 2); 2 * p <= m; p++)
            use(p, id);
    }
    // Nonconstant values on a free child of length j.  The constant
    // child is accounted for separately.  j=a contributes no new mark.
    template <class Apply> void free_child(int j, Id id, Apply &apply) const {
        if (j <= 1)
            return;
        if (j == rows[id].a)
            id = rows[id].tail;
        Stack z{};
        if (2 * rows[id].a < j)
            apply(j, id, z, 0, true);
        else {
            Trace t{};
            int k = 0;
            while (id) {
                t[k++] = rows[id].a;
                id = rows[id].tail;
            }
            descend(j, k, t, 0, 0, z, true, apply);
        }
    }
};
} // namespace arcs
