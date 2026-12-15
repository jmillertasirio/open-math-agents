#pragma once
// Exact per-list loss envelopes and their first-run corrections.

#include <cstring>
#include <memory>
#include <omp.h>
namespace subsets {
struct Stat {
    I b[MaxSize]{}, a[MaxSize]{};
    void plus(const Stat &v) {
        for (int j = 0; j < Size; j++)
            b[j] += v.b[j], a[j] += v.a[j];
    }
};
constexpr int MaxShift = MaxD * B + 3 * MaxD + 64;
struct Sampler {
    Stat *val[B + 1][B + 1][2 * Age + 1]{};
    Stat *adj[B + 1][B + 1][2 * Age + 1]{};
    int v[B + 2]{}, g[B + 2]{}, raw[1 << MaxMark][MaxShift]{};
    I visits = 0;
    // Each D-wide block holds one contribution per residue class.
    void make(int m, int h, int *cost) {
        fill_n(cost, Size, 0);
        cost[0] = 1;
        for (int mask = 1; mask < S; mask++) {
            int mark = bit_floor(unsigned(mask)), u = mask - mark;
            int *C = raw[mask] + 2 * D + 16;
            int a = V[mark], l = V[u], top = V[mask] * m;
            fill_n(C, top + D + 13, 0);
            if (!u)
                for (int i = 0; i <= h; i++)
                    ++C[a * v[i]];
            else if (has_single_bit(unsigned(u))) {
                for (int i = 0; i <= h; i++) {
                    int *dst = C + a * v[i];
                    for (int j = 0; j <= h; j++)
                        ++dst[l * v[j]];
                }
            } else {
                const int *src = raw[u] + 2 * D + 16;
                for (int i = 0; i <= h; i++) {
                    int *dst = C + a * v[i];
                    for (int j = 0; j <= m * l; j++)
                        dst[j] += src[j];
                }
            }
            int r[MaxD] = {}, hi = 0;
            for (int y = top / D * D; y + D - 1 >= -D - 13; y -= D) {
                int high = hi;
#pragma omp simd reduction(max : high)
                for (int j = 0; j < D; j++) {
                    int x = y + j;
                    r[j] += Sign * ((C[x + 1] - C[x]) + (C[x + 12] - C[x + 13]));
                    high = max(high, r[j]);
                }
                if (high > hi)
                    for (int j = D - 1; j >= 0; j--)
                        if (r[j] > hi) {
                            int x = y + j;
                            int k = x <= 0 ? 0 : (x * H + m - 1) / m;
                            cost[at(mask) + k] += r[j] - hi;
                            hi = r[j];
                        }
            }
        }
    }
    void go(int m, int h, int age, bool descend = true) {
        visits++;
        int p = g[h], r = age + (p * 2 > m ? Age : 0), a = h ? h - m / p : 0;
        auto &ptr = val[m][h][r];
        if (!ptr)
            ptr = new Stat;
        int price[MaxSize];
        make(m, h, price);
        for (int i = 0; i < Size; i++)
            ptr->b[i] += price[i], ptr->a[i] += I(price[i]) * a;
        auto credit = [&](int fresh, int k, int times) {
            if (!times)
                return;
            int target = k == 1 ? (min(Age, age + 1) + fresh * Age) : fresh;
            auto &ptr = adj[k][h][target];
            if (!ptr)
                ptr = new Stat;
            for (int j = 0; j < Size; j++)
                ptr->b[j] += I(price[j]) * times;
        };
        int avail = B - m;
        for (int k = 1; k * (m + 1) <= avail; k++)
            credit(1, k, avail / k - m);
        if (h)
            for (int k = 1; k * m <= 2 * avail; k++) {
                int times = 0;
                for (int j = h - 2; j >= 0; j--) {
                    int x = m - v[j];
                    if (x * k > avail)
                        break;
                    if (x % p)
                        times++;
                }
                credit(0, k, times);
            }
        if (!descend)
            return;
        for (int i = h - 1; i >= 0; i--) {
            int q = m - v[i];
            if (q > avail)
                break;
            if (q == p || q % p) {
                v[h + 1] = m + q;
                g[h + 1] = q;
                go(m + q, h + 1, q == p ? 0 : min(Age, age + 1));
            }
        }
        if (h)
            for (int q = m + 1; q <= avail; q++) {
                v[h + 1] = m + q;
                g[h + 1] = q;
                go(m + q, h + 1, min(Age, age + 1));
            }
    }
};
void compute() {
    I bound = 1;
    for (int j = 0; j < Flags; j++)
        bound *= B + 1;
    assert(bound * Peak < INT_MAX);
    vector<unique_ptr<Sampler>> data;
    vector<pair<int, int>> tasks;
    for (int p = 0; p <= B; p++) {
        tasks.emplace_back(p, 0);
        if (p)
            for (int q = p; p + q <= B; q++)
                tasks.emplace_back(p, q);
    }
#pragma omp parallel
    {
        auto holder = make_unique<Sampler>();
        auto &s = *holder;
#pragma omp for schedule(dynamic)
        for (int z = 0; z < int(tasks.size()); z++) {
            auto [p, q] = tasks[z];
            s.v[1] = s.g[1] = p;
            if (q) {
                s.v[2] = p + q;
                s.g[2] = q;
                s.go(p + q, 2, p == q ? 0 : 2);
            } else
                s.go(p, p != 0, p != 0, false);
        }
#pragma omp critical
        data.push_back(move(holder));
    }
    I all = 0;
    for (auto &s : data)
        all += s->visits;
    assert(all == (B == 32 ? 4133 : B == 64 ? 81138 : B == 128 ? 2581348 : 134363132));
    cout << D << " : " << all << " lists, " << Size << " weights\n";
    for (int u = 0; u < 2; u++) {
        ofstream f(source() + (u ? ".pre" : ".val"));
        I n = 0;
        for (int i = 0; i <= B; i++)
            for (int j = 0; j <= B; j++)
                for (int r = 0; r <= 2 * Age; r++) {
                    Stat v;
                    for (auto &s : data) {
                        auto *p = u ? s->adj[i][j][r] : s->val[i][j][r];
                        if (p)
                            v.plus(*p);
                    }
                    if (!v.b[0])
                        continue;
                    f << i << " " << j << " " << r;
                    n += v.b[0];
                    for (int l = 0; l < Size; l++) {
                        assert(v.b[l] >= 0 && v.a[l] >= 0);
                        f << " " << v.b[l];
                        if (!u)
                            f << " " << v.a[l];
                    }
                    f << "\n";
                }
        f.close();
        assert(f && n + u == all);
    }
    for (auto &s : data) {
        for (auto a : {s->val, s->adj})
            for (int i = 0; i <= B; i++)
                for (int j = 0; j <= B; j++)
                    for (auto *p : a[i][j])
                        delete p;
    }
}
} // namespace subsets
