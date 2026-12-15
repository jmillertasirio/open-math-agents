#include <cassert>
#include <array>
#include <iterator>
#define main compactMain
#include "../../compact/compact.cpp"
#undef main
#include "Weights.hpp"
using namespace histograms;
struct Histogram {
    vector<I> x;
    void init(int m, int d) {
        x.resize(d * m + 1);
    }
    void save(ofstream &f) {
        f.write((const char *)x.data(), x.size() * 8);
        assert(f);
        vector<I>().swap(x);
    }
};
struct Row {
    Histogram p[size(pairs)], t[size(triples)];
};
template <int d = 0> inline void pair_add(Row &v, int a, int b, I y) {
    if constexpr (d < size(pairs)) {
        constexpr int s = pairs[d][0], t = pairs[d][1];
        v.p[d].x[s * a + t * b] += y;
        if (b != a)
            v.p[d].x[t * a + s * b] += y;
        pair_add<d + 1>(v, a, b, y);
    }
}
template <int d = 0> inline void add(Row &v, int a, int b, int c, I y) {
    if constexpr (d < size(triples)) {
        constexpr int r = triples[d][0], s = triples[d][1], t = triples[d][2];
        auto x = v.t[d].x.data();
        x[r * a + s * b + t * c] += y;
        if (b != c) {
            x[r * a + s * c + t * b] += y;
            x[r * c + s * a + t * b] += y;
        }
        if (a != b) {
            x[r * b + s * a + t * c] += y;
            x[r * b + s * c + t * a] += y;
        }
        if (a != b && b != c)
            x[r * c + s * b + t * a] += y;
        add<d + 1>(v, a, b, c, y);
    }
}
void compute(Row &v, int m) {
    bool tri = 8 * m <= n;
    I count = query(m, 0);
    W bound = W(count) * (m + 1) * (m + 1) * (tri ? m + 1 : 1);
    assert(0 < count && bound < INT64_MAX);
    for (int i = 0; i < (int)size(pairs); i++)
        v.p[i].init(m, pairs[i][0] + pairs[i][1]);
    if (tri)
        for (int i = 0; i < (int)size(triples); i++)
            v.t[i].init(m, triples[i][0] + triples[i][1] + triples[i][2]);
    for (int a = 0; a <= m; a++)
        for (int b = 0; b <= a; b++) {
            Code two = push(a, b);
            I r = query(m, two);
            assert(r >= 0 && r <= count);
            pair_add(v, a, b, r);
            if (tri) {
                add(v, a, b, b, r);
                for (int c = 0; c < b; c++) {
                    I y = c ? query(m, push(two, c)) : r;
                    assert(y >= 0 && y <= r);
                    add(v, a, b, c, y);
                }
            }
        }
}
int main(int argc, char **argv) {
    assert(argc == 3);
    start = omp_get_wtime();
    n = stoi(argv[1]);
    assert(n > 0 && n % 8 == 0 && n <= 5376);
    target = n;
    init();
    build_dir();
    for (int lo = 1; lo <= target;) {
        int x = min(target, 3 * lo / 2);
        cerr << "Base " << lo << " to " << x << " @" << omp_get_wtime() - start << endl;
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); ++j)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    ofstream f(argv[2], ios::binary);
    assert(f);
    vector<Row> r(n / 4 + 1);
    for (int i = 0; i <= n / 4; i += 24) {
        int k = min(i + 24, n / 4 + 1);
#pragma omp parallel for schedule(dynamic, 1)
        for (int m = i; m < k; m++)
            compute(r[m], m);
        for (int m = i; m < k; m++) {
            for (auto &v : r[m].p)
                v.save(f);
            if (8 * m <= n)
                for (auto &v : r[m].t)
                    v.save(f);
        }
        cerr << "output " << k - 1 << " @" << omp_get_wtime() - start << endl;
    }
    f.close();
    assert(f);
}
