// Project the joint counts for three independent borders to (4m-u, v+bw).
#include <array>
#include <memory>
#define main compactMain
#include "../../compact/compact.cpp"
#undef main
struct P {
    int a, b;
};
constexpr P weights[] = {{1, 2}, {1, 4}};
constexpr int D = std::size(weights);
int L;
struct Counter {
    vector<I> H[D];
    void init() {
        for (int d = 0; d < D; d++)
            H[d].resize((4 * L + 1) * ((weights[d].a + weights[d].b) * L + 1));
    }
    void add(int m, int u, int v, int w, I k) {
        int z = 4 * m - u;
        for (int d = 0; d < D; d++) {
            int a = weights[d].a, b = weights[d].b, s = (a + b) * L + 1;
            I *h = H[d].data() + z * s;
            h[a * v + b * w] += k;
            if (v != w)
                h[a * w + b * v] += k;
        }
    }
    void tally(int m) {
        I y = query(m, 0);
        for (int a = 0; a <= m; a++)
            for (int b = 0; b <= a; b++) {
                Code two = push(a, b);
                I p = query(m, two);
                assert(0 <= p && p <= y);
                for (int c = b; c >= 0 && 8 * m - 4 * a - 2 * b - c <= n; --c) {
                    I t = !c || c == b ? p : query(m, push(two, c));
                    assert(0 <= t && t <= p);
                    add(m, a, b, c, t);
                    if (a != b)
                        add(m, b, a, c, t);
                    if (c != b)
                        add(m, c, a, b, t);
                }
            }
    }
};
int main(int argc, char **argv) {
    assert(argc == 4);
    start = omp_get_wtime();
    n = stoi(argv[1]);
    L = stoi(argv[2]);
    assert(n > 0 && n % 8 == 0 && n <= 4096 && L > 0 && L <= min(768, n / 4));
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
    // Use an upper bound for every individual entry, summing over the selected
    // u and v. Given m, u, v and both projections, w has at most one choice.
    W bound = 0;
    for (int l = 0; l <= L; l++)
        bound += W(query(l, 0)) * (l + 1);
    assert(bound < INT64_MAX);
    vector<Counter> z(omp_get_max_threads());
#pragma omp parallel
    {
        auto &r = z[omp_get_thread_num()];
        r.init();
#pragma omp for schedule(dynamic, 1)
        for (int m = 0; m <= L; m++) {
            if (m % 32 == 0)
                cerr << m << " @" << omp_get_wtime() - start << endl;
            r.tally(m);
        }
    }
    ofstream out(argv[3], ios::binary);
    for (int d = 0; d < D; d++) {
        auto &q = z[0].H[d];
        for (int j = 1; j < (int)z.size(); j++)
            for (size_t i = 0; i < q.size(); i++)
                q[i] += z[j].H[d][i];
        W s = 0;
        for (auto x : q) {
            assert(x >= 0);
            s += x;
        }
        assert(s < INT64_MAX);
        cout << d << " " << I(s) << endl;
        out.write(reinterpret_cast<const char *>(q.data()), q.size() * sizeof(I));
        assert(out);
    }
    out.close();
    assert(out);
    return 0;
}
