// Enumerate ordered positions once, then apply all compatible step profiles.
#define main compact_main
#include "../../compact/compact.cpp"
#undef main
#include <array>
#include <limits>
namespace spectrum {
constexpr int S = 4, D = 31;
struct Form {
    int d, mult;
    array<int, S> c;
};
vector<Form> forms[S + 1];
int N;
struct Scratch {
    vector<I> counts;
    array<I, 4097> line;
    array<int, S> u{};
};
vector<Scratch> work;
void add(I &a, I b) {
    assert(b >= 0 && a <= numeric_limits<I>::max() - b);
    a += b;
}
template <int s, int j = 0>
inline void visit(int m, int lo, int budget, Code code, Scratch &r, Size &queries, Size &uses) {
    // The smallest possible remaining sum at a next position x is
    // (2^k - 1)*x + (2^k - k - 1), k=s-j. Positions increase strictly.
    constexpr int k = s - j, weight = 1 << (k - 1);
    const int hi = min(m - k + 1, (budget - ((1 << k) - k - 1)) / ((1 << k) - 1));
    if constexpr (k > 1) {
        for (int x = lo; x <= hi; x++) {
            r.u[j] = x;
            visit<s, j + 1>(m, x + 1, budget - weight * x, code | (Code(m - x) << (16 * j)), r,
                            queries, uses);
        }
    } else if (lo <= hi) {
        for (int x = lo; x <= hi; x++) {
            r.line[x] = query(m, code | (Code(m - x) << (16 * j)));
            assert(r.line[x] >= 0 && r.line[x] <= (numeric_limits<I>::max() / 8));
        }
        queries += hi - lo + 1;
        // Keep the last position in a contiguous buffer.
        int min_cost = lo;
        for (int i = 0; i < j; i++)
            min_cost += (1 << (s - 1 - i)) * r.u[i];
        for (const auto &f : forms[s]) {
            int d = f.d, b = (d + 1) * m + d;
            if (b + min_cost > N)
                break;
            for (int i = 0; i < j; i++)
                b += f.c[i] * r.u[i];
            int p = f.c[j], end = min(hi, (N - b) / p);
            if (lo > end)
                continue;
            uses += end - lo + 1;
            I *dest = r.counts.data() + d * (N + 1) + b;
            for (int x = lo; x <= end; x++)
                add(dest[p * x], r.line[x] * f.mult);
        }
    }
}
template <int s> void stage() {
    Size queries = 0, uses = 0;
    const int hi = (N - (1 << s)) / ((1 << s) + 1);
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : queries, uses)
    for (int m = s; m <= hi; m++) {
        auto &r = work[omp_get_thread_num()];
        int budget = min(n - m, N - ((1 << s) + 1) * m - (1 << s));
        visit<s>(m, 1, budget, 0, r, queries, uses);
    }
    cerr << s << " positions, " << queries << " queries, " << uses << " applications. Elapsed "
         << omp_get_wtime() - start << endl;
}
void profiles() {
    int d, s, mult;
    while (cin >> d) {
        cin >> s >> mult;
        assert(cin && 1 <= d && d <= D && 0 <= s && s <= S && (1 << s) <= d && 0 < mult &&
               mult <= 8);
        auto &row = forms[s];
        assert(row.empty() || row.back().d <= d);
        Form f{d, mult, {}};
        for (int i = 0; i < s; i++) {
            cin >> f.c[i];
            assert(cin && 0 < f.c[i] && f.c[i] < d);
        }
        // Check the coefficient bound used for the pruning and row budget.
        for (int i = 0; i < s; i++)
            assert(accumulate(f.c.begin() + i, f.c.end(), 0) >= (1 << (s - i)) - 1);
        assert(accumulate(f.c.begin(), f.c.end(), 0) < d);
        row.push_back(f);
    }
    assert(cin.eof() && forms[0].size() == D);
}
void compute() {
    target = n;
    init();
    build_dir();
    for (int lo = 1; lo <= target;) {
        int x = min(target, 3 * lo / 2);
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); ++j)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    work.resize(omp_get_max_threads());
    for (auto &r : work)
        r.counts.resize((D + 1) * (N + 1));
    auto &r = work[0].counts;
    for (int m = 0; m <= n; m++) {
        I a = query(m, 0);
        assert(a >= 0 && a <= numeric_limits<I>::max() / 8);
        for (auto &f : forms[0]) {
            int k = (f.d + 1) * m + f.d;
            if (k <= N)
                add(r[f.d * (N + 1) + k], a * f.mult);
        }
    }
    stage<1>();
    stage<2>();
    stage<3>();
    stage<4>();
    for (size_t j = 1; j < work.size(); j++)
        for (size_t i = 0; i < r.size(); i++)
            add(r[i], work[j].counts[i]);
    cout << "k";
    for (int k = 1; k <= D; k++)
        cout << "\tT" << k;
    cout << '\n';
    for (int m = 1; m <= N; m++) {
        cout << m;
        for (int k = 1; k <= D; k++) {
            auto &y = r[k * (N + 1) + m];
            if (m >= k)
                add(y, r[k * (N + 1) + m - k]);
            cout << '\t' << y;
        }
        cout << '\n';
    }
    cerr << "Finished in " << omp_get_wtime() - start << " seconds\n";
}
} // namespace spectrum
int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    start = omp_get_wtime();
    spectrum::N = stoi(argv[1]);
    n = spectrum::N / 2;
    assert(1 <= n && n <= 4096 && spectrum::N % 2 == 0);
    cout.exceptions(ios::badbit | ios::failbit);
    spectrum::profiles();
    spectrum::compute();
}
