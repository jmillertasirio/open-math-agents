// Exact signed prefixes for small marked lists. See the compact marked recurrence.
#include <array>
#include <sstream>
#define main compactMain
#include "../../compact/compact.cpp"
#undef main

namespace exact {
constexpr int limit[] = {0, 1536, 672, 156, 56, 31, 20};
constexpr int topZ = 1 << 19;
constexpr int levels = 19;
struct Job {
    int d, sgn;
    vector<int> w;
    string file;
};
vector<Job> work[7];
void read() {
    ifstream input("compute.txt");
    assert(input);
    string line;
    while (getline(input, line)) {
        istringstream in(line);
        int v;
        in >> v;
        assert(in && 7 <= abs(v) && abs(v) <= 64);
        Job j{abs(v), v > 0 ? 1 : -1, {}, "A" + to_string(v)};
        int a;
        while (in >> a) {
            assert(a >= 1);
            j.w.push_back(a);
            j.file += "_" + to_string(a);
        }
        assert(in.eof() && j.w.size() <= 6 && is_sorted(j.w.begin(), j.w.end()) &&
               accumulate(j.w.begin(), j.w.end(), 0) == j.d - 1);
        work[j.w.size()].push_back(move(j));
    }
}
template <int F> struct Term {
    array<T, F> b;
    I value;
};
template <int F> void gather(vector<Term<F>> &out, int m, int u, Code s, int pos, Term<F> &t) {
    for (int v = 0; v <= u; v++) {
        auto w = push(s, v);
        I a = query(m, w);
        assert(a >= 1);
        if (a == 1)
            continue;
        t.b[pos] = v;
        if (!pos) {
            t.value = a - 1;
            out.push_back(t);
        } else
            gather<F>(out, m, v, w, pos - 1, t);
    }
}
template <int F> void compute(const Job &job, const vector<vector<Term<F>>> &source) {
    const int d = job.d, B = limit[F];
    vector<I> raw[levels];
    int top[levels];
    for (int p = 0; p < levels; p++) {
        I c = I(2 * d) << p;
        top[p] = min<I>(topZ / c, ((B + 1) * (c - d + 1) + d - 1) / c);
        raw[p].resize(c * top[p] + 1);
    }
    // The constant period set belongs to every selection. Add the remaining
    // contributions only for selections which admit more than that one set.
    for (int m = 0; m <= B; m++) {
        vector<I> x(1, 1);
        for (int w : job.w) {
            vector<I> y(x.size() + m * w);
            for (int i = 0; i < int(y.size()); i++) {
                if (i < int(x.size()))
                    y[i] = x[i];
                if (i >= w)
                    y[i] += y[i - w];
                if (i >= (m + 1) * w)
                    y[i] -= x[i - (m + 1) * w];
                assert(y[i] >= 0);
            }
            x.swap(y);
        }
        const int r = m * (d - 1);
        assert(int(x.size()) == r + 1);
        for (const auto &t : source[m]) {
            auto a = t.b;
            do {
                int z = 0;
                for (int i = 0; i < F; i++)
                    z += a[i] * job.w[i];
                x[z] += t.value;
            } while (next_permutation(a.begin(), a.end()));
        }
        for (int p = 0; p < levels; p++) {
            I c = I(2 * d) << p;
            auto &v = raw[p];
            I first = max<I>(0, c * (m - top[p]));
            for (I j = first; j <= r; j++)
                v[c * m - j] += x[j];
        }
    }
    ofstream out(job.file + ".peak");
    for (int p = 0; p < levels; p++) {
        I c = I(2 * d) << p;
        auto &x = raw[p];
        vector<I> y(d);
        I record = 0;
        auto get = [&](int i) { return i >= 0 ? x[i] : I(0); };
        out << top[p];
        for (int i = 0; i < int(x.size()); i++) {
            int z = i - d;
            I &v = y[i % d];
            v += job.sgn * ((get(z - 1) - get(z)) + (get(z - 12) - get(z - 13)));
            record = max(record, v);
            if (i % c == 0)
                out << " " << record;
        }
        out << "\n";
    }
    out.close();
    assert(out);
}
template <int F> void run() {
    int B = limit[F];
    assert((B << F) <= n);
    W total = 0;
    for (int i = 0; i <= B; i++) {
        W t = query(i, 0);
        for (int j = 0; j < F; j++)
            t *= i + 1;
        total += t;
    }
    assert(8 * total < INT64_MAX);
    vector<vector<Term<F>>> source(B + 1);
#pragma omp parallel for schedule(dynamic)
    for (int m = 0; m <= B; m++) {
        Term<F> term{};
        gather<F>(source[m], m, m, 0, F - 1, term);
    }
    size_t size = 0;
    for (auto &v : source)
        size += v.size();
    cerr << F << " marks, " << size << " terms, " << work[F].size() << " rows @"
         << omp_get_wtime() - start << endl;
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < int(work[F].size()); i++)
        compute<F>(work[F][i], source);
    cerr << "Done " << F << " @" << omp_get_wtime() - start << endl;
}
} // namespace exact
int main() {
    start = omp_get_wtime();
    exact::read();
    n = target = 3072;
    init();
    build_dir();
    for (int lo = 1; lo <= target;) {
        int x = min(target, 3 * lo / 2);
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); ++j)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    exact::run<4>();
    exact::run<3>();
    exact::run<5>();
    exact::run<6>();
    exact::run<1>();
    exact::run<2>();
    cout << "All prefix scans completed.\n";
    return 0;
}
