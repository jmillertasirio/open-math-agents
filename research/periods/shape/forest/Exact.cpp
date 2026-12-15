// Convolve the computed series with the indicated geometric factors.
#include "Plan.hpp"
#include <omp.h>
namespace forest {
using Block = array<vector<Big>, lastRoot + 1>;
void solve(const Plan &p, const string &folder) {
    const auto started = omp_get_wtime();
    int n = p.jobs.size();
    vector<Block> work(omp_get_max_threads());
    for (auto &block : work)
        for (auto &v : block)
            v.resize(p.hi + 1);
#pragma omp parallel
    {
        Block &area = work[omp_get_thread_num()];
        vector<Big> x(p.hi + 1), h(x.size());
#pragma omp for schedule(dynamic, 4)
        for (int c = 0; c < n; c++) {
            const Job &q = p.jobs[c];
            if (!q.cut)
                continue;
            int v = accumulate(q.d.begin(), q.d.end(), 0);
            int last = p.hi - v;
            if (last < 0)
                continue;
            fill_n(x.data(), last + 1, 0);
            if (q.cut > 0)
                x[0] = 1;
            else {
                int a = 2 * q.d.back(), g = a;
                for (int w : q.b)
                    g = gcd(g, w);
                string name = folder + "/h_" + to_string(a / g);
                for (int w : q.b)
                    name += "_" + to_string(w / g);
                ifstream f(name, ios::binary);
                checkpoint::get(f, h.data(), last / g + 1);
                assert(h[0] == 1);
                for (int j = 0; j <= last / g; j++) {
                    assert(h[j] >= 0);
                    x[j * g] = h[j];
                }
            }
            for (int w : {1, 12})
                for (int j = last; j >= w; j--)
                    assert(!__builtin_sub_overflow(x[j], x[j - w], &x[j]));
            for (int w : q.d)
                for (int j = w; j <= last; j++)
                    assert(!__builtin_add_overflow(x[j], x[j - w], &x[j]));
            auto &t = area[q.d.front()];
            for (int j = 0; j <= last; j++) {
                Big y;
                assert(!__builtin_mul_overflow(x[j], Big(q.coef), &y));
                assert(!__builtin_add_overflow(t[v + j], y, &t[v + j]));
            }
        }
    }
    ofstream f("known" + to_string(p.hi) + ".bin", ios::binary);
    for (int d = 1; d <= lastRoot; d++) {
        auto &out = work[0][d];
        for (int i = 1; i < int(work.size()); i++)
            for (int j = 0; j <= p.hi; j++)
                assert(!__builtin_add_overflow(out[j], work[i][d][j], &out[j]));
        if (d == 1)
            for (int j = 0; j <= p.hi; j += 2)
                assert(!out[j]);
        checkpoint::put(f, out.data(), out.size());
    }
    f.close();
    assert(f);
    cerr << n << " jobs for " << p.hi << " in " << omp_get_wtime() - started << " seconds\n";
}
} // namespace forest
int main(int argc, char **argv) {
    assert(argc > 2);
    for (int i = 2; i < argc; i++)
        forest::solve(forest::Plan(std::stoi(argv[i])), argv[1]);
}
