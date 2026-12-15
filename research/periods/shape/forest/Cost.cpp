// Sum upper bounds for the residual terms of each expansion.
#include "Plan.hpp"
#include <omp.h>
namespace forest {
void solve(const Plan &p) {
    auto t0 = omp_get_wtime();
    int n = p.jobs.size(), size = p.b - p.a;
    constexpr int batch = 128;
    int count = (n + batch - 1) / batch;
    vector<vector<Roots>> by(count, vector<Roots>(size));
#pragma omp parallel
    {
        bounds::start_rounding();
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < count; i++) {
            for (int c = i * batch; c < min(n, (i + 1) * batch); c++) {
                const Job &q = p.jobs[c];
                if (q.cut < 0)
                    continue;
                Bound price(q, p.hi, 96, true);
                if (price.bumps.empty())
                    continue;
                int step = q.d.front();
                for (int j = 0; j < size; j++)
                    by[i][j][step] += price.value(grid[p.a + 1 + j]);
            }
        }
        bounds::check_rounding();
    }
    vector<Roots> total(size);
    for (auto &v : by)
        for (int j = 0; j < size; j++)
            for (int d = 1; d <= lastRoot; d++)
                total[j][d] += v[j][d];
    for (int j = 0; j < size; j++) {
        I upper = grid[p.a + 1 + j];
        R scale = counts::phi(grid[p.a + j] / 8).lo;
        cout << upper;
        for (int d = 1; d <= lastRoot; d++) {
            R x = total[j][d];
            assert(x >= 0 && isfinite(x));
            if (p.hi <= 8192) {
                assert(x < 0x1p63L);
                cout << " " << int64_t(ceil(x));
            } else
                cout << " " << x / scale;
        }
        cout << " " << accumulate(total[j].begin() + 2, total[j].end(), R(0)) / scale << "\n";
    }
    cout.flush();
    checkpoint::save(("error" + to_string(p.hi) + ".bin").c_str(), total);
    cerr << n << " jobs for " << p.hi << " in " << omp_get_wtime() - t0 << " seconds\n";
}
} // namespace forest
int main(int argc, char **argv) {
    bounds::start_rounding();
    forest::prepare();
    assert(argc > 1);
    for (int i = 1; i < argc; i++)
        forest::solve(forest::Plan(std::stoi(argv[i])));
    bounds::check_rounding();
}
