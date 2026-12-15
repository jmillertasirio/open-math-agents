// Separate root losses from the costs of the deeper terms.
#define BANDS
#include "../forest/Plan.hpp"
#include <omp.h>
namespace forest {
constexpr int ncol = 32;
using Price = array<R, ncol>;
string number(R x) {
    assert(isfinite(x) && 0 <= x && x < 0x1p117L);
    __int128_t y = __int128_t(ceil(x));
    string v;
    do {
        v += char('0' + y % 10);
        y /= 10;
    } while (y);
    reverse(v.begin(), v.end());
    return v;
}
void solve(const Plan &p) {
    auto t0 = omp_get_wtime();
    int n = p.jobs.size(), size = p.b - p.a;
    constexpr int batch = 128;
    int count = (n + batch - 1) / batch;
    vector<vector<Price>> by(count, vector<Price>(size));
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
                assert(1 <= step && step <= 15 && step != 8);
                if (q.cut && q.d.size() == 1)
                    step += 16;
                for (int j = 0; j < size; j++)
                    by[i][j][step] += price.value(grid[p.a + 1 + j]);
            }
        }
        bounds::check_rounding();
    }
    vector<Price> total(size);
    for (auto &v : by)
        for (int j = 0; j < size; j++)
            for (int d = 1; d < ncol; d++)
                total[j][d] += v[j][d];
    for (int j = 0; j < size; j++) {
        cout << grid[p.a + 1 + j];
        for (R x : total[j])
            cout << "\t" << number(x);
        cout << "\n";
    }
    cout.flush();
    cerr << n << " jobs for " << p.hi << " in " << omp_get_wtime() - t0 << " seconds\n";
}
} // namespace forest
int main(int argc, char **argv) {
    bounds::start_rounding();
    forest::prepare();
    assert(argc > 1);
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    for (int i = 1; i < argc; i++)
        forest::solve(forest::Plan(std::stoi(argv[i])));
    bounds::check_rounding();
}
