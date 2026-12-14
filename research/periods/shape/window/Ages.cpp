// Count the non-free lists by length, height and number of initial singleton runs.
// Ages are capped at seven. For age zero also count eligible switches.
#if defined(NDEBUG)
#error Enable assertions.
#endif
#include <string>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
using namespace std;
using I = int64_t;
constexpr int Max = 1024, Age = 7;
struct Row {
    I runs[8], active;
};
Row countBy[Max + 1][Max + 1];
int Q[Max + 1];
int n;
I visited;
// Enumerate only while a further leading copy is possible.
void visit(int m, int h, int r) {
    ++visited;
    int rest = n - m;
    int next = min(r + 1, Age);
    if (h) {
        int q = Q[h - 1];
        auto &z = countBy[h + 1][m + q];
        z.runs[0]++;
        z.active += h - m / q;
        if (2 * q <= rest) {
            Q[h] = q;
            visit(m + q, h + 1, 0);
        }
        int p = q;
        for (int i = h - 2; i >= 0; --i) {
            p += Q[i];
            if (p > rest)
                break;
            if (p % q) {
                countBy[h + 1][m + p].runs[next]++;
                if (2 * p <= rest) {
                    Q[h] = p;
                    visit(m + p, h + 1, next);
                }
            }
        }
    }
    for (int p = m + 1; p <= rest / 2; ++p) {
        Q[h] = p;
        visit(m + p, h + 1, next);
    }
}
int main(int argc, char **argv) {
    if (argc != 2) {
        cerr << "Usage: Ages N\n";
        return 1;
    }
    n = stoi(argv[1]);
    assert(n > 0 && n <= Max);
    cout.exceptions(ios::failbit | ios::badbit);
    visit(0, 0, 0);
    cout << "m\th\tactive\t0\t1\t2\t3\t4\t5\t6\t7\n";
    I all = 0;
    for (int m = 1; m <= n; m++)
        for (int h = 1; h <= m; h++) {
            auto &z = countBy[h][m];
            I total = 0;
            for (auto a : z.runs)
                total += a;
            if (!total)
                continue;
            cout << m << '\t' << h << '\t' << z.active;
            for (auto a : z.runs)
                cout << '\t' << a;
            cout << '\n';
            all += total;
        }
    if (n == Max)
        assert(all == 189308663117LL && visited == 74585078815LL);
    cerr << "Visits " << visited << " forced outputs " << all << " cpu "
         << double(clock()) / CLOCKS_PER_SEC << endl;
}
