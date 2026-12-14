// Generate the input to the window calculation by counting only progression starts.
// Compile with assertions.  Usage: ./starts N [steps.tsv] > ages.tsv
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <numeric>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int Max = 1024, Main = 40, Short = 96, Age = 7;
int N, L;
I visited, starts;
struct Tally {
    I age[8]{}, active{};
    void add(const Tally &t) {
        for (int j = 0; j <= Age; j++)
            age[j] += t.age[j];
        active += t.active;
    }
    void one(int r, int w) {
        age[r]++;
        active += w;
    }
    I num() const {
        return accumulate(age, age + 8, I(0));
    }
};
Tally out[Max + 1][Max + 1];
vector<Tally> table[Main + 1];
// Separate counts for cross-checking the step decomposition.
I step[Max + 1][Max + 1];
void enter(int m, int h, int r, int d, int u) {
    assert(2 <= d && d <= m && m <= N && u >= 0);
    ++starts;
    if (d <= Main && h < Short) {
        table[d][m * Short + h].one(r, u);
    } else {
        for (; m <= N; m += d) {
            out[m][h].one(r, u);
            step[d][m]++;
        }
    }
}
// The front gap is at index h.  w is the coefficient of the first free gap.
int gap[Max + 1], w[Max + 1];
// Continue with forced gaps only. Record even when a further copy will not fit.
void forced(int m, int h, int a, int d) {
    ++visited;
    int q = gap[h], b = w[h];
    int x = m + q;
    int t = d + b;
    enter(x, h + 1, 0, t, h - m / q);
    if (x + q <= N) {
        gap[h + 1] = q;
        w[h + 1] = b;
        forced(x, h + 1, 0, t);
    }
    int p = q, r = min(Age, a + 1);
    for (int i = h - 1; i > 0; i--) {
        p += gap[i];
        if (p > N - m)
            break;
        b += w[i];
        if (p % q) {
            enter(m + p, h + 1, r, d + b, 0);
            if (m + 2 * p <= N) {
                gap[h + 1] = p;
                w[h + 1] = b;
                forced(m + p, h + 1, r, d + b);
            }
        }
    }
}
// A tail of length m needs room for the gap m+1 and at least one copy.
void tail(int m, int h, int a) {
    gap[h + 1] = m + 1;
    w[h + 1] = 1;
    forced(2 * m + 1, h + 1, min(a + 1, Age), 1);
    w[h + 1] = 0;
    if (h) {
        int p = 0, q = gap[h];
        for (int i = h; i > 0; i--) {
            p += gap[i];
            if (p > L - m)
                break;
            if (p == q || p % q) {
                gap[h + 1] = p;
                tail(m + p, h + 1, p == q ? 0 : min(a + 1, Age));
            }
        }
    }
    for (int p = m + 1; p <= L - m; p++) {
        gap[h + 1] = p;
        tail(m + p, h + 1, min(a + 1, Age));
    }
}
int main(int argc, char **argv) {
    if (argc != 2 && argc != 3)
        return 1;
    N = stoi(argv[1]);
    assert(2 <= N && N <= Max);
    L = (N - 2) / 3;
    cout.exceptions(ios::failbit | ios::badbit);
    for (int d = 2; d <= Main; d++)
        table[d].resize((N + 1) * Short);
    tail(0, 0, 0);
    // For small steps and heights accumulate along each residue class.
    for (int d = 2; d <= Main; d++) {
        auto &a = table[d];
        for (int m = 1; m <= N; m++)
            for (int h = 2; h < Short && h <= m; h++) {
                auto &t = a[m * Short + h];
                if (m >= d)
                    t.add(a[(m - d) * Short + h]);
                out[m][h].add(t);
                step[d][m] += t.num();
            }
    }
    cout << "m\th\tactive\t0\t1\t2\t3\t4\t5\t6\t7\n";
    I all = 0;
    for (int m = 2; m <= N; m++) {
        I z = 0;
        for (int h = 2; h <= m; h++) {
            const auto &x = out[m][h];
            if (x.num()) {
                z += x.num();
                cout << m << '\t' << h << '\t' << x.active;
                for (I y : x.age)
                    cout << '\t' << y;
                cout << '\n';
            }
        }
        for (int d = 2; d <= m; d++) {
            all += step[d][m];
            z -= step[d][m];
        }
        assert(z == 0);
    }
    if (argc == 3) {
        ofstream f;
        f.exceptions(ios::failbit | ios::badbit);
        f.open(argv[2]);
        for (int m = 2; m <= N; m++) {
            f << m;
            for (int d = 2; d <= m; d++)
                f << '\t' << step[d][m];
            f << '\n';
        }
        f.close();
    }
    cerr << "Visits " << visited << " starts " << starts << " forced outputs " << all << " cpu "
         << double(clock()) / CLOCKS_PER_SEC << endl;
}
