// Progression starts for the first fifteen steps, using the archived rows.
#include "Archive.hpp"
#include <array>
#include <fstream>
#include <iostream>
#include <omp.h>
namespace early {
using namespace std;
using marked::Archive;
using I = int64_t;
using Wide = __int128_t;
constexpr int maxN = 2 * marked::maxBudget, steps = 15;
constexpr int row = maxN + 1;
struct Profile {
    int d, coeff;
    array<int, 3> b{};
};
int N;
vector<Profile> forms[4];
struct Scratch {
    array<I, marked::maxBudget + 1> value{};
    vector<I> count = vector<I>((steps + 1) * row);
    // Difference arrays for complete intervals of constant counts.
    vector<I> diff = vector<I>((steps + 1) * steps * row);
    void add(int d, int shift, I x) {
        assert(x >= 0 && x <= INT64_MAX - count[d * row + shift]);
        count[d * row + shift] += x;
    }
    void interval(int d, int stride, int l, int r, int coeff) {
        I *v = diff.data() + (d * steps + stride) * row;
        v[l] += coeff;
        if (r + stride <= N)
            v[r + stride] -= coeff;
    }
};
void read(istream &input) {
    int d, s, c;
    while (input >> d >> s >> c) {
        assert(d >= 1 && d <= steps && s >= 0 && s <= 3 && (1 << s) <= d && c > 0 && c <= 16);
        Profile p{d, c};
        for (int j = 0; j < s; j++) {
            input >> p.b[j];
            assert(input && p.b[j] >= 1);
        }
        for (int j = 0; j < s; j++)
            assert(accumulate(p.b.begin() + j, p.b.end(), 0) >= (1 << (s - j)) - 1);
        assert(accumulate(p.b.begin(), p.b.end(), 0) < d);
        assert(forms[s].empty() || d >= forms[s].back().d);
        forms[s].push_back(p);
    }
    assert(input.eof() && forms[0].size() == steps);
}
void line(const Archive &t, Scratch &v, int m, int x, int y, int hi) {
    const int a = m - x, b = m - y;
    bool unit = x + y <= m && t.gcd(x, y) == 1;
    int stop = y;
    struct Apply {
        int d, w, mu, L, R;
    };
    array<Apply, 64> jobs;
    int count = 0;
    for (auto &p : forms[3]) {
        int d = p.d, c = (d + 1) * m + d;
        if (c + 4 * x + 3 * y + 1 > N)
            break;
        int j = c + p.b[0] * x + p.b[1] * y, w = p.b[2];
        if (j + (y + 1) * w > N)
            continue;
        int r = min(m, (N - j) / w);
        assert(r <= hi);
        if (unit) {
            v.interval(d, w, j + (y + 1) * w, j + r * w, p.coeff);
            continue;
        }
        stop = max(stop, r);
        assert(count < int(jobs.size()));
        jobs[count++] = {d, w, p.coeff, j, r};
    }
    if (!count)
        return;
    // With x+y<=m the first two periods force their gcd.
    if (x + y <= m) {
        int g = t.gcd(x, y);
        for (int z = y + 1; z <= stop; z++) {
            int p = z <= m - g ? t.gcd(g, z) : g;
            int r = m % p;
            int l = z <= m - g ? 0 : m - z;
            v.value[z] = t.any(p + r, r, l);
        }
    } else {
        for (int z = y + 1; z <= stop; z++)
            v.value[z] = t.count(m, a, b, m - z);
    }
    for (int i = 0; i < count; i++) {
        auto [d, w, mu, l, r] = jobs[i];
        assert(mu == 1);
        I *dst = v.count.data() + d * row + l;
        for (int z = y + 1; z <= r; z++) {
            assert(v.value[z] > 0 && v.value[z] <= INT64_MAX - dst[z * w]);
            dst[z * w] += v.value[z];
        }
    }
}
void starts(const Archive &t, Scratch &v, int m) {
    int n = N / 2;
    for (auto &p : forms[0]) {
        int d = p.d, z = (d + 1) * m + d;
        if (z <= N)
            v.add(d, z, t.count(m));
    }
    for (int x = 1; x <= min({m, n - m, N - 3 * m - 2}); x++) {
        auto one = t.count(m, m - x);
        assert(one > 0 && one <= INT64_MAX / 16);
        for (auto &p : forms[1]) {
            int d = p.d, z = (d + 1) * m + d;
            if (z + x > N)
                break;
            z += p.b[0] * x;
            if (z <= N)
                v.add(d, z, p.coeff * one);
        }
        int end = min({m, n - m - 2 * x, N - 5 * m - 4 - 2 * x});
        for (int y = x + 1; y <= end; y++) {
            I two = t.count(m, m - x, m - y);
            assert(two > 0 && two <= one);
            for (auto &p : forms[2]) {
                int d = p.d, z = (d + 1) * m + d;
                if (z + 2 * x + y > N)
                    break;
                z += p.b[0] * x + p.b[1] * y;
                if (z <= N)
                    v.add(d, z, p.coeff * two);
            }
            int hi = min({m, n - m - 4 * x - 2 * y, N - 9 * m - 8 - 4 * x - 2 * y});
            if (hi > y)
                line(t, v, m, x, y, hi);
        }
    }
}
string decimal(Wide n) {
    assert(n >= 0);
    string s;
    do {
        s += char('0' + n % 10);
        n /= 10;
    } while (n > 0);
    reverse(s.begin(), s.end());
    return s;
}
void evaluate(const Archive &t) {
    const double started = omp_get_wtime();
    vector<Scratch> work(omp_get_max_threads());
    for (int first = 0; first <= N / 2; first += 128) {
#pragma omp parallel for schedule(dynamic, 1)
        for (int m = first; m < min(first + 128, 1 + N / 2); m++)
            starts(t, work[omp_get_thread_num()], m);
        cerr << first << " @" << omp_get_wtime() - started << " s" << endl;
    }
    vector<array<Wide, steps + 1>> a(N + 1);
    for (int d = 1; d <= steps; d++)
        for (auto &w : work) {
            for (int b = 1; b < d; b++) {
                I *x = w.diff.data() + (d * steps + b) * row;
                for (int i = 0; i <= N; i++) {
                    if (i >= b)
                        x[i] += x[i - b];
                    assert(x[i] >= 0);
                    a[i][d] += x[i];
                }
            }
            for (int i = 0; i <= N; i++)
                a[i][d] += w.count[d * row + i];
        }
    cout << "k";
    for (int d = 1; d <= steps; d++)
        cout << "\tT" << d;
    cout << "\n";
    for (int m = 1; m <= N; m++) {
        cout << m;
        for (int d = 1; d <= steps; d++) {
            if (m >= d)
                a[m][d] += a[m - d][d];
            cout << "\t" << decimal(a[m][d]);
        }
        cout << "\n";
    }
    cout.flush();
}
} // namespace early
int main(int argc, char **argv) {
    assert(argc == 4);
    early::N = std::stoi(argv[1]);
    assert(early::N % 2 == 0 && early::N >= 32 && early::N <= early::maxN);
    std::ifstream input(argv[3]);
    early::read(input);
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    marked::Archive db(argv[2], early::N / 2);
    early::evaluate(db);
}
