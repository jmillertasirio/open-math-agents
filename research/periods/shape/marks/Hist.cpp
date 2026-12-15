// Positive coefficients of marked series with independent choices.
// For each requested (K,C,b), output through X^K, using C m - sum b_i v_i.
#include "Archive.hpp"
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <omp.h>
namespace series {
using namespace std;
using marked::Archive;
using Wide = __uint128_t;
using I = uint64_t;
constexpr int maxTerms = 64;
constexpr int maxN = 131072;

struct Task {
    int n, c, s, l;
    array<int, 3> b{};
    string name;
};
struct Form {
    int pos, l, n;
    array<int, 3> w;
};
using Line = vector<I>;
using Jobs = vector<Task>;
struct Tick {
    I *dst;
    int end, w;
};
struct Scratch {
    vector<Line> hist;
    vector<Form> active;
    vector<Tick> lines;
    array<I, marked::maxBudget + 1> y{};
    // Remove the contribution common to the multiples of each period.
    array<I, marked::maxBudget + 1> one{}, psi{};
    vector<I> a, b;
    void divisors(const Archive &t, int m) {
        for (int i = 1; i <= m; i++)
            one[i] = psi[i] = t.count(m, m - i);
        for (int i = 1; i <= m; i++) {
            for (int j = 2 * i; j <= m; j += i) {
                assert(psi[j] >= psi[i]);
                psi[j] -= psi[i];
            }
        }
    }
    void base(const Archive &t, int m, const Task &q, int pos) {
        assert(q.s == 3);
        int start = q.l * m;
        if (start > q.n)
            return;
        I *dst = hist[pos].data() + start;
        int last = q.n - start;
        assert(!__builtin_add_overflow(*dst, t.count(m), dst));
        if (int(a.size()) <= last) {
            a.resize(last + 1);
            b.resize(last + 1);
        }
        for (int i = 1; i <= m && i * q.b[0] <= last; i++)
            if (psi[i]) {
                int h = m / i, r = last / i;
                auto [x, y, z] = q.b;
                if ((h + 1) * (h + 1) <= x + y + z) {
                    for (int u = 0; u <= h && x * u <= r; u++) {
                        for (int v = 0; v <= h && x * u + y * v <= r; v++) {
                            int at = x * u + y * v;
                            for (int j = at ? 0 : z; j <= z * h && at + j <= r; j += z) {
                                auto &p = dst[i * (at + j)];
                                assert(!__builtin_add_overflow(p, psi[i], &p));
                            }
                        }
                    }
                } else {
                    int end = 0;
                    a[0] = 1;
                    for (int v : q.b) {
                        int w = (h + 1) * v;
                        int hi = min(r, end + v * h);
                        for (int j = 0; j <= hi; j++) {
                            I p = j <= end ? a[j] : 0;
                            if (j >= v)
                                p += b[j - v];
                            if (j >= w)
                                p -= a[j - w];
                            assert(p <= (I(1) << 40));
                            b[j] = p;
                        }
                        a.swap(b);
                        end = hi;
                    }
                    for (int j = 1; j <= end; j++) {
                        I add;
                        assert(!__builtin_mul_overflow(psi[i], a[j], &add));
                        I &p = dst[i * j];
                        assert(!__builtin_add_overflow(p, add, &p));
                    }
                }
            }
    }
    void correct(int v, I value, int g) {
        assert(value >= one[g]);
        y[v] = value - one[g];
    }
    Scratch(const Jobs &jobs) {
        for (auto &p : jobs)
            hist.emplace_back(p.n + 1);
    }
    void singles(int m, int x, I value, const Form &p) {
        int i = p.l * m + x * p.w[0];
        if (i <= p.n) {
            auto &v = hist[p.pos][i];
            assert(!__builtin_add_overflow(v, value, &v));
        }
    }
    void apply(int start) {
        for (auto &q : lines) {
            auto [dst, last, w] = q;
            for (int i = start, j = 0; i <= last; i++, j += w) {
                assert(!__builtin_add_overflow(dst[j], y[i], &dst[j]));
            }
        }
    }
};
struct Group {
    Jobs jobs;
    array<vector<Form>, 4> forms;
    int top = 0;
    void add(const Task &p) {
        int job = jobs.size();
        jobs.push_back(p);
        top = max(top, p.n / p.l);
        for (int s = 0; s <= p.s; s++) {
            int n = 1;
            for (int i = 0; i < p.s; i++)
                n *= s + 1;
            for (int i = 0; i < n; i++) {
                Form f{job, p.l, p.n, {}};
                int t = i;
                for (int j = 0; j < p.s; j++) {
                    int k = t % (s + 1);
                    if (k)
                        f.w[k - 1] += p.b[j];
                    t /= s + 1;
                }
                if (find(f.w.begin(), f.w.begin() + s, 0) == f.w.begin() + s)
                    forms[s].push_back(f);
            }
        }
    }
    void lower(const Archive &t, Scratch &z, int m) const {
        auto full = t.count(m);
        for (auto &p : forms[0])
            z.singles(m, 0, full, p);
        for (auto &p : forms[1]) {
            int hi = min(m, (p.n - p.l * m) / p.w[0]);
            for (int x = 1; x <= hi; x++)
                z.singles(m, x, t.count(m, m - x), p);
        }
        z.active.clear();
        int right = 0;
        for (auto &p : forms[2]) {
            if (p.l * m + p.w[0] + 2 * p.w[1] > p.n)
                continue;
            z.active.push_back(p);
            right = max(right, (p.n - p.l * m - p.w[1]) / (p.w[0] + p.w[1]));
        }
        for (int x = 1; x < m && x <= right; x++) {
            int last = x;
            z.lines.clear();
            for (auto &p : z.active) {
                int i = p.l * m + p.w[0] * x;
                int hi = min(m, (p.n - i) / p.w[1]);
                if (hi <= x)
                    continue;
                last = max(last, hi);
                z.lines.push_back({z.hist[p.pos].data() + i + p.w[1] * (x + 1), hi, p.w[1]});
            }
            for (int y = x + 1; y <= last; y++)
                z.y[y] = t.count(m, m - x, m - y);
            z.apply(x + 1);
        }
    }
    void pairs(const Archive &t, Scratch &z, int m) const {
        if (!m)
            return;
        int right = 0;
        z.active.clear();
        for (auto &p : forms[2]) {
            if (p.l * m + p.w[0] + 2 * p.w[1] > p.n)
                continue;
            z.active.push_back(p);
            right = max(right, (p.n - p.l * m - p.w[1]) / (p.w[0] + p.w[1]));
        }
        for (int x = 1; x < m && x <= right; x++) {
            int start = max(x, m - x) + 1;
            int last = start - 1;
            z.lines.clear();
            for (auto &p : z.active) {
                int i = p.l * m + p.w[0] * x;
                if (i + p.w[1] * start > p.n)
                    continue;
                int hi = min(m, (p.n - i) / p.w[1]);
                last = max(last, hi);
                z.lines.push_back({z.hist[p.pos].data() + i + p.w[1] * start, hi, p.w[1]});
            }
            for (int y = start; y <= last; y++)
                z.correct(y, t.count(m, m - x, m - y), t.gcd(x, y));
            z.apply(start);
        }
    }
    void upper(const Archive &t, Scratch &z, int m) const {
        int xstop = 0;
        z.active.clear();
        for (auto &p : forms[3]) {
            auto [i, j, k] = p.w;
            if (p.l * m + i + 2 * j + 3 * k > p.n)
                continue;
            z.active.push_back(p);
            xstop = max(xstop, (p.n - p.l * m - j - 2 * k) / (i + j + k));
        }
        vector<Form> rows;
        rows.reserve(z.active.size());
        for (int x = 1; x <= xstop && x + 1 < m; x++) {
            rows.clear();
            int ystop = 0;
            for (auto &p : z.active) {
                auto [i, j, k] = p.w;
                int v = p.l * m + x * i;
                int r = (p.n - v - k) / (j + k);
                if (r <= x)
                    continue;
                rows.push_back({p.pos, v, p.n, {0, j, k}});
                ystop = max(ystop, r);
            }
            for (int y = x + 1; y <= ystop && y < m; y++) {
                int g = t.gcd(x, y);
                int start = y + 1;
                if (x + y <= m) {
                    if (g == 1)
                        continue;
                    start = max(start, m - g + 1);
                }
                if (start > m)
                    continue;
                z.lines.clear();
                int last = start - 1;
                for (auto &p : rows) {
                    int q = p.l + y * p.w[1], k = p.w[2];
                    if (q + start * k > p.n)
                        continue;
                    int hi = min(m, (p.n - q) / k);
                    if (hi < start)
                        continue;
                    last = max(last, hi);
                    z.lines.push_back({z.hist[p.pos].data() + q + start * k, hi, k});
                }
                if (x + y <= m) {
                    int r = m % g;
                    for (int j = start; j <= last; j++)
                        z.correct(j, t.any(g + r, r, m - j), t.gcd(g, j));
                } else if (g == 1) {
                    for (int j = start; j <= last; j++)
                        z.correct(j, t.count(m, m - x, m - y, m - j), 1);
                } else {
                    for (int j = start; j <= last; j++)
                        z.correct(j, t.count(m, m - x, m - y, m - j), t.gcd(g, j));
                }
                z.apply(start);
            }
        }
    }
    void run(const Archive &t) const {
        vector<Scratch> tmp;
        for (int i = 0; i < omp_get_max_threads(); i++)
            tmp.emplace_back(jobs);
        auto started = omp_get_wtime();
        const bool deep = !forms[3].empty();
        for (int u = 0; u <= top; u += 128) {
#pragma omp parallel for schedule(dynamic, 1)
            for (int m = u; m <= min(top, u + 127); m++) {
                Scratch &z = tmp[omp_get_thread_num()];
                if (deep) {
                    z.divisors(t, m);
                    for (int i = 0; i < int(jobs.size()); i++)
                        z.base(t, m, jobs[i], i);
                    pairs(t, z, m);
                    upper(t, z, m);
                } else
                    lower(t, z, m);
            }
            if (deep)
                cerr << "  " << u << " @ " << omp_get_wtime() - started << endl;
        }
        for (int j = 0; j < int(jobs.size()); j++) {
            vector<Wide> out(jobs[j].n + 1);
            for (auto &p : tmp)
                for (int i = 0; i <= jobs[j].n; i++)
                    out[i] += p.hist[j][i];
            assert(out[0] == 1);
            ofstream f(jobs[j].name, ios::binary);
            f.exceptions(ios::badbit | ios::failbit);
            f.write(reinterpret_cast<const char *>(out.data()), out.size() * sizeof(Wide));
            f.close();
        }
    }
};
void run(int budget, const string &file, istream &input) {
    vector<Group> groups;
    bool deep = false;
    Task p;
    while (input >> p.name >> p.n >> p.c >> p.s) {
        assert(p.n >= 0 && p.n <= maxN && p.c >= 1 && p.c <= maxN && p.s >= 0 && p.s <= 3);
        p.l = p.c;
        for (int j = 0; j < p.s; j++) {
            input >> p.b[j];
            assert(input && p.b[j] > 0 && p.b[j] < p.l);
            p.l -= p.b[j];
        }
        assert(2 * p.l > p.c && p.n * (1 << p.s) <= int64_t(p.c) * budget);
        if (p.s == 3)
            sort(p.b.begin(), p.b.end());
        deep |= p.s == 3;
        if (groups.empty() || groups.back().jobs.size() == maxTerms ||
            (groups.back().jobs.front().s == 3) != (p.s == 3))
            groups.emplace_back();
        groups.back().add(p);
    }
    assert(input.eof() && !groups.empty());
    Archive t(file, budget, deep);
    auto start = omp_get_wtime();
    for (auto &g : groups) {
        g.run(t);
        cerr << g.jobs.front().name << " and " << g.jobs.size() - 1 << " others @ "
             << omp_get_wtime() - start << endl;
    }
}
} // namespace series
int main(int argc, char **argv) {
    assert(argc == 4);
    std::ifstream f(argv[3]);
    series::run(std::stoi(argv[1]), argv[2], f);
}
