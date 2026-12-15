// The common-divisor contribution to an entire step, followed by the
// correction on tuples that do not force their common divisor.
#include "Deep.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <omp.h>
namespace divisors {
using namespace std;
using DB = marked::Deep;
using I = int64_t;
using Big = __int128_t;
constexpr int maxS = 6;
using Vec = array<int, maxS>;
struct Row {
    Vec w;
    int mu;
};
struct Recipe {
    vector<Row> signedRows, ordered[maxS + 1];
    int order = 0;
    int terms = 0;
    void prepare(int d) {
        map<Vec, int> coeff;
        for (auto &[w, v] : signedRows) {
            int f = 0;
            while (f < maxS && w[f])
                f++;
            assert(f > 0 && (1 << f) <= d && accumulate(w.begin(), w.end(), 0) == d - 1);
            for (int i = 0; i < f; i++)
                assert(w[i] >= (1 << (f - i - 1)));
            order = max(f, order);
            for (int s = 2; s <= f; s++) {
                Vec z{};
                auto visit = [&](auto &&self, int left, int used) -> void {
                    if (used + left < s)
                        return;
                    if (!left) {
                        assert(!__builtin_add_overflow(coeff[z], v, &coeff[z]));
                        return;
                    }
                    self(self, left - 1, used);
                    for (int j = 0; j < s; j++) {
                        bool add = !z[j];
                        z[j] += w[left - 1];
                        self(self, left - 1, used + add);
                        z[j] -= w[left - 1];
                    }
                };
                visit(visit, f, 0);
            }
        }
        for (auto &[w, v] : coeff) {
            if (!v)
                continue;
            assert(v > 0 && v <= 10000000);
            int s = 0;
            while (s < maxS && w[s])
                s++;
            for (int i = 0; i < s; i++)
                assert(accumulate(w.begin() + i, w.begin() + s, 0) >= (1 << (s - i)) - 1);
            ordered[s].push_back({w, v});
            terms++;
        }
    }
};
using Recipes = map<int, Recipe>;
Recipes read(istream &in, int first, int last) {
    Recipes rows;
    int d, s, c;
    while (in >> d >> s >> c) {
        assert(d >= 1 && s >= 0 && s <= 7 && c);
        vector<int> w(s);
        for (int &i : w) {
            in >> i;
            assert(in && i >= 1 && i < d);
        }
        if (d < first || d > last)
            continue;
        assert(s <= maxS && c >= -1000000 && c <= 1000000);
        Row r{};
        r.mu = c;
        copy(w.begin(), w.end(), r.w.begin());
        rows[d].signedRows.push_back(r);
    }
    assert(in.eof() && int(rows.size()) == last - first + 1);
    for (auto &[d, r] : rows)
        r.prepare(d);
    return rows;
}
constexpr int side = marked::maxBudget + 1;
template <class T, class S> void add(T &a, S b) {
    assert(!__builtin_add_overflow(a, b, &a));
}
template <class T> void sub(T &a, T b) {
    assert(!__builtin_sub_overflow(a, b, &a));
}
struct Work {
    vector<Big> base;
    vector<I> delta, x, y;
    array<I, side> one, psi, value;
    DB::Marks marks{};
    Vec u{};
    int m, n, origin, limit;
    Work(int k) : base(k + 1), delta(k + 1), x(k + 1), y(k + 1), n(k) {}
    // Weighted products of finite geometric sums, dilated by each divisor.
    void common(const DB &t, const Recipe &r) {
        I all = t.count(m);
        for (int j = 1; j <= m; j++)
            one[j] = psi[j] = t.count(m, m - j);
        for (int j = 1; j <= m; j++)
            if (psi[j])
                for (int k = j + j; k <= m; k += j)
                    sub(psi[k], psi[j]);
        for (auto &[w, v] : r.signedRows) {
            add(base[origin], Big(v) * all); // all positions zero
            for (int j = 1; j <= min(m, limit); j++)
                if (psi[j]) {
                    int h = m / j, e = 0, top = limit / j;
                    x[0] = 1;
                    for (int a : w) {
                        if (!a)
                            break;
                        int hi = min(top, e + a * h);
                        int l = a * (h + 1);
                        for (int i = 0; i <= hi; i++) {
                            I z = i <= e ? x[i] : 0;
                            if (i >= a)
                                add(z, y[i - a]);
                            if (i >= l)
                                sub(z, x[i - l]);
                            assert(z >= 0);
                            y[i] = z;
                        }
                        x.swap(y);
                        e = hi;
                    }
                    Big c = Big(v) * psi[j];
                    for (int i = 1; i <= e; i++) {
                        Big piece;
                        assert(!__builtin_mul_overflow(c, x[i], &piece));
                        add(base[origin + i * j], piece);
                    }
                }
        }
    }
    template <int S> void line(const DB &t, const vector<Row> &rows, int g, int lo, int hi) {
        static_assert(S >= 2 && S <= maxS);
        if (lo > hi)
            return;
        int last = lo - 1;
        auto fill = [&](int b) {
            for (int i = last + 1; i <= b; i++) {
                marks[S - 1] = m - i;
                auto v = t.many(m, S, marks);
                I q = g == 1 ? 1 : one[t.gcd(g, i)];
                assert(v >= q);
                value[i] = v - q;
            }
            last = b;
        };
        for (auto &[w, v] : rows) {
            int at = origin;
            for (int i = 0; i < S - 1; i++)
                at += u[i] * w[i];
            int a = w[S - 1];
            if (at + a * lo > n)
                continue;
            int right = min(m, (n - at) / a);
            assert(right <= hi);
            if (right > last)
                fill(right);
            I *p = delta.data() + at;
            if (v == 1) {
                for (int i = lo; i <= right; i++)
                    assert(!__builtin_add_overflow(p[i * a], value[i], &p[i * a]));
            } else {
                for (int i = lo; i <= right; i++) {
                    I y;
                    assert(!__builtin_mul_overflow(value[i], I(v), &y));
                    assert(!__builtin_add_overflow(p[i * a], y, &p[i * a]));
                }
            }
        }
    }
    template <int S, int J>
    void extend(const DB &t, const vector<Row> &rows, int g, bool failed, int left, int from) {
        if constexpr (J == S - 1) {
            if (!failed)
                from = max(from, m - g + 1);
            line<S>(t, rows, g, from, min(m, left));
        } else {
            constexpr int w = 1 << (S - 1 - J);
            int stop = min(m - (S - 1 - J), left / (2 * w - 1));
            for (int v = from; v <= stop; v++) {
                bool fail = failed || (J && v + g > m);
                int h = J ? (g == 1 ? 1 : t.gcd(g, v)) : v;
                if (!fail && h == 1)
                    continue;
                u[J] = v;
                marks[J] = m - v;
                extend<S, J + 1>(t, rows, h, fail, left - w * v, v + 1);
            }
        }
    }
    template <int S> void extra(const DB &t, const Recipe &r) {
        if (int(r.ordered[S].size()) && limit > m / 2)
            extend<S, 0>(t, r.ordered[S], 0, false, limit, 1);
        if constexpr (S < maxS)
            extra<S + 1>(t, r);
    }
    void run(const DB &t, const Recipe &r, int d, int j) {
        m = j;
        origin = (d + 1) * m + d;
        limit = n - origin;
        assert(limit >= 0);
        common(t, r);
        extra<2>(t, r);
    }
};
string show(Big v) {
    assert(v >= 0);
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
void run(const DB &t, int k, int d, const Recipe &r) {
    assert((int64_t(k - d) << r.order) <= int64_t(2 * d) * t.n);
    int last = (k - d) / (d + 1);
    assert(2 * last <= t.n);
    double start = omp_get_wtime();
    cerr << "d = " << d << " through " << k << " (" << r.terms << " correction rows)" << endl;
    vector<Work> w;
    for (int i = 0; i < omp_get_max_threads(); i++)
        w.emplace_back(k);
    for (int j = 0; j <= last; j += 64) {
#pragma omp parallel for schedule(dynamic, 1)
        for (int m = j; m <= min(last, j + 63); m++)
            w[omp_get_thread_num()].run(t, r, d, m);
        if (j % 128 == 0)
            cerr << "  " << j << " @ " << omp_get_wtime() - start << endl;
    }
    vector<Big> total(k + 1);
    for (auto &a : w)
        for (int i = 0; i <= k; i++) {
            add(total[i], a.base[i]);
            add(total[i], a.delta[i]);
        }
    ofstream out("t" + to_string(d) + ".txt");
    out.exceptions(ios::badbit | ios::failbit);
    for (int i = 1; i <= k; i++) {
        assert(total[i] >= 0);
        if (i >= d)
            add(total[i], total[i - d]);
        out << show(total[i]) << "\n";
    }
    out.close();
    cerr << "done " << d << " at " << omp_get_wtime() - start << endl;
}
} // namespace divisors
int main(int argc, char **argv) {
    using namespace divisors;
    assert(argc == 7);
    int budget = stoi(argv[1]), n = stoi(argv[4]), lo = stoi(argv[5]), hi = stoi(argv[6]);
    assert(16 <= budget && budget <= marked::maxBudget && 16 <= lo && lo <= hi && hi <= 64 &&
           hi <= n && n <= 65536);
    ifstream input(argv[3]);
    auto r = read(input, lo, hi);
    DB table(argv[2], budget);
    for (auto &[d, b] : r)
        run(table, n, d, b);
}
