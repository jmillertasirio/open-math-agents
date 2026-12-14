// Count distinct binary border sets. See README.md for derivations and tests.
// Requires GCC or Clang with OpenMP, unsigned 32-bit indices and 128-bit integers.
#ifdef NDEBUG
#error This program requires runtime checks
#endif
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
using Code = __uint128_t;
using T = uint16_t;
using Id = uint32_t;
static_assert(sizeof(unsigned int) == 4 && INT_MAX >= 2147483647);
const int Max = 8200;
int n, mu[Max];
// Decreasing positive border lengths with the largest in the bottom 16 bits.
inline int top(Code s) {
    return T(s);
}
inline Code push(Code s, int b) {
    if (!b || b == top(s))
        return s;
    if (b > top(s)) {
        assert(!(s >> 112));
        return (s << 16) | b;
    }
    Code base = s;
    int k = 0;
    while (top(s) > b) {
        s >>= 16;
        k += 16;
    }
    if (top(s) == b)
        return base;
    assert(k < 128 && !(base >> 112));
    return ((s << 16) | b) << k | (base & ((Code(1) << k) - 1));
}
// Contiguous rows, indexed by suffix. The three offsets are modulo 2^32.
struct Node {
    Id tail, child, start, send, temp;
    T b, end, cut, level;
};
struct Range {
    Id first, last;
};
vector<Node> dir;
vector<Id> order, base_order;
Range batches[Max][9];
vector<I> big, buffer, front;
vector<uint32_t> small;
int target;
using Size = uint64_t;
double start;
inline int boundary(const Node &v) {
    return max(1 + int(v.cut), 3 * (v.b + dir[v.tail].b + 1) + 2);
}
Size needed(int j, int b, int c) {
    Size cnt = 1;
    for (int x = b + c + 1; 3 * x + 2 <= j; x++)
        cnt += needed((j + x) / 2, x, b);
    return cnt;
}
void build_dir() {
    const Size size = needed(n, 0, 0);
    assert(size < INT_MAX);
    dir.reserve(size);
    dir.push_back({0, 0, 0, 0, 0, 0, T(n), T(target), 0});
    Size off[2] = {}, out = 0, cells = 0, base = 0;
    for (Id i = 0; i < dir.size(); ++i) {
        auto &v = dir[i];
        int b = v.b, c = dir[v.tail].b, m = v.end;
        int first = b + c + 1;
        assert(v.level < 8);
        v.child = Id(dir.size()) - first;
        for (int x = first; 3 * x + 2 <= m; x++) {
            assert(dir.size() < size);
            dir.push_back(
                {i, 0, 0, 0, 0, T(x), T((m + x) / 2), T((v.cut + x) / 2), T(v.level + 1)});
        }
        const int lb = 2 * b + 1;
        assert(lb <= m && v.cut <= m);
        int slot = (v.level >= 3);
        v.start = Id(off[slot]) - lb;
        off[slot] += max(0, (v.level <= 1 ? m : int(v.cut)) - lb + 1);
        int begin = boundary(v);
        v.send = Id(out) - begin;
        out += max(0, m + 1 - begin);
        cells += m + 1 - lb;
        if (v.cut >= lb) {
            base_order.push_back(i);
            base += v.cut + 1 - lb;
        }
        if (v.cut < m)
            batches[b][v.level].last++;
    }
    assert(dir.size() == size && off[0] <= UINT32_MAX && off[1] <= UINT32_MAX &&
           out <= UINT32_MAX);
    Id count = 0;
    for (int b = n / 3; b >= 0; b--)
        for (int k = 7; k >= 0; k--) {
            auto &u = batches[b][k];
            u.first = count;
            count += u.last;
            u.last = u.first;
        }
    order.resize(count);
    for (Id id = 0; id < dir.size(); id++) {
        auto &v = dir[id];
        if (v.cut < v.end)
            order[batches[v.b][v.level].last++] = id;
    }
    Size peak = 0;
    for (int b = n / 3; b >= 0; b--) {
        Size tmp = 0;
        for (int k = 7; k >= 0; k--) {
            auto u = batches[b][k];
            for (Id j = u.first; j < u.last; j++) {
                auto &v = dir[order[j]];
                int l = max(2 * b + 1, int(v.cut) + 1);
                v.temp = Id(tmp) - l;
                tmp += v.end + 1 - l;
            }
        }
        peak = max(peak, tmp);
    }
    assert(peak <= UINT32_MAX);
    cerr << "Rows " << size << " cells " << cells << " base " << base << " pending " << out
         << " scratch " << peak << endl;
    big.resize(off[0]);
    small.resize(off[1]);
    buffer.resize(out);
    front.resize(peak);
}

// Optional diagnostics. Keep the entire table only for the small independent test.
vector<Size> auditOffset;
vector<I> auditValues;
void begin_audit() {
    Size size = 0;
    for (const auto &v : dir) {
        auditOffset.push_back(size - 2 * v.b - 1);
        size += v.end - 2 * v.b;
    }
    auditValues.resize(size);
}
void dump_states() {
    for (Id id = 0; id < dir.size(); ++id) {
        const auto &v = dir[id];
        for (int m = 2 * v.b + 1; m <= v.end; ++m) {
            I a = auditValues[auditOffset[id] + m];
            assert(a > 0);
            cout << m << " " << a;
            for (Id z = id; z; z = dir[z].tail)
                cout << " " << dir[z].b;
            cout << "\n";
        }
    }
}

vector<T> gc;
int stride;
inline int gd(int p, int r) {
    assert(0 <= r && r < stride && p < stride);
    return gc[p * stride + r];
}
struct Group {
    T g;
    int16_t w;
};
struct Link {
    Id from, to;
};

vector<Group> S;
vector<Link> O[Max];
// Precompute the Mertens coefficients, then group d <= b by gcd(m-b,d).
void init() {
    stride = n / 3 + 2;
    gc.resize(stride * stride);
    for (int p = 0; p < stride; p++)
        for (int r = 0; r < stride; r++)
            gc[p * stride + r] = T(gcd(p, r));
    mu[1] = 1;
    vector<vector<int>> D(n + 1);
    for (int i = 1; i <= n; i++) {
        for (int j = i * 2; j <= n; j += i)
            mu[j] -= mu[i];
        for (int j = i; j <= n; j += i)
            D[j].push_back(i);
    }
    for (int i = 1; i <= n; i++)
        mu[i] += mu[i - 1];
    vector<vector<int>> F(n / 2 + 1);
    for (int u = 1; u <= n / 2; u++) {
        F[u].push_back(0);
        for (int j = 1; j <= u; j++)
            F[u].push_back(F[u].back() + mu[u / j]);
        assert(F[u].back() == 1);
    }
    for (int m = 1; m <= n; m++) {
        O[m].resize(min((m + 1) / 2, n / 3 + 1));
        for (int b = 1; b < int(O[m].size()); b++) {
            assert(S.size() <= UINT32_MAX);
            Id st = Id(S.size());
            for (auto it = D[m - b].rbegin(); it != D[m - b].rend(); ++it) {
                int g = *it;
                if (g > b)
                    continue;
                int a = F[m / (2 * g)][b / g];
                for (Id u = st; u < S.size(); u++)
                    if (S[u].g % g == 0)
                        a -= S[u].w;
                if (a) {
                    assert(abs(a) < 32767);
                    S.push_back({T(g), int16_t(a)});
                }
            }
            assert(S.size() <= UINT32_MAX);
            O[m][b] = {st, Id(S.size())};
        }
    }
}
inline I lookup(Id id, int m) {
    const auto &v = dir[id];
    assert(m > 2 * v.b && m <= v.cut);
    Id at = v.start + m;
    I x = v.level < 3 ? big[at] : small[at];
    assert(x > 0);
    return x;
}
inline I get(Id id, int m) {
    assert(id < dir.size());
    const auto &v = dir[id];
    assert(v.level <= 1 && m > 2 * v.b && m <= v.end);
    I x = big[v.start + m];
    assert(x > 0);
    return x;
}
inline void save(Id id, int m, I x) {
    const auto &v = dir[id];
    assert(x > 0 && m > 2 * v.b && m <= v.cut);
    if (!auditValues.empty())
        auditValues[auditOffset[id] + m] = x;
    Id at = v.start + m;
    if (v.level < 3)
        big[at] = x;
    else {
        assert(x <= UINT32_MAX);
        small[at] = uint32_t(x);
    }
}
// Given a canonical suffix and an additional largest proper mark, find the row.
inline Id attach(Id id, int x) {
    auto &v = dir[id];
    int b = v.b;
    assert(b < x);
    Id tail = v.tail;
    int p = x - b;
    if (p <= dir[tail].b) {
        do {
            p = gd(p, x - dir[tail].b);
            tail = dir[tail].tail;
        } while (p <= dir[tail].b);
        id = dir[tail].child + (x - p);
        assert(id < dir.size() && dir[id].b == x - p && dir[id].tail == tail);
    }
    Id next = dir[id].child + x;
    assert(next < dir.size() && dir[next].b == x && dir[next].tail == id);
    return next;
}
inline Id locate(Code s) {
    int y[8], k = 0;
    while (s >> 16) {
        y[k++] = top(s);
        s >>= 16;
    }
    Id id = top(s);
    while (k)
        id = attach(id, y[--k]);
    return id;
}
// A forced period and a further period summing to at most m can be
// replaced by their gcd. Then contract through all complete copies.
inline I query(int m, Code s) {
    assert(top(s) <= m);
    if (!m) {
        assert(!s);
        return 1;
    }
    if (top(s) == m)
        s >>= 16;
    while (2 * top(s) >= m) {
        int p = m - top(s);
        s >>= 16;
        while (top(s) >= p) {
            p = gd(p, m - top(s));
            if (p == 1)
                return 1;
            s >>= 16;
        }
        int r = m % p;
        m = p + r;
        s = push(s, r);
    }
    return lookup(locate(s), m);
}
inline I period(int m, int p, Code s) {
    if (p == 1)
        return 1;
    while (top(s) >= p) {
        p = gd(p, (m - top(s)) % p);
        if (p == 1)
            return 1;
        s >>= 16;
    }
    int r = m % p;
    return query(p + r, push(s, r));
}
I narrow(W a);

// Under a fixed forced period, all additional marks up to g-1.
inline I extra(int v, int p, Code rest, Code base, int len, int x) {
    if (x < p)
        return query(len, push(base, x));
    p = gd(p, (v - x) % p);
    return period(v, p, rest);
}
// Apply the recurrence to an interval of lengths with the same marks.
// The first two contributions are the free sum and grouped small periods.
template <bool upper> void apply(Id id, int lo, int high) {
    const auto v = dir[id];
    const int b = v.b, l = max(2 * b + 1, lo), r = min(high, int(upper ? v.end : v.cut));
    if (l > r)
        return;
    Code s = 0;
    int shift = 0;
    for (Id j = id; j; j = dir[j].tail) {
        s |= Code(dir[j].b) << shift;
        shift += 16;
    }
    static thread_local W buf[Max];
    W sum = 0;
    for (int x = b; x < l / 2; ++x)
        sum += query(x, s);
    for (int m = l; m <= r; m++) {
        if (m % 2)
            sum += query(m / 2, s);
        W w = sum;
        const auto &t = O[m][b];
        for (Id j = t.from; j < t.to; j++)
            w += W(S[j].w) * period(m, S[j].g, s >> 16);
        buf[m] = w;
    }
    // Direct lookups, y=d+x > 2b, x<d.
    for (int x = 0; 3 * x + 2 <= r; ++x) {
        int y = 2 * max(b, x) + 1;
        int d = y - x;
        if (y + d > r)
            continue;
        Id ix = 0;
        bool set = false;
        for (int q = 2; q * d + x <= r; ++q) {
            int w = mu[q / 2];
            if (!w)
                continue;
            int first = max(0, (l - (q * d + x) + q - 1) / q);
            int last = (r - x) / q - d;
            if (first > last)
                continue;
            if (!set) {
                ix = (x > b ? attach(id, x) : locate(push(s, x)));
                set = true;
            }
            const auto &u = dir[ix];
            assert(y + first > 2 * u.b && y + last <= u.end);
            auto add = [&](auto &arr, Id offset, int a, int e) {
                if (a > e)
                    return;
                auto src = arr.data() + (offset + y + a);
                W *dst = buf + ((d + a) * q + x);
                if (q == 2) {
                    for (int j = 0; j <= e - a; j++) {
                        assert(src[j]);
                        dst[2 * j] += src[j];
                    }
                } else {
                    for (int j = 0; j <= e - a; j++) {
                        assert(src[j]);
                        dst[q * j] += W(w) * src[j];
                    }
                }
            };
            int cut = int(u.cut) - y;
            if (first <= cut) {
                if (u.level < 3)
                    add(big, u.start, first, min(last, cut));
                else
                    add(small, u.start, first, min(last, cut));
            }
            // Above the base cutoff only unchanged insertions at q=2,3 survive.
            // A new head has already contributed through the pending sums.
            if (last > cut) {
                assert(upper && u.level == v.level + 1 && q <= 3 && u.b >= b);
                if (u.b == b)
                    add(front, u.temp, max(first, cut + 1), last);
                else
                    assert(u.tail == id && u.b == x &&
                           (d + max(first, cut + 1)) * q + x >= boundary(v));
            }
        }
    }
    // Forced lookups, y=d+x=b+g <= 2b and x < g.
    for (int g = 1; g <= b && 2 * b + g + 1 <= r; g++) {
        int y = b + g, p = g;
        Code rest = s >> 16;
        while (top(rest) >= p) {
            p = gd(p, b - top(rest));
            rest >>= 16;
        }
        int t = y % p, len = p + t;
        Code base = push(rest, t);
        for (int q = 2; q * (b + 1) + g - 1 <= r; q++) {
            int w = mu[q / 2];
            if (!w)
                continue;
            int first = max(0, (q * y - r + q - 2) / (q - 1));
            if (q * y < l)
                continue;
            int last = min(g - 1, (q * y - l) / (q - 1));
            if (first > last)
                continue;
            W *a = buf + (q * y - (q - 1) * last);
            if (p == 1) {
                if (q == 2) {
                    for (int j = 0; j <= last - first; j++)
                        a[j]++;
                } else {
                    for (int j = 0; j <= last - first; j++)
                        a[(q - 1) * j] += w;
                }
            } else {
                for (int x = last; x >= first; x--) {
                    a[(q - 1) * (last - x)] += W(w) * extra(y, p, rest, base, len, x);
                }
            }
        }
    }
    if (!upper) {
        for (int m = l; m <= r; m++)
            save(id, m, narrow(buf[m]));
        return;
    }
    const auto &parent = dir[v.tail];
    for (int m = l; m <= r; m++) {
        if (m >= boundary(v))
            buf[m] += buffer[v.send + m];
        I value = narrow(buf[m]);
        assert(value > 0);
        if (!auditValues.empty())
            auditValues[auditOffset[id] + m] = value;
        front[v.temp + m] = value;
        if (v.level <= 1)
            big[v.start + m] = value;
        // For fixed b a parent has a unique such child, so writes do not race.
        if (!b)
            continue;
        for (int j = 2 * m - b; j <= parent.end; j += m - b) {
            assert(j >= boundary(parent) && j <= 3 * m - 2 * b);
            I &cell = buffer[parent.send + j];
            cell = narrow(W(cell) + value);
        }
    }
}
I narrow(W a) {
    assert(LLONG_MIN <= a && a <= LLONG_MAX);
    return I(a);
}
void results() {
    vector<I> A{1}, D{0}, R{0};
    cout << "k\ta\tD\tR\tdelta\tgap\tH1_slack\tH2_slack\n";
    bool good = true;
    for (int m = 1; m <= n; m++) {
        A.push_back(get(0, m));
        W main = 0, rest = 0;
        for (int i = 0; 2 * i < m; i++)
            main += A[i];
        for (int d = m / 4 + 1; 2 * d <= m; d++)
            main += get(m % d, d + m % d);
        for (int d = 1; 6 * d <= m; d++)
            rest += W(mu[m / (2 * d)]) * get(m % d, d + m % d);
        assert(A[m] == main + rest);
        D.push_back(narrow(main));
        R.push_back(narrow(rest));
        auto diff = [m](const vector<I> &a) {
            return W(a[m]) - a[m - 1] - a[m - 12] + a[m - 13];
        };
        cout << m << "\t" << A[m] << "\t" << D[m] << "\t" << R[m] << "\t" << A[m] - A[m - 1];
        if (m >= 14) {
            I gap = narrow(diff(A)), sl1 = narrow(2 * diff(D) - A[(m - 1) / 4]),
              sl2 = narrow(2 * diff(R) + A[(m - 1) / 4]);
            if (gap <= 0 || sl1 <= 0 || sl2 < 0) {
                good = false;
                cerr << "Inequality failed at index " << m - 13 << "\n";
            }
            cout << "\t" << gap << "\t" << sl1 << "\t" << sl2 << "\n";
        } else
            cout << "\tNA\tNA\tNA\n";
    }
    if (!good)
        exit(1);
}

// All one-mark queries through n/2 fit in the two retained levels.
I single(int m, int b) {
    if (!m)
        return 1;
    if (b == m || b == 0)
        return get(0, m);
    if (2 * b < m)
        return get(b, m);
    int p = m - b, r = m % p;
    return get(r, p + r);
}
void shape(const string &path, const string &marks) {
    ofstream out, borders;
    if (!marks.empty()) {
        borders.exceptions(ios::badbit | ios::failbit);
        borders.open(marks);
    }
    vector<W> charge(n + 1), height(n + 1), two(n + 1), three(n + 1);
    for (int m = 0; m <= n / 2; m++) {
        if (!marks.empty())
            borders << m;
        for (int b = 0; b <= m; b++) {
            I count = single(m, b);
            if (!marks.empty())
                borders << " " << count;
            if (b < m) {
                charge[m] += b % 2 ? -count : count;
                height[m] += count;
            }
            int j = 4 * m + 2 - b, k = 6 * m + 3 - 2 * b;
            if (j <= n)
                two[j] += count;
            if (k <= n)
                three[k] += count;
        }
        if (!marks.empty())
            borders << "\n";
    }
    if (!marks.empty())
        borders.close();
    if (path.empty())
        return;
    out.exceptions(ios::badbit | ios::failbit);
    out.open(path);
    out << "n\tstep2\tstep3\tcount\tcharge\theight\n";
    for (int m = 0; m <= n; m++) {
        out << m << "\t" << narrow(two[m]) << "\t" << narrow(three[m]);
        if (2 * m <= n)
            out << "\t" << single(m, 0) << "\t" << narrow(charge[m]) << "\t" << narrow(height[m]);
        else
            out << "\t-\t-\t-";
        out << "\n";
    }
    out.close();
}
int usage() {
    cerr << "Use compact N [--dense] [--states] [--shape FILE] [--borders FILE]\n"
         << "1 <= N <= 8192. Limit --dense to 4096 and --states to 512.\n";
    return 2;
}
int main(int argc, char **argv) try {
    start = omp_get_wtime();
    if (argc < 2)
        return usage();
    size_t last;
    n = stoi(argv[1], &last);
    bool dense = false, states = false;
    string series, marks;
    for (int j = 2; j < argc; j++) {
        string opt = argv[j];
        if (opt == "--dense")
            dense = true;
        else if (opt == "--states")
            states = true;
        else if (opt == "--shape" && j + 1 < argc)
            series = argv[++j];
        else if (opt == "--borders" && j + 1 < argc)
            marks = argv[++j];
        else
            return usage();
    }
    if (n < 1 || n > 8192 || last != string(argv[1]).size() || (dense && n > 4096) ||
        (states && n > 512) || (!marks.empty() && marks == series))
        return usage();
    cout.exceptions(ios::badbit | ios::failbit);
    target = dense ? n : 2 * n / 3;
    init();
    build_dir();
    if (states)
        begin_audit();
    int lo = 1;
    while (lo <= target) {
        int x = min(target, 3 * lo / 2);
        cerr << "base [" << lo << "," << x << "] " << omp_get_wtime() - start << " s\n";
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); ++j)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    Size visited = 0;
    for (int b = n / 3; b >= 0; b--) {
        for (int k = 7; k >= 0; k--) {
            auto u = batches[b][k];
            if (u.first == u.last)
                continue;
#pragma omp parallel for schedule(dynamic, 32) if (u.last - u.first >= 128)
            for (Id j = u.first; j < u.last; j++) {
                Id id = order[j];
                apply<true>(id, dir[id].cut + 1, n);
            }
            visited += u.last - u.first;
        }
        if (b % 50 == 0)
            cerr << "head " << b << " rows " << visited << " time " << omp_get_wtime() - start
                 << " s\n";
    }
    assert(visited == order.size());
    if (!series.empty() || !marks.empty())
        shape(series, marks);
    if (states)
        dump_states();
    else
        results();
    cout.flush();
    cerr << "Time " << omp_get_wtime() - start << " s\n";
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 2;
}
