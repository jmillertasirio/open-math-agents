// Sum signed border statistics. See Weighted.md for derivations and tests.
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
struct Value {
    I c, s;
};
struct Small {
    uint32_t c;
    int32_t s;
    operator Value() const { return {c, s}; }
};
struct Sum {
    W c = 0, s = 0;
    void add(Value z) {
        c += z.c;
        s += z.s;
    }
    void mix(Value z, int w, int f) {
        c += W(w) * z.c;
        s += W(w) * z.s + W(f) * z.c;
    }
    Value value() const;
};
inline int sign(int i) {
    return 1 - 2 * (i & 1);
}
inline I narrow(W a) {
    assert(LLONG_MIN <= a && a <= LLONG_MAX);
    return I(a);
}
inline Value Sum::value() const {
    return {narrow(c), narrow(s)};
}
vector<Value> big, buffer, front;
vector<Small> small;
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
vector<Value> auditValues;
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
            Value a = auditValues[auditOffset[id] + m];
            assert(a.c > 0);
            cout << m << " " << a.c << " " << a.s;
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
    int f;
};
struct Link {
    Id from, to;
};
vector<Group> S;
vector<Link> O[Max];
vector<int> D[Max];
int euler[Max], K[Max][2];

int checked(W x) {
    assert(INT_MIN < x && x < INT_MAX);
    return int(x);
}
struct Coeff {
    int w = 0, f[2] = {};
};
// B counts the extra signs before inversion. First form -B, then the
// inversion K, and finally partial sums of K minus B, by parity.
void init() {
    stride = n / 3 + 2;
    gc.resize(stride * stride);
    for (int p = 0; p < stride; p++)
        for (int r = 0; r < stride; r++)
            gc[p * stride + r] = T(gcd(p, r));
    mu[1] = 1;
    for (int i = 1; i <= n; i++) {
        for (int j = i * 2; j <= n; j += i)
            mu[j] -= mu[i];
        for (int j = i; j <= n; j += i)
            D[j].push_back(i);
    }
    for (int i = 1; i <= n; i++)
        for (int j : D[i])
            euler[i] += mu[j] * (i / j);
    vector<int> M(n + 1);
    for (int i = 1; i <= n; i++)
        M[i] = M[i - 1] + mu[i];
    vector<vector<Coeff>> raw(n + 1);
    for (int q = 2; q <= n; q++) {
        raw[q].resize(q / 2 + 1);
        for (int j = 1; 2 * j <= q; j++) {
            int d = q / j, w = M[d / 2];
            auto &a = raw[q][j];
            a = raw[q][j - 1];
            a.w += w;
            a.f[0] = checked(a.f[0] - W(w) * j * (d - 1));
            a.f[1] = checked(a.f[1] - W(w) * (j % 2) * (1 - d % 2));
        }
        assert(raw[q].back().w == 1);
        for (int j = 1; 2 * j <= q; j++) {
            auto &v = raw[q / j].back();
            for (int h = 0; h < 2; h++)
                K[q][h] = checked(W(K[q][h]) - mu[j] * v.f[h * (j % 2)]);
        }
    }
    for (int q = 2; q <= n; q++) {
        W a[2] = {};
        for (int j = 1; 2 * j <= q; j++) {
            for (int h = 0; h < 2; h++) {
                a[h] += K[q / j][h * (j % 2)];
                auto &x = raw[q][j].f[h];
                x = checked(x + a[h]);
            }
        }
        assert(raw[q].back().f[0] == 0 && raw[q].back().f[1] == 0);
        mu[q] = M[q];
    }
    // Combine small periods by their gcd with m-b.
    for (int m = 1; m <= n; m++) {
        O[m].resize(min((m + 1) / 2, n / 3 + 1));
        for (int b = 1; b < int(O[m].size()); b++) {
            assert(S.size() <= UINT32_MAX);
            Id st = Id(S.size());
            for (auto it = D[m - b].rbegin(); it != D[m - b].rend(); ++it) {
                int g = *it;
                if (g > b)
                    continue;
                auto &z = raw[m / g][b / g];
                I a = z.w, f = z.f[g % 2];
                for (Id u = st; u < S.size(); u++)
                    if (S[u].g % g == 0) {
                        a -= S[u].w;
                        f -= S[u].f;
                    }
                if (a || f) {
                    assert(abs(a) < 32767);
                    S.push_back({T(g), int16_t(a), checked(f)});
                }
            }
            assert(S.size() <= UINT32_MAX);
            O[m][b] = {st, Id(S.size())};
        }
    }
}
inline Value lookup(Id id, int m) {
    const auto &v = dir[id];
    assert(m > 2 * v.b && m <= v.cut);
    Id at = v.start + m;
    Value x = v.level < 3 ? big[at] : Value(small[at]);
    assert(x.c > 0);
    return x;
}
inline Value get(Id id, int m) {
    assert(id < dir.size());
    const auto &v = dir[id];
    assert(v.level <= 1 && m > 2 * v.b && m <= v.end);
    Value x = big[v.start + m];
    assert(x.c > 0);
    return x;
}
inline void save(Id id, int m, Value x) {
    const auto &v = dir[id];
    assert(x.c > 0 && m > 2 * v.b && m <= v.cut);
    if (!auditValues.empty())
        auditValues[auditOffset[id] + m] = x;
    Id at = v.start + m;
    if (v.level < 3)
        big[at] = x;
    else {
        assert(x.c <= UINT32_MAX && INT_MIN <= x.s && x.s <= INT_MAX);
        small[at] = {uint32_t(x.c), int32_t(x.s)};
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
    return lookup(locate(s), m).c;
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
inline Value constant(int m) {
    return {1, 1 - (m % 2)};
}
// Return the full weight after restoring the removed copies. The helper
// supplies only ordinary counts, all at strict divisors of p.
template <typename Count> inline Value lift(int m, int p, Value z, Count count) {
    int e = m / p - 1;
    if (p % 2)
        z.s = narrow(z.s + W(sign(m) * (e % 2)) * z.c);
    else {
        W d = z.c;
        for (int v : D[p]) {
            if (v == p)
                break;
            d += W(sign(v) * euler[p / v]) * count(v);
        }
        assert(d >= 0);
        z.s = narrow(z.s + W(sign(m) * e) * d);
    }
    return z;
}
Value wp(int m, int p, Code s);
inline Value wquery(int m, Code s) {
    assert(top(s) <= m);
    if (!m) {
        assert(!s);
        return {1, 1};
    }
    if (top(s) == m)
        s >>= 16;
    if (2 * top(s) >= m)
        return wp(m, m - top(s), s >> 16);
    return lookup(locate(s), m);
}
Value wp(int m, int p, Code s) {
    if (p == 1)
        return constant(m);
    while (top(s) >= p) {
        p = gd(p, (m - top(s)) % p);
        if (p == 1)
            return constant(m);
        s >>= 16;
    }
    int r = m % p;
    return lift(m, p, wquery(p + r, push(s, r)), [m, s](int v) { return period(m, v, s); });
}
// Apply the recurrence to an interval of lengths with the same marks.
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
    static thread_local Sum buf[Max];
    Sum sum;
    for (int x = b; x < l / 2; ++x)
        sum.add(wquery(x, s));
    for (int m = l; m <= r; m++) {
        if (m % 2)
            sum.add(wquery(m / 2, s));
        Sum w = sum;
        w.s += sign(m) * w.c;
        const auto &t = O[m][b];
        for (Id j = t.from; j < t.to; j++) {
            auto a = S[j];
            w.mix(wp(m, a.g, s >> 16), a.w, sign(m) * a.f);
        }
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
        // A zero Mertens weight can still give a nonzero K correction.
        for (int q = 2; q * d + x <= r; ++q) {
            int w = mu[q / 2];
            if (!w && !K[q][0] && !K[q][1])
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
                Sum *dst = buf + ((d + a) * q + x);
                if (q == 2) {
                    for (int j = 0; j <= e - a; j++) {
                        assert(src[j].c > 0);
                        dst[2 * j].mix(src[j], 1, sign(x));
                    }
                } else {
                    int f[2] = {K[q][0] * sign(x), K[q][1] * sign(q + x)};
                    for (int j = 0; j <= e - a; j++) {
                        assert(src[j].c > 0);
                        dst[q * j].mix(src[j], w, f[(d + a + j) % 2]);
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
        for (int q = 2; q * (b + 1) + g - 1 <= r; q++) {
            int w = mu[q / 2];
            if (!w && !K[q][0] && !K[q][1])
                continue;
            int first = max(0, (q * y - r + q - 2) / (q - 1));
            if (q * y < l)
                continue;
            int last = min(g - 1, (q * y - l) / (q - 1));
            if (first > last)
                continue;
            Sum *a = buf + (q * y - (q - 1) * last);
            if (p == 1) {
                Value z = constant(y);
                for (int x = last; x >= first; x--) {
                    int d = y - x;
                    a[(q - 1) * (last - x)].mix(z, w, sign(q * d + x) * K[q][d % 2]);
                }
            } else {
                for (int x = last; x >= first; x--) {
                    int d = y - x;
                    a[(q - 1) * (last - x)].mix(wp(y, p, push(rest, x)), w,
                                                sign(q * d + x) * K[q][d % 2]);
                }
            }
        }
    }
    if (!upper) {
        for (int m = l; m <= r; m++)
            save(id, m, buf[m].value());
        return;
    }
    const auto &parent = dir[v.tail];
    for (int m = l; m <= r; m++) {
        if (m >= boundary(v))
            buf[m].add(buffer[v.send + m]);
        Value value = buf[m].value();
        assert(value.c > 0);
        if (!auditValues.empty())
            auditValues[auditOffset[id] + m] = value;
        front[v.temp + m] = value;
        if (v.level <= 1)
            big[v.start + m] = value;
        // Only this child writes to this parent at fixed b.
        if (!b)
            continue;
        for (int j = 2 * m - b; j <= parent.end; j += m - b) {
            assert(j >= boundary(parent) && j <= 3 * m - 2 * b);
            auto &cell = buffer[parent.send + j];
            Sum t{cell.c, cell.s};
            t.mix(value, 1, sign(j) * K[j / (m - b)][(m - b) % 2]);
            cell = t.value();
        }
    }
}
Value single(int m, int b) {
    if (!m)
        return {1, 1};
    if (b == m || b == 0)
        return get(0, m);
    if (2 * b < m)
        return get(b, m);
    int p = m - b, r = m % p;
    return lift(m, p, get(r, p + r), [m](int v) { return get(m % v, v + m % v).c; });
}
void results(const string &marks) {
    ofstream borders;
    if (!marks.empty()) {
        borders.exceptions(ios::badbit | ios::failbit);
        borders.open(marks);
    }
    cout << "n\ta\tfull\tproper\theight\th_full\tsquare\n";
    for (int m = 0; m <= n; m++) {
        auto z = single(m, 0);
        cout << m << "\t" << z.c << "\t" << z.s << "\t" << narrow(z.s - W(sign(m)) * z.c);
        if (2 * m <= n) {
            if (!marks.empty())
                borders << m;
            W h = 0, hs = 0, sq = 0, cs = 0;
            for (int b = 0; b <= m; ++b) {
                auto v = single(m, b);
                if (!marks.empty())
                    borders << " " << v.c << " " << v.s;
                if (b < m) {
                    h += v.c;
                    hs += v.s;
                }
                sq += W(sign(b)) * v.s;
                cs += W(sign(b)) * v.c;
            }
            if (!marks.empty())
                borders << "\n";
            assert(cs == z.s && sq >= 0 && sq * z.c >= W(z.s) * z.s);
            cout << "\t" << narrow(h) << "\t" << narrow(hs) << "\t" << narrow(sq) << "\n";
        } else
            cout << "\t-\t-\t-\n";
    }
    if (!marks.empty())
        borders.close();
}
int usage() {
    cerr << "Use weighted N [--dense] [--states] [--borders FILE]\n"
         << "1 <= N <= 7680. Limit --dense to 4096 and --states to 512.\n";
    return 2;
}
int main(int argc, char **argv) try {
    start = omp_get_wtime();
    if (argc < 2)
        return usage();
    size_t last;
    n = stoi(argv[1], &last);
    bool dense = false, states = false;
    string marks;
    for (int j = 2; j < argc; j++) {
        string opt = argv[j];
        if (opt == "--dense")
            dense = true;
        else if (opt == "--states")
            states = true;
        else if (opt == "--borders" && j + 1 < argc)
            marks = argv[++j];
        else
            return usage();
    }
    if (n < 1 || n > 7680 || last != string(argv[1]).size() || (dense && n > 4096) ||
        (states && n > 512) || (!marks.empty() && states))
        return usage();
    cout.exceptions(ios::badbit | ios::failbit);
    target = dense ? n : 5 * n / 8;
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
    if (states)
        dump_states();
    else
        results(marks);
    cout.flush();
    cerr << "Time " << omp_get_wtime() - start << " s\n";
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 2;
}
