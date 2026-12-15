// Upper bounds on counts when every free gap is at most a given limit.
// A canonical row has zero, one or two nontrivial required borders.
#ifdef NDEBUG
#error This calculation requires runtime checks
#endif
#include <bit>
#include <cstdint>
#include <fstream>
#include <array>
#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <climits>
#include <omp.h>
using namespace std;

using I = long long;
using W = __int128_t;
constexpr int top = 49152;
int N, cap, stride, B;
vector<int> mu;
vector<short> gd;
vector<vector<size_t>> pos;
using Token = uint16_t;
constexpr int bin = 1024;
I upper[65536];
vector<Token> cells;
Token pack(I value) {
    assert(value >= 1 && value < (I(1) << 61));
    unsigned x = max(0, int(bit_width(uint64_t(value))) - 11);
    int v = x * bin + int(((value - 1) >> x) + 1);
    assert(v >= 1 && v < 65536 && upper[v] >= value && upper[v - 1] < value);
    return Token(v);
}
void init_pack() {
    for (int j = 1; j < 65536; j++) {
        int w = max(0, j / bin - 1);
        if (w >= 52)
            break;
        upper[j] = I(j - w * bin) << w;
        assert(upper[j] > upper[j - 1]);
    }
}
inline int G(int p, int q) {
    if (p == 1)
        return 1;
    return p < stride && q < stride ? gd[p * stride + q] : gcd(p, q);
}
inline I read(int m, int a = 0, int b = 0) {
    if (m == 0)
        return 1;
    assert(m > 2 * a && a >= 0 && b >= 0 && (!b || b < a));
    assert(4 * m - 2 * a - b <= N || (!b && (2 * m - a <= N || !a)));
    if (b && 4 * m - 2 * a - b > B)
        return min(read(m, a), read(m, b));
    auto x = cells[pos[a][b] + m];
    assert(x >= 1);
    return upper[x];
}
// For a canonical triple, each pair gives an upper bound.
// A unique choice at length a must be the constant word's border set.
inline I query(int m, int a, int b = 0, int c = 0) {
    if (!m)
        return 1;
    if (a < b)
        swap(a, b);
    if (b < c)
        swap(b, c);
    if (a < b)
        swap(a, b);
    if (b == c)
        c = 0;
    if (a == b)
        b = c, c = 0;
    if (m == a)
        a = b, b = c, c = 0;
    while (2 * a >= m) {
        int p = m - a;
        if (b >= p) {
            p = G(p, m - b);
            b = c;
            c = 0;
            if (b >= p) {
                p = G(p, m - b);
                b = 0;
            }
        }
        if (p == 1)
            return 1;
        int r = m % p;
        m = p + r;
        if (!r || r == b || r == c)
            a = b, b = c, c = 0;
        else if (r > b)
            a = r;
        else if (r > c)
            a = b, b = r;
        else
            a = b, b = c, c = r;
    }
    if (c && b + c >= a)
        b = a - G(a - b, a - c), c = 0;
    if (!c)
        return read(m, a, b);
    I y = min(read(m, a, b), read(m, a, c));
    if (y == 1)
        return 1;
    I v = query(a, b, c);
    if (v == 1)
        return min(y, read(m, a, a - 1));
    return min(y, read(m, b, c));
}
int endm(int a, int b) {
    return b ? (B + 2 * a + b) / 4 : a ? (N + a) / 2 : N;
}
struct Sums {
    int g, w;
};
vector<vector<int>> divs, prefix;
vector<vector<Sums>> sumTable(int a, int lo, int hi) {
    vector<vector<Sums>> val(hi - lo + 1);
    if (!a)
        return val;
    for (int m = lo; m <= hi; m++) {
        auto &row = val[m - lo];
        auto &v = divs[m - a];
        for (auto i = v.rbegin(); i != v.rend(); i++) {
            int g = *i;
            if (g > a || g == 1)
                continue;
            int c = prefix[m / (2 * g)][a / g];
            for (auto [r, w] : row)
                if (r % g == 0)
                    c -= w;
            if (c)
                row.push_back({g, c});
        }
    }
    return val;
}
size_t offset(int a, int b) {
    return pos[a][b];
}
void apply(int a, int b, int l, int h, const vector<vector<Sums>> &val) {
    const int r = min(h, endm(a, b));
    if (r < l)
        return;
    static thread_local W buf[top + 1];
    for (int m = l; m <= r; m++) {
        // The all-ones list belongs to every forced-period query.
        // For m>=2 count it once, before applying positive weights.
        W w = m >= 2;
        for (int j = max(a, m - cap); 2 * j < m; j++)
            w += query(j, a, b);
        for (auto [g, c] : val[m - l])
            if (c > 0) {
                int p = b >= g ? G(g, (m - b) % g) : g;
                if (p == 1)
                    continue;
                int x = m % p;
                w += W(c) * (query(x + p, x, b >= g ? 0 : b) - 1);
            }
        buf[m] = w;
    }
    // Period d>a, remainder x=m mod d with d+x>2a.
    for (int x = 0; 3 * x + 2 <= r; x++) {
        int y = 2 * max(a, x) + 1, d = y - x;
        if (y + d > r)
            continue;
        int u = a, v = b, t = x;
        if (t > v)
            swap(t, v);
        if (v > u)
            swap(u, v);
        if (t == v)
            t = 0;
        if (v == u)
            v = t, t = 0;
        if (t && u <= v + t) {
            v = u - G(u - v, u - t);
            t = 0;
        }
        if (t && query(u, v, t) == 1) {
            v = u - 1;
            t = 0;
        }
        size_t i = offset(u, v), j = 0, k = 0;
        int stop = endm(u, v);
        size_t lhs = offset(u, 0), rhs = offset(v, 0);
        if (t) {
            j = offset(u, t);
            k = offset(v, t);
        }
        for (int q = 2; q * d + x <= r; q++) {
            int w = mu[q / 2];
            if (w <= 0)
                continue;
            int low = max(y, (l - x + q - 1) / q + x);
            int high = (r - x) / q + x;
            if (low > high)
                continue;
            int m = q * (low - x) + x;
            int below = min(stop, high);
            assert(below >= high || (!b && v && high <= endm(u, 0) && high <= endm(v, 0)));
            if (t)
                for (int z = low; z <= below; z++, m += q) {
                    Token v = min({cells[i + z], cells[j + z], cells[k + z]});
                    assert(v > 0);
                    buf[m] += W(w) * (upper[v] - 1);
                }
            else
                for (int z = low; z <= below; z++, m += q) {
                    assert(cells[i + z] > 0);
                    buf[m] += W(w) * (upper[cells[i + z]] - 1);
                }
            for (int z = max(low, below + 1); z <= high; z++, m += q) {
                // Above the budget for pairs, either single requirement
                // gives an upper bound. Here the parent has no second mark.
                assert(m <= r);
                Token x = min(cells[lhs + z], cells[rhs + z]);
                assert(x);
                buf[m] += W(w) * (upper[x] - 1);
            }
        }
    }
    // For d+x=a+g<=2a, the mark a forces period g.
    for (int g = 1; g <= a && 2 * a + g + 1 <= r; g++) {
        const int y = a + g;
        int p = g;
        if (p <= b)
            p = G(p, a - b);
        if (p == 1)
            continue;
        int u = y % p, s = b < g ? b : 0;
        for (int q = 2; q * (a + 1) + g - 1 <= r; q++) {
            int w = mu[q / 2];
            if (w <= 0)
                continue;
            if (q * y < l)
                continue;
            int first = max(0, (q * y - r + q - 2) / (q - 1));
            int last = min(g - 1, (q * y - l) / (q - 1));
            int m = q * y - (q - 1) * first;
            for (int x = first; x <= last; x++, m -= q - 1) {
                int z = x < p ? p : G(p, (y - x) % p);
                if (z == 1)
                    continue;
                I a = x < p ? query(p + u, u, s, x) : query(z + y % z, y % z);
                buf[m] += W(w) * (a - 1);
            }
        }
    }
    for (int m = l; m <= r; m++) {
        assert(buf[m] >= 1 && buf[m] < LLONG_MAX);
        cells[pos[a][b] + m] = pack(I(buf[m]));
    }
}
void prepare(int argc, char **argv) {
    assert(argc == 4 || argc == 5);
    N = stoi(argv[1]);
    cap = stoi(argv[2]);
    B = stoi(argv[3]);
    assert(1 <= cap && cap <= N && 1 <= B && B <= N && N <= top);
    stride = N / 3 + 2;
    init_pack();
    cout.exceptions(ios::badbit | ios::failbit);
    auto t0 = omp_get_wtime();
    mu.resize(N + 1);
    mu[1] = 1;
    for (int i = 1; i <= N; i++)
        for (int j = 2 * i; j <= N; j += i)
            mu[j] -= mu[i];
    for (int i = 1; i <= N; i++)
        mu[i] += mu[i - 1];
    divs.resize(N + 1);
    for (int i = 1; i <= N; i++)
        for (int j = i; j <= N; j += i)
            divs[j].push_back(i);
    prefix.resize(N / 2 + 1);
    for (int i = 1; i <= N / 2; i++) {
        auto &v = prefix[i];
        v.push_back(0);
        for (int j = 1; j <= i; j++)
            v.push_back(v.back() + mu[i / j]);
    }
    gd.resize(stride * stride);
    for (int i = 1; i < stride; i++)
        for (int j = 0; j <= i; j++)
            gd[i * stride + j] = gd[j * stride + i] = gcd(i, j);
    pos.resize(stride);
    size_t k = 0;
    for (int a = 0; a < stride; a++) {
        auto &row = pos[a];
        row.resize(max(1, a));
        for (int b = 0; b < max(1, a); b++) {
            row[b] = k - 2 * a - 1;
            k += max(0, endm(a, b) - 2 * a);
        }
    }
    cells.resize(k);
    cerr << k << " cells" << endl;
    for (int l = 1; l <= N;) {
        int h = min(N, 3 * l / 2);
#pragma omp parallel for schedule(dynamic)
        for (int a = 0; a < min(stride, (h + 1) / 2); a++) {
            int lo = max(l, 2 * a + 1), hi = min(h, endm(a, 0));
            if (lo > hi)
                continue;
            auto val = sumTable(a, lo, hi);
            for (int b = 0; b < max(1, a); b++)
                apply(a, b, lo, hi, val);
        }
        cerr << h << " " << read(h) << " in " << omp_get_wtime() - t0 << endl;
        l = h + 1;
    }
}
#ifndef IMPORT_CAPPED
int main(int argc, char **argv) {
    prepare(argc, argv);
    for (int m = 1; m <= N; m++)
        cout << m << "\t" << read(m) << "\n";
    cout.flush();
    if (argc == 5) {
        assert(N <= 512);
        ofstream full(argv[4]);
        full.exceptions(ios::badbit | ios::failbit);
        for (int a = 0; a < stride; a++)
            for (int b = 0; b < max(1, a); b++)
                for (int m = 2 * a + 1; m <= endm(a, b); m++)
                    full << m << " " << a << " " << b << " " << read(m, a, b) << "\n";
        full.close();
    }
    return 0;
}
#endif
