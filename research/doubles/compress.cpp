// Farkas certificate search adapted from research/nonagonal.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
#include "poly.hpp"
using I = long long;
using V = poly::Vec;
struct M {
    int id;
    V v, w;
};
I gcd3(I a, I b, I c) {
    return gcd(gcd(a, b), c);
}
I narrow(I a) {
    return a;
}
using B = uint64_t;
constexpr B oddbits = 0x5555555555555555ULL;
istream &operator>>(istream &i, V &a) {
    return i >> a[0] >> a[1] >> a[2];
}
istream &operator>>(istream &i, M &m) {
    return i >> m.id >> m.v >> m.w;
}
void print(M a) {
    cout << " " << a.id;
}
I det(V a, V b, V c) {
    return poly::dot(poly::cross(a, b), c);
}
struct Conflict {
    B bits;
    array<I, 4> factors;
};
struct N {
    int size = 0;
    int choice = -1;
};
struct Tree {
    int m;
    vector<V> W;
    vector<Conflict> clauses;
    vector<vector<int>> idx;
    unordered_map<B, N> memo;
    void add(B mask, I a, I b, I c = 0, I d = 0) {
        if (a < 0) {
            a = -a;
            b = -b;
            c = -c;
            d = -d;
        }
        if (a <= 0 || b <= 0 || c < 0 || d < 0)
            return;
        I g = gcd(gcd(a, b), gcd(c, d));
        int k = clauses.size();
        clauses.push_back({mask, {a / g, b / g, c / g, d / g}});
        for (B s = mask; s; s &= s - 1)
            idx[countr_zero(s)].push_back(k);
    }
    Tree(const vector<M> &P) : m(P.size() * 2), idx(m) {
        assert(m <= 62);
        for (auto p : P) {
            W.push_back(p.v);
            W.push_back(p.w);
        }
        for (int i = 0; i < m; i++)
            for (int j = (i | 1) + 1; j < m; j++) {
                V x = W[i], y = W[j];
                B a = (1ULL << i) | (1ULL << j);
                V n = poly::cross(x, y);
                if (n == V{}) {
                    if (poly::dot(x, y) < 0)
                        add(a, gcd3(y[0], y[1], y[2]), gcd3(x[0], x[1], x[2]));
                    continue;
                }
                for (int k = (j | 1) + 1; k < m; k++) {
                    V z = W[k];
                    B b = a | (1ULL << k);
                    I D = narrow(poly::dot(n, z));
                    if (!D) {
                        I A = poly::dot(poly::cross(y, z), n), B1 = poly::dot(poly::cross(z, x), n);
                        if (A > 0 && B1 > 0)
                            add(b, A, B1, poly::dot(n, n));
                        continue;
                    }
                    for (int l = (k | 1) + 1; l < m; l++) {
                        V t = W[l];
                        I A = det(y, z, t), B1 = -det(x, z, t), C = det(x, y, t);
                        if (A && B1 && C)
                            add(b | (1ULL << l), A, B1, C, -D);
                    }
                }
            }
    }
    int conflict(B mask, int j) const {
        for (int c : idx[j])
            if (!(clauses[c].bits & ~mask))
                return c;
        return -1;
    }
    N solve(B mask, int last) {
        if (last >= 0) {
            int r = conflict(mask, last);
            if (r >= 0)
                return {0, -1 - r};
        }
        auto it = memo.find(mask);
        if (it != memo.end())
            return it->second;
        B avail = oddbits & ((1ULL << m) - 1) & ~(mask | (mask >> 1));
        B forced = 0;
        for (B s = avail; s; s &= s - 1) {
            int i = countr_zero(s);
            bool a = conflict(mask | (1ULL << i), i) >= 0,
                 b = conflict(mask | (2ULL << i), i + 1) >= 0;
            if (a && b)
                return memo[mask] = {1, i};
            if (a || b)
                forced |= 1ULL << i;
        }
        N best{100000, -1};
        if (forced)
            avail = forced;
        int n = 0;
        for (B s = avail; s; s &= s - 1) {
            int i = countr_zero(s);
            N a = solve(mask | (1ULL << i), i);
            if (a.size + 1 >= best.size)
                continue;
            N b = solve(mask | (2ULL << i), i + 1);
            int u = a.size + b.size + 1;
            if (u < best.size)
                best = {u, i};
            if (best.size == 2 || ++n >= (forced ? 3 : 6))
                break;
        }
        assert(best.choice >= 0);
        return memo[mask] = best;
    }
    void write(B mask, int last, vector<int> &path) {
        N a = solve(mask, last);
        if (a.size == 0) {
            auto c = clauses[-a.choice - 1];
            cout << " 0 " << popcount(c.bits);
            int j = 0;
            for (B m = c.bits; m; m &= m - 1) {
                int i = countr_zero(m);
                auto a = find(path.rbegin(), path.rend(), i);
                assert(a != path.rend());
                cout << ' ' << (a - path.rbegin()) << ' ' << c.factors[j++];
            }
        } else {
            cout << ' ' << a.choice / 2 + 1;
            path.push_back(a.choice);
            write(mask | (1ULL << path.back()), path.back(), path);
            path.back()++;
            write(mask | (1ULL << path.back()), path.back(), path);
            path.pop_back();
        }
    }
};
bool covered(const vector<M> &A) {
    poly::Clauses c;
    for (auto x : A)
        c.push_back({x.v, x.w});
    return poly::excludes(c);
}
vector<M> reduce(vector<M> P) {
    for (int i = P.size() - 1; i >= 0; i--) {
        vector<M> Q = P;
        Q.erase(Q.begin() + i);
        if (covered(Q))
            P = move(Q);
    }
    return P;
}
int main(int ac, char **av) {
    int k = ac > 1 ? atoi(av[1]) : 1;
    mt19937 rng(1234);
    int ct = 0, maxlen = 0, tot = 0, T = 0, maxT = 0;
    string line;
    while (getline(cin, line)) {
        if (line[0] != 'G') {
            cout << line << "\n";
            continue;
        }
        istringstream s(line.substr(1));
        int n;
        s >> n;
        vector<M> P(n);
        for (auto &m : P)
            s >> m;
        assert(covered(P));
        auto best = reduce(P);
        for (int j = 1; j < k; ++j) {
            shuffle(P.begin(), P.end(), rng);
            auto test = reduce(P);
            if (test.size() < best.size())
                best = move(test);
        }
        Tree t(best);
        auto z = t.solve(0, -1);
        cout << "G " << best.size();
        for (auto p : best)
            print(p);
        vector<int> a;
        t.write(0, -1, a);
        cout << "\n";
        tot += best.size();
        maxlen = max(maxlen, (int)best.size());
        T += z.size;
        maxT = max(maxT, z.size);
        if (++ct % 100 == 0)
            cerr << ct << " size=" << tot << " max=" << maxlen << " nodes=" << T << " max=" << maxT
                 << endl;
    }
    cerr << ct << " total=" << tot << " max=" << maxlen << " nodes=" << T << " max=" << maxT
         << endl;
}
