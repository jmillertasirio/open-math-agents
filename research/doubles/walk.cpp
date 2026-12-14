// Enumerate projective directions and primitive transfers for x^2+y^2+5z^2.
// "split" uses a power of 3 and another prime. "ram" uses two split
// primes and one of the four isotropic lines at the ramified factor 3.
#include <bits/stdc++.h>
#include <cassert>
#include <sys/resource.h>
using namespace std;
#include "poly.hpp"
using Z = long long;
using V = poly::Vec;
Z mod(Z a, int p) {
    auto t = a % p;
    return t < 0 ? t + p : t;
}
Z dot(V a, V b) {
    return poly::dot(a, b);
}
Z norm(V a) {
    return dot(a, a);
}
V mul(V a, Z k) {
    return {a[0] * k, a[1] * k, a[2] * k};
}
V add(V a, V b) {
    return {a[0] + b[0], a[1] + b[1], a[2] + b[2]};
}
V flip(V a, int bits) {
    for (int i = 0; i < 3; i++)
        if (bits >> i & 1)
            a[i] = -a[i];
    return a;
}
Z content(V a) {
    return gcd(a[0], gcd(a[1], a[2]));
}
V sign(V a) {
    return max(a, mul(a, -1));
}
bool vdiv(V a, int d) {
    return !(a[0] % d || a[1] % d || a[2] % d);
}
V divv(V a, int d) {
    assert(vdiv(a, d));
    return {a[0] / d, a[1] / d, a[2] / d};
}
struct Move {
    int d;
    V x, y, z;
    auto operator<=>(const Move &) const = default;
    V act(V a) const { return {dot(x, a), dot(y, a), dot(z, a)}; }
    V col(int i) const { return {x[i], y[i], z[i]}; }
    Move f(int m) const {
        return {d, m & 1 ? mul(x, -1) : x, m & 2 ? mul(y, -1) : y, m & 4 ? mul(z, -1) : z};
    }
};
ostream &operator<<(ostream &o, V a) {
    return o << a[0] << " " << a[1] << " " << a[2];
}
ostream &operator<<(ostream &o, Move m) {
    return o << m.d << " " << m.x << " " << m.y << " " << m.z;
}
bool ramified;
constexpr V W{1, 1, 5};
constexpr int parms = 4;
Z weighted(V a, V b) {
    return W[0] * a[0] * b[0] + W[1] * a[1] * b[1] + W[2] * a[2] * b[2];
}
vector<V> columns(int i, Z d) {
    Z n = W[i] * d * d;
    vector<V> r;
    for (Z a = 0; W[0] * a * a <= n; a++)
        for (Z c = 0; W[0] * a * a + W[2] * c * c <= n; c++) {
            Z u = n - W[0] * a * a - W[2] * c * c;
            Z b = sqrt(u / W[1]);
            if (W[1] * b * b != u)
                continue;
            r.push_back({a, b, c});
            if (a && b)
                r.push_back({a, -b, c});
            if (c && (a || b)) {
                r.push_back({a, b, -c});
                if (a && b)
                    r.push_back({a, -b, -c});
            }
        }
    return r;
}
int Q;
vector<Move> M;
void matrices() {
    set<Move> setM;
    for (int d = 1; d <= Q; d++)
        if (Q % d == 0) {
            auto Y = columns(1, d);
            for (V a : columns(0, d))
                for (V b : Y) {
                    if (weighted(a, b))
                        continue;
                    V c = mul(poly::cross(a, b), W[2]);
                    bool ok = true;
                    for (int i = 0; i < 3; i++)
                        if (c[i] % (W[i] * d))
                            ok = false;
                        else
                            c[i] /= W[i] * d;
                    if (!ok)
                        continue;
                    assert(weighted(c, c) == W[2] * d * d);
                    if (gcd(d, gcd(content(a), gcd(content(b), content(c)))) > 1)
                        continue;
                    for (int j : {1, -1})
                        for (int k : {1, -1}) {
                            Move m{d, sign({a[0], j * b[0], k * c[0]}),
                                   sign({a[1], j * b[1], k * c[1]}),
                                   sign({a[2], j * b[2], k * c[2]})};
                            if (m.x > m.y)
                                continue;
                            auto orient = [&](V x) {
                                assert(x[2] % 5 == 0);
                                if ((x[0] + x[1] - d) % 5 == 0)
                                    return x;
                                assert((x[0] + x[1] + d) % 5 == 0);
                                return mul(x, -1);
                            };
                            m.x = orient(m.x);
                            m.y = orient(m.y);
                            setM.insert(m);
                        }
                }
        }
    M.assign(setM.begin(), setM.end());
    auto it = find(M.begin(), M.end(), Move{1, {1, 0, 0}, {0, 1, 0}, {0, 0, 1}});
    if (it != M.end())
        iter_swap(M.begin(), it);
    assert(M[0].d == 1);
}
double cpu() {
    return double(clock()) / CLOCKS_PER_SEC;
}
int mem() {
    rusage r;
    getrusage(RUSAGE_SELF, &r);
    return r.ru_maxrss / 1024;
}
struct Entry {
    int s;
    int start, n;
};
struct Chart {
    int p, q;
    vector<int> inv;
    vector<V> A;
    vector<int> id;
    vector<array<int, 8>> flips;
    vector<vector<Entry>> input;
    vector<int> output;
    int index(V t) {
        int k = -1;
        for (int i = 0; i < 3; i++)
            if (t[i] % p) {
                k = i;
                break;
            }
        assert(k >= 0);
        Z u = inv[mod(t[k], q)];
        assert(u);
        int a = mod(t[(k + 1) % 3] * u, q), b = mod(t[(k + 2) % 3] * u, q);
        return k * q * q + a * q + b;
    }
    int findId(V t) {
        int j = id[index(t)];
        assert(j >= 0);
        return j;
    }
    void store(V t) {
        int j = index(t);
        assert(id[j] < 0);
        id[j] = A.size();
        A.push_back(t);
    }
    Chart(int q_) : q(q_) {
        for (int i = 2; i <= q; i++)
            if (q % i == 0) {
                p = i;
                break;
            }
        int l = q;
        while (l % p == 0)
            l /= p;
        assert(l == 1 && p % 2 && p != 5);
        id.assign(3 * q * q, -1);
        inv.assign(q, 0);
        for (int i = 1; i < q; i++)
            if (i % p)
                for (int j = 1; j < q; j++)
                    if (i * j % q == 1) {
                        inv[i] = j;
                        break;
                    }
        {
            vector<int> square(p, 0);
            for (int i = 1; i < p; i++)
                square[i * i % p] = 1;
            for (int k = 0; k < 3; k++)
                for (int i = 0; i < q; i++)
                    for (int j = 0; j < q; j++) {
                        V t{};
                        t[k] = 1;
                        t[(k + 1) % 3] = i;
                        t[(k + 2) % 3] = j;
                        if (index(t) / (q * q) != k ||
                            (ramified && p == 3 ? mod(weighted(t, t), 3) != 0
                                                : !square[mod(-5 * weighted(t, t), p)]))
                            continue;
                        store(t);
                    }
        }
        flips.resize(A.size());
        for (int i = 0; i < A.size(); i++)
            for (int k = 0; k < 8; k++)
                flips[i][k] = findId(flip(A[i], k));
        input.resize(M.size());
        for (int i = 0; i < M.size(); i++) {
            auto &m = M[i];
            int e = gcd(m.d, q), h = q / e;
            V base{};
            if (e > 1) {
                for (int j = 0; j < 3; j++)
                    if (!vdiv(m.col(j), p)) {
                        base = m.col(j);
                        break;
                    }
                assert(!vdiv(base, p));
                assert(vdiv(poly::cross(m.x, m.y), e) && vdiv(poly::cross(m.x, m.z), e) &&
                       vdiv(poly::cross(m.y, m.z), e));
            }
            for (int s = 0; s < A.size(); s++) {
                V t = A[s], u = m.act(t);
                if (!vdiv(u, e))
                    continue;
                u = divv(u, e);
                input[i].push_back({s, int(output.size()), e});
                for (int j = 0; j < e; j++) {
                    auto v = add(u, mul(base, h * j));
                    if (ramified && p == 3 && vdiv(v, 3))
                        continue;
                    output.push_back(findId(v));
                }
                auto &row = input[i].back();
                if (ramified && p == 3) {
                    row.n = output.size() - row.start;
                    assert(row.n > 0);
                    if (q == 3 && e == 3) {
                        assert(output[row.start] == output.back());
                        row.n = 1;
                    }
                }
            }
        }
        cout << "chart " << q << " p " << p << " cells " << A.size() << " out " << output.size()
             << " time " << cpu() << " MB " << mem() << endl;
    }
};
vector<Chart> charts;
struct Arc {
    int mid;
    array<int, 3> eid;
};
vector<vector<Arc>> arcs;
void build(int i, int j, int a, Arc r) {
    if (j == charts.size()) {
        arcs[a].push_back(r);
        return;
    }
    auto &h = charts[j];
    int k = 0;
    for (auto &e : h.input[i]) {
        r.eid[j] = k++;
        build(i, j + 1, a * h.A.size() + e.s, r);
    }
}
struct Jump {
    int params, mask;
};
Jump orient(const Arc &a, int x) {
    auto &m = M[a.mid];
    int d = m.d;
    V v{x % 2 ? 3 : 1, x / 2 ? 3 : 1, 1};
    V t = m.act(v);
    assert(t[0] % 2 && t[1] % 2 && t[2] % 2);
    return {int(mod(t[0] * d, 4) / 2 + 2 * (mod(t[1] * d, 4) / 2)), (t[2] - d) % 4 ? 4 : 0};
}

// A watch records a transfer which might close as soon as the last
// target is excluded. Failures of the geometric test are kept for
// refinement or for explicit cycle certificates.
struct Table {
    vector<int> primes, denoms;
    vector<char> active;
    vector<int> partner;
    int norm(int v) const { return min(v, partner[v]); }
    int n;
    vector<int> head, dead;
    struct Watch {
        int from, k, next;
    };
    vector<Watch> watches;
    long long volume = 0, hits = 0, ng = 0, ni = 0;
    vector<int> score;
    vector<char> seen;
    vector<vector<int>> bucket;
    int best = 0;
    ofstream out;
    void addscore(int v, int ds) {
        if (!active[v] || seen[v])
            return;
        int b = score[v] += ds;
        if (bucket.size() <= b)
            bucket.resize(b + 1);
        best = max(best, b);
        bucket[b].push_back(v);
    }
    void record(int z, int i, int t, int k, bool only) {
        watches[z] = {i, only ? -(k + 1) : k + 1, head[t]};
        head[t] = z;
        if (only)
            addscore(t, 1);
    }
    template <class Fn> void each(const Arc &arc, Jump b, Fn f) {
        int n = charts.size();
        array<const Entry *, 3> E{};
        for (int i = 0; i < n; i++)
            E[i] = &charts[i].input[arc.mid][arc.eid[i]];
        int total = E[0]->n * (n >= 2 ? E[1]->n : 1) * (n >= 3 ? E[2]->n : 1);
        for (int k = 0; k < total; k++) {
            int z = k, h = 0;
            for (int j = 0; j < n; j++) {
                auto &F = charts[j];
                auto e = E[j];
                int v = F.output[e->start + z % e->n];
                z /= e->n;
                h = h * F.A.size() + F.flips[v][b.mask];
            }
            int id = h * parms + b.params;
            if (!f(id))
                return;
        }
    }
    int target(const Arc &arc, Jump b, bool &only) {
        int last = -1, len = 0;
        only = true;
        each(arc, b, [&](int id) {
            int s = norm(id);
            len++;
            if (active[s]) {
                if (last >= 0) {
                    only = false;
                    return false;
                }
                last = s;
            }
            return true;
        });
        if (last < 0)
            volume += len;
        return last;
    }
    void drop(int i, int k) {
        if (k < 0)
            ng++;
        else {
            ni++;
            out << i << " " << arcs[i / parms][k].mid + 1 << "\n";
        }
        active[i] = 0;
        if (head[i] >= 0)
            dead.push_back(i);
    }
    void propagate() {
        while (!dead.empty()) {
            int z = dead.back();
            dead.pop_back();
            for (int j = head[z]; j >= 0;) {
                auto w = watches[j];
                if (active[w.from]) {
                    int k = abs(w.k) - 1;
                    auto &r = arcs[w.from / parms][k];
                    bool only;
                    int t = target(r, orient(r, w.from % parms), only);
                    ++hits;
                    if (t < 0)
                        drop(w.from, k);
                    else if (t != w.from)
                        record(j, w.from, t, k, only);
                }
                j = w.next;
            }
        }
    }
    int reduce(V v, int p, int q) const {
        int k = 0;
        while (v[k] % p == 0)
            k++;
        int inv = 0;
        while (v[k] * inv % q != 1)
            inv++;
        int a = v[(k + 1) % 3] * inv % q, b = v[(k + 2) % 3] * inv % q;
        return k * q * q + a * q + b;
    }
    vector<vector<int>> look;
    void init(const Table &last) {
        n = arcs.size() * parms;
        partner.resize(n);
        active.assign(n, 1);
        vector<vector<int>> swapIndex, red;
        int nf = charts.size();
        for (int i = 0; i < nf; i++) {
            auto &C = charts[i];
            denoms.push_back(C.q);
            primes.push_back(C.p);
            look.push_back(C.id);
            vector<int> si, ri;
            for (auto v : C.A) {
                if (i < last.primes.size()) {
                    assert(last.primes[i] == C.p && C.q % last.denoms[i] == 0);
                    int k = reduce(v, C.p, last.denoms[i]);
                    ri.push_back(last.look[i][k]);
                    assert(ri.back() >= 0);
                }
                swap(v[0], v[1]);
                si.push_back(C.findId(v));
            }
            swapIndex.push_back(move(si));
            red.push_back(move(ri));
        }
        vector<int> oldSize;
        for (auto &v : last.look)
            oldSize.push_back(1 + *max_element(v.begin(), v.end()));
        for (int i = 0; i < n; i++) {
            int j = i / parms, s = 0, m = 1, u = 0, l = 1;
            for (int k = nf - 1; k >= 0; k--) {
                int a = j % charts[k].A.size();
                j /= charts[k].A.size();
                s += swapIndex[k][a] * m;
                m *= charts[k].A.size();
                if (k < last.primes.size()) {
                    u += red[k][a] * l;
                    l *= oldSize[k];
                }
            }
            partner[i] = s * parms + ((i % 2) * 2 + i % 4 / 2);
            if (i > partner[i])
                active[i] = 0;
            else if (!last.active.empty())
                active[i] = last.active[last.norm(u * parms + i % parms)];
        }
    }
    void solve(string f) {
        out.open(f + ".trace");
        out << Q << " " << M.size() << "\n";
        for (auto &m : M)
            out << m << "\n";
        head.assign(n, -1);
        score.assign(n, 0);
        seen.assign(n, 0);
        bucket.resize(1);
        int na = count(active.begin(), active.end(), 1);
        cout << "s " << na << "/" << n << " cpu " << cpu() << " MB " << mem() << endl;
        vector<pair<int, bool>> T;
        for (int i = 0; i < n; i++) {
            if (!active[i])
                continue;
            auto &L = arcs[i / parms];
            T.clear();
            int chosen = -1;
            for (auto &r : L) {
                bool only;
                int j = target(r, orient(r, i % parms), only);
                if (j < 0) {
                    chosen = T.size();
                    break;
                }
                T.emplace_back(j, only);
            }
            if (chosen >= 0)
                drop(i, chosen);
            else {
                for (int k = 0; k < T.size(); k++)
                    if (T[k].first != i) {
                        int w = watches.size();
                        watches.emplace_back();
                        record(w, i, T[k].first, k, T[k].second);
                    }
                addscore(i, 0);
            }
            propagate();
        }
        cout << "jumped " << ni << " links " << watches.size() << " time " << cpu() << " MB "
             << mem() << endl;
        vector<poly::Pair> G;
        while (true) {
            while (best >= 0 && bucket[best].empty())
                --best;
            if (best < 0)
                break;
            int i = bucket[best].back();
            bucket[best].pop_back();
            if (!active[i] || seen[i] || score[i] != best)
                continue;
            if (best) {
                int b = 0;
                for (int j = head[i]; j >= 0; j = watches[j].next) {
                    auto &w = watches[j];
                    if (active[w.from] && w.k < 0)
                        b++;
                }
                if (b < best) {
                    score[i] = b;
                    addscore(i, 0);
                    continue;
                }
            }
            seen[i] = 1;
            G.clear();
            for (auto &r : arcs[i / parms]) {
                auto b = orient(r, i % parms);
                auto m = M[r.mid].f(b.mask);
                G.push_back({m.z, m.x});
                G.push_back({m.z, m.y});
            }
            if (!poly::excludes(G))
                continue;
            out << i << " 0 " << arcs[i / parms].size();
            for (auto &r : arcs[i / parms])
                out << " " << r.mid;
            out << "\n";
            drop(i, -1);
            propagate();
        }
        out << -1 << "\n";
        out.close();
        cout << "left " << count(active.begin(), active.end(), 1) << " geo " << ng << " transfers "
             << ni << " images " << volume << " links " << watches.size() << " hits " << hits
             << " time " << cpu() << " MB " << mem() << endl;
    }
    void save(string f) {
        ofstream o(f + ".sur"), b(f + ".edges"), g(f + ".multi");
        int arcsN = 0, loops = 0, none = 0;
        for (int i = 0; i < n; i++)
            if (active[i]) {
                o << i << " 0\n";
                int cnt = 0;
                for (auto &r : arcs[i / parms])
                    if (r.mid) {
                        auto h = orient(r, i % parms);
                        vector<int> J;
                        each(r, h, [&](int t) {
                            if (active[norm(t)])
                                J.push_back(t);
                            return true;
                        });
                        assert(J.size());
                        Move m = M[r.mid].f(h.mask);
                        g << i << " " << m;
                        for (int t : J)
                            g << " " << (norm(t) == t ? t + 1 : -(norm(t) + 1));
                        g << "\n";
                        if (J.size() != 1)
                            continue;
                        int j = norm(J[0]);
                        if (J[0] != j)
                            swap(m.x, m.y);
                        b << i << " 0 " << j << " 0 " << m << "\n";
                        arcsN++;
                        cnt++;
                        loops += (i == j);
                    }
                none += cnt == 0;
            }
        cout << "edges " << arcsN << " self " << loops << " none " << none << endl;
    }
    void clear() {
        head.clear();
        watches.clear();
        seen.clear();
        bucket.clear();
        score.clear();
    }
};
int main(int ac, char **av) {
    assert(ac >= 4);
    ramified = string(av[2]) == "ram";
    assert(ramified || string(av[2]) == "split");
    Table last;
    for (int i = 3; i < ac; i++) {
        Q = 1;
        M.clear();
        charts.clear();
        arcs.clear();
        vector<int> ds;
        string k = av[i];
        replace(k.begin(), k.end(), ',', ' ');
        istringstream is(k);
        for (int a; is >> a;) {
            ds.push_back(a);
            Q *= a;
        }
        assert(ds.size() >= last.primes.size() && ds.size() <= 3);
        matrices();
        int n = 1;
        cout << "Q=" << Q << " moves " << M.size() << " cpu " << cpu() << endl;
        for (int a : ds) {
            charts.emplace_back(a);
            n *= charts.back().A.size();
        }
        arcs.resize(n);
        for (int i = 0; i < M.size(); i++)
            build(i, 0, 0, {i, {}});
        Table t;
        t.init(last);
        string file = string(av[1]) + to_string(Q);
        t.solve(file);
        if (count(t.active.begin(), t.active.end(), 1) < (ramified ? 7000 : 20000))
            t.save(file);
        t.clear();
        last = move(t);
    }
}
