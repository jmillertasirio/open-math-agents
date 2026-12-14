#include <bits/stdc++.h>
#include <cassert>
using namespace std;
#include "poly.hpp"
using Z = long long;
using V = poly::Vec;
struct M {
    int d;
    V x, y, z;
};
V pull(V v, const M &m) {
    auto at = [&](int i) { return v[0] * m.x[i] + v[1] * m.y[i] + v[2] * m.z[i]; };
    return {at(0), at(1), at(2)};
}
struct Edge {
    M m;
    vector<int> next;
};
struct Node {
    int h;
    bool active = true;
    vector<Edge> G;
    vector<M> cls;
};
using namespace poly;
void emit(ostream &o, const M &m) {
    o << m.d;
    for (auto v : {m.x, m.y, m.z})
        for (auto a : v)
            o << " " << a;
}
const M Id{1, {1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
int main(int argc, char **argv) {
    string s = argv[1];
    ifstream f(s + ".multi"), g(s + ".sur");
    assert(f && g);
    vector<Node> N;
    unordered_map<int, int> idx;
    int i, x;
    while (g >> i >> x) {
        idx[i] = N.size();
        N.push_back(Node{i, true, {}, {}});
    }
    string line;
    while (getline(f, line)) {
        istringstream r(line);
        M a;
        r >> i >> a.d;
        for (auto u : {&a.x, &a.y, &a.z})
            for (auto &v : *u)
                r >> v;
        assert(r);
        vector<int> T;
        while (r >> x)
            T.push_back(x);
        assert(!T.empty());
        auto &n = N[idx.at(i)];
        n.G.push_back(Edge{a, move(T)});
        n.cls.push_back(a);
    }
    for (auto &n : N)
        n.cls.insert(n.cls.begin(), Id);
    ofstream o(s + "+.multi"), b(s + "+.sur"), out(s + ".ahead");
    long long ct = 0, nd = 0, chk = 0;
    int level = argc > 2 ? atoi(argv[2]) : 100;
    bool post = argc > 3;
    long long worst = 0;
    do {
        bool go = false;
        for (auto &n : N)
            if (n.active) {
                for (auto &e : n.G)
                    if (e.m.d <= level || post) {
                        vector<int> rest;
                        for (int t : e.next) {
                            auto &v = N[idx.at(abs(t) - 1)];
                            if (!v.active)
                                continue;
                            if (e.m.d > level) {
                                rest.push_back(t);
                                continue;
                            }
                            M m = e.m;
                            if (t < 0)
                                swap(m.x, m.y);
                            Clauses c;
                            for (auto &a : n.cls) {
                                c.push_back({a.z, a.x});
                                c.push_back({a.z, a.y});
                            }
                            for (auto &a : v.cls) {
                                V z = pull(a.z, m);
                                c.push_back({z, pull(a.x, m)});
                                c.push_back({z, pull(a.y, m)});
                            }
                            chk++;
                            if (excludes(c)) {
                                out << "E " << n.h << " " << t << " ";
                                emit(out, e.m);
                                out << "\n";
                                ct++;
                            } else
                                rest.push_back(t);
                        }
                        e.next.swap(rest);
                        if (e.next.empty()) {
                            out << "D " << n.h << " ";
                            emit(out, e.m);
                            out << "\n";
                            n.active = false;
                            go = true;
                            nd++;
                            break;
                        }
                    }
            }
        if (!go)
            break;
        level = 0;
        post = true;
    } while (true);
    for (auto &n : N)
        if (n.active) {
            b << n.h << " 0\n";
            int forced = 0;
            for (auto &e : n.G) {
                o << n.h << " ";
                emit(o, e.m);
                int k = 0;
                for (int t : e.next)
                    if (N[idx.at(abs(t) - 1)].active)
                        o << " " << t, k++;
                assert(k);
                if (k == 1)
                    forced++;
                o << "\n";
            }
            if (!forced)
                worst++;
        }
    cout << s << " size " << N.size() << " tests " << chk << " prune " << ct << " removed " << nd
         << " left " << N.size() - nd << " free " << worst << " time " << clock() * .000001 << endl;
}
