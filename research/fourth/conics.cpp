// Exact search on a finite set of conics for A300666. Every output point
// is checked by substitution before it contributes to the count.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z = int64_t;
using B = __int128_t;
using Point = pair<Z, Z>;

void require(bool ok) {
    if (!ok)
        throw runtime_error("failed internal arithmetic check");
}
Z norm(B t, Z p) {
    Z a = t % p;
    return a < 0 ? a + p : a;
}
Z mpow(Z a, Z m, Z p) {
    Z r = 1;
    while (m) {
        if (m & 1)
            r = r * a % p;
        a = a * a % p;
        m /= 2;
    }
    return r;
}
Z isqrt(Z n) {
    require(n >= 0);
    Z r = sqrt((double)n);
    while ((r + 1) * (r + 1) <= n)
        r++;
    while (r * r > n)
        r--;
    return r;
}
// Tonelli-Shanks, with -1 denoting failure.
Z modular_root(Z n, Z p) {
    if (p % 4 == 3) {
        Z r = mpow(n, (p + 1) / 4, p);
        return r * r % p == n ? r : -1;
    }
    if (mpow(n, p / 2, p) != 1)
        return -1;
    int m = 0;
    Z d = p - 1;
    while (d % 2 == 0) {
        m++;
        d /= 2;
    }
    Z a = 2;
    while (mpow(a, p / 2, p) != p - 1)
        ++a;
    Z c = mpow(a, d, p), x = mpow(n, (d + 1) / 2, p), t = mpow(n, d, p);
    while (t != 1) {
        int j = 0;
        for (Z b = t; b != 1; b = b * b % p)
            ++j;
        require(j > 0 && j < m);
        Z f = mpow(c, 1ll << (m - j - 1), p);
        x = x * f % p;
        c = f * f % p;
        t = t * c % p;
        m = j;
    }
    require(x * x % p == n);
    return x;
}

struct Form {
    Z a, b, c;
    Point L, R;
    // A lattice basis for X = r V modulo P. Divide X^2 + H V^2
    // by P and use nearest-integer binary form reduction.
    Form(Z P, Z r, Z H) : a(P), b(r), c((B(r) * r + H) / P), L(P, 0), R(r, 1) {
        for (;;) {
            Z small = norm(B(b) + a / 2, a) - a / 2;
            Z q = (b - small) / a;
            b = small;
            c = (B(b) * b + H) / a;
            R.first = B(R.first) - B(q) * L.first;
            R.second = B(R.second) - B(q) * L.second;
            if (a <= c)
                break;
            swap(a, c);
            swap(L, R);
        }
        require(a > 0 && a <= c && abs(b) * 2 <= a && a * c - b * b == H);
        require(B(L.first) * L.first + B(H) * L.second * L.second == B(a) * P);
        require(B(R.first) * R.first + B(H) * R.second * R.second == B(c) * P);
        require(B(L.first) * R.first + B(H) * L.second * R.second == B(b) * P);
    }
};

struct Conic {
    Z t, s, C, D, H, N;
    int hits = 0;
    map<Point, vector<Point>> cache;
    Conic(Z t, Z s)
        : t(t), s(s), C(12 - 4 * s - 16 * t * t), D(12 * t + 2 * s * t - 4 * t * t * t),
          H(20 - 12 * t * t + 2 * t * t * t * t + s * s), N(D * D + C * H) {}
    bool ok(Z p, Z u, Z v) const {
        if (u <= 0 || u >= 2 * p)
            return false;
        B b = p + t * u;
        return b * b <= 3 * B(u) * u && B(v) * v == B(C) * p * p + 2 * B(D) * p * u - B(H) * u * u;
    }
    Point slow(Z p) const {
        for (Z u = 1; u < 2 * p; ++u) {
            Z b = p + t * u;
            if (b * b > 3 * u * u)
                continue;
            B raw = B(C) * p * p + 2 * B(D) * p * u - B(H) * u * u;
            if (raw < 0)
                continue;
            require(raw <= numeric_limits<Z>::max());
            Z y = raw;
            Z v = isqrt(y);
            if (v * v == y)
                return {u, v};
        }
        return {-1, -1};
    }
    const vector<Point> &representations(Z A, Z B1) {
        auto [it, fresh] = cache.try_emplace({A, B1});
        if (fresh) {
            // A*(A i^2+2 B1 i j+C j^2)=(A i+B1 j)^2 + H j^2.
            // Only j>=0 is needed since both final signs are tested.
            for (Z j = 0; H * j * j <= A * N; j++) {
                Z y = A * N - H * j * j, r = isqrt(y);
                if (r * r != y)
                    continue;
                for (Z k : {r, -r})
                    if (!((k - B1 * j) % A))
                        it->second.emplace_back((k - B1 * j) / A, j);
            }
        }
        return it->second;
    }
    Point fast(Z p) {
        if (H % p == 0)
            return slow(p);
        // If p divides V, p also divides X, then u. This would descend
        // to an impossible first-branch solution for n=1. Otherwise X/V
        // is a root of -H modulo p^2, up to sign.
        if (N <= 0)
            return {-1, -1};
        Z z = modular_root(norm(-H, p), p);
        if (z < 0)
            return {-1, -1};
        Z L = norm(-(z * z + H) / p, p) * mpow(2 * z % p, p - 2, p) % p;
        Z r = z + L * p, P = p * p;
        require((B(r) * r + H) % P == 0);
        Form f(P, r, H);
        for (auto [i, j] : representations(f.a, f.b)) {
            Z X = i * f.L.first + j * f.R.first, V = abs(i * f.L.second + j * f.R.second);
            for (Z y : {X, -X}) {
                Z h = y + D * p;
                if (h % H)
                    continue;
                Z u = h / H;
                if (ok(p, u, V))
                    return {u, V};
            }
        }
        return {-1, -1};
    }
};

int main(int argc, char **argv) {
    if (argc < 2 || argc > 4) {
        cerr << "usage: conics upper [crosscheck [send_points]]\n";
        return 2;
    }
    Z top = stoll(argv[1]), test = argc > 2 ? stoll(argv[2]) : 0;
    bool emit = argc > 3;
    require(5 <= top && top <= 1000000000 && test >= 0 && test <= 10000);
    vector<Conic> F;
    auto add = [&](Z t, Z s) {
        Conic form(t, s);
        if (form.N < 0 ||
            any_of(F.begin(), F.end(), [&](const Conic &v) { return v.t == t && v.s == s; }))
            return;
        F.push_back(form);
    };
    // Put some frequent hits first. The order only changes which point is emitted.
    for (auto [t, s] : vector<Point>{{-2, -14},
                                     {-2, -7},
                                     {0, -6},
                                     {-3, -12},
                                     {-2, -22},
                                     {-1, -5},
                                     {0, -1},
                                     {-1, -10},
                                     {-2, -9},
                                     {-1, -4},
                                     {-3, -15},
                                     {0, -3},
                                     {-3, -9},
                                     {-1, -15},
                                     {-1, -11},
                                     {-3, -10}})
        add(t, s);
    for (Z t = -3; t <= 0; ++t)
        for (Z s = -1; s >= -30; --s)
            add(t, s);
    int regular = int(F.size());
    for (Z t = -5; t <= 1; ++t)
        for (Z s = 3; s >= -80; --s)
            add(t, s);
    int medium = int(F.size());
    for (Z t = -8; t <= 1; ++t)
        for (Z s = 3; s >= -200; --s)
            add(t, s);
    int large = int(F.size());
    for (Z t = -20; t <= 1; ++t)
        for (Z s = 3; s >= -1000; --s)
            add(t, s);
    vector<bool> composite(top + 1);
    long long total = 0, left = 0, extra = 0, last = 0, outer = 0;
    size_t tested = 0;
    for (Z p = 2; p <= top; ++p) {
        if (composite[p])
            continue;
        if (p * p <= top)
            for (Z i = p * p; i <= top; i += p)
                composite[i] = true;
        if (p < 5)
            continue;
        ++total;
        bool solved = false;
        for (size_t k = 0; k < F.size(); ++k) {
            auto &f = F[k];
            auto [u, v] = f.fast(p);
            if (p <= test) {
                auto ref = f.slow(p);
                if ((ref.first < 0) != (u < 0)) {
                    cerr << "disagreement p=" << p << " t=" << f.t << " s=" << f.s
                         << " direct=" << ref.first << " fast=" << u << "\n";
                    return 1;
                }
                ++tested;
            }
            if (u < 0)
                continue;
            require(f.ok(p, u, v));
            B a = u, b = p + f.t * u;
            B w = B(2) * p * p - 2 * f.t * B(p) * u + f.s * B(u) * u, z = a * v;
            require((w + z) % 2 == 0);
            B Z1 = (w + z) / 2, Z2 = (w - z) / 2, X = a * a, Y = 3 * a * a - b * b;
            require(Y >= 0 && X * X + Y * Y + Z1 * Z1 + Z2 * Z2 == B(3) * p * p * p * p);
            if (!solved) {
                f.hits++;
                extra += int(k) >= regular;
                last += int(k) >= medium;
                if (int(k) >= large) {
                    ++outer;
                    if (!emit)
                        cout << "outer " << p << " " << f.t << " " << f.s << " " << u << " " << v
                             << "\n";
                }
                if (emit)
                    cout << p << " " << f.t << " " << f.s << " " << u << " " << v << "\n";
                solved = true;
            }
            if (p > test)
                break;
        }
        if (!solved) {
            ++left;
            cout << "miss " << p << "\n";
        }
        if (total % 500000 == 0)
            cerr << "at " << p << " total " << total << " misses " << left << ", "
                 << clock() / double(CLOCKS_PER_SEC) << " s" << endl;
    }
    long long answer = left;
    for (auto &f : F)
        answer += f.hits;
    require(answer == total);
    cerr << "primes " << total << ", " << regular << " conics leave " << left + extra << ", "
         << medium << " conics leave " << left + last << ", " << large << " conics leave "
         << left + outer << ", " << F.size() << " conics leave " << left << ", " << tested
         << " cross-checks, " << clock() / double(CLOCKS_PER_SEC) << " s" << endl;
    for (auto &f : F)
        if (f.hits)
            cerr << f.t << " " << f.s << " " << f.hits << "\n";
}
