#pragma once
// Read the first-run corrections and propagate the envelope on every subset.
#include "Multiple.hpp"
namespace subsets {
using R = long double;
constexpr int Log = bit_width(unsigned(B)) - 1, W = B, L = 24;
int val(int z) {
    auto f = [](int n) { return int(n >= D && n % D == 0); };
    return Sign * (f(z) - f(z - 1) - f(z - 12) + f(z - 13));
}
int A[MaxD * 3 + 13];
int sumcap(I w) {
    assert(12 % gcd(I(D), w) == 0 && w > 0);
    return A[w >= first ? first + (w - first) % D : w];
}
void checkK() {
    // All prefixes, and all intervals for the repeated-run cap.
    for (int w = 1; w < first + D; w++)
        if (12 % gcd(D, w) == 0) {
            int cycle = lcm(D, w);
            for (int i = 0; i < w; i++) {
                int a = 0, b = 0;
                for (int j = i; j <= D + 13 + 2 * cycle + w; j += w) {
                    a -= val(j);
                    A[w] = max(A[w], a);
                    b = max(0, b - val(j));
                    assert(b <= 2);
                }
                int t = 0;
                for (int j = i + w * (1 + (D + 13) / w); j < i + w * (1 + (D + 13) / w) + cycle;
                     j += w)
                    t += val(j);
                assert(t == 0);
            }
        }
    for (int u = 1; u < S; u++)
        assert(0 < capped[u] && capped[u] <= D);
}
constexpr int Fib[] = {2, 3, 5, 8, 13, 21, 34, 55};
using Vec = array<R, L + 1>;
struct Block {
    Slots<Vec> b{};
    void add(const Block &v, int dep, R factor = 1) {
        for (int u = 0; u < Size; u++)
            for (int j = 0; j <= dep + Flags - bits[u]; j++)
                b[u][j] += factor * v.b[u][j];
    }
    void mul(const Block &v, int dep, R factor = 1) {
        for (int u = 0; u < Size; u++)
            for (int j = 0; j <= dep + Flags - bits[u]; j++)
                b[u][j] += factor * (j * v.b[u][j] + (j + 1) * v.b[u][j + 1]);
    }
};
struct Box {
    int n = 0, dep = 1;
    Block kind[2 * Age + 1]{}, pri[Age + 1]{}, all, fr, forced, active;
};
vector<Box> t;
int idx(I m) {
    assert(0 <= m && m <= (1 << last));
    if (m <= B)
        return int(m);
    int l = int(bit_width(uint64_t(m))) - Log - 1;
    return l * W + ((m - 1) >> l) + 1;
}
void init() {
    t.resize(B + 1 + (last - Log) * W);
    for (int n = 0; n <= B; n++)
        t[n].n = n;
    int i = B;
    for (int n = B; n < 1 << last; n *= 2)
        for (int j = 1; j <= W; j++)
            t[++i].n = n + n / W * j;
    for (; i; i--) {
        auto &a = t[i];
        assert(idx(a.n) == i);
        t[i - 1].dep = max(t[i - 1].dep, a.dep);
        if (i > B) {
            auto &b = t[idx(2 * a.n / 3)];
            b.dep = max(b.dep, a.dep + 1);
        }
    }
    cerr << "depth " << t[0].dep << " "
         << R(Size) * t.size() * (2 * Age + 1 + Age + 1 + 4) * sizeof(Vec) / 1e6 << " MB" << endl;
    assert(t[0].dep + Flags + 1 <= L);
    ifstream f(source() + ".val");
    int n, h, r;
    while (f >> n >> h >> r) {
        int z = r > Age ? r - Age : r;
        auto &a = t[n];
        int jmax = a.dep + Flags;
        I b, p;
        assert(n >= 0 && n <= B && 0 <= h && h <= n && 0 <= r && r <= 2 * Age);
        for (int u = 0; u < Size; u++) {
            f >> b >> p;
            assert(f && b >= 0 && p >= 0);
            R v = 1, w = 1;
            for (int j = 0; j <= min(jmax, h); j++) {
                a.kind[r].b[u][j] += v * b;
                a.all.b[u][j] += w * b;
                if (!r)
                    a.active.b[u][j] += w * p;
                if (r <= Age && n)
                    a.forced.b[u][j] += w * b;
                w = w * (h - j) / (j + 1);
                v = v * max(0, h - z - j) / (j + 1);
            }
        }
    }
    assert(t[B].all.b[0][0] > 0);
    for (int i = 1; i <= B; i++) {
        auto &a = t[i];
        const auto &p = t[i - 1];
        for (int j = 0; j <= 2 * Age; j++)
            a.kind[j].add(p.kind[j], a.dep);
        a.all.add(p.all, a.dep);
        a.active.add(p.active, a.dep);
        a.forced.add(p.forced, a.dep);
    }
}
void shift(Block &dest, const Block &src, int dep, int k, R factor = 1, Block *active = nullptr,
           int offset = 0) {
    Vec w;
    w[0] = factor;
    for (int i = 1; i <= min(k, dep + Flags); i++)
        w[i] = w[i - 1] * (k + 1 - i) / i;
    for (int u = 0; u < Size; u++) {
        int m = dep + Flags - bits[u];
        for (int j = 0; j <= m; j++) {
            R a = src.b[u][j];
            R b = active && j < m ? ((j + offset) * a + (j + 1) * src.b[u][j + 1]) : 0;
            for (int i = 0; i <= min(m - j, k); i++) {
                dest.b[u][j + i] += a * w[i];
                if (active && j + i < m)
                    active->b[u][j + i] += b * w[i];
            }
        }
    }
}
R weight(const Vec &x, int j, int k, int r) {
    if (!k)
        return x[j];
    return (j + r) * weight(x, j, k - 1, r) + (j + 1) * weight(x, j + 1, k - 1, r);
}

void attach(int n, Block &dest, const Block &src, int dep, int k, int l, int r, int target,
            R factor, Block *active = nullptr, bool free = false) {
    Block m{};
    R pk[MaxMark + 1] = {1};
    for (int x = 1; x <= Flags; x++)
        pk[x] = pk[x - 1] * l;
    int q = free ? 1 : 2;
    for (int u = 0; u < S; u++) {
        int s = popcount(unsigned(u));
        for (int mask = u;; mask = (mask - 1) & u) {
            int c = popcount(unsigned(mask)), left = u ^ mask;
            R scale = (!left && c && l > 2 && n < k * capped[u]) ? 2 * pk[c - 1]
                                                                 : pk[c] * (!left && c ? Peak : 1);
            for (int i = 0; i <= V[left] * H; i++) {
                int w = at(u) + V[mask] * H + (i * q + q + k - 1) / (q + k);
                for (int j = 0; j <= dep + Flags - s; j++)
                    m.b[w][j] += scale * src.b[at(left) + i][j];
            }
            if (!mask)
                break;
        }
    }
    shift(dest, m, dep, l + r - target, factor, active, r);
}
Box diff;
vector<Block> lessK, lessA;
void correction() {
    lessK.resize(B + 1);
    lessA.resize(B + 1);
    auto &v = t[B];
    for (int r = 0; r <= 2 * Age; r++)
        diff.kind[r] = v.kind[r];
    diff.kind[0].b[0][0] -= 1;
    for (int u = 1; u < S; u++)
        diff.kind[0].b[at(u)][0] -= Peak;
    diff.active = v.active;
    ifstream f(source() + ".pre");
    int k, h, r;
    I total = 0;
    while (f >> k >> h >> r) {
        int z = k == 1 ? r : 0, age = z > Age ? z - Age : z;
        bool fresh = k == 1 ? r > Age : r;
        int q = fresh ? 1 : 2;
        int lo = 1;
        while (lo < k && lo + (lo > 20 ? lo / 8 : 0) < k)
            lo += 1 + (lo > 20 ? lo / 8 : 0);
        I base[MaxSize];
        for (int i = 0; i < Size; i++)
            f >> base[i];
        assert(f);
        total += base[0];
        R pk[MaxMark + 1] = {1};
        for (int x = 1; x <= Flags; x++)
            pk[x] = pk[x - 1] * k;
        R low[L + 1], C[L + 1];
        C[0] = low[0] = 1;
        for (int i = 1; i <= v.dep + Flags; i++) {
            int z = max(0, h + k - age - i + 1);
            C[i] = C[i - 1] * z / i;
            low[i] = bounds::ratio_lo(bounds::times_lo(low[i - 1], z), i);
        }
        for (int u = 0; u < S; u++) {
            int s = popcount(unsigned(u));
            for (int mask = u;; mask = (mask - 1) & u) {
                int c = popcount(unsigned(mask)), left = u ^ mask;
                for (int i = 0; i <= V[left] * H; i++) {
                    int w = at(u) + V[mask] * H + (i * q + q + lo - 1) / (q + lo);
                    R scale = bounds::times_lo(pk[c] * (!left && c ? Peak : 1), base[at(left) + i]);
                    for (int j = 0; j <= v.dep + Flags - s; j++) {
                        R debit = bounds::times_lo(scale, low[j]);
                        diff.kind[z].b[w][j] -= debit;
                        if (lo > 2 && !left && c) {
                            R x = (Peak * pk[c] - 2 * pk[c - 1]) * base[0] * C[j];
                            lessK[lo].b[w][j] += x;
                            lessA[lo].b[w][j] += x * h;
                        }
                        if (!z)
                            diff.active.b[w][j] -= bounds::times_lo(debit, h);
                    }
                }
                if (!mask)
                    break;
            }
        }
    }
    cerr << "correction " << total << " res " << diff.kind[0].b[0][0] << " active "
         << diff.active.b[0][0] << endl;
    assert(total + 1 == v.all.b[0][0]);
    for (int i = 0; i <= 2 * Age; i++)
        assert(diff.kind[i].b[0][0] == 0);
}
void primary(int i) {
    auto &a = t[i];
    auto &p = t[i - 1];
    auto &x = t[idx((a.n - 1) / 2)];
    const int dep = a.dep;
    R delta = a.n - p.n;
    a.fr = p.fr;
    a.fr.add(x.all, dep, delta);
    for (int r = 0; r <= Age; r++) {
        Block tmp = x.kind[r];
        if (r)
            tmp.add(x.kind[r + Age], dep);
        Block &v = a.pri[r];
        v = p.pri[r];
        v.add(tmp, dep, delta);
        if (i > B) {
            int target = min(r + 1, Age);
            auto &y = a.kind[target + Age];
            attach(a.n, y, v, dep, 1, 1, r, target, 1, nullptr, true);
        }
    }
}
void step(int i) {
    auto &a = t[i];
    const int n = a.n, dep = a.dep;
    primary(i);
    if (n <= B)
        return;
    for (int u = 0; u < S; u++)
        a.kind[0].b[at(u)][0] = (u ? Peak : 1);
    for (int r = 0; r <= Age * 2; r++)
        a.kind[r].add(diff.kind[r], dep);
    a.active.add(diff.active, dep);
    for (int k = 1; k <= n;) {
        int l = k <= 20 ? k : min(n, k + k / 8), count = l + 1 - k;
        Block sw{};
        if (k <= B && k > 2 && n < D * k)
            for (int u = 1; u < S; u++)
                if (n < capped[u] * k)
                    for (int j = 0; j <= dep + Flags - popcount(unsigned(u)); j++) {
                        int i = at(u) + V[u] * H;
                        a.kind[0].b[i][j] += lessK[k].b[i][j];
                        a.active.b[i][j] += lessA[k].b[i][j];
                    }
        if (k > 1) {
            auto &r = t[idx((2 * n + k) / (k + 1))].fr;
            attach(n, a.kind[0], r, dep, k, l, 0, 0, R(count) * (k + 1) / (2 * k), &a.active, true);
        }
        if (k <= n / 2) {
            for (int r = 0; r <= 2 * Age; r++) {
                Block z{};
                int age = r > Age ? r - Age : r;
                if (!r)
                    z = t[idx(3 * n / (3 + 2 * k))].active;
                else {
                    int fresh = r > Age;
                    for (int j = 2; j <= age; j++) {
                        int q = Fib[j - fresh], p = q - (fresh ? 1 : 2);
                        auto &v = t[idx(I(n) * q / (q + I(p) * k))];
                        z.add(v.kind[r], dep);
                    }
                    int parts = k == 1 ? 32 : k <= 3 ? 8 : 1;
                    for (int j = 0; j < parts; j++) {
                        I b = I(Fib[age - fresh]) * parts, p = b - (fresh ? 1 : 2) * (parts - j);
                        int m = n * b / (b + p * k);
                        I q = 2 * parts - j;
                        if (!fresh && age == 1)
                            m = min<I>(m, n * q / (q + k * parts));
                        auto &v = t[idx(m)];
                        z.mul(v.kind[r], dep, R(1) / parts);
                    }
                }
                if (k == 1) {
                    int trg = min(Age, age + 1);
                    attach(n, a.kind[trg], z, dep, k, l, age, trg, 1);
                } else
                    shift(sw, z, dep, age);
            }
            if (k >= 2)
                attach(n, a.kind[0], sw, dep, k, l, 0, 0, count, &a.active);
        }
        k = l + 1;
    }
    for (int r = 0; r <= 2 * Age; r++) {
        int z = r > Age ? r - Age : r;
        for (int u = 0; u < Size; u++)
            for (int j = 0; j <= dep + Flags - bits[u]; j++) {
                assert(a.kind[r].b[u][j] >= 0);
                if (j < dep + Flags - bits[u])
                    assert(a.active.b[u][j] >= 0);
            }
        shift(a.all, a.kind[r], dep, z);
        if (r <= Age)
            shift(a.forced, a.kind[r], dep, z);
    }
}
R Cb(I n, I C, int tail, int mark, I x = 0, I scale = 1) {
    R cost = 0;
    for (int j = 0; j <= V[mark] * H; j++) {
        I den = x ? x * H - j : C * H - j;
        I num = I(n) * C * H * (x ? 2 : 1);
        int m = (num + (x ? den - 1 : 0)) / den;
        const auto &a = t[idx(m)];
        const auto &p = tail == 1 ? a.forced.b : tail ? a.fr.b : a.all.b;
        cost += p[at(mark) + j][0] * (x ? R(den) / (2 * H * scale) : 1);
    }
    return cost * (mark ? 1 : Peak);
}
R csw(I n, I C, I k, int mask, int force) {
    int rem = S - 1 - mask;
    I y = (C - V[mask]) * k * H;
    R cost = 0;
    for (int b = 0; b <= V[rem] * H; b++) {
        int pos = at(rem) + b;
        I x = (C - V[mask]) * H - b;
        auto get = [&](I den, I num) { return idx(I(n) * C * H * den / (x * den + y * num)); };
        if (!get(1, 0))
            continue;
        const auto &v = t[get(3, 2)];
        cost += v.active.b[pos][0];
        for (int i = 1; i <= 2 * Age; i++) {
            int fresh = i > Age, r = fresh ? i - Age : i;
            if (fresh && force == 1)
                continue;
            for (int j = 2; j <= r; j++) {
                int q = Fib[j - fresh], p = q - (fresh ? 1 : 2);
                cost += t[get(q, p)].kind[i].b[pos][0];
            }
            int parts = k == 1 ? 16 : k <= 4 ? 4 : 1;
            for (int j = 0; j < parts; j++) {
                int q = Fib[r - fresh] * parts, p = q - (fresh ? 1 : 2) * (parts - j);
                int e = get(q, p);
                if (!fresh && r == 1)
                    e = min(e, get(2 * parts - j, parts));
                cost += t[e].kind[i].b[pos][1] / parts;
            }
        }
    }
    return cost * (rem ? 1 : Peak);
}
struct Micro {
    array<Slots<array<R, 2>>, 15> x{};
};
vector<Micro> pr;
void initP() {
    pr.resize(t.size());
    for (int i = 1; i < int(t.size()); i++) {
        auto &k = t[idx((t[i].n - 1) / 2)];
        R dt = t[i].n - t[i - 1].n;
        for (int r = 0; r <= 2 * Age; r++)
            for (int u = 0; u < Size; u++)
                for (int j = 0; j < 2; j++) {
                    pr[i].x[r][u][j] = pr[i - 1].x[r][u][j] + dt * k.kind[r].b[u][j];
                }
    }
}
R two(I n, I C) {
    // (C-A)(4b+2y-u)-B(2b+y) - S(z)
    R cost = 0;
    for (int a = 0; a < S; a++) {
        for (int b = S - 1 - a;; b = (b - 1) & (S - 1 - a)) {
            int r = S - 1 - a - b, d = popcount(unsigned(r));
            I w = 2 * (C - V[a]) - V[b], X = w + C - V[S - 1], Y = C - V[a];
            bool res = 12 % gcd(I(D), w) != 0;
            R mult = res ? 0 : sumcap(w);
            R price = 0;
            for (int f = 0; f <= 2 * Age; f++) {
                int fr = f > Age, age = fr ? f - Age : f;
                auto get = [&](I q, I p, int j) {
                    I h = X * q + Y * p;
                    if (res) {

                        R tot = 0;
                        for (int b = 0; b <= V[r] * H; b++) {
                            I l = h * H + (V[r] * H - b) * q;
                            int i = idx((2 * C * n * q * H + l - 1) / l);
                            tot += pr[i].x[f][at(r) + b][j] * R(l) / (2 * w * q * H);
                        }
                        return tot;
                    }
                    int i = idx(max<I>(0, (n * C - w) * q / h));
                    return mult * weight(t[i].kind[f].b[0], j, d, age + 1);
                };
                price += get(1, 0, 0);
                for (int i = 1; i <= age; i++) {
                    I q = Fib[i - fr];
                    price += get(q, q - (fr ? 1 : 2), 0);
                }
                int parts = res ? 12 : 2;
                for (int l = 0; l < parts; l++) {
                    I q = Fib[age - fr] * parts;
                    price += get(q, q - (fr ? 1 : 2) * (parts - l), 1) / parts;
                }
            }
            cost += price * (res && !r ? Peak : 1);
            if (!b)
                break;
        }
    }
    return cost;
}
R line(I n, I C) {
    if (n == 0)
        return 0;
    R loss = two(n, C);
    for (int m = 0; m < S; m++) {
        I x = C - V[S - 1], y = C - V[m];
        R a = 0, b = 0, l = 0;
        for (I k = 1; k <= (n * C / x);) {
            I last = k <= 12 ? k : k + k / 5, num = last - k + 1;
            R f = num;
            for (int j = 0; j < popcount(unsigned(m)); j++)
                f *= last;
            auto z = csw(n, C, k, m, k == 1);
            if (k == 1)
                a += f * z;
            else
                b += f * z;
            if (k > 2) {
                l += f * Cb(n, C, 2, S - 1 - m, (k + 1) * y, k * y);
            }
            k = last + 1;
        }
        loss += a + b + l;
    }
    return loss;
}
template <typename Refine> R initial(I n, I C, Refine refine) {
    R y = 0;
    // after any first free gap with full mark

    for (int m = 1; m < S; m++) {
        I a = 2 * C - V[m] - V[S - 1], w = C - V[m];
        if (n * C >= w + D) {
            if (12 % gcd(I(D), w)) {
                y += refine(m, C, n, Cb(n, C, 2, S - 1 - m, 2 * w, w));
                continue;
            }
            int b = (n * C - w - D) / a;
            y +=
                refine(m, C, n,
                       sumcap(w) * weight(t[idx(b)].all.b[0], 0, Flags - popcount(unsigned(m)), 1));
        }
    }
    return y;
}
struct Entry {
    I n;
    R value;
};

void prepare() {
    checkK();
    init();
    correction();
    for (int i = 1; i < int(t.size()); i++) {
        step(i);
        int n = t[i].n;
        if (n >= B && !(n & (n - 1)))
            cerr << D << " " << n << " " << t[i].all.b[0][0] / counts::phi(n).lo << endl;
        bounds::check_rounding();
    }
    initP();
}
struct Keep {
    R operator()(int, I, R current) const {
        return current;
    }
};
template <typename Refine, typename Direct = Keep, typename Forced = Keep>
vector<Entry> prices(int depth, int lineDepth, int stepSize, Refine refine, Direct direct = {},
                     Forced forced = {}) {
    assert(stepSize >= 1 && width >= 32);
    vector<multiple::Fine> feed;
    if (D <= 8)
        checkpoint::load(D == 7 ? "seven.bin" : "eight.bin", feed, multiple::levels + 1);
    int levels = idx(width);
    vector<R> val(levels + 1), s = val;
    auto round = [&](int j) {
        return j <= 1 ? j : min(levels, (j + stepSize - 1) / stepSize * stepSize);
    };
    int cut = -1;
    for (int p = depth; p >= 0; p--) {
        I C = I(2 * D) << p;
        R f = 0;
        int lastpos = round(idx(max(32, width >> p)));
        int prev = 0;
        for (int i = 1; i <= lastpos; i = round(i + 1)) {
            I n = t[i].n;
            R term = Cb(n, C, 0, S - 1);
            if (p < depth) {
                R y = Cb(n, C, 1, S - 1);
                if (p <= lineDepth)
                    y = min(y, line(n, C));
                R z = initial(n, C, refine);
                int pos = round(idx(n / 2));
                assert(pos <= cut);
                f += R(n - t[prev].n) * val[pos];
                if (D <= 8 && p <= multiple::depth) {
                    auto &v = feed.at(steps::lookup(n))[p];
                    assert(v.total > 0);
                    term = min(term, v.total);
                    if (v.forced > 0)
                        y = min(y, v.forced);
                    if (v.full > 0)
                        z = min(z, v.full);
                }
                term = min(term, Peak + f + z + forced(p, n, y));
            }
            s[i] = max(s[prev], direct(p, n, term));
            prev = i;
            if (i == lastpos)
                break;
        }
        cut = lastpos;
        s.swap(val);
    }
    vector<Entry> table;
    for (int i = 0;; i = round(i + 1)) {
        int n = t[i].n;
        table.push_back({n, val[i]});
        if (n >= 1024 && !(n & (n - 1)))
            cout << n << " " << val[i] / counts::phi(I(n) * D / 4).lo << endl;
        if (i == levels)
            break;
    }
    return table;
}
} // namespace subsets
