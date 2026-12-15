// Sweep the unexpanded residual terms with at most one ordered prefix,
// and the two proper prefixes on selected steps.
#include "../bridge/Single.hpp"
namespace single_kernel {
using Peaks = vector<array<R, 2>>;
constexpr int pairL = 1024, TopArg = 262144;
vector<Arr> tt[4];
void readPairs(const char *file) {
    for (int d = 2; d <= 3; d++)
        tt[d].resize(2 * d * pairL + 1, Arr(pairL + 1));
    ifstream p(file, ios::binary);
    assert(p);
    for (int m = 0; m <= pairL; m++) {
        vector<array<I, 2>> v((m + 1) * (m + 2) / 2);
        checkpoint::get(p, v.data(), v.size());
        for (int u = 0; u < m; u++)
            for (int b = 0; b < u; b++) {
                I mass = v[u * (u + 1) / 2 + b][0];
                assert(mass >= 0 && mass <= single[m][0]);
                for (int d = 2; d <= 3; d++) {
                    tt[d][2 * d * m - (d - 1) * u][b] += mass;
                    tt[d][2 * d * m - (d - 1) * b][u] += mass;
                }
            }
    }
    assert(p.peek() == char_traits<char>::eof());
}
struct Sweep : Single {
    // Direct signed contribution for up to two ordered marks, remaining by the raw bound.
    void small(int C, int p, int N, vector<vector<Rule>> &remain, vector<Peaks> &gain) {
        int top = N * C;
        map<int, vector<Rule>> group;
        auto main = rules[p];
        auto [f, dr] = summed(C - r);
        assert(!dr);
        main.push_back({int(C - r), int(2 * C - 2 * r), 1, {}, f, dr});
        for (auto &s : main) {
            if (s.b.size() < 2 || (s.b.size() == 2 && (s.w == 2 * C || s.w == 3 * C)))
                group[s.w].push_back(s);
            else
                remain[0].push_back(s);
        }
        vector<vector<Big>> loss(2, vector<Big>(top + 1));
        for (auto &[w, cur] : group) {
            int key = w == 2 * C ? 1 : 0;
            vector<Big> x(top + 1), y(top + 1);
            vector<Big> miss(top + 1);
            vector<Rule> extra;
            int pairs = 0;
            for (auto &s : cur) {
                int B = s.b.size() == 2 ? pairL : Base;
                if (top / s.c > B)
                    extra.push_back(s);
                int scale = s.num;
                if (s.b.size() == 2) {
                    int d = w / C;
                    assert(scale == 1 && s.c == (d + 1) * C - r &&
                           ((s.b[0] == r && s.b[1] == C * (d - 1)) ||
                            (s.b[1] == r && s.b[0] == C * (d - 1))));
                    pairs++;
                    continue;
                }
                if (s.b.empty()) {
                    for (int m = 0; m <= min(B, top / s.c); m++) {
                        Big g = Big(1) * single[m][0] * scale;
                        x[s.c * m] += g;
                        if (top / s.c > B)
                            miss[s.c * m] += g;
                    }
                } else {
                    int a = s.c, b = s.b[0];
                    for (int m = 1; m <= min(B, top / a); m++) {
                        int lim = min(m, (top - a * m) / b);
                        for (int u = 1; u <= lim; u++) {
                            Big g = Big(1) * single[m][m - u] * scale;
                            x[m * a + b * u] += g;
                            if (top / s.c > B)
                                miss[m * a + b * u] += g;
                        }
                    }
                }
            }
            if (pairs) {
                assert(pairs == 2);
                int d = w / C;
                for (int t = 0; t < (int)tt[d].size(); t++) {
                    for (int v = 0; v <= pairL; v++) {
                        if (!tt[d][t][v])
                            continue;
                        int z = C * t - r * v;
                        assert(z >= 0);
                        if (z <= top) {
                            x[z] += tt[d][t][v];
                            if (top / ((d + 1) * C - r) > pairL)
                                miss[z] += tt[d][t][v];
                        }
                    }
                }
            }
            Big total = 0, sum = 0;
            int iu = 0;
            auto [peakW, driftW] = summed(w);
            for (int i = 0; i <= top; i++) {
                sum += total;
                total += miss[i];
                if (i >= d)
                    x[i] += x[i - d];
                if (i >= w)
                    y[i] = y[i - w];
                for (auto [a, v] : seed)
                    if (i >= w + a)
                        y[i] -= v * x[i - w - a];
                loss[key][i] += y[i];
                if (i == grid[iu] * C) {
                    if (!extra.empty()) {
                        Cost z(i, 8192);
                        R price = 0;
                        for (auto &s : extra) {
                            if (i / s.c <= int(s.b.size() == 2 ? pairL : Base))
                                continue;
                            R cost = peakW * z.Mark(s.c, s.b);
                            if (driftW)
                                cost += driftW * z.Mark(s.c, s.b, 1) / lcm(d, s.w);
                            price += s.num * cost;
                        }
                        // subtract only for included price terms
                        if (price) {
                            R rem = price;
                            bool all = true;
                            for (auto &s : extra)
                                if (i / s.c <= int(s.b.size() == 2 ? pairL : Base))
                                    all = false;
                            if (all)
                                rem +=
                                    (-checkpoint::lower(total * peakW * lcm(d, w) + sum * driftW) /
                                     lcm(d, w));
                            assert(rem >= 0);
                            for (int k = 0; k <= 1; k++)
                                gain[key][iu][k] += rem;
                        }
                    }
                    iu++;
                }
            }
        }
        for (int key = 0; key < 2; key++) {
            for (int i = 1; i <= at(N); i++) {
                int hi = grid[i] * C, lo = grid[i - 1] * C;
                Big a[2] = {loss[key][lo + 2], loss[key][lo + 1]};
                for (int j = lo + 3; j <= hi; j++)
                    a[j % 2] = max(a[j % 2], loss[key][j]);
                for (int j = 0; j <= 1; j++)
                    gain[key][i][j] += checkpoint::upper(a[j]);
            }
        }
    }
    void price() {
        constexpr int stop = 4;
        for (int t = c; t <= (c << stop); t *= 2)
            exact(t);
        Table a[2], b[2];
        for (int k = 0; k < 2; k++) {
            a[k].resize(Levels + 1);
            b[k].resize(Levels + 1);
        }
        for (int p = stop; p >= 0; p--) {
            int C = c << p;
            int end = at((TopArg + C - 1) / C), N = grid[end];
            R fresh[2]{};
            vector<Peaks> gain(2, Peaks(end + 1));
            vector<vector<Rule>> extra(2);
            if (C * N / (C - r) > Base) {
                small(C, p, N, extra, gain);
                assert(p < stop);
            }
            for (int i = 0; i <= end; i++) {
                I n = grid[i], m = n * C / (C - r);
                R part = 0;
                if (m > Base) {
                    part = priceLarge(n, C, 9) + peak + int(c == 10);
                    Cost z(n * C, 8192);
                    for (auto &s : extra[0]) {
                        R q = s.peak * z.Mark(s.c, s.b);
                        if (s.drift)
                            q += s.drift * z.Mark(s.c, s.b, 1) / lcm(d, s.w);
                        part += s.num * q;
                    }
                }
                for (int k = 0; k < 2; k++) {
                    if (i)
                        fresh[k] += (n - grid[i - 1]) * a[k][at(n / 2)];
                    R y;
                    if (m <= Base)
                        y = direct[k][p][n];
                    else {
                        R first = gain[0][i][k], old = gain[1][i][k];
                        if (c == 10)
                            old = min(old + raw(n, 1, 0),
                                      square[p][at((n + 3) / 4)] + large(n, 3, 0));
                        y = fresh[k] + part + first + old;
                    }
                    b[k][i] = max(i ? b[k][i - 1] : R(0), y);
                }
            }
            for (int k = 0; k < 2; k++)
                b[k].swap(a[k]);
        }
        for (int k = 0; k < 2; k++)
            cost[k] = move(a[k]);
    }
};
void run(char **argv) {
    prep();
    movement::read(argv[1]);
    readPairs(argv[3]);
    ifstream f(argv[2]);
    vector<array<R, 12>> result(at(TopArg) + 1);
    for (int u = 0; u < KS; u++) {
        Sweep kernel;
        kernel.init(u, f);
        if (u == 5)
            kernel.priceSquare();
        kernel.price();
        for (int i = 0; i < (int)result.size(); i++)
            for (int p = 0; p <= 1; p++)
                result[i][2 * u + p] = kernel.cost[p].at(at((grid[i] + kernel.c - 1) / kernel.c));
        cout << "kernel " << u << " at 262144";
        for (int k = 0; k < 2; k++)
            cout << "  " << result[at(262144)][2 * u + k] / counts::phi(32768).lo;
        cout << endl;
        bounds::check_rounding();
    }
    f >> ws;
    assert(f.eof());
    checkpoint::save("single.bin", result);
}
} // namespace single_kernel
int main(int argc, char **argv) {
    assert(argc == 4);
    bounds::start_rounding();
    single_kernel::run(argv);
    bounds::check_rounding();
}
