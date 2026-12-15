// Separate the alternating full marks, then sweep proper displacements.
#include "../bridge/Displacement.hpp"

namespace shift_bounds {
// Exact displacements on profiles with at most one positive prefix, through 4096.
constexpr int sweepTop = 262144, PP = 5;
Map exactD[PP][8];
Map score[PP][8];
void sweep() {
    for (int p = 1; p < PP; p++) {
        int q = 4 << p;
        if (q * 4096 > sweepTop)
            break;
        for (int d = 2; d <= 7; d++) {
            int end = at(sweepTop / q);
            vector<Big> all(sweepTop + 1);
            auto &debit = score[p][d];
            for (auto &r : mv[p][d]) {
                if ((d <= 3 && !r.l) || r.l == d)
                    continue;
                int l = r.l, w = q * d - l, a = q * (d + 1) - 1 - l;
                if (r.b.size() <= 1) {
                    vector<Big> x(sweepTop + 1), y(sweepTop + 1);
                    int b = r.b.empty() ? 0 : r.b[0];
                    int c = 0;
                    if (b) { // use the true coefficient at multiplier 4096
                        auto &s = mv[10][d][&r - mv[p][d].data()];
                        c = ((s.b[0] + 128) / 4096) * q;
                        assert(abs(c - b) <= d);
                    }
                    int sign = l & 1 ? -1 : 1;
                    for (int m = b ? 1 : 0; m <= min(Top, sweepTop / a); m++) {
                        int stop = b ? min(m, (sweepTop - a * m) / b) : 0;
                        for (int u = b ? 1 : 0; u <= stop; u++) {
                            int z = a * m + b * u;
                            int h = q * (d + 1) * m + c * u;
                            assert(z <= h && h - z <= 2 * d * m);
                            Big v = Big(1) * marks[m][m - u] * sign * r.mu;
                            if (z & 1)
                                v = -v;
                            if (z + w <= sweepTop)
                                x[z + w] += v;
                            if (h + q * d <= sweepTop)
                                y[h + q * d] += v;
                        }
                    }
                    for (int z = 0; z <= sweepTop; z++) {
                        if (z >= w)
                            x[z] += sign * x[z - w];
                        if (z >= q * d)
                            y[z] += sign * y[z - q * d];
                        all[z] += x[z] - y[z];
                    }
                }
                for (int i = at(3600); i <= end; i++) {
                    I n = grid[i];
                    if (r.b.size() <= 1 && n * q / a <= Top)
                        continue;
                    R w0 = R(n) / (q - 1);
                    R scale = (l & 1) ? 1 : 1 + w0 * (l ? R(2 * l) / (d + l) : 1.L / (d + 1)) / d;
                    Cost z(n * q, 10000000);
                    R h = z.Mark(a, r.b);
                    if (r.b.size() == 1 && (2 * a + r.b[0]) * (Top + 1) > 2 * n * q) {
                        h = min(h, z.Force(a, 1, r.b[0], r.b[0]));
                    }
                    debit[i] += scale * r.mu * h;
                }
            }
            Big h = 0, high = 0;
            int i = 0;
            for (int z = 0; z <= sweepTop; z++) {
                h += all[z];
                high = max(high, h < 0 ? -h : h);
                if (z == grid[i] * q) {
                    exactD[p][d][i] = checkpoint::upper(high);
                    i++;
                }
            }
            assert(i == end + 1);
        }
    }
}

Map triple[PP];
R alternating(I m) {
    R fixed = many(m, 2, 0);
    Cost z(m);
    for (int d = 3; d <= 7; d++)
        fixed = min(fixed, z.fixed(1, {}, 1, 2, d));
    R err = 0;
    for (int j = 1; j <= at(m / 2); j++)
        err += (grid[j] - grid[j - 1]) * wv[0][at((grid[j] + 1) / 2)];
    // At odd steps sum first over the free excess.
    R parts = many(m, 4, 0, true);
    R y = 0;
    for (int d = 4; d <= 10; d++) {
        for (auto &r : prices::rules.at({1, {}}).sub)
            if (r.d == d) {
                if (d & 1)
                    y += z.Mark(r.c, r.b) * r.mu;
                else
                    y += z.Mark(r.c, r.b, 1) * r.mu / d;
            }
        parts = min(parts, y + many(m, d + 1, 0, true));
    }
    return raw(m / 2, 0, 0) + fixed + err + many(m, 3, 0) + parts;
}
R cell(I n, int p) {
    R current = price(n, p);
    if (!p || p >= PP || n * (4 << p) > sweepTop || n < 3600)
        return current;
    int q = 4 << p, i = at(n);
    I m = n + n / (q - 1);
    R term = alternating(m) + oldVals[p][at((n + 3) / 4)] + triple[p][at((n + 5) / 6)];
    for (int d = 2; d <= 7; d++) {
        term += exactD[p][d][i] + score[p][d][i];
        if (d >= 3)
            current = min(current, term + tail(n, q, d + 1));
    }
    return current;
}
void run(const char *file) {
    prep();
    ifstream f("ordered.txt");
    prices::read(f);
    mread("shift.txt");
    read();
    one(file);
    slots();
    sweep();
    for (int p = 1; p < PP; p++)
        triple[p] = oldPrice<3>(6, 1, 4 << p, Peel);
    compute(cell);
    vector<array<R, 2>> result;
    for (int i = 0; i <= at(32768); i++) {
        result.push_back({wv[0][i], wv[1][i]});
        if (i >= at(4096) && !(i % 256))
            cout << grid[i] << " " << 3 * wv[1][i] / counts::phi(grid[i]).lo << endl;
    }
    checkpoint::save("motion.bin", result);
}
} // namespace shift_bounds
int main(int argc, char **argv) {
    assert(argc == 2);
    bounds::start_rounding();
    shift_bounds::run(argv[1]);
    bounds::check_rounding();
}
