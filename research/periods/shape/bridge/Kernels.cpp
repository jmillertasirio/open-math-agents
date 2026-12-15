#include "Single.hpp"
namespace single_kernel {
struct K : Single {
    R forced(I C, I n, int p) {
        Cost z(n * C);
        I a = C - r;
        R raw = peak * tall(n * C / a, 1, 1);
        if (p >= 8)
            return raw + (c == 10 ? marker::raw(n, 1, 0) : 0);
        R y = priceLarge(n, C, 9);
        R old2 = 0;
        for (auto &s : rules[p]) {
            R w = s.peak * z.Mark(s.c, s.b);
            if (s.drift)
                w += s.drift * z.Mark(s.c, s.b, 1) / lcm(d, s.w);
            if (c == 10 && s.w == 2 * C)
                old2 += s.num * w;
            else
                y += s.num * w;
        }
        if (c != 10)
            return min(y, raw);
        R old = square[p][at((n + 3) / 4)];
        assert(n <= (1 << 21));
        y += min(old2 + marker::raw(n, 1, 0), old + large(n, 3, 0));
        return min(y, raw + marker::raw(n, 1, 0));
    }
    void price() {
        for (int t = c;; t *= 2) {
            exact(t);
            if (t > r * Base + 64) {
                assert(t % d == 0 && t % 2 == 0);
                break;
            }
        }
        constexpr int limit = 21, stop = 14;
        Table a[2], b[2];
        for (int k = 0; k < 2; k++) {
            a[k].resize(Levels + 1);
            b[k].resize(Levels + 1);
        }
        for (int p = stop; p >= 0; p--) {
            I C = I(c) << p;
            int w = C - r < 32 ? C - r : 64 * d + ((C - r) % d);
            auto [x, z] = summed(w);
            assert(!z);
            R fresh[2]{};
            int end = at(1 << max(10, limit - p));
            for (int i = 0; i <= end; i++) {
                I n = grid[i], m = n * C / (C - r);
                R rawBound = peak * tall(m, 0, 1) + (c == 10 ? raw(n, 0, 0) : 0);
                R part = 0;
                if (m > Base && p < stop) {
                    part = forced(C, n, p) + x * raw(m / 2, 0, 0) + peak + int(c == 10);
                }
                for (int k = 0; k < 2; k++) {
                    if (i && p < stop)
                        fresh[k] += (n - grid[i - 1]) * a[k][at(n / 2)];
                    R y = rawBound;
                    if (m <= Base)
                        y = direct[k][min<int>(p, direct[k].size() - 1)][n];
                    else if (p < stop)
                        y = min(y, fresh[k] + part);
                    b[k][i] = max(i ? b[k][i - 1] : R(0), y);
                }
            }
            for (int k = 0; k < 2; k++)
                b[k].swap(a[k]);
        }
        for (int k = 0; k < 2; k++)
            cost[k] = move(a[k]);
    }
    R priceAt(I n, int parity) const {
        int i = at((n + c - 1) / c);
        assert(i <= at(1 << 21));
        return cost[parity][i];
    }
};
void run(char **argv) {
    prep();
    movement::read(argv[1]);
    ifstream f(argv[2]);
    vector<array<R, 12>> result(at(1 << 24) + 1);
    for (int u = 0; u < KS; u++) {
        K kernel;
        kernel.init(u, f);
        if (u == 5)
            kernel.priceSquare();
        kernel.price();
        for (int i = 0; i < (int)result.size(); i++)
            for (int p = 0; p <= 1; p++)
                result[i][2 * u + p] = kernel.priceAt(grid[i], p);
        cout << "kernel " << u << " at 262144";
        for (int k = 0; k < 2; k++)
            cout << "  " << result[at(262144)][2 * u + k] / counts::phi(32768).lo;
        cout << endl;
        bounds::check_rounding();
    }
    f >> ws;
    assert(f.eof());
    checkpoint::save("kernels.bin", result);
}
} // namespace single_kernel
int main(int argc, char **argv) {
    assert(argc == 3);
    bounds::start_rounding();
    single_kernel::run(argv);
    bounds::check_rounding();
}
