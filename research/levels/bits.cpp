#include "dense.hpp"

// For each order, try successively finer rounding and larger masks.
void solve(int d, I n) {
    I first = I(d) * (d == 2 ? 0 : (d < 334 ? 4096 : 30000));
    assert(first <= n);
    for (int div : {12, 20, 32, 64, 128, 512, 200000}) {
        int h = max(1, (d + 2) / div);
        Attempt a{d, h, int(length(d + 2, first, h) - 1), int(length(d + 2, n, h))};
        int x = max(3, floor_root(324 * a.t, 25));
        if (d < 10)
            x += floor_root(169 * a.t, 100);
        int maxx = max(14, floor_root(81 * a.t));
        if (h == 1)
            maxx = floor_root(225 * a.t) + 17;
        for (; x <= maxx; x += (x + 8) / 9) {
            int f = a.check(x);
            if (f != a.t)
                continue;
            printf("%d %d %d %d %d %d\n", d, h, x, a.s, a.t, a.width(x));
            return;
        }
        if (h == 1)
            break;
    }
    fprintf(stderr, "No sweep for %d\n", d);
    exit(1);
}
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    I n = atoll(argv[1]);
    int f = atoi(argv[2]), l = atoi(argv[3]);
    if (f < 2 || l > 33333 || f > l || n != 1000000000)
        return 2;
    for (int d = f; d <= l; d++) {
        solve(d, n);
        if (d % 128 == 0 || d < 100) {
            fflush(stdout);
            fprintf(stderr, "through %d\n", d);
        }
    }
}
