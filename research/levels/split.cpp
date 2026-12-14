#include "dense.hpp"

#include <iostream>
#include <sstream>
#include <string>

// Limit the work in each kernel computation by splitting in the third index.
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    int D = atoi(argv[1]), E = atoi(argv[2]);
    string line;
    while (getline(cin, line)) {
        if (line.empty())
            continue;
        istringstream in(line);
        int d, h, X, S, T, W;
        in >> d >> h >> X >> S >> T >> W;
        if (!in || d < 2 || d > 33333 || h < 1 || 4LL * h > d + 2 || X < 1 || X > 5000 || S < 0 ||
            T <= S || T > 25000)
            return 2;
        if (d < D || d > E)
            continue;
        if (Attempt{d, h, S, T}.width(X) != W)
            return 2;
        const I cap = 4800000000LL;
        int s = S;
        I lo = I(d) * (d == 2 ? 0 : (d < 334 ? 4096 : 30000));
        int pieces = 0;
        while (s < T) {
            int t = T;
            int x = X;
            Attempt a{d, h, s, t};
            if (I(a.width(X)) * (T - a.warmup(X, s) + X / 2) > cap) {
                t = min(T, s + 5000);
                for (;;) {
                    a.t = t;
                    int y = min(X, floor_root(6561LL * X * X * t, 10000 * T) + 3);
                    while (y < X && a.check(y) < t)
                        y = min(X, y + (y + 8) / 9);
                    I usage = I(a.width(y)) * (t - a.warmup(y, s) + y / 2);
                    if (usage <= cap || t - s < 160) {
                        x = y;
                        break;
                    }
                    int length = min((t - s) * 4 / 5, int((t - s) * cap / usage));
                    t = s + max(120, length);
                }
            }
            int b = a.warmup(x, s), k = s - b;
            I hi = t == T ? 1000000001LL : upper(d + 2, t, h) * h;
            printf("%d %d %d %d %d %d %lld %lld %d\n", d, h, x, b, k, t - b, (long long)lo,
                   (long long)hi, a.width(x));
            s = t;
            lo = hi;
            pieces++;
        }
        if (pieces > 1)
            fprintf(stderr, "d=%d count=%d\n", d, pieces);
        fflush(stdout);
    }
}
