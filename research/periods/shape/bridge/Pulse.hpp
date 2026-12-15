// A finite set of starting pulses with a common period d. See ../window/Kernels.md.
#pragma once
#include "Marked.hpp"
namespace marker {
struct Pulse {
    int d = 0, c = 0, r = 0, peak = 0;
    vector<pair<int, int>> seed;
    int get(int z) const {
        int y = 0;
        for (auto [j, v] : seed)
            if (z >= j && (z - j) % d == 0)
                y += v;
        return y;
    }
    pair<int, int> summed(int w) const {
        int g = gcd(w, d);
        int top = seed.back().first;
        int a = 0, b = 0;
        // For the truncated mean there is at most one point before the periodic regime if w>=top.
        if (w < top) {
            int l = w * d / g;
            vector<int> p(top + 2 * l + 1);
            for (int j = w; j < int(p.size()); j++) {
                p[j] = p[j - w] + get(j - w);
                a = max(a, -p[j]);
                if (j >= l + top)
                    b = max(b, p[j - l] - p[j]);
            }
        } else {
            for (int t0 = 0; t0 < top + d; t0++) {
                int v = get(t0), s = 0;
                a = max(a, -v);
                for (int j = 1; j <= d / g; j++) {
                    int x = get(top + (t0 - top + (w % d) * j + 64 * d) % d);
                    v += x;
                    s += x;
                    a = max(a, -v);
                }
                b = max(b, -s);
            }
        }
        return {a, b};
    }
};
} // namespace marker
