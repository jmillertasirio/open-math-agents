// Ordered prefixes as in ../window/Prices.hpp, with a larger recursion cutoff.
#pragma once
#include "Tables.hpp"
#include "../window/Prices.hpp"

namespace marker {
using namespace std;
using prices::grid, prices::at, prices::raw, prices::tall, prices::many, prices::large, prices::P;
using prices::R, prices::I;
void prep() {
    checkpoint::prices();
    prices::prep();
}
struct Cost : prices::Cost {
    I cap;
    explicit Cost(I n, I maxDen = 2048) : prices::Cost(n), cap(maxDen) {
        assert(n >= 0 && n <= (I(1) << 54));
    }
    R Mark(I a, int s, const int *b, int p = 0, int depth = 4) const {
        assert(a > 0 && p <= prices::J && depth >= 0);
        R y = M(a, s, p);
        if (!s || !depth || a > cap || p == prices::J)
            return y;
        I x = accumulate(b, b + s, I(0)), w = a + x;
        assert(x > 0 && x <= (1 << 26));
        R u = Force(a, s, x, *b, p);
        if (u >= y)
            return y;
        R l = Mark(a + w, s, b, p + 1, depth - 1);
        R r = Mark(a + w, s - 1, b + 1, p + 1, depth - 1);
        return min(y, u + (1 << p) * (l + r) / w);
    }
    R Mark(I a, const vector<int> &b, int p = 0) const {
        return Mark(a, int(b.size()), b.data(), p);
    }
};
} // namespace marker
