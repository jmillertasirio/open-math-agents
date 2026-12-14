// Search for small masks in the rounded polygonal sweep.
#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Word = uint64_t;
using I = int64_t;
constexpr Word ones = ~Word(0);

// The estimate is only a starting point. All decisions use integer arithmetic.
int floor_root(I a, I b = 1) {
    I n = a / b;
    int r = static_cast<int>(sqrt(static_cast<double>(n)));
    while (I(r) * r > n)
        --r;
    while (I(r + 1) * (r + 1) <= n)
        ++r;
    return r;
}

I poly(I d, I x) {
    return d * (x * (x - 1) / 2) + x;
}
I upper(I d, I x, I h) {
    return (poly(d, x) + h - 1) / h;
}
I length(I d, I u, int h) {
    I z = floor_root(2 * u, d);
    while (z > 0 && upper(d, z - 1, h) * h > u)
        z--;
    while (upper(d, z, h) * h <= u)
        z++;
    return z;
}

// Set the inclusive range [v,w].
void add(vector<Word> &a, int v, int w) {
    int i = v / 64, j = w / 64;
    Word lo = ones << (v % 64), hi = ones >> (63 - w % 64);
    if (i == j) {
        a[i] |= lo & hi;
        return;
    }
    a[i] |= lo;
    for (int t = i + 1; t < j; t++)
        a[t] = ones;
    a[j] |= hi;
}
bool full(const vector<Word> &a, int bits) {
    int i = bits / 64;
    for (int j = 0; j < i; j++)
        if (a[j] != ones)
            return false;
    return !(~a[i] & ((Word(1) << (bits % 64)) - 1));
}

// The mask has a zero sentinel after the last word of init.
void propel(vector<Word> &a, const vector<Word> &init, int shift) {
    int n = (int)init.size(), off = shift / 64, rem = shift % 64, m = n - off;
    if (rem) {
        for (int j = 0; j < m; j++)
            a[j] = init[j] | (a[j + off] >> rem) | (a[j + off + 1] << (64 - rem));
    } else {
        for (int j = 0; j < m; j++)
            a[j] = init[j] | a[j + off];
    }
    copy(init.begin() + max(m, 0), init.end(), a.begin() + max(m, 0));
}

// Check the third indices in [s,t). The prefix before s only builds the mask.
struct Attempt {
    int d, h, s, t;
    int width(int x) const { return int(upper(d, x, h) + upper(d + 1, x, h)) + (d + 2) / h - 3; }
    int delta(int u) const { return int(upper(d + 2, u + 1, h) - upper(d + 2, u, h)); }

    // Earlier shifts cannot reach the beginning of the desired interval.
    int warmup(int x, int start) const {
        I w = width(x);
        int a = start;
        while (a && upper(d + 2, start, h) - upper(d + 2, a - 1, h) < w)
            a--;
        return a;
    }

    int check(int x) const {
        int w = width(x), slack = (d + 2) / h - 4;
        assert(slack >= 0 && w > 0);
        if (w < delta(t - 1) - 1)
            return s;
        vector<Word> init((w + 64) / 64 + 2, 0);
        for (int a = 0; a <= x; a++) {
            int u = (int)upper(d, a, h);
            for (int b = 0; b <= x; b++) {
                int v = u + (int)upper(d + 1, b, h);
                add(init, v, v + slack);
            }
        }
        auto mask = init;
        mask.push_back(0);
        for (int i = warmup(x, s); i < t; i++) {
            int z = delta(i);
            if (i >= s && (z > w || !full(mask, z)))
                return i;
            if (i < t - 1)
                propel(mask, init, z);
        }
        return t;
    }
};
