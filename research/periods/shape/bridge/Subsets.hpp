// Subsets of the marks in the distinguished family at each of the four steps.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
namespace subsets {
using namespace std;
using I = int64_t;
constexpr int D = STEP;
static_assert(D == 7 || D == 8 || D == 16 || D == 32);
constexpr int B = D <= 8 ? 256 : D == 16 ? 128 : 64;
constexpr int H = B / 64, Age = 7, S = D == 7 ? 4 : D, Flags = bit_width(unsigned(S)) - 1;
constexpr int V0 = D == 7 ? 2 : 1;
constexpr auto V = []() {
    array<int, S> x{};
    for (int i = 0; i < S; i++)
        x[i] = V0 * i;
    return x;
}();
constexpr int at(int u) {
    return u + H * V0 * u * (u - 1) / 2;
}
constexpr int Size = at(S);
constexpr int bp(int i) {
    int u = 0;
    while (at(u + 1) <= i)
        ++u;
    return popcount(unsigned(u));
}
constexpr auto capped = []() {
    array<int, S> result{};
    for (int u = 1; u < S; u++) {
        // Least gap at which no new coordinate is guaranteed a bounded short sum.
        for (int p = 1; p <= D; p++) {
            bool ok = true;
            for (int a = 1; a < S; a *= 2)
                if ((u & a) && 12 % gcd(D, p * V[a]) == 0)
                    ok = false;
            if (ok) {
                result[u] = p;
                break;
            }
        }
    }
    return result;
}();
inline string source() {
    return "base" + to_string(D);
}

constexpr int Sign = 1, Peak = 1, MaxD = D, MaxMark = Flags, MaxSize = Size;
#ifdef SHORT_RANGE
constexpr int last = D == 32 ? 14 : D == 16 ? 14 : D == 8 ? 15 : 16;
#else
constexpr int last = D == 32 ? 14 : D == 16 ? 16 : D == 8 ? 18 : 17;
#endif
constexpr int width = 1 << (last - 1), first = 2 * D + 13;
constexpr auto bits = []() {
    array<int, Size> v{};
    for (int i = 0; i < Size; i++)
        v[i] = bp(i);
    return v;
}();
template <typename V> using Slots = array<V, Size>;
} // namespace subsets
