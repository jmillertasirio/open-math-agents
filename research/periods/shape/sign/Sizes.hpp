#pragma once
#include <array>
#include <cassert>
#ifdef NDEBUG
#error These calculations require assertions.
#endif
// M is the last word length included in the initial enumeration.
// Exact histograms of marked borders are used below height cutoff.
namespace periods {
constexpr int M = 344, cutoff = 50;
constexpr int J = 16, A = 12;
constexpr int grid[J] = {0, 1, 2, 4, 6, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64};
inline int bucket(int a, int b) {
    assert(a >= 0 && a <= b && b > 0);
    int i = 0;
    while (a * 64 > grid[i] * b)
        ++i;
    return i;
}
constexpr int sign(int x) {
    return (x & 1) ? -1 : 1;
}
} // namespace periods
