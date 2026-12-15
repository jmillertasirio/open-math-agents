// File order for canonical rows of the marked recurrence.
#pragma once
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

namespace marked {
using Integer = int64_t;
using Size = uint64_t;
static_assert(std::endian::native == std::endian::little);

constexpr int maxBudget = 8192;
constexpr int end(int n, int b, int c = 0, int d = 0) {
    if (!b)
        return n;
    if (!c)
        return (n + b) / 2;
    if (!d)
        return (n + 2 * b + c) / 4;
    return (n + 4 * b + 2 * c + d) / 8;
}
constexpr int firstTwo(int n, int b) {
    return std::max(1, 6 * b + 4 - n);
}
constexpr int firstThree(int n, int b, int c) {
    return std::max(1, 12 * b + 8 - n - 2 * c);
}
// For fixed b, enumerate singles, pairs or triples in increasing suffix order.
template <class Call> void block(int n, int b, int order, Call emit) {
    if (order < 2) {
        if (bool(b) == bool(order) && end(n, b) > 2 * b)
            emit(0, 0);
        return;
    }
    if (order == 2) {
        for (int c = firstTwo(n, b); c < b; c++)
            emit(c, 0);
        return;
    }
    assert(order == 3);
    for (int c = 1; c < b; c++) {
        for (int d = firstThree(n, b, c); d < std::min(c, b - c); d++)
            emit(c, d);
    }
}
constexpr Size identifier = 0x324b52414d53544cULL;
std::string name(const std::string &key, int level) {
    return key + (level == 2 ? ".pairs" : level == 3 ? ".triples" : ".deep");
}
struct Header {
    Size id;
    int n, order;
};
static_assert(sizeof(Header) == 16);
} // namespace marked
