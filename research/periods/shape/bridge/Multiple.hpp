// Column codes for the simultaneous marked-border checks.
#pragma once
#include "Tables.hpp"
namespace multiple {
using R = long double;
using Costs = std::array<std::array<R, 2>, 18>; // [step or code][parity]
constexpr int old = 15, proper = 16, odd = 17;
struct Price {
    R total, forced, full;
};
constexpr int levels = 1024 + 11 * 256, depth = 16;
using Fine = std::array<Price, depth + 1>;
} // namespace multiple
