// Independent check using the sorted divisors of practical seeds.
// This file uses no prime sieve, recursion over prime powers, or parity split.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error This checker needs its assertions enabled.
#endif

namespace {
using U = std::uint64_t;
constexpr U seed_bound = 524288;
constexpr U span = 1ULL << 26;
constexpr U k_end = 2048;

struct Seed {
    U m, cap;
};

std::vector<Seed> seeds() {
    // Visit each divisor in increasing order. A gap below m can never be filled.
    std::vector<U> weight(seed_bound + 1);
    for (U d = 1; d <= seed_bound; ++d) {
        for (U n = d; n <= seed_bound; n += d) {
            if (weight[n] + 1 >= d) weight[n] += d;
        }
    }
    std::vector<Seed> out;
    for (U m = 1; m <= seed_bound; ++m)
        if (weight[m] >= m) out.push_back({m, weight[m] + 1});
    return out;
}

bool practical(U m) {
    // Direct test on a putative summand. No input to this test exceeds 10^11.
    assert(m > 0);
    if (m % 2) return m == 1;
    std::vector<U> high;
    U available = 0;
    for (U d = 1; d * d <= m; ++d) {
        if (d > available + 1) return false;
        if (m % d) continue;
        available += d;
        if (d * d < m) high.push_back(m / d);
    }
    for (auto i = high.rbegin(); i != high.rend(); ++i) {
        if (*i > available + 1) return false;
        available += *i;
    }
    return available >= m;
}

bool remaining(U n) {
    for (U k = 0, u = 0; u < n; u += 12 * k + 1, ++k)
        if (practical(n - u)) return true;
    return false;
}

struct Slab {
    const U low, high; // inclusive
    std::vector<U> masks;
    U survivors = 0;
    std::vector<U> holes;

    Slab(U l, U h, const std::vector<Seed> &list, const std::vector<U> &shifts)
        : low(l), high(h), masks((high - low + shifts.back()) / 64 + 3) {
        const U first = low > shifts.back() ? low - shifts.back() : 1;
        for (auto [m, cap] : list) {
            const U a = (first + m - 1) / m;
            const U b = std::min(high / m, cap);
            if (a > b) continue;
            // Position 0 represents high. Larger positions represent smaller m*t.
            const U end = high - m * a;
            for (U pos = high - m * b; pos <= end; pos += m)
                masks[pos >> 6] |= U(1) << (pos & 63);
        }
    }

    void cover(const std::vector<U> &shifts) {
        for (U i = 0; i <= high - low; i += 64) {
            const U size = std::min(U(64), high - low + 1 - i);
            U missing = ~U(0) >> (64 - size);
            for (U u : shifts) {
                const U j = (i + u) >> 6;
                const U b = u & 63;
                missing &= ~(masks[j] >> b);
                if (b) missing &= ~(masks[j + 1] << (64 - b));
                if (!missing) break;
            }
            if (!missing) continue;
            for (U j = 0; j < size; ++j) {
                if (!(missing & (U(1) << j))) continue;
                const U n = high - i - j;
                ++survivors;
                if (!remaining(n)) holes.push_back(n);
            }
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::size_t parsed = 0;
    const U limit = std::stoull(argv[1], &parsed);
    if (parsed != std::string(argv[1]).size() || !limit || limit > 100000000000ULL)
        return 2;
    const auto list = seeds();
    std::vector<U> shifts;
    for (U k = 0, u = 0; k <= k_end && u < limit; u += 12 * k + 1, ++k)
        shifts.push_back(u);

    U holes = 0, examined = 0, slow = 0;
    for (U l = 1; l <= limit; l += span) {
        const U h = std::min(limit, l + span - 1);
        Slab slab(l, h, list, shifts);
        slab.cover(shifts);
        slow += slab.survivors;
        examined += h - l + 1;
        for (auto it = slab.holes.rbegin(); it != slab.holes.rend(); ++it)
            std::cout << ++holes << ' ' << *it << '\n';
        if (examined % (128 * span) == 0)
            std::cerr << "Through " << examined << ", extra checks " << slow << '\n';
    }
    assert(examined == limit);
    std::cerr << "Seeds " << list.size() << ", tested " << examined
              << ", extra checks " << slow << ", exceptions " << holes << '\n';
    return std::cout.good() ? 0 : 1;
}
