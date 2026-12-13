// Independent C++20 check of both sharp cutoffs and all surviving pairs.
// Uses only the polynomial formulas. No Lean source or band plan is read.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Index = std::int64_t;
using Word = std::uint64_t;
using Rows = std::map<int, std::vector<int>>;

Index polygon(int k, Index x) {
    return (k - 2) * x * (x - 1) / 2 + x;
}

struct Binary {
    // Bit n means n = G_m(z) + P_j(x). List z in the order 0, 1, -1, 2, -2, ...
    Index limit;
    std::vector<Word> bits;

    Binary(int m, int j, Index hi) : limit(hi), bits(hi / 64 + 2) {
        for (Index i = 0;; ++i) {
            const Index z = (i & 1) ? (i + 1) / 2 : -(i / 2);
            const Index g = polygon(m, z);
            if (g > limit) break;
            for (Index x = 0;; ++x) {
                const Index n = g + polygon(j, x);
                if (n > limit) break;
                bits[n / 64] |= Word{1} << (n % 64);
            }
        }
    }

    // Window starting at i. A negative starting position pads with zero bits.
    Word window(Index i) const {
        if (i < 0) return bits[0] << (-i);
        const int r = i % 64;
        const Index w = i / 64;
        return r == 0 ? bits[w] : (bits[w] >> r) | (bits[w + 1] << (64 - r));
    }

    Index first_gap(int k) const {
        for (Index base = 0; base <= limit; base += 64) {
            Word missing = ~bits[base / 64];
            if (limit - base < 63) missing &= (Word{1} << (limit - base + 1)) - 1;
            for (Index y = 1; missing; ++y) {
                const Index t = polygon(k, y);
                if (t > base + 63) break;
                missing &= ~window(base - t);
            }
            if (missing) return base + std::countr_zero(missing);
        }
        return limit + 1;
    }
};

Rows candidates(int m, int cutoff, int last_k, int expected) {
    Rows result;
    int count = 0;
    std::vector<std::pair<int, int>> last;
    // For n <= cutoff all side counts >= cutoff + 1 are interchangeable.
    // The only usable indices of a clipped term are zero and one.
    for (int j = 3; j <= cutoff + 1; ++j) {
        const Binary mask(m, j, cutoff);
        for (int k = j; k <= cutoff + 1; ++k) {
            const auto miss = mask.first_gap(k);
            if (miss == cutoff) last.emplace_back(j, k);
            if (miss <= cutoff) continue;
            if (k > cutoff) throw std::runtime_error("unbounded survivors");
            result[j].push_back(k);
            ++count;
        }
    }
    if (last.size() != 1 || last.front() != std::pair{3, last_k} || count != expected)
        throw std::runtime_error("different cutoff, last pair or count");
    std::cout << "m=" << m << " cutoff=" << cutoff << " last=(3," << last_k
              << ") survivors=" << count << std::endl;
    return result;
}

void verify(int m, const Rows& rows, Index hi) {
    for (const auto& [j, sides] : rows) {
        const Binary mask(m, j, hi);
        for (const int k : sides) {
            const Index miss = mask.first_gap(k);
            std::cout << "G" << m << " P" << j << " P" << k;
            if (miss <= hi) {
                std::cerr << " first missing integer " << miss << std::endl;
                throw std::runtime_error("gap");
            }
            std::cout << " covered 0.." << hi << std::endl;
        }
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc == 1) {
        verify(7, candidates(7, 1722, 46, 52), 1000000000);
        verify(5, candidates(5, 923, 39, 67), 1000000000);
    } else if (argc == 2 && std::string(argv[1]) == "--quick") {
        verify(7, candidates(7, 1722, 46, 52), 1000000);
        verify(5, candidates(5, 923, 39, 67), 1000000);
    } else if (argc == 2 && std::string(argv[1]) == "--extras") {
        verify(7, {{3, {34, 35, 36, 37, 38, 40, 43}}, {4, {38}}}, 10000000000LL);
        verify(5, {{3, {57}}}, 10000000000LL);
    } else {
        std::cerr << "Usage: audit [--quick | --extras]\n";
        return 2;
    }
    std::cout << "All checks passed.\n";
}
