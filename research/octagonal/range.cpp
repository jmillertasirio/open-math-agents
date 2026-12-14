// Check Sun's generalized heptagonal + ordinary octagonal + ordinary
// nonagonal conjecture on [0,limit]. The optional second argument
// chooses the outer polygon (8 or 9). For each n, the loss is the gap between
// the largest affordable outer index and the largest usable one. Report each
// new maximum in processing order and the first index attaining that loss.
// Within a word the losses are processed in increasing order, so two
// consecutive diagnostics can have their indices reversed. The final maximum,
// first occurrence and number of occurrences are independent of this order.
// C++20, single threaded. A failed check means a larger window may be needed.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using I = std::int64_t;
using W = std::uint64_t;
constexpr int max_shifts = 256;

constexpr I polygon(I k, I x) {
    return (k - 2) * x * (x - 1) / 2 + x;
}

// Bits for a sum of a generalized heptagonal number and a k-gonal number.
struct Pairs {
    std::vector<W> bits;
    explicit Pairs(I k, I top) : bits(top / 64 + 3) {
        std::vector<I> inner;
        for (I x = 0; polygon(k, x) <= top; ++x)
            inner.push_back(polygon(k, x));
        for (I i = 0;; ++i) {
            const I z = (i & 1) ? (i + 1) / 2 : -(i / 2);
            const I g = polygon(7, z);
            if (g > top)
                break;
            for (I x : inner) {
                const I s = x + g;
                if (s > top)
                    break;
                bits[s / 64] |= W{1} << (s % 64);
            }
        }
    }
};

struct Slice {
    const W *start;
    unsigned shift;

    // 64 bits beginning at the difference of two polygonal numbers, plus 64*i.
    W get(I i) const {
        const W a = start[i];
        return shift == 0 ? a : (a >> shift) | (start[i + 1] << (64 - shift));
    }
    void add(W *dst, I count) const {
        if (shift == 0) {
            for (I i = 0; i < count; ++i)
                dst[i] |= start[i];
        } else {
            for (I i = 0; i < count; ++i)
                dst[i] |= (start[i] >> shift) | (start[i + 1] << (64 - shift));
        }
    }
};

struct Scan {
    I outer, limit, last = 0, max_loss = -1, first_record = -1, count_record = 0;
    I checked = 0;
    std::vector<W> block;
    std::array<Slice, max_shifts> slices;

    Scan(I k, I end) : outer(k), limit(end) {
        if (k != 8 && k != 9)
            throw std::logic_error("outer order");
        if (end < 0 || end > 10000000000000LL)
            throw std::logic_error("limit");
        while (polygon(k, last + 1) <= limit)
            ++last;
        block.resize(width(last) / 64 + 1);
    }
    I width(I j) const { return (outer - 2) * j + 1; }

    // One slab consists of [P(j),P(j+1)), truncated at the global endpoint.
    // For every offset t and loss h <= j we ask whether t + P(j)-P(j-h)
    // occurs in the binary table. The shifts are tried in increasing order.
    template <int Batch> void slab(const Pairs &table, I j) {
        const I base = polygon(outer, j);
        if (checked != base)
            throw std::logic_error("out of order");
        const I len = std::min(width(j), limit + 1 - base);
        const I words = (len + 63) / 64;
        const int stop = int(std::min<I>(j + 1, max_shifts));
        for (I h = 0; h < stop; ++h) {
            const I q = base - polygon(outer, j - h);
            if (q / 64 + words >= I(table.bits.size()))
                throw std::logic_error("table bound");
            slices[h] = {table.bits.data() + q / 64, unsigned(q % 64)};
        }
        // Batch some initial shifts across the slab for sequential reads.
        // Never batch past the current record, so we learn the sharp maximum.
        const int warm = std::min({Batch, stop, int(max_loss)});
        std::copy_n(table.bits.data(), words, block.data());
        for (int h = 1; h < warm; ++h)
            slices[h].add(block.data(), words);
        if (len % 64)
            block[words - 1] |= ~W{0} << (len % 64);
        for (I i = 0; i < words; ++i) {
            W missing = ~block[i];
            if (warm <= 0 && missing != ~W{0}) {
                W active = (i + 1 == words && len % 64) ? (W{1} << (len % 64)) - 1 : ~W{0};
                mark(base + 64 * i, 0, block[i] & active);
            }
            if (missing == 0)
                continue;
            for (int h = std::max(warm, 1); missing && h < stop; ++h) {
                W hit = missing & slices[h].get(i);
                if (hit && h >= max_loss)
                    mark(base + 64 * i, h, hit);
                missing ^= hit;
            }
            if (missing) {
                std::cerr << "No representation in window at "
                          << base + 64 * i + std::countr_zero(missing) << ", j=" << j
                          << " window=" << stop << std::endl;
                throw std::runtime_error("uncovered bit");
            }
        }
        checked += len;
    }
    void mark(I n, I h, W hit) {
        if (!hit || h < max_loss)
            return;
        if (h > max_loss) {
            max_loss = h;
            first_record = n + std::countr_zero(hit);
            count_record = 0;
            std::cout << "record " << h << " n " << first_record << std::endl;
        }
        count_record += std::popcount(hit);
    }
    template <int Batch> void run() {
        auto start = std::chrono::steady_clock::now();
        auto elapsed = [&]() {
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        };
        const I top = std::min(limit, width(last) * max_shifts - 1);
        Pairs table(17 - outer, top);
        std::cout << "outer " << outer << " limit " << limit << " last " << last << " table " << top
                  << " batch " << Batch << " ready " << elapsed() << std::endl;
        for (I i = 0; i <= last; ++i) {
            slab<Batch>(table, i);
            if (i && i % 10000 == 0)
                std::cout << "through " << checked - 1 << " seconds " << elapsed() << std::endl;
        }
        if (checked != limit + 1)
            throw std::logic_error("wrong total");
        std::cout << "checked " << checked << " maximum " << max_loss << " first " << first_record
                  << " occurrences " << count_record << " seconds " << elapsed() << std::endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    if (argc > 3)
        throw std::invalid_argument("usage: range [limit [8|9]]");
    I limit = argc > 1 ? std::stoll(argv[1]) : 1113951567870;
    I k = argc > 2 ? std::stoll(argv[2]) : 9;
    Scan scan(k, limit);
    scan.run<22>();
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
