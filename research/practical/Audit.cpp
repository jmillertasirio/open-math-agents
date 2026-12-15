// An independent calculation. Use all positive divisors in increasing
// order, then search one pair at a time. No prime enumeration or bit sets.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for the divisor audit.
#endif

namespace {
using U = std::uint32_t;
constexpr U block = 1 << 16;

bool subset_sums(U n) {
    std::vector<bool> reached(n + 1);
    reached[0] = true;
    for (U d = 1; d <= n; ++d)
        if (n % d == 0)
            for (U k = n; k >= d; --k)
                if (reached[k - d])
                    reached[k] = true;
    for (U k = 1; k <= n; ++k)
        if (!reached[k])
            return false;
    return true;
}

void sieve(U limit, const std::string &file) {
    assert(limit % 2 == 0 && limit <= 1000000000);
    U end = limit / 2;
    std::vector<U> cap(end + 1, 1);
    for (U d = 2; d <= end; ++d) {
        // Iterate over n = 2*i which are multiples of d with d <= n/2.
        U step = d % 2 ? d : d / 2;
        for (U i = d; i <= end; i += step) {
            U v = cap[i];
            if (v && v < 2 * i - 1)
                cap[i] = v + 1 < d ? 0 : v + d;
        }
    }
    std::vector<char> practical(end + 1);
    std::ofstream output(file, std::ios::binary);
    assert(output);
    for (U i = 1; i <= end; ++i)
        practical[i] = cap[i] >= 2 * i - 1;
    for (U n = 1; n <= 2048; ++n)
        assert(subset_sums(n) == (n % 2 ? n == 1 : practical[n / 2] == 1));
    assert(output.write(practical.data() + 1, end));
}

void scan(U top, const std::string &file, const std::string &target) {
    assert(top <= 999000000);
    std::ifstream input(file, std::ios::binary);
    std::ofstream out(target, std::ios::binary);
    std::vector<char> p((top + 1000000) / 2 + 1);
    assert(input.read(p.data() + 1, p.size() - 1) && out);
    std::vector<U> gaps;
    U best = 0, where = 0;
    for (U n = 1; n <= top; ++n) {
        U y = (n + 1) / 2;
        for (;;) {
            U x = n + 1 - y;
            assert(x < p.size() && y > 0);
            if (p[y] && p[x])
                break;
            --y;
        }
        U q = 2 * (n + 1 - y);
        gaps.push_back(q - n);
        if (q - n > best) {
            best = q - n;
            where = n;
        }
        if (gaps.size() == block || n == top) {
            assert(out.write(reinterpret_cast<const char *>(gaps.data()),
                             gaps.size() * sizeof(U)));
            gaps.clear();
        }
    }
    std::cout << "Direct search through " << top << ", largest q(n)-n is " << best
              << " at " << where << ".\n";
}
} // namespace

int main(int argc, char **argv) {
    assert(argc == 4);
    U top = std::stoul(argv[1]);
    assert(top >= 10000 && top <= 999000000 && top % 2 == 0);
    sieve(top + 1000000, argv[2]);
    scan(top, argv[2], argv[3]);
}
