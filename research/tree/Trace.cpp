// Walk each path up to its first intersection with an older one.
// In direct mode the practical sieve and the successor search are also independent.
#include "Practical.h"

namespace {
using namespace PracticalTree;
using Small = std::uint32_t;

bool subset_sums(Small n) {
    std::vector<bool> reached(n + 1);
    reached[0] = true;
    for (Small d = 1; d <= n; ++d)
        if (n % d == 0)
            for (Small k = n; k >= d; --k)
                if (reached[k - d])
                    reached[k] = true;
    for (Small k = 1; k <= n; ++k)
        if (!reached[k])
            return false;
    return true;
}

std::vector<char> sieve(Small limit) {
    assert(limit % 2 == 0 && limit <= 1000000000);
    Small end = limit / 2;
    std::vector<Small> cap(end + 1, 1);
    for (Small d = 2; d <= end; ++d) {
        // Iterate over n = 2*i which are multiples of d with d <= n/2.
        Small step = d % 2 ? d : d / 2;
        for (Small i = d; i <= end; i += step) {
            Small v = cap[i];
            if (v && v < 2 * i - 1)
                cap[i] = v + 1 < d ? 0 : v + d;
        }
    }
    std::vector<char> practical(end + 1);
    for (Small i = 1; i <= end; ++i)
        practical[i] = cap[i] >= 2 * i - 1;
    for (Small n = 1; n <= 2048; ++n)
        assert(subset_sums(n) == (n % 2 ? n == 1 : practical[n / 2] == 1));
    return practical;
}

struct Direct {
    std::vector<char> present;
    explicit Direct(U n) : present(sieve(static_cast<Small>(n + n % 2))) {}

    bool contains(U p) const {
        if (p % 2)
            return p == 1;
        assert(p / 2 < present.size());
        return present[p / 2];
    }

    U least(U p) const {
        // Try individual pairs, starting with the nearest.
        for (U i = p / 2 + 1; i <= p; ++i)
            if (contains(2 * i) && contains(2 * (p + 1 - i)))
                return 2 * i;
        assert(false);
    }
};

template <class Numbers>
void trace(U top, const Numbers &numbers, const std::string &events) {
    const U cap = top + margin;
    std::vector<bool> marked(cap / 2 + 1);
    Joins results;
    std::vector<Small> expected;
    if (events != "-") {
        assert(top <= 200000000);
        std::ifstream data(events, std::ios::binary);
        assert(data);
        expected.resize(top / 2 + 1);
        U pair[2];
        while (data.read(reinterpret_cast<char *>(pair), sizeof(pair))) {
            const auto [p, j] = pair;
            assert(p > 1 && p <= top && !(p % 2) && p <= j && j <= cap);
            assert(numbers.contains(p) && !expected[p / 2]);
            expected[p / 2] = static_cast<Small>(j);
        }
        assert(data.eof() && data.gcount() == 0);
    }
    for (U p = 1; p <= top; p += (p == 1 ? 1 : 2)) {
        if (!numbers.contains(p))
            continue;
        U q = numbers.least(p);
        results.successor(p, q);
        U z = p;
        while (z <= cap && !marked[z / 2]) {
            assert(numbers.contains(z));
            marked[z / 2] = true;
            U target = z == p ? q : numbers.least(z);
            assert(z < target && target <= 2 * z);
            z = target;
        }
        if (p == 1) {
            assert(z > cap);
        } else {
            // Leaving the table before an actual intersection is a failed test.
            assert(z <= cap);
            if (!expected.empty())
                assert(expected[p / 2] == z);
            results.join(p, z);
        }
    }
    results.report(top);
}

} // namespace

int main(int argc, char **argv) {
    assert(argc == 4);
    const auto top = std::stoull(argv[1]);
    assert(top >= 2 && top <= 100000000000ULL);
    if (std::string(argv[2]) == "direct") {
        assert(top <= 200000000);
        trace(top, Direct(top + 2 * margin), argv[3]);
    } else {
        assert(std::string(argv[2]) == "packed");
        trace(top, Table(top + 2 * margin), argv[3]);
    }
}
