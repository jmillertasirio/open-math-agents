// Generate practical numbers, then translate their bits by each U(k).
// Use -std=c++20 and keep assertions enabled.
#include <algorithm>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <thread>
#include <vector>

#ifdef NDEBUG
#error This verifier requires assertions.
#endif

namespace {
using U = std::uint64_t;
constexpr U ones = ~U(0);
constexpr U max_input = 100000000000ULL;

U polygonal(U k) {
    return k == 0 ? 0 : k * (9 * k - 7) / 2;
}

U parse(std::string_view s) {
    U x = 0;
    const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), x);
    if (ec != std::errc() || ptr != s.data() + s.size()) return 0;
    return x;
}

// A marked integer m is formed by adjoining increasing prime powers.
// Each new prime must be at most 1 + the old sum of divisors.
class Practicals {
    const U limit;
    std::vector<U> primes;
    std::vector<U> map;
    U sieve_end = 64;
    U made = 1; // the practical number 1 is handled separately

    void extend(U m, U sigma, std::size_t first) {
        const U last = std::min(limit / m, sigma + 1);
        assert(last < sieve_end);
        for (std::size_t i = first; i < primes.size() && primes[i] <= last; ++i) {
            const U p = primes[i];
            U next = m * p, power_sum = 1 + p;
            for (;;) {
                assert(next <= limit && !(next & 1));
                const U bit = U(1) << ((next / 2) % 64);
                U &word = map[next / 128];
                assert(!(word & bit));
                word |= bit;
                ++made;
                if (i + 1 < primes.size() && primes[i + 1] <= limit / next) {
                    assert(power_sum <= 50 * next / sigma);
                    extend(next, sigma * power_sum, i + 1);
                }
                if (p > limit / next) break;
                next *= p;
                power_sum = p * power_sum + 1;
            }
        }
    }

public:
    explicit Practicals(U n) : limit(n), map(n / 128 + 1) {
        while (sieve_end * sieve_end <= 50 * n) sieve_end *= 2;
        std::vector<bool> composite(sieve_end);
        for (U p = 2; p < sieve_end; ++p) {
            if (composite[p]) continue;
            primes.push_back(p);
            for (U z = p * p; z < sieve_end; z += p) composite[z] = true;
        }
        extend(1, 1, 0);
        U total = 1;
        for (const U bits : map) total += static_cast<U>(std::popcount(bits));
        assert(total == made && !(map.front() & 1));
    }

    U count() const { return made; }

    // Source bit t represents 2t. Read 64 bits starting at t = 64w-shift.
    // Out-of-table negative positions contribute zero.
    U read(U w, U shift) const {
        const U j = w - shift / 64;
        const U b = shift % 64;
        U v = map[j] << b;
        if (j && b) v |= map[j - 1] >> (64 - b);
        return v;
    }
};

struct Results {
    U total = 0;
    U via_one = 0;
    U largest_index = 0;
    U example = 0;
    std::vector<U> exceptions;
};

struct Shift {
    U k, offset;
};

void check(const Practicals &p, const std::vector<Shift> &shifts, U end, U limit, U parity,
           U start, U stop, Results &out) {
    const U top = (limit - parity) / 2;
    for (U w = start; w < stop; ++w) {
        U need = w == top / 64 ? (ones >> (63 - top % 64)) : ones;
        if (w == 0 && !parity) need &= ~U(1);
        out.total += static_cast<U>(std::popcount(need));
        for (auto [k, offset] : shifts) {
            if (!need || offset / 64 > w) break;
            const U hit = need & p.read(w, offset);
            if (hit && (!out.example || k > out.largest_index)) {
                out.largest_index = k;
                out.example = 2 * (64 * w + static_cast<U>(std::countr_zero(hit))) + parity;
            }
            need ^= hit;
        }
        while (need) {
            const U t = 64 * w + static_cast<U>(std::countr_zero(need));
            need &= need - 1;
            const U n = 2 * t + parity;
            assert(1 <= n && n <= limit);
            // The only remaining practical candidate is 1.
            U lo = 0, hi = end;
            while (lo < hi) {
                const U mid = (lo + hi) / 2;
                if (polygonal(mid) + 1 < n) lo = mid + 1;
                else hi = mid;
            }
            if (polygonal(lo) + 1 == n) ++out.via_one;
            else out.exceptions.push_back(n);
        }
    }
}
} // namespace

int main(int argc, char **argv) {
    const U limit = argc > 1 ? parse(argv[1]) : 0;
    const U jobs = argc == 3 ? parse(argv[2]) : 1;
    if (argc > 3 || !limit || limit > max_input || !jobs || jobs > 16) {
        std::cerr << "Usage: sweep LIMIT [THREADS] with 1 <= LIMIT <= 10^11 and 1..16 threads\n";
        return 2;
    }
    const Practicals p(limit);
    std::cerr << "Practical numbers through " << limit << " including 1: " << p.count() << '\n';
    // U(k) has parity 0,1,1,0 in each consecutive block of four indices.
    std::vector<Shift> shifts[2];
    U end = 0;
    for (; polygonal(end) < limit; ++end) {
        const U u = polygonal(end);
        shifts[u % 2].push_back({end, u / 2});
    }
    std::vector<U> all;
    U tested = 0;
    for (U h : {0U, 1U}) {
        const U words = (limit - h) / 128 + 1;
        std::vector<Results> rows(jobs);
        std::vector<std::thread> workers;
        for (U i = 0; i < jobs; ++i) {
            const U start = i * words / jobs, stop = (i + 1) * words / jobs;
            workers.emplace_back([&, start, stop, i] {
                check(p, shifts[h], end, limit, h, start, stop, rows[i]);
            });
        }
        for (auto &th : workers) th.join();
        Results stats;
        for (const auto &r : rows) {
            all.insert(all.end(), r.exceptions.begin(), r.exceptions.end());
            stats.total += r.total;
            stats.via_one += r.via_one;
            if (r.example && (!stats.example || r.largest_index > stats.largest_index)) {
                stats.largest_index = r.largest_index;
                stats.example = r.example;
            }
        }
        tested += stats.total;
        assert(stats.total == (limit + h) / 2);
        std::cerr << "Parity " << h << ", tested " << stats.total << ", only through 1 "
                  << stats.via_one;
        if (stats.example)
            std::cerr << ", max least k with even summand " << stats.largest_index
                      << " at " << stats.example;
        std::cerr << '\n';
    }
    assert(tested == limit);
    std::sort(all.begin(), all.end());
    std::cerr << "Exceptions " << all.size() << '\n';
    for (std::size_t i = 0; i < all.size(); ++i)
        std::cout << i + 1 << ' ' << all[i] << '\n';
    return std::cout.good() ? 0 : 1;
}
