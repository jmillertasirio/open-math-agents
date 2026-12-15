// Finite checks for Sun's practical-number map. See the proof of the
// enumeration rule and of the descent criterion in README.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
#include <omp.h>

#ifdef NDEBUG
#error Enable assertions for these checks.
#endif

namespace {
using U = std::uint64_t;

class Table {
    // Bit i records whether 2*i is practical. 'down' reads the opposite way.
    std::vector<U> up, down;
    std::vector<unsigned> primes;

    void extend(U x, U sigma, std::size_t next) {
        assert(x <= bound);
        if (x != 1) {
            assert(x % 2 == 0 && !contains(x));
            const U i = x / 2;
            up[i / 64] |= U(1) << (i % 64);
            down[i / 64] |= U(1) << (63 - i % 64);
            ++count;
        }
        U last = std::min(bound / x, sigma + 1);
        // If the sieve was too short, abort instead of neglecting a prime.
        assert(last < sieve);
        for (; next < primes.size() && primes[next] <= last; ++next) {
            U p = primes[next], m = x * p, s = p + 1;
            for (;;) {
                // The total sum of divisors of m is at most m times
                // the harmonic sum through m, here less than 50*m.
                assert(s <= 50 * m / sigma);
                extend(m, sigma * s, next + 1);
                if (bound / m < p)
                    break;
                m *= p;
                s = s * p + 1;
            }
        }
    }

    U forward(U i) const {
        U v = up[i / 64] >> (i % 64);
        if (i % 64)
            v |= up[i / 64 + 1] << (64 - i % 64);
        return v;
    }

    U backward(U j) const {
        U v = down[j / 64] >> (63 - j % 64);
        if (j / 64 && j % 64 != 63)
            v |= down[j / 64 - 1] << (1 + j % 64);
        return v;
    }

public:
    const U bound;
    U count = 0;
    U sieve = 0;

    explicit Table(U b) : up(b / 128 + 3), down(b / 128 + 3), bound(b) {
        assert(1000 <= bound && bound < (U(1) << 40));
        sieve = 128;
        while (sieve * sieve <= 50 * bound)
            sieve *= 2;
        std::vector<bool> possible(sieve, true);
        for (U p = 2; p < sieve; ++p) {
            if (!possible[p])
                continue;
            primes.push_back(p);
            for (U t = p * p; t < sieve; t += p)
                possible[t] = false;
        }
        extend(1, 1, 0);
    }

    bool contains(U n) const {
        assert(n <= bound);
        if (n % 2)
            return n == 1;
        return (up[n / 128] >> ((n / 2) % 64)) & 1;
    }

    // Look for the first set bit common to two opposing 64-bit windows.
    U least(U n) const {
        assert(n >= 1 && n < bound);
        U i = n / 2 + 1, j = n + 1 - i;
        for (;;) {
            assert(2 * i <= bound);
            U bits = forward(i) & backward(j);
            if (bits) {
                U q = 2 * (i + std::countr_zero(bits));
                assert(n < q && q <= bound && q <= 2 * n);
                return q;
            }
            assert(j > 64);
            i += 64;
            j -= 64;
        }
    }

    void compare(const std::string &file) const {
        std::ifstream input(file);
        U i, value;
        for (U k = 1; k <= 10000; ++k) {
            assert((input >> i >> value) && i == k);
            U q = least(i);
            assert(value == (q % 4 ? q : q / 2));
        }
        std::string extra;
        assert(!(input >> extra) && input.eof());
    }

    void compare_gaps(const std::string &file, U top) const {
        std::ifstream input(file, std::ios::binary);
        assert(input && top <= bound);
        std::array<std::uint32_t, 65536> data;
        for (U start = 0; start < top; start += data.size()) {
            auto size = std::min<U>(data.size(), top - start);
            assert(input.read(reinterpret_cast<char *>(data.data()), size * sizeof(data[0])));
            for (U i = 0; i < size; ++i) {
                U n = start + i + 1;
                assert(data[i] == least(n) - n);
            }
        }
        char extra;
        assert(!input.get(extra) && input.eof());
    }

    // The independent sieve writes one byte per even number starting at 2.
    void compare_bits(const std::string &file, U length) const {
        std::ifstream input(file, std::ios::binary);
        assert(input && length <= bound);
        std::array<char, 65536> data;
        for (U start = 0; start < length / 2; start += data.size()) {
            auto size = std::min<U>(data.size(), length / 2 - start);
            assert(input.read(data.data(), size));
            for (U i = 0; i < size; ++i)
                assert(data[i] == contains(2 * (start + i + 1)));
        }
        char extra;
        assert(!input.get(extra) && input.eof());
    }
};

struct High {
    U best = 0, at = std::numeric_limits<U>::max();
    void add(U x, U n) {
        if (x > best || (x == best && n < at)) {
            best = x;
            at = n;
        }
    }
    void print(const char *s) const {
        std::cout << s << '\t' << best << '\t' << at << '\n';
    }
};

struct Fraction {
    U num = 0, den = 1;
    void add(U x, U n) {
        using Big = __uint128_t;
        if (Big(x) * den > Big(n) * num || (Big(x) * den == Big(n) * num && n < den)) {
            num = x;
            den = n;
        }
    }
    void print(const char *s) const {
        std::cout << s << '\t' << num << '\t' << den << '\n';
    }
};

// Check both arithmetic conditions behind the reduction. A chain of
// intersecting intervals [x,q(x)] forces every common endpoint to extend
// to its rightmost end. Only the first member of a component needs the
// ratio test. Finish even a component crossing the nominal search limit.
void barriers(const Table &t, U top) {
    U start = 0, stop = 0, visited = 0, extra = 0, count = 0, root = 25;
    High length, final, delta;
    Fraction ratio, surprise;
    auto record = [&]() {
        if (start) {
            assert(start < stop && 2 * stop <= 3 * start);
            ratio.add(stop, start);
            length.add(stop - start, start);
            final.add(stop, start);
            ++count;
        }
    };
    for (U x = 642; x <= std::max(top, stop); x += 12) {
        if (!t.contains(x))
            continue;
        const U q = t.least(x);
        if (x <= top) {
            ++visited;
            while ((root + 1) * (root + 1) <= x)
                ++root;
            assert(root * root <= x && q - x <= 4 * root);
            surprise.add((q - x) * (q - x), x);
            delta.add(q - x, x);
        } else
            ++extra;
        if (stop < x) {
            record();
            start = x;
        }
        stop = std::max(stop, q);
    }
    record();
    std::cout << "split_checks\t" << visited << "\nextra_starts\t" << extra
              << "\ncomponents\t" << count << '\n';
    surprise.print("max_squared_gap_over_x");
    delta.print("max_split_gap");
    ratio.print("max_end_over_start");
    length.print("widest_component");
    final.print("last_endpoint");
}

struct Stats {
    U count = 0, even = 0, rise = 0, evenRise = 0, inP = 0, risingP = 0;
    std::array<U, 256> freq{};
    High jumps, evenJumps, gap, high, last, width, jumpsP;
    Fraction landing, peakP, qratio, landingP;

    void check(const Table &t, U n) {
        U x = n, k = 0, r, q;
        const bool p = n % 12 == 6 && t.contains(n);
        for (;;) {
            q = t.least(x);
            if (!k) {
                gap.add(q - n, n);
                if (n >= 4096)
                    qratio.add(q, n);
            }
            if (q % 4 == 0)
                break;
            assert(q % 12 == 6 && q > x && (k == 0 || (q - x) % 12 == 0));
            x = q;
            ++k;
            assert(k < freq.size());
        }
        r = q / 2;
        assert(r >= 4 && r < n);
        ++count;
        ++freq[k];
        rise += k != 0;
        jumps.add(k, n);
        if (n % 2 == 0) {
            ++even;
            evenRise += k != 0;
            evenJumps.add(k, n);
        }
        high.add(x, n);
        width.add(x - n, n);
        last.add(q, n);
        if (n >= 4096)
            landing.add(r, n);
        if (p) {
            ++inP;
            risingP += k != 0;
            jumpsP.add(k, n);
            if (n >= 4096) {
                peakP.add(x, n);
                landingP.add(r, n);
            }
        }
    }

    void combine(const Stats &s) {
        count += s.count;
        even += s.even;
        rise += s.rise;
        evenRise += s.evenRise;
        inP += s.inP;
        risingP += s.risingP;
        for (U i = 0; i < freq.size(); ++i)
            freq[i] += s.freq[i];
        for (auto f : {&Stats::gap, &Stats::jumps, &Stats::evenJumps, &Stats::high, &Stats::last,
                       &Stats::width, &Stats::jumpsP})
            (this->*f).add((s.*f).best, (s.*f).at);
        for (auto f : {&Stats::landing, &Stats::peakP, &Stats::qratio, &Stats::landingP})
            (this->*f).add((s.*f).num, (s.*f).den);
    }

    void report(const Table &t, U top) const {
        assert(count == top - 4 && even == top / 2 - 2 && rise + freq[0] == count);
        assert(std::accumulate(freq.begin(), freq.end(), U(0)) == count);
        std::cout << "last_start\t" << top << "\ntable_limit\t" << t.bound
                  << "\neven_practical\t" << t.count << "\nstarts\t" << count << "\nrising\t"
                  << rise << "\neven\t" << even << "\neven_rising\t" << evenRise
                  << "\nP\t" << inP << "\nP_rising\t" << risingP << '\n';
        jumps.print("max_rises");
        evenJumps.print("max_rises_even");
        jumpsP.print("max_rises_P");
        gap.print("max_q_minus_n");
        width.print("max_peak_minus_n");
        high.print("max_peak");
        last.print("max_final_q");
        qratio.print("max_q_over_n_from_4096");
        landing.print("max_landing_over_n_from_4096");
        peakP.print("max_peak_over_n_P_from_4096");
        landingP.print("max_landing_over_n_P_from_4096");
        for (U i = 0; i <= jumps.best; ++i)
            std::cout << "frequency\t" << i << '\t' << freq[i] << '\n';
        std::cout << "example";
        U m = jumps.at;
        for (U i = 0; i <= jumps.best; ++i) {
            std::cout << '\t' << m;
            U q = t.least(m);
            assert((q % 4 == 0) == (i == jumps.best));
            m = q % 4 ? q : q / 2;
        }
        std::cout << '\t' << m << '\n';
    }
};
} // namespace

int main(int argc, char **argv) {
    assert((argc >= 2 && argc <= 3) || argc == 5);
    U top = std::stoull(argv[1]);
    assert(10000 <= top && top <= 500000000000ULL);
    U limit = top + 1000000;
    Table table(limit);
    assert(table.least(4) == 6 && table.least(6) == 8);
    if (argc >= 3 && std::string(argv[2]) != "-")
        table.compare(argv[2]);
    if (argc == 5) {
        table.compare_bits(argv[3], limit);
        table.compare_gaps(argv[4], top);
    }
    Stats total;
#pragma omp parallel
    {
        Stats partial;
#pragma omp for schedule(static)
        for (U n = 5; n <= top; ++n)
            partial.check(table, n);
#pragma omp critical
        total.combine(partial);
    }
    total.report(table, top);
    barriers(table, top);
}
