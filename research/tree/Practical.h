#pragma once

// Enumerate practical numbers and compute the closest practical split.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for these checks.
#endif

namespace PracticalTree {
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

    // Largest practical at most n. The bit table omits the vertex 1.
    U previous(U n) const {
        assert(n <= bound);
        if (!n)
            return 0;
        U i = n / 2, j = i / 64;
        U bits = up[j] & (~U(0) >> (63 - i % 64));
        while (!bits) {
            if (!j)
                return 1;
            bits = up[--j];
        }
        return 2 * (64 * j + 63 - std::countl_zero(bits));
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
};

struct High {
    U value = 0, at = 0;

    void add(U v, U x) {
        if (v > value || (v == value && (!at || x < at))) {
            value = v;
            at = x;
        }
    }

    void report(const char *name) const {
        std::cout << name << '\t' << value << '\t' << at << '\n';
    }
};

// Compare a^2 / b by exact cross multiplication. Even the full
// table size cubed is below 2^120.
struct Square {
    U a = 0, b = 1;

    void add(U x, U y) {
        assert(y > 0);
        using Wide = __uint128_t;
        Wide left = Wide(x) * x * b;
        Wide right = Wide(a) * a * y;
        if (left > right || (left == right && y < b)) {
            a = x;
            b = y;
        }
    }

    void report(const char *name) const {
        std::cout << name << '\t' << a << '\t' << b << '\n';
    }
};

// Use the same reporting format for two independent algorithms.
// Add one record (p,J(p)) per practical p>1, in any order.
struct Joins {
    U vertices = 1, leaves = 1;
    U terminal = 1;
    High lag, gap;
    Square lag_ratio, gap_ratio;
    U late_lag = 0, late_gap = 0, late_multiple = 0;
    U largest = 1;
    U cubic = 0;

    // x <= c * floor(sqrt(y)).
    static bool within(U x, U c, U y) {
        const U k = (x + c - 1) / c;
        return __uint128_t(k) * k <= y;
    }

    void join(U p, U j) {
        assert(p >= 2 && p <= j);
        ++vertices;
        largest = std::max(largest, p);
        terminal = std::max(terminal, j);
        if (j == p)
            return;
        ++leaves;
        lag.add(j - p, p);
        lag_ratio.add(j - p, p);
        if (!within(j - p, 1, p))
            late_lag = std::max(late_lag, p);
        if (!within(j - p, 10, p))
            late_multiple = std::max(late_multiple, p);
        if (__uint128_t(j - p) * (j - p) * (j - p) > __uint128_t(p) * p)
            cubic = std::max(cubic, p);
    }

    void successor(U p, U q) {
        assert(1 <= p && p < q && q <= 2 * p);
        gap.add(q - p, p);
        gap_ratio.add(q - p, p);
        if (!within(q - p, 4, p))
            late_gap = std::max(late_gap, p);
    }

    void report(U top) const {
        assert(terminal >= largest);
        std::cout << "cutoff\t" << top << '\n';
        std::cout << "vertices\t" << vertices << '\n';
        std::cout << "largest_vertex\t" << largest << '\n';
        std::cout << "leaves\t" << leaves << '\n';
        std::cout << "first_common_vertex\t" << terminal << '\n';
        gap.report("max_gap");
        lag.report("max_delay");
        gap_ratio.report("max_gap_squared_over_start");
        lag_ratio.report("max_delay_squared_over_start");
        std::cout << "last_gap_above_4_floor_sqrt\t" << late_gap << '\n';
        std::cout << "last_delay_above_10_floor_sqrt\t" << late_multiple << '\n';
        std::cout << "last_delay_above_floor_sqrt\t" << late_lag << '\n';
        std::cout << "last_delay_cubed_above_square\t" << cubic << '\n';
    }
};

constexpr U margin = 1 << 20;

} // namespace PracticalTree
