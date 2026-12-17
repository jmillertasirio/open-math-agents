// Independently count the classes by the number of roots of U(2u) modulo each prime.
// A double root gives one distinct value of u and a simple pair gives two.
#include <array>
#include <iostream>

int main() {
    constexpr unsigned primes[] = {5, 7, 11, 13, 17, 19, 23};
    constexpr unsigned period = 5 * 7 * 11 * 13 * 17 * 19 * 23;
    std::array<std::array<unsigned, 23>, 7> roots{};
    for (unsigned i = 0; i < 7; ++i) {
        const unsigned p = primes[i];
        ++roots[i][0]; // u = 0
        for (unsigned u = 1; u < p; ++u)
            ++roots[i][u * (18 * u - 7) % p];
    }
    std::array<unsigned, 4> counts{};
    for (unsigned n = 0; n < period; ++n) {
        bool split = false, single = false;
        unsigned pairs = 0;
        for (unsigned i = 0; i < 3; ++i) {
            const unsigned t = roots[i][n % primes[i]];
            split |= (t == 2);
            single |= (t == 1);
        }
        for (unsigned i = 3; i < 7; ++i)
            pairs += (roots[i][n % primes[i]] == 2);
        const unsigned group = split ? 0 : single && pairs >= 1 ? 1 : pairs >= 2 ? 2 : 3;
        ++counts[group];
    }
    std::cout << "Period " << period << ", small split " << counts[0]
              << ", single and split " << counts[1]
              << ", two larger splits " << counts[2] << ", residual " << counts[3] << '\n';
    constexpr std::array<unsigned, 4> expected = {30228601, 3738714, 1862490, 1352340};
    return counts == expected && std::cout.good() ? 0 : 1;
}
