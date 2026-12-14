// A separate check of the six progressions, using plain 64-bit words.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int step = 223092870;
constexpr int width = 1 << 20;
constexpr int words = width / 64;
constexpr std::array primes = {
    11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199
};

int inverse(int c, int p) {
    for (int j = 1; j < p; ++j)
        if (Word(c) * j % p == 1)
            return j;
    throw std::runtime_error("No multiplicative inverse");
}

struct Scan {
    bool hit[42][200]{};
    std::vector<Word> bank[42];
    int shift[42]{};

    Scan() {
        for (int i = 0; i < 42; ++i) {
            int p = primes[i];
            // A positive root x marks exactly the class -x^2/2.
            for (int x = 1; x < p; ++x)
                hit[i][p - ((x * x * inverse(2, p)) % p)] = true;
            if (i < 5) continue;
            // One period in whole words, extended to allow any word offset.
            shift[i] = inverse(64 * (step % p), p);
            bank[i].reserve(p + words);
            for (int t = 0; t < p; ++t) {
                Word mask = 0;
                for (int j = 0; j < 64; ++j) {
                    int residue = Word(step) * (64 * t + j) % p;
                    mask |= Word(!hit[i][residue]) << j;
                }
                bank[i].push_back(mask);
            }
            for (int t = p; t < p + words; ++t)
                bank[i].push_back(bank[i][t % p]);
        }
    }

    void row(int b, std::vector<Word> &out) const {
        int lanes = 0;
        for (int a = b; a < step; a += 210) {
            if (hit[0][a%11] || hit[1][a%13] || hit[2][a%17] ||
                hit[3][a%19] || hit[4][a%23]) continue;
            ++lanes;
            std::array<const Word*, 42> masks{};
            for (int i = 5; i < 42; ++i) {
                int p = primes[i];
                int offset = ((a % p) * shift[i]) % p;
                masks[i] = bank[i].data() + offset;
            }
            // Test nine primes first. Empty blocks require no further work.
            for (int t = 0; t < words; t += 8) {
                Word block[8], live = 0;
                for (int j = 0; j < 8; ++j) {
                    int k = t + j;
                    block[j] = masks[5][k] & masks[6][k] & masks[7][k] & masks[8][k]
                             & masks[9][k] & masks[10][k] & masks[11][k] & masks[12][k]
                             & masks[13][k];
                    live |= block[j];
                }
                for (int i = 14; i < 42 && live; i += 4) {
                    live = 0;
                    for (int j = 0; j < 8; ++j) {
                        int k = t + j;
                        block[j] &= masks[i][k] & masks[i+1][k] & masks[i+2][k] & masks[i+3][k];
                        live |= block[j];
                    }
                }
                if (!live) continue;
                for (int j = 0; j < 8; ++j) {
                    while (block[j]) {
                        int index = 64 * (t + j) + std::countr_zero(block[j]);
                        block[j] &= block[j] - 1;
                        Word d = a + Word(step) * index;
                        for (int i = 0; i < 42; ++i)
                            if (hit[i][d % primes[i]]) throw std::runtime_error("False miss");
                        out.push_back(d);
                    }
                }
            }
        }
        if (lanes != 45360) throw std::runtime_error("Wrong number of progressions");
        std::cout << "Residue " << b << " checked\n";
    }
};

int main() {
    Scan scan;
    std::vector<Word> out;
    for (int b : {1, 79, 109, 121, 151, 169})
        scan.row(b, out);
    std::sort(out.begin(), out.end());
    for (Word d : out) std::cout << "Miss " << d << '\n';
    const std::vector<Word> expected = {
        37580212935001, 54953066439391, 102402903031909, 228024422731849
    };
    if (out != expected) throw std::runtime_error("Different set of misses");
    std::cout << "All six progressions below " << Word(step) * width << " passed.\n";
}
