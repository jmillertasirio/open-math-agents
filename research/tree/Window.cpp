// Candidate search only. The Lean verifier has no dependency on this file.
// Byte i is one if n-2*i passed the practical-number criterion.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for these checks.
#endif

using U = std::uint64_t;

int main(int argc, char **argv) {
    assert(argc == 4);
    const U n = std::stoull(argv[1]), w = std::stoull(argv[2]);
    assert(n % 4 == 0 && n < (U(1) << 40) && w < n / 4);
    std::vector<unsigned> primes;
    for (unsigned p = 2; U(p) * p <= n; p++) {
        bool prime = true;
        for (U d : primes) {
            if (d * d > p)
                break;
            if (p % d == 0) {
                prime = false;
                break;
            }
        }
        if (prime)
            primes.push_back(p);
    }

    std::ofstream out(argv[3], std::ios::binary);
    const U block = 1 << 18;
    for (U start = 0; start < 2 * w; start += block) {
        const U count = std::min(2 * w - start, block);
        std::vector<U> rem(count), cap(count, 1);
        for (U j = 0; j < count; j++)
            rem[j] = n - 2 * (start + j);

        // Track the sum of the divisors of the prefix already removed.
        // If the next prime is too large, cap+1 cannot be represented.
        for (U p : primes) {
            const U first = p == 2 ? 0 : (n / 2 - start) % p;
            for (U j = first; j < count; j += p == 2 ? 1 : p) {
                if (!cap[j])
                    continue;
                assert(rem[j] % p == 0);
                if (p > cap[j] + 1) {
                    cap[j] = 0;
                    continue;
                }
                U sum = 1;
                do {
                    rem[j] /= p;
                    sum = sum * p + 1;
                } while (rem[j] % p == 0);
                assert(sum <= 50 * n / cap[j]);
                cap[j] *= sum;
            }
        }

        // The remainder is one or a prime above sqrt(n).
        for (U j = 0; j < count; j++)
            out.put(char(cap[j] && rem[j] <= cap[j] + 1));
    }
    out.close();
    assert(out);
}
