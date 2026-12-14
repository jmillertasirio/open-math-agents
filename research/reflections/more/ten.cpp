// Search for bit mask parameters for ten different square indices.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
using L = std::int64_t;

L tri(L x) {
    return x * (x + 1) / 2;
}
L pent(L x) {
    return x * (3 * x - 1) / 2;
}

void search(L X, L Z, L lo, L hi, bool each) {
    if (X < 1 || X > 10000 || Z < 1 || Z > 6000 || lo < 31 || lo >= hi || hi > 31623)
        throw std::invalid_argument("parameter out of bounds");
    const L cap = tri(X) + pent(Z) + 1;
    std::vector<U> A((cap + 63) / 64 + 1);
    for (L t = 0; t <= X; ++t)
        for (L z = 0; z <= Z; ++z) {
            L u = tri(t) + pent(z);
            A[u / 64] |= U(1) << (u % 64);
        }
    L misses = 0, cutoff = 0, overlap = 0;
    for (L i = lo; i < hi; i++) {
        L width = 2 * i + 1;
        if (each) {
            misses = 0;
            cutoff = 0;
            overlap = 0;
        }
        for (L b = 0; b < width; b += 64) {
            L length = std::min<L>(64, width - b);
            U todo = length == 64 ? ~U(0) : (U(1) << length) - 1;
            U a = 0, b1 = 0, c = 0, d = 0;
            for (L j = i;; --j) {
                L r = i * i - j * j + b;
                if (j < 0 || r >= cap) {
                    misses += std::popcount(todo);
                    break;
                }
                U bit = A[r / 64] >> (r % 64);
                if (r % 64)
                    bit |= A[r / 64 + 1] << (64 - r % 64);
                U p = a & bit, q = b1 & p;
                U done = todo & d & p;
                todo -= done;
                if (done)
                    cutoff = std::max(cutoff, r + 64 - std::countl_zero(done));
                if (!todo) {
                    overlap = std::max(overlap, i - j);
                    break;
                }
                a ^= bit;
                b1 ^= p;
                d |= c & q;
                c ^= q;
            }
        }
        if (each)
            std::cout << i << " " << misses << " " << cutoff << " " << overlap << "\n";
        if (!each && misses > 100)
            break;
    }
    if (!each)
        std::cout << misses << " " << cutoff << " " << overlap << std::endl;
}

int main(int argc, char **) {
    if (argc > 1) {
        search(6000, 3500, 31, 31623, true);
        return 0;
    }
    L a, b, l, h;
    while (std::cin >> a >> b >> l >> h)
        search(a, b, l, h, false);
}
