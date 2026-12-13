// Independent C++20 search. A nonzero exit means the chosen finite
// masks did not cover every value. It would not imply a counterexample.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Word = std::uint64_t;
constexpr Int limit = 10'000'000'000;
constexpr Int cutoff = 35'000'000;

Int polygon(int k, Int i) {
    return (k-2)*i*(i-1)/2+i;
}

struct Binary {
    std::vector<Word> bits;

    Binary(int j, int k) : bits((2*cutoff+63)/64+2) {
        for (Int a=0; polygon(j,a)<=cutoff; ++a)
            for (Int b=0; polygon(k,b)<=cutoff; ++b) {
                Int n = polygon(j,a) + polygon(k,b);
                bits[n/64] |= Word(1) << (n%64);
            }
    }

    Word read(Int first) const {
        Word v = bits[first/64] >> (first%64);
        if (first%64 != 0)
            v |= bits[first/64+1] << (64-first%64);
        return v;
    }
};

bool scan(int i, int j, int k) {
    const Binary binary(j,k);
    Int depth=0, max_back=0;
    for (Int x=0; polygon(i,x)<=limit; ++x) {
        Int low = polygon(i,x), high = std::min(limit+1,polygon(i,x+1));
        for (Int n=low; n<high; n+=64) {
            int count = static_cast<int>(std::min<Int>(64,high-n));
            Word need = count == 64 ? ~Word(0) : (Word(1)<<count)-1;
            for (Int a=x; a>=0 && need; --a) {
                Int start = n-polygon(i,a);
                if (start>2*cutoff) break;
                Word found = need & binary.read(start);
                if (!found) continue;
                need &= ~found;
                depth = std::max(depth,start+63-std::countl_zero(found));
                max_back = std::max(max_back,x-a);
            }
            if (need) {
                std::cerr << "No hit for " << n+std::countr_zero(need) << "\n";
                return false;
            }
        }
    }
    std::cout << "P" << i << " + P" << j << " + P" << k << " through " << limit
              << ", largest binary sum " << depth << ", largest lookback "
              << max_back << std::endl;
    return true;
}

int main() {
    return scan(4,5,6) && scan(5,6,4) && scan(6,4,5) ? 0 : 1;
}
