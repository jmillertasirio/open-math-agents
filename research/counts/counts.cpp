// Compute A160324 by packing coefficients into 32-bit digits.
// Build with g++ -O3 -std=c++20 counts.cpp -lgmpxx -lgmp -o counts
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u32 = std::uint32_t;
u64 value(int j, u64 a) {
    if (j == 0) return a*a;
    if (j == 1) return (3*a*a-a)/2;
    return 2*a*a-a;
}
int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) throw std::runtime_error("counts N [first-occurrences.txt]");
    const u64 n = std::stoull(argv[1]);
    if (n > 1000000000) throw std::runtime_error("N must be at most one billion");
    // Each pair of indices determines the third at most once.
    // There are at most 31623^2 such pairs below the cutoff.
    constexpr unsigned width = 32;
    mpz_class z(1);
    for (int j = 0; j < 3; ++j) {
        mpz_class x;
        for (u64 i = 0; value(j,i) <= n; ++i)
            mpz_setbit(x.get_mpz_t(), width*value(j,i));
        z *= x;
        mpz_fdiv_r_2exp(z.get_mpz_t(), z.get_mpz_t(), width*(n+1));
    }
    std::vector<u32> digits(n+1, 0);
    size_t size = 0;
    mpz_export(digits.data(), &size, -1, 4, 0, 0, z.get_mpz_t());
    if (size>n+1) throw std::runtime_error("bad truncation");
    z = 0;
    const u64 cutoff = std::min<u64>(n,100000);
    std::vector<u32> brute(cutoff+1);
    for (u64 x=0; x*x<=cutoff; ++x)
        for (u64 y=0; x*x+value(1,y)<=cutoff; ++y)
            for (u64 a=0; x*x+value(1,y)+value(2,a)<=cutoff; ++a)
                ++brute[x*x+value(1,y)+value(2,a)];
    if (!std::equal(brute.begin(),brute.end(),digits.begin()))
        throw std::runtime_error("mismatch with direct enumeration");
    auto peak = std::max_element(digits.begin(),digits.end());
    std::vector<std::int64_t> first(*peak+2,-1);
    std::vector<u32> freq(*peak+2,0);
    u64 gap = 1, through = 0;
    for (u64 i=0; i<=n; ++i) {
        u32 k=digits[i];
        ++freq[k];
        if (first[k]<0) first[k]=i;
        while (first[gap]>=0) ++gap;
        if (i==n || i+1==(u64{1}<<through)) {
            if (through>=12 || i==n)
                std::cout<<"through "<<i<<" first missing "<<gap<<" last attained "<<k<<'\n';
            ++through;
        }
    }
    std::cout << "maximum "<<*peak<<" first at "<<peak-digits.begin()
              <<" distinct "<<std::count_if(freq.begin(),freq.end(),[](auto x){return x>0;})
              <<" zeros "<<freq[0]<<"\n";
    if (argc==3) {
        std::ofstream out(argv[2]);
        if (!out) throw std::runtime_error("cannot open output");
        for (u64 k=1; k<first.size(); ++k) out<<k<<" "<<first[k]<<" "<<freq[k]<<"\n";
    }
}
