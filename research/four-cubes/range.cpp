// Independent exact search for the first missed exceptional integer at a given height.
// Every base for a number congruent to 5 modulo 9 is 2 modulo 3. Its contribution
// to the integer index k = (n+4)/9 is (x^3+1)/9. Negation handles residue 4.
#include <algorithm>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using I = std::int64_t;
using Word = std::uint64_t;
using Clock = std::chrono::steady_clock;

struct TripleTable {
    std::vector<I> terms;
    I low, high;
    std::vector<Word> bits;
    explicit TripleTable(I height) {
        for (I x=-height; x<=height; ++x) {
            if ((x+1)%3==0) terms.push_back((x*x*x+1)/9);
        }
        low=3*terms.front();
        high=3*terms.back();
        bits.assign((high-low)/64+3,0);
        // Enumerate sorted triples once. The fourth term runs over all bases.
        for (std::size_t i=0;i<terms.size();++i)
            for (std::size_t j=i;j<terms.size();++j) {
                const I start=terms[i]+terms[j]-low;
                for (std::size_t k=j;k<terms.size();++k) {
                    const I u=start+terms[k];
                    bits[u/64] |= Word{1}<<(u%64);
                }
            }
    }
    // Bits for the sixty-four consecutive triple sums starting at start.
    Word slice(I start) const {
        I index=start-low;
        if (index<0) return index<=-64 ? 0 : bits.front()<<(-index);
        if (start>high) return 0;
        const auto hi=index/64;
        int shift=index%64;
        Word tail=bits[hi]>>shift;
        if (shift) tail |= bits[hi+1]<<(64-shift);
        return tail;
    }
    Word hits(I index) const {
        Word h=0;
        for (auto t:terms) {
            h |= slice(index-t);
            if (h==~Word{0}) break;
        }
        return h;
    }
    // The smaller of the first missing 9j-4 (j>=1) and 9j+4 (j>=0).
    I firstGap(I limit) const {
        for (I j=0;9*j+4<=limit;j+=64) {
            Word a=~hits(j+1);
            Word b=~hits(-j-63);
            if (a || b) {
                I x=a ? 9*(j+1+std::countr_zero(a))-4 : limit+1;
                I y=b ? 9*(j+std::countl_zero(b))+4 : limit+1;
                return std::min({x,y,limit+1});
            }
        }
        return limit+1;
    }
};

I argument(std::string_view text, I max, const char* name) {
    I x=0;
    const auto end=text.data()+text.size();
    auto [pos, ec]=std::from_chars(text.data(), end, x);
    if (ec!=std::errc{} || pos!=end || x<1 || x>max)
        throw std::invalid_argument(std::string(name)+" must be in 1.."+std::to_string(max));
    return x;
}

int main(int argc, char** argv) try {
    if (argc<3) {
        std::cerr<<"Usage: range LAST HEIGHT [HEIGHT ...]\n";
        return 2;
    }
    const I limit=argument(argv[1],200'000'000'000LL,"LAST");
    for (int i=2;i<argc;++i) {
        const I h=argument(argv[i],2500,"HEIGHT");
        auto start=Clock::now();
        const TripleTable table(h);
        I v=table.firstGap(limit);
        std::cout<<"height "<<h<<", "<<table.terms.size()<<" bases, ";
        if (v<=limit) std::cout<<"first miss "<<v;
        else std::cout<<"no gaps through "<<limit;
        std::cout<<", "<<std::chrono::duration<double>(Clock::now()-start).count()<<" s"<<std::endl;
    }
} catch (const std::exception& error) {
    std::cerr<<error.what()<<'\n';
    return 2;
}
