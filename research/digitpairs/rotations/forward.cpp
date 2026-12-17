// Forward check of the four-rotation constraints for P = 56598313.
// Uses an interval partition for the unknown common shift.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>

namespace ahead {
using L = std::uint64_t;
constexpr L p = 56598313;
constexpr L m = p*p;
constexpr L h = 1154745390822023;
constexpr L limit = 1600;

void need(bool ok) {
    if (!ok) throw std::logic_error("consistency check failed");
}

// 5 intervals for the unknown suffix times 10 preceding digits,
// separately for each possible carry (-1,0,1) of the output sum.
struct Set {
    L bits[3]{};
    void add(int code) {
        bits[code/50] |= L(1)<<(code%50);
    }
    bool empty() const {
        return (bits[0]|bits[1]|bits[2])==0;
    }
};
using Four = std::array<int,4>;
using Five = std::array<int,5>;

Four digits(int base, int t, int u, int v) {
    Four a={t+u,t+base-u,t+v,t+base-v};
    for (int& n:a) n=10*(n%base)/base;
    return a;
}

Five cut(int base, int u, int v) {
    Five thresholds={0,u,base-u,v,base-v};
    std::sort(thresholds.begin(),thresholds.end());
    for (int j=1;j<5;++j) need(thresholds[j]>thresholds[j-1]);
    return thresholds;
}

int delta(const Four& a, const Four& b) {
    return std::abs(a[0]-b[0])+std::abs(a[1]-b[1])
          -std::abs(a[2]-b[2])-std::abs(a[3]-b[3]);
}

// A transition depends on two digits from each shift and the order of
// the four fractional remainders. Store sparse lists of successors.
struct Rule {
    Set usable, initial;
    std::uint16_t start[151]{};
    unsigned char next[500]{};

    void fill(int a, int b, int c, int d, int order) {
        // Four distinct remainders u,1-u,v,1-v. Replace them by
        // ranks 1,2,3,4 divided by 5, preserving their order.
        int r=(order&4) ? 2 : 1, s=3-r;
        if (order&1) r=5-r;
        if (order&2) s=5-s;
        int u=5*c+r, v=5*d+s;
        Five split=cut(50,u,v);
        int U=50*a+u, V=50*b+v;
        std::array<std::uint16_t,500> source{};
        std::array<unsigned char,500> dest{};
        int edges=0;
        for (int t=0;t<50;++t) {
            int cell=int(std::upper_bound(split.begin(),split.end(),t)-split.begin())-1;
            Four now=digits(50,t,u,v);
            // Next cell is t%5. Current decimal digit is t/5.
            for (int q=0;q<10;++q) {
                Four old=digits(500,50*q+t,U,V);
                int z=delta(old,now);
                // Determine both carries with integer equations.
                for (int carry=-1;carry<=1;++carry) {
                    int y=10*carry-z;
                    if (y< -1 || y>1) continue;
                    int i=50*(carry+1)+5*q+cell, j=50*(y+1)+t;
                    usable.add(i);
                    initial.add(j);
                    need(edges<500);
                    source[edges]=i;
                    dest[edges]=j;
                    start[i+1]++;
                    edges++;
                }
            }
        }
        for(int i=1;i<=150;++i) start[i]+=start[i-1];
        std::uint16_t offsets[150];
        std::copy(start,start+150,offsets);
        for(int j=0;j<edges;++j) next[offsets[source[j]]++]=dest[j];
    }

    Set advance(const Set& prev) const {
        Set result;
        for(int b=0;b<3;++b) {
            L w=prev.bits[b]&usable.bits[b];
            while(w) {
                int j=b*50+std::countr_zero(w);
                w&=w-1;
                for(int i=start[j];i<start[j+1];++i) result.add(next[i]);
            }
        }
        return result;
    }
};

std::vector<Rule> rules(80000);
void prepare() {
    for(int i=0;i<10000;++i) for(int k=0;k<8;++k) {
        rules[i*8+k].fill(i/1000,i/100%10,i/10%10,i%10,k);
    }
}

int take(L& u, L& v) {
    u*=10; v*=10;
    int pair=int(u/m)*10+int(v/m);
    u%=m; v%=m;
    return pair;
}

int rank_code(L u,L v) {
    return (u>m/2) + 2*(v>m/2) + 4*(std::min(u,m-u)>std::min(v,m-v));
}

// A word surviving K tests is unresolved. An empty set proves that
// no common shift can pass this prefix of the four-rotation relation.
int test(L u, L v, int cap=int(limit)) {
    need(0<u && u<m && 0<v && v<m && u!=v && u+v!=m);
    int before=take(u,v);
    Set active;
    for (int k=1;k<=cap;++k) {
        int current=take(u,v);
        const Rule& r=rules[8*(100*before+current)+rank_code(u,v)];
        active=k==1 ? r.initial : r.advance(active);
        if (active.empty()) return k;
        before=current;
    }
    return 0;
}

// An independent representative for each orbit of multiplication by
// 10. Since 10 generates the nonzero residues mod p, we can arrange
// u = 3 mod p, or u = 3p for the single orbit of nonzero multiples.
constexpr L residue=3;
constexpr L pstep=(h%p)*p;
constexpr L start=(residue*h)%m;

int normalized(L i) {
    L u=p*i+residue;
    L v=(start+(i*(pstep/p)%p)*p)%m;
    return test(u,v);
}
}

#ifndef ROTATION_TESTING
int main() {
    using namespace ahead;
    try {
        prepare();
        constexpr L count=p;
        int special=test(residue*p,(residue*pstep)%m);
        std::cout<<"special "<<special<<std::endl;
        need(special>0);
        std::vector<L> hist(limit+1);
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            std::vector<L> local(limit+1);
#ifdef _OPENMP
#pragma omp for schedule(dynamic,1024)
#endif
            for(L i=0;i<count;++i) local[normalized(i)]++;
#ifdef _OPENMP
#pragma omp critical
#endif
            for(L j=0;j<=limit;++j) hist[j]+=local[j];
        }
        L left=count;
        for (L j=1;j<=limit;++j) {
            left-=hist[j];
            if(j%25==0 || j==1 || !left) std::cout<<j<<" "<<hist[j]<<" "<<left<<std::endl;
            if(!left)break;
        }
        need(left==0 && hist[0]==0);
        std::cout<<"Verified all "<<count<<" unit classes and the multiple of p."<<std::endl;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
#endif
