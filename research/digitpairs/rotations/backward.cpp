// Backward check of four synchronized copies of the adjacent-digit rule.
// Build possible input prefixes from right to left, retaining only the
// carry of the output relation, four digits, and four addition carries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

namespace back {
using Int = std::int64_t;
constexpr Int p=56598313, m=p*p, h=1154745390822023;
constexpr int limit=1600;
static_assert(m%10==9);

void require(bool ok) {
    if (!ok) throw std::runtime_error("inconsistent enumeration");
}

// Given the remainder after shifting one digit, recover its predecessor.
// The deleted digit is the last decimal digit of the new remainder.
Int previous(Int u) {
    return (u+(u%10)*m)/10;
}

Int partner(Int u) {
    // Compute h*u modulo m without a wide product.
    Int v=0;
    for(Int z=h;z;z/=2) {
        if(z%2) v=(v+u)%m;
        u=2*u%m;
    }
    return v;
}

struct Column {
    int a,b,c,d,mask;
};

struct State {
    Column digits;
    int carry;
};

Column incoming[10][10][16][10];

void prepare() {
    for(int i=0;i<10;++i) for(int j=0;j<10;++j) {
        int shift[4]={i,9-i,j,9-j};
        for(int mask=0;mask<16;++mask) for(int q=0;q<10;++q) {
            int z[4], newmask=0;
            for(int k=0;k<4;++k) {
                int x=q+shift[k]+((mask>>k)&1);
                z[k]=x%10;
                if(x>=10) newmask|=1<<k;
            }
            incoming[i][j][mask][q]={z[0],z[1],z[2],z[3],newmask};
        }
    }
}

// u/m and v/m are the shifts just AFTER the last input digit.
// Returns zero if there is still a path after cap adjacent comparisons.
int test(Int u,Int v,int cap=limit) {
    require(0<u && u<m && 0<v && v<m && u!=v && u+v!=m);
    State first[480],second[480];
    State *cur=first,*next=second;
    int n=0;
    int seen[16][10][3]={};
    // The unknown common suffix lies in one of five half-open cells.
    for(Int t:std::array<Int,5>{0,m-u,u,m-v,v}) {
        int mask=(t>=m-u)+2*(t>=u)+4*(t>=m-v)+8*(t>=v);
        for(auto& c:incoming[u%10][v%10][mask])
            for(int k=-1;k<=1;++k) cur[n++]={c,k};
    }
    for(int i=1;i<=cap;++i) {
        u=previous(u);
        v=previous(v);
        auto& choices=incoming[u%10][v%10];
        int size=0;
        for(int t=0;t<n;++t) {
            auto& a=cur[t].digits;
            for(int q=0;q<10;++q) {
                auto& b=choices[a.mask][q];
                int sum=cur[t].carry+std::abs(a.a-b.a)+std::abs(a.b-b.b)
                                   -std::abs(a.c-b.c)-std::abs(a.d-b.d);
                if(sum%10) continue;
                int k=sum/10;  // |sum| <= 19, hence -1 <= k <= 1.
                int& stamp=seen[a.mask][q][k+1];
                if(stamp==i) continue;
                stamp=i;
                next[size++]={b,k};  // At most 16 * 10 * 3 distinct keys.
            }
        }
        if(size==0) return i;
        n=size;
        std::swap(cur,next);
    }
    return 0;
}
}

#ifndef ROTATION_TESTING
int main() {
    using namespace back;
    try {
        prepare();
        int special=test(p,partner(p));
        std::cout<<"special "<<special<<std::endl;
        require(special!=0);
        using Histogram=std::array<Int,limit+1>;
        Histogram hist{};
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            Histogram local{};
#ifdef _OPENMP
#pragma omp for schedule(dynamic,256)
#endif
            for(Int j=0;j<p;++j) {
                Int u=1+p*j;
                ++local[test(u,partner(u))];
            }
#ifdef _OPENMP
#pragma omp critical
#endif
            for(int i=0;i<=limit;++i) hist[i]+=local[i];
        }
        Int left=p;
        for(int i=1;i<=limit;++i) {
            left-=hist[i];
            if(i<=15 || i%10==0 || left==0)
                std::cout<<i<<" "<<hist[i]<<" "<<left<<std::endl;
            if(left==0) break;
        }
        require(left==0 && hist[0]==0);
        std::cout<<"Verified all "<<p<<" unit classes and the multiple of p."<<std::endl;
    } catch(const std::exception& ex) {
        std::cerr<<ex.what()<<std::endl;
        return 1;
    }
}
#endif
