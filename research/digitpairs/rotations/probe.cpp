// Check the two searches against literal two-digit transitions, direct
// three-digit words, and each other on matching windows of varying length.
#define ROTATION_TESTING
#include "forward.cpp"
#include "backward.cpp"
#include <random>

namespace {
using back::Int;
using back::m;
using back::p;
using Four = std::array<int,4>;

void check(bool ok) {
    if(!ok) throw std::runtime_error("probe mismatch");
}

int difference(const Four& a,const Four& b) {
    int total=0;
    for(int i=0;i<4;++i)
        total+=(i<2 ? 1 : -1)*std::abs(a[i]-b[i]);
    return total;
}

// With D=11 use real gaps between thresholds, including both exact
// boundaries and interior points. Recover the edges by literal division.
void verify_rule(int digits,int rank) {
    constexpr int D=11;
    int r=(rank&4) ? 4 : 2;
    int s=6-r;
    if(rank&1) r=D-r;
    if(rank&2) s=D-s;
    int u=(digits/1000*10+digits/10%10)*D+r;
    int v=(digits/100%10*10+digits%10)*D+s;
    Four shifts={u,100*D-u,v,100*D-v};
    ahead::Set edges[150]{}, initial{}, usable{};
    for(int t=0;t<100*D;++t) {
        Four first,second;
        int l=0,b=0;
        for(int j=0;j<4;++j) {
            int z=(t+shifts[j])/D;
            first[j]=z/10%10;
            second[j]=z%10;
            l+=(t%(10*D)+shifts[j]%(10*D)>=10*D);
            b+=(t%D+shifts[j]%D>=D);
        }
        int delta=difference(first,second);
        for(int d=-1;d<=1;++d) {
            if((delta+d)%10!=0) continue;
            int i=50*((delta+d)/10+1)+5*(t/(10*D))+l;
            int j=50*(d+1)+5*(t/D%10)+b;
            edges[i].add(j);
            initial.add(j);
            usable.add(i);
        }
    }
    auto& rule=ahead::rules[digits*8+rank];
    for(int i=0;i<150;++i) {
        ahead::Set found;
        for(int j=rule.start[i];j<rule.start[i+1];++j) {
            check(rule.next[j]<150);
            found.add(rule.next[j]);
        }
        for(int k=0;k<3;++k) check(edges[i].bits[k]==found.bits[k]);
    }
    for(int k=0;k<3;++k) {
        check(rule.initial.bits[k]==initial.bits[k]);
        check(rule.usable.bits[k]==usable.bits[k]);
    }
}

bool literal(Int u,Int v) {
    // Direct Window 2. The three-digit input prefixes can change only
    // when the common suffix crosses one of the four shifted boundaries.
    std::array<Int,4> shifts={u,m-u,v,m-v};
    std::array<Int,5> cut{};
    for(int j=0;j<4;++j) cut[j+1]=m-1000*shifts[j]%m;
    for(Int r:cut) for(Int a=0;a<1000;++a) {
        Four x,y,z;
        for(int j=0;j<4;++j) {
            int w=int((a*m+r+1000*shifts[j])/m%1000);
            x[j]=w/100;
            y[j]=w/10%10;
            z[j]=w%10;
        }
        for(int k=-1;k<=1;++k) {
            int b=10*k-difference(x,y);
            if(std::abs(b)<=1 && std::abs(10*b-difference(y,z))<=1)
                return true;
        }
    }
    return false;
}

void compare(Int u,Int v,bool tiny) {
    int f=ahead::test(u,v);
    check(f>0);
    Int a=u,b=v;
    for(int j=0;j<f;++j) {
        a=10*a%m;
        b=10*b%m;
    }
    // A prefix of f input digits is possible. One more is impossible.
    check(back::test(a,b,f-1)==0);
    check(back::test(10*a%m,10*b%m,f)>0);
    if(tiny) {
        bool ok=literal(u,v);
        check(ok==(f>2));
        check(ok==(back::test(1000*u%m,1000*v%m,2)==0));
    }
    int g=back::test(u,v);
    check(g>0);
    a=u; b=v;
    for(int j=0;j<g;++j) {
        a=back::previous(a);
        b=back::previous(b);
    }
    check(ahead::test(a,b,g-1)==0);
    check(ahead::test(back::previous(a),back::previous(b),g)>0);
}
}

int main() {
    try {
        ahead::prepare();
        back::prepare();
        for(int digits=0;digits<10000;++digits)
            for(int rank=0;rank<8;++rank) verify_rule(digits,rank);
        std::cout<<"Matched all 80000 transition tables."<<std::endl;
        std::mt19937_64 rng(34532803);
        for(int i=0;i<24000;++i) {
            Int u;
            switch(i%6) {
                case 0: u=p*Int(1+rng()%(p-1)); break;
                case 1: u=1+p*(rng()%p); break;
                case 2: u=3+p*(rng()%p); break;
                case 3: u=i; break;
                case 4: u=m-i; break;
                default: u=1+rng()%(m-1); break;
            }
            Int v=back::partner(u);
            check(10*back::previous(u)%m==u);
            if(i%6==2) check(ahead::test(u,v)==ahead::normalized(u/p));
            compare(u,v,i<3000);
        }
        std::cout<<"Matched 24000 forward and reverse cutoffs and 3000 direct windows."
                 <<std::endl;
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
