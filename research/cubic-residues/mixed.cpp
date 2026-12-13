// A123365 mixed equation and even all-inert case. Read an exponent d and check through 10^d.
// The search uses no rounding or probabilistic primality tests.
// Code for independent numerical verification, separate from the Lean proofs.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <thread>
#include <syncstream>

using U = unsigned __int128;
using F = std::uint64_t;
constexpr int width = 28;
using Clock = std::chrono::steady_clock;
std::string decimal(U n) {
    if (n < 10) return std::string(1, char('0' + int(n)));
    return decimal(n/10) + char('0' + int(n%10));
}

struct Primes {
    std::vector<int> p, q;
    explicit Primes(int limit) {
        std::vector<bool> marked(limit+1);
        for (int i=2;i<=limit;++i) {
            if (marked[i]) continue;
            if (i%3==1) p.push_back(i);
            if (i%6==5) q.push_back(i);
            if (i<=limit/i)
                for (int j=i*i;j<=limit;j+=i) marked[j]=true;
        }
    }
};

U limitOf(int d) {
    if (d < 1 || d > 36) throw std::invalid_argument("use 1 through 36");
    U x = 1;
    for (int i=0;i<d;++i) x *= 10;
    return x;
}
// x is at most 1000000001. Stop before using any factor of x beyond R.
bool fits(U R, F x, int count) {
    // Here R <= 10^36 and x*x <= 1.01*10^18.
    const F xx = x*x;
    U v = 1;
    if (count == 2) return U(xx)*xx <= R;
    if (count == 1) return xx <= R;
    for (int i=0;i<count;++i) {
        if (v > R/xx) return false;
        v *= xx;
    }
    return v <= R;
}
int root4(U N) {
    int lo=0,hi=1000000001;
    while (lo+1<hi) {
        int mid=(lo+hi)/2;
        if (fits(N,mid,2)) lo=mid; else hi=mid;
    }
    return lo;
}
struct Stats {
    F splits=0, tails=0, congruent=0, full=0, hits=0;
    F maxcandidate=0;
    void append(const Stats& b) {
        splits+=b.splits; tails+=b.tails; congruent+=b.congruent;
        full+=b.full; hits+=b.hits;
        maxcandidate=std::max(maxcandidate,b.maxcandidate);
    }
};
struct Search {
    const U N;
    const Primes& primes;
    Stats stats;
    explicit Search(U limit, const Primes& primes_) : N(limit), primes(primes_) {}

    // Lower bound using the least possible distinct primes in a suffix.
    // Return 0 if it exceeds the available budget.
    U suffix_min(int start,int length,U budget) const {
        U v=1;
        for (int i=0;i<length;++i) {
            int j=start+i;
            // The sieve covers every nonfinal prime. A missing last prime can be
            // much larger, so use a safe lower bound beyond the table.
            F q=j<int(primes.q.size()) ? F(primes.q[j]) : F(primes.q.back())+6;
            const F sq=q*q;
            if (v>budget/sq) return 0;
            v*=sq;
        }
        return v;
    }

    // A=(p+2)*C(prefix), B=p*prefix. Test the one remaining prime.
    void last(U A,U B,F lower) {
        ++stats.tails;
        if (A<=B) return;
        const U whole=A/(A-B);
        const U r=whole-(whole%6==0);
        if (r<lower || r%6!=5) return;
        const U budget=N/B;
        if (r>budget/r) return;
        // r divides A-2 because all relevant local counts are 1 mod r.
        if ((A-2)%r) return;
        ++stats.congruent;
        stats.maxcandidate=std::max(stats.maxcandidate,F(r));
        // Any composite r surviving the filters is also checked. No
        // negative conclusion ever relies on assuming this r is prime.
        U y=r*r;
        std::array<U,3> prev{1,r,y-r+1};
        for (unsigned f=2;;++f) {
            if (f>2) prev[f%3]+=y-y/r;
            if (f%3!=1) {
                ++stats.full;
                if (A*prev[f%3]==B*y+2) {
                    std::osyncstream(std::cerr)<<"candidate n="<<decimal(B*y)<<" r="<<decimal(r)
                             <<" f="<<f<<" A="<<decimal(A)<<" B="<<decimal(B)<<'\n';
                    ++stats.hits;
                }
            }
            if (y>budget/r) break;
            y*=r;
        }
    }

    void visit(U A,U B,int start,int count) {
        // At least two distinct inert primes remain. For the least q,
        // A/(A-B)-2 < q < count*A/(A-B). See the proof in README.md.
        assert(count>=2);
        if (A<=B) return;
        const U R=N/B,delta=A-B;
        if (start>=int(primes.q.size())) return;
        U lo=A/delta;
        if (lo>1) --lo;
        if (lo>U(primes.q.back())) return;
        start=int(std::lower_bound(primes.q.begin()+start,primes.q.end(),int(lo))-primes.q.begin());
        U hi=(A*count-1)/delta;
        for (int i=start;i<int(primes.q.size());++i) {
            const F q=primes.q[i];
            if (q>hi || !fits(R,q,count)) break;
            const F sq=q*q;
            U room=R/sq;
            U small=suffix_min(i+1,count-1,room);
            if (small==0) break;
            U y=sq;
            std::array<U,3> prev{1,q,y-q+1};
            for (unsigned e=2;;++e) {
                if (e>2) prev[e%3]+=y-y/q;
                if (e%3!=1) {
                    U c=A*prev[e%3],b=B*y;
                    if (c>b) {
                        ++stats.splits;
                        if (count==2) last(c,b,q+6);
                        else visit(c,b,i+1,count-1);
                    }
                }
                if (room/q<small) break;
                room/=q;
                y*=q;
            }
        }
    }
    // If n=2^e * b and every prime is 2 mod 3, start the same recursion
    // with A=3*C(2^e) and B=2^e. Include every possible exponent of 2.
    void even(int t) {
        U y=2;
        std::array<U,3> prev{1,2,3};
        for (int e=1;y<=N;++e) {
            if (!fits(N/y,5,t)) break;
            if (e>=3) prev[e%3]+=y/2;
            visit(3*prev[e%3],y,0,t);
            y*=2;
        }
    }
    void row(int t,int shard=0,int stride=1) {
        for (int index=shard;index<int(primes.p.size());index+=stride) {
            const int p=primes.p[index];
            const int first=(p+3)/2;
            if (!fits(N/p,first,t)) break;
            int i=int(std::lower_bound(primes.q.begin(),primes.q.end(),first)-primes.q.begin());
            visit(p+2,p,i,t);
        }
    }
};

int main(int argc,char**argv) {
    const int d=argc>=2 ? std::stoi(argv[1]) : 20;
    const int jobs=argc>=3 ? std::stoi(argv[2]) : 1;
    if (jobs<1 || jobs>64) throw std::invalid_argument("use 1 through 64 threads");
    const U N=limitOf(d);
    // The two largest odd inert primes have product of squares at least
    // q^4 for any q before the last. The other factors contribute at
    // least 7*5^2 in the mixed case and 2*5^16 in the even case.
    const int top=std::max(100,root4(N/175));
    const Primes primes(top);
    if (fits(N/(top+1),F(top+4)/2,3))
        throw std::runtime_error("insufficient bound for p");
    if (fits(N,5,width))
        throw std::runtime_error("insufficient bound for t");
    F total=0;
    std::cout<<"d="<<d<<" sieve="<<top<<"\n";
    for (int mode=0;mode<=1;++mode) {
      std::cout<<(mode ? "even" : "mixed")<<std::endl;
      for (int t=(mode?10:3);t<width;++t) {
        if (!fits(N/(mode?2:7),5,t)) break;
        auto begin=Clock::now();
        Search tree(N,primes);
        if (mode) tree.even(t);
        else if (jobs==1) tree.row(t);
        else {
            std::vector<std::thread> threads;
            std::vector<Stats> parts(jobs);
            for (int i=0;i<jobs;++i)
                threads.emplace_back([&,i] {
                    Search part(N,primes);
                    part.row(t,i,jobs);
                    parts[i]=part.stats;
                });
            for (auto& worker:threads) worker.join();
            for (const auto& s:parts) tree.stats.append(s);
        }
        const auto& a=tree.stats;
        total+=a.hits;
        if (!a.splits) continue;
        std::cout<<"t="<<t<<" prefixes="<<a.splits<<" tails="<<a.tails
                 <<" survivors="<<a.congruent<<" equations="<<a.full
                 <<" hits="<<a.hits<<" max_r="<<a.maxcandidate
                 <<" seconds="<<std::chrono::duration<double>(Clock::now()-begin).count()<<std::endl;
      }
    }
    std::cout<<"unresolved="<<total<<'\n';
    return total ? 1 : 0;
}
