// Independent meet-in-the-middle enumeration for A373421.
// Build with g++ -std=c++20 -O3 -pthread crosscheck.cpp -lgmpxx -lgmp -o crosscheck
// All mathematical quantities use GMP integers. Intervals are [lo, hi).
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>
#include <gmpxx.h>

namespace {
using Z = mpz_class;
using std::vector;
using std::max;
using std::min;

void require(bool ok, const char *what) {
    if (!ok) throw std::runtime_error(what);
}

Z pent(const Z& k) { return (3*k-1)*k/2; }

Z residue(const Z& x, const Z& d) {
    Z r;
    mpz_mod(r.get_mpz_t(), x.get_mpz_t(), d.get_mpz_t());
    return r;
}

Z inverse(const Z& x, const Z& d) {
    Z r;
    require(mpz_invert(r.get_mpz_t(), x.get_mpz_t(), d.get_mpz_t()) != 0,
            "The periods must be coprime");
    return r;
}

Z common(const Z& a, const Z& b) {
    Z g;
    mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return g;
}

struct Range {
    Z lo, hi;
    bool valid() const { return lo < hi; }
    Range plus(const Z& c) const { return {lo+c, hi+c}; }
    Range meet(const Range& v) const {
        return {max(lo,v.lo), min(hi,v.hi)};
    }
    bool operator<(const Range& v) const { return lo < v.lo; }
    bool operator==(const Range& v) const = default;
};
using Union = vector<Range>;

Union unite(Union values) {
    std::sort(values.begin(),values.end());
    Union out;
    for (auto& x : values) {
        if (!x.valid()) continue;
        if (out.empty() || x.lo > out.back().hi) out.push_back(std::move(x));
        else if (out.back().hi < x.hi) out.back().hi = std::move(x.hi);
    }
    return out;
}

Union intersect(const Union& a, const Union& b) {
    Union out;
    size_t i=0, j=0;
    while (i<a.size() && j<b.size()) {
        if (a[i].lo < b[j].hi && b[j].lo < a[i].hi)
            out.push_back(a[i].meet(b[j]));
        if (a[i].hi < b[j].hi) ++i;
        else ++j;
    }
    return out;
}

// Project intervals to one turn of the circle of circumference g,
// then lift all the resulting intervals to the new period.
Union project(const Union& in, const Z& g, const Z& period) {
    Union arcs;
    for (const auto& s : in) {
        Z len = s.hi-s.lo;
        if (len>=g) return {{0,period}};
        Z a = residue(s.lo,g), b = a+len;
        if (b<=g) arcs.push_back({a,b});
        else {
            arcs.push_back({a,g});
            arcs.push_back({0,b-g});
        }
    }
    Union ans;
    auto disjoint = unite(std::move(arcs));
    for (Z j=0; j<period; j+=g)
        for (const auto& s : disjoint) ans.push_back(s.plus(j));
    return ans;
}

struct Level {
    Z p;
    Union ranges;
};

// q = twice the practical divisor, t = its exact power of 3.
Z capacity(const Z& q, const Z& t) {
    require(q % (4*t) == 0, "Invalid dyadic exponent");
    return (q/2) * (1 + ((q/t-1)*(3*t-1))/2);
}

// Greatest integer D in [0,L] with P(H)-P(H-D) <= C.
// Solve the quadratic in D with a ceiling square root. Verify maximality.
Z width(const Z& L, const Z& H, const Z& C) {
    Z needed = pent(H)-C;
    if (pent(H-L)>=needed) return L;
    Z disc = 24*needed+1;
    Z root = sqrt(disc);
    if (root*root < disc) ++root;
    Z d = (6*H-1-root)/6;
    require(0<=d && d<L && pent(H-d)>=needed && pent(H-d-1)<needed,
            "Quadratic width failed");
    return d;
}

// For each period q, cut away the last D positions of each of its copies.
Union trim(const Union& old, const Z& q, const Z& D) {
    Union out;
    for (const auto& s : old) {
        Z r = (s.lo/q)*q;
        for (; r<s.hi; r+=q) {
            auto keep = s.meet({r,r+q-D});
            if (keep.valid()) out.push_back(std::move(keep));
        }
    }
    return out;
}

vector<Level> levels(const Z& L, const Z& H) {
    vector<Level> v;
    const Z top = pent(H);
    for (Z t=1;;t*=3) {
        // Start each ternary exponent afresh and check minimality.
        Z w = H/t;
        auto e = mpz_sizeinbase(w.get_mpz_t(),2);
        Z p = t << max<mp_bitcnt_t>(2,e);
        while (capacity(p,t)<top) p *= 2;
        while (p>4*t && capacity(p/2,t)>=top) p /= 2;
        require(4*t<=p && p<=16*L && p>L, "Period out of bounds");
        Union a{{0,p-L}};
        Z q=p;
        for (int j=0; j<4 && q>4*t; ++j) {
            q/=2;
            Z d=width(L,H,capacity(q,t));
            if (d==0) break;
            a=trim(a,q,d);
        }
        v.push_back({p,std::move(a)});
        if (p==4*t) break;
    }
    return v;
}

vector<Z> allowed_sums(const Z& p) {
    vector<Z> ans;
    for (int i=1; i<6; ++i) {
        Z v=1+i*p;
        if (v%3==0) ans.push_back(v/3);
    }
    require(ans.size()==2, "The initial sum has exactly two lifts");
    return ans;
}

// Starting at the last level, prune by the odd differences. Sweep backward
// with the congruence constraint, impose the sum, then sweep forward.
bool prune(vector<Level>& v, const Z& L, const Z& H, const vector<Z>& sums) {
    const Z t=v.back().p/4;
    Union image;
    for (int j : {-3,-1,1,3})
        for (const auto& s : v.back().ranges) image.push_back(s.plus(j*t));
    v.back().ranges = intersect(v.back().ranges, unite(std::move(image)));
    if (v.back().ranges.empty()) return false;
    auto cross = [](const Level& a, Level& b) {
        const Z g=common(a.p,b.p);
        auto possible=project(a.ranges,g,b.p);
        b.ranges=intersect(b.ranges,possible);
        return !b.ranges.empty();
    };
    for (size_t i=v.size()-1; i>0; --i)
        if (!cross(v[i],v[i-1])) return false;
    Union reflected;
    for (const Z& s : sums)
        for (const auto& a : v.front().ranges)
            reflected.push_back({s-2*H-a.hi+1,s-2*L-a.lo+1});
    v.front().ranges=intersect(v.front().ranges,unite(std::move(reflected)));
    if (v.front().ranges.empty()) return false;
    for (size_t i=1; i<v.size(); ++i)
        if (!cross(v[i-1],v[i])) return false;
    return true;
}

// At a given level each integer in 'at' reaches the indicated endpoint
// by adding 'add'. The endpoint is the initial or final level.
struct Route {
    Range at;
    Z add;
};
using Routes = vector<Route>;

Routes walk(const vector<Level>& v, size_t first, size_t last) {
    Routes routes;
    for (const auto& s : v[first].ranges) routes.push_back({s,0});
    for (size_t i=first; i!=last;) {
        size_t j=i<last ? i+1 : i-1;
        Z g=common(v[i].p,v[j].p);
        const auto& a=v[i].ranges;
        const auto& b=v[j].ranges;
        // A forced zero displacement with unchanged support is an identity.
        if (a.back().hi<=g && a==b) { i=j; continue; }
        Routes result;
        for (Z shift=g-v[i].p; shift<v[j].p; shift+=g) {
            if (a.back().hi+shift<=b.front().lo || a.front().lo+shift>=b.back().hi)
                continue;
            for (const auto& path : routes) {
                Range target=path.at.plus(shift);
                auto it=std::partition_point(b.begin(),b.end(),
                                [&](const Range& r){ return r.hi<=target.lo; });
                for (;it!=b.end() && it->lo<target.hi;++it)
                    result.push_back({it->meet(target),path.add-shift});
            }
        }
        routes.swap(result);
        i=j;
    }
    return routes;
}

// Join the two independent walks in the middle. The final-coordinate
// interval is stored with the amount to add to recover the first coordinate.
Routes join(const vector<Level>& v) {
    size_t mid=v.size()/2;
    auto a=walk(v,0,mid);
    auto b=walk(v,v.size()-1,mid);
    Routes out;
    for (const auto& l : a) {
        for (const auto& r : b) {
            if (l.at.lo>=r.at.hi || r.at.lo>=l.at.hi) continue;
            out.push_back({l.at.meet(r.at).plus(r.add),l.add-r.add});
        }
    }
    std::sort(out.begin(),out.end(),
            [](const Route& x,const Route& y){return x.at < y.at;});
    return out;
}

// Given the two translated endpoints, solve for the two absolute indices.
// For the first one solve n = P(last) + T*u, with u determined modulo p0/2.
void candidate(const Range& K, const Z& start, const Z& finish,
               const Z& t, const Z& m, const Z& inv, vector<Z>& found) {
    const Z last_pent=pent(finish);
    const Z u=residue((pent(start)-last_pent)*inv,m);
    const Z period=t*m;
    const Z first=pent(K.lo-1)+1;
    const Z top=pent(K.hi-1);
    Z n=first+residue(last_pent+u*t-first,period);
    for (;n<=top;n+=period) if (n>2671) found.push_back(n);
}

void enumerate(const Z& L, const Z& H, vector<Z>& out) {
    auto v=levels(L,H);
    const Z p0=v.front().p, pend=v.back().p, t=pend/4;
    const auto sums=allowed_sums(p0);
    if (!prune(v,L,H,sums)) return;
    const Routes rows=join(v);
    const Z m=p0/2;
    const Z inv=inverse(t,m);
    // Maintain all overlapping intervals by an ordered sweep. If a row at
    // the lower endpoint has range I, the upper endpoint must be in I+j*T.
    for (int j : {1,3}) {
        Z z=t*j;
        vector<size_t> active;
        size_t next=0;
        for (const auto& x : rows) {
            Range r=x.at.plus(z);
            while (next<rows.size() && rows[next].at.lo<r.hi) {
                active.push_back(next);
                ++next;
            }
            size_t keep=0;
            for (size_t id : active) {
                const auto& y=rows[id];
                if (y.at.hi<=r.lo) continue;
                active[keep++]=id;
                if (y.at.lo>=r.hi) continue;
                Range common_y=r.meet(y.at);
                for (const auto& S : sums) {
                    // Initial A+B = S and final B'-A' = z.
                    // A=A'+x.add and B=B'+y.add.
                    Z B=(S+z+y.add-x.add)/2;
                    Z A=S-B;
                    if (B>=p0 || A>=p0 || B<L || A<L) continue;
                    Z Y=B-y.add;
                    Z X=A-x.add;
                    require(Y-X==z, "Parity condition lost");
                    if (Y>=pend || X<L) continue;
                    Range Ks={Y-common_y.hi+1,Y-common_y.lo+1};
                    Ks=Ks.meet({L,H+1});
                    if (Ks.valid()) candidate(Ks,A,X,t,m,inv,out);
                }
            }
            active.resize(keep);
        }
    }
}

vector<Z> group(int exponent) {
    vector<Z> result;
    const Z step=Z(1)<<(exponent-5);
    for (int i=32;i<64;++i)
        enumerate(i*step,(i+1)*step-1,result);
    std::sort(result.begin(),result.end());
    result.erase(std::unique(result.begin(),result.end()),result.end());
    return result;
}

// The divisors of c*m include c times the divisors of m, even when c
// shares a factor with m. No primality assumption on c is used.
void check_row(std::istream& file, const Z& expected) {
    int a,b;
    Z n,c,r,k;
    require(static_cast<bool>(file>>n>>a>>b>>c>>r>>k), "Missing witness");
    require(n==expected, "Candidate lists differ");
    require(a>=1 && a<=1601 && b>=0 && b<=1601 &&
            c>0 && r>0 && k>=0, "Witness outside valid range");
    Z t;
    mpz_ui_pow_ui(t.get_mpz_t(),3,static_cast<unsigned long>(b));
    Z twice=(((Z(2)<<a)-1)*(3*t-1));
    require(2*c<=twice+2 && 2*r<=c*twice+2, "Practicality failed");
    require(((t*c*r)<<a)+pent(k)==n, "Decomposition failed");
}
} // namespace

int main(int argc, char **argv) try {
    if (argc<2 || argc>5) {
        std::cerr<<"usage: crosscheck WITNESSES_OR_DASH [threads [first [last]]]\n";
        return 2;
    }
    const int jobs=argc>2 ? std::stoi(argv[2]) : 1;
    const int low=argc>3 ? std::stoi(argv[3]) : 5;
    const int high=argc>4 ? std::stoi(argv[4]) : 799;
    require(1<=jobs && jobs<=64 && 5<=low && low<=high && high<=799,
            "Invalid range or thread count");
    const bool emit=std::string(argv[1])=="-";
    std::ifstream witnesses;
    if (!emit) {
        witnesses.open(argv[1]);
        require(witnesses.good(), "Unable to read witness file");
    }
    vector<vector<Z>> result(static_cast<size_t>(high+1));
    std::atomic<int> pending{high}, done{0};
    const auto begin=std::chrono::steady_clock::now();
    auto worker=[&]() {
        for (;;) {
            const int z=pending--;
            if (z<low) return;
            result[static_cast<size_t>(z)]=group(z);
            int count=++done;
            if (count%50==0) std::cerr<<"Computed "<<count<<" groups\n";
        }
    };
    vector<std::thread> jobs_list;
    for (int j=1;j<jobs;++j) jobs_list.emplace_back(worker);
    worker();
    for (auto& th : jobs_list) th.join();
    size_t count=0;
    for (int z=low;z<=high;++z) {
        for (const auto& n : result[static_cast<size_t>(z)]) {
            if (emit) std::cout<<n<<"\n";
            else check_row(witnesses,n);
            ++count;
        }
    }
    if (!emit) {
        std::string extra;
        require(!(witnesses>>extra) && witnesses.eof(), "Unexpected witness data");
    }
    auto elapsed=std::chrono::duration<double>(
        std::chrono::steady_clock::now()-begin).count();
    std::cerr<<(high-low+1)<<" groups, "<<count<<" candidates, "
             <<elapsed<<" seconds\n";
} catch (const std::exception& e) {
    std::cerr << "Verification failed: " << e.what() << '\n';
    return 1;
}
