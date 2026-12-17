// Independent arithmetic verification of the cubic obstruction.
// g++ -O3 -std=c++20 -fopenmp verify.cpp -lgmpxx -lgmp
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using I = mpz_class;
using std::string;
using std::vector;

void require(bool ok) {
    if (!ok) throw std::logic_error("invariant failed");
}

int remainder(const I& x, int d) {
    return static_cast<int>(mpz_fdiv_ui(x.get_mpz_t(), d));
}

I positive_ceil(const I& a, const I& d) {
    require(a > 0 && d > 0);
    I z;
    mpz_cdiv_q(z.get_mpz_t(), a.get_mpz_t(), d.get_mpz_t());
    return z;
}

int preceding(const I& n, int next) {
    int p = remainder(next-n, 9);
    return p == 0 && n < 0 ? 9 : p;
}

// Literal decimal block for exact inputs. Pad it enough to leave two
// or more unchanged leading digits. No carry loop is used.
I literal(const I& n, int next) {
    if (n == 0) return 0;
    int p = preceding(n, next);
    size_t m = n.get_str().size() + 4;
    I t;
    mpz_ui_pow_ui(t.get_mpz_t(), 10, m);
    I w = p*t + n - next;
    require(w >= 0 && w < 9*t && w%9 == 0);
    I q = w/9;
    string s = q.get_str();
    require(s.size() <= m);
    s = string(m-s.size(), '0') + s;
    require(s[0]-'0' == p && s[1] == s[0]);
    s += char('0'+next);
    string f;
    for (size_t i=1; i<s.size(); ++i) f += char('0'+std::abs(s[i]-s[i-1]));
    return I(f, 10);
}

I end_term(const I& b) {
    I f = literal(125*(b*b-9), 0);
    return f - f%10000 + 1250;
}

bool square_end(const I& f) {
    I z = 8*f;
    I r;
    mpz_sqrt(r.get_mpz_t(), z.get_mpz_t());
    return r*r == z;
}

struct Type {
    int A, sb, sc, rb, rc;
    std::array<int,5> before;

    Type(int a, int bsign, int csign, int b_res, int c_res)
        : A(a), sb(bsign), sc(csign), rb(b_res), rc(c_res) {
        // Pick large representatives with those residues and signs.
        I b = 90*sb+rb, c = 90*sc+rc;
        I z = 125*(b*b-9);
        before[0] = preceding(z, 0);
        before[1] = preceding(250*b*c, before[0]);
        before[2] = preceding(125*c*c, before[1]);
        before[3] = preceding(250*A*b, before[2]);
        before[4] = preceding(250*A*c, before[3]);
        require(before[4] == 125*A*A%9);
    }
    bool match(const I& b) const {
        return remainder(b, 2) == 1 && remainder(sb*b, 9) == rb;
    }
};

vector<Type> types() {
    vector<Type> out;
    for (int sb : {-1,1}) for (int sc : {-1,1})
    for (int A : {8,4,2}) for (int b=0; b<9; ++b) for (int c=0; c<9; ++c) {
        if ((A+b+c)*(A+b+c)%9 == 0) out.emplace_back(A,sb,sc,b,c);
    }
    require(out.size() == 324);
    return out;
}

struct Interval {
    I l, h;
};
struct Cover {
    Interval all;
    std::array<Interval, 5> v;
    int n = 0;
    void add(const I& a, const I& b) {
        require(a > 0 && a <= b && n < 5);
        if (!n || a < all.l) all.l = a;
        if (!n || b > all.h) all.h = b;
        v[n++] = {a,b};
    }
};

Cover exact_scaled(const I& num, const I& den) {
    Cover r;
    r.add(num/den, positive_ceil(num,den));
    return r;
}

// For two final digits, enumerate all possible input pairs. Save the
// extrema for every inclusive interval and every preceding digit.
struct LastTwo {
    unsigned char lo[10][100][100]{};
    unsigned char hi[10][100][100]{};
    LastTwo() {
        for (int p=0; p<10; ++p) for (int i=0; i<100; ++i) {
            int a=100, b=0;
            for (int j=i; j<100; ++j) {
                int d=10*std::abs(p-j/10)+std::abs(j/10-j%10);
                lo[p][i][j] = a = std::min(a,d);
                hi[p][i][j] = b = std::max(b,d);
            }
        }
    }
};
const LastTwo last;

struct Prefix {
    I high = -1, val;
    int p = -1;
    int end = -1;
    int width = -1;
    void compute(int lead, const I& z, int d) {
        if (width==d && lead==p && high==z) return;
        p=lead; high=z; width=d;
        string s = z.get_str();
        require(z >= 0 && int(s.size()) <= d+2);
        s = string(d+2-s.size(),'0') + s;
        end = lead;
        for (char& ch : s) {
            int k = ch-'0';
            ch = char('0'+std::abs(end-k));
            end = k;
        }
        val = I(s, 10)*10000;
    }
};

// d+4 decimal positions retained. Round both endpoints OUT, including
// both possible words when the number has two decimal expansions.
// Split into intervals of at most 100 prefixes and look up the final
// two adjacent differences for every such interval.
struct DigitBounds {
    const I& unit;
    int d;
    Prefix cache[5];
    Cover operator()(int slot, int lead, int sign, const I& a, const I& b, int pad=0) {
        require(a > pad && a <= b && sign*sign == 1);
        I q=lead*unit;
        I left = q + (sign==1 ? a : I(-b));
        I right = q + (sign==1 ? b : I(-a));
        require(left > 0 && right < 9*unit);
        I l = (left-1)/90, r = right/90;
        require(l <= r && r-l <= 300);
        int start = remainder(l,100);
        int stop = start + int(I(r-l).get_ui());
        I high = l/100;
        Cover out;
        while (stop >= 0) {
            int finish = std::min(99,stop);
            Prefix& c = cache[slot];
            c.compute(lead,high,d);
            I x = c.val+100*last.lo[c.end][start][finish];
            I y = c.val+100*(1+last.hi[c.end][start][finish]);
            if (a <= y) out.add(std::max(a,x)-pad, y+pad);
            ++high; start=0; stop-=100;
        }
        require(out.n>0);
        return out;
    }
};

// The two equations below are in normalized coefficients (a,b,c,d,e)
// in ascending degree. In this implementation we eliminate b^2/a using
// the exponent ratio R/S and test c = (R/S)*(d^2/(4e) + 2*a*d/b).
bool feasible(const Interval& a, const Interval& b, const Interval& c,
              const Interval& d, const Interval& e) {
    I small_num=e.l*b.l*b.l, small_den=a.h*d.h*d.h;
    I large_num=e.h*b.h*b.h, large_den=a.l*d.l*d.l;
    // Find the first power of 10 at least as large as the lower bound.
    I R=1, S=1;
    while (small_num > small_den*R) R*=10;
    if (R==1) while (10*small_num*S <= small_den) S*=10;
    for (; R*large_den <= large_num*S; R*=10) {
        if (4*S*c.h*e.h*b.h < R*d.l*(d.l*b.h+8*e.h*a.l)) continue;
        if (4*S*c.l*e.l*b.l > R*d.h*(d.h*b.l+8*e.l*a.h)) continue;
        return true;
    }
    return false;
}

bool feasible(const Cover& a, const Cover& b, const Cover& c, const Cover& d, const Cover& e) {
    if (!feasible(a.all,b.all,c.all,d.all,e.all)) return false;
    if (a.n+b.n+c.n+d.n+e.n==5) return true;
    for (int i=0; i<a.n; ++i) for (int j=0; j<b.n; ++j)
    for (int k=0; k<c.n; ++k) for (int l=0; l<d.n; ++l)
    for (int m=0; m<e.n; ++m) {
        if (feasible(a.v[i],b.v[j],c.v[k],d.v[l],e.v[m])) return true;
    }
    return false;
}

struct Node {
    int id;
    I b,c;
};

struct Step {
    const Type& p;
    const I& T;
    DigitBounds& bound;
    int width;

    Cover low(const I& b) {
        I b1 = b+width;
        return bound(0,p.before[0],1,125*b*b/T-1,positive_ceil(125*b1*b1,T),1);
    }
    Cover mixed(const I& b, int w, const I& c, const I& denom) {
        return bound(1,p.before[1],p.sb*p.sc,250*b*c/denom,
                     positive_ceil(250*(b+w)*(c+width),denom));
    }
    Cover mid(const I& c) {
        I c1 = c+width;
        return bound(2,p.before[2],1,125*c*c/T,positive_ceil(125*c1*c1,T));
    }
    Cover linear_b(const I& b) {
        return bound(3,p.before[3],p.sb,250*p.A*b,250*p.A*(b+width));
    }
    Cover linear_c(const I& c) {
        return bound(4,p.before[4],p.sc,250*p.A*c,250*p.A*(c+width));
    }
};

// Small odd b are checked directly. Only the normalized interval for
// |c| needs subdivision. cc is the left endpoint at the preceding level.
void small(const vector<Type>& family) {
    int count=0, jobs=0, last_d=0;
    for (int b=1; b<100000; b+=2) {
        I f = end_term(b);
        if (!square_end(f)) continue;
        ++count;
        int B=1;
        while (10*B<=b) B*=10;
        for (const Type& p : family) {
            if (!p.match(b)) continue;
            ++jobs;
            I g = literal(250*p.A*p.sb*b,p.before[2]);
            vector<I> pending{0};
            I T=1;
            for (int d=0; !pending.empty(); ++d,T*=10) {
                require(d < 100);
                last_d=std::max(last_d,d);
                const I unit=100000*T;
                DigitBounds digits{unit,d,{}};
                Step step{p,T,digits,1};
                auto a0=exact_scaled(f*T,I(B)*B), a3=exact_scaled(g*T,B);
                vector<I> next;
                for (const auto& cc : pending) for (int k=0; k<10; ++k) {
                    I c=cc*10+k;
                    if (c==0) continue;
                    auto u=step.mixed(b,0,c,B);
                    if (feasible(a0,u,step.mid(c),a3,step.linear_c(c))) next.push_back(c);
                }
                pending=std::move(next);
            }
        }
    }
    std::cout<<"small "<<count<<" types "<<jobs<<" deepest "<<last_d<<std::endl;
}

void refine(const vector<Type>& family, const Node& node, const I& T, DigitBounds& digits,
            int width, int factor, int radix, vector<Node>& out) {
    auto& p=family[node.id];
    Step step{p,T,digits,width};
    std::array<I,10> y;
    std::array<Cover,10> mid,top;
    int first = digits.d ? 0 : 1;
    for (int j=first; j<radix; ++j) {
        y[j]=factor*node.c+j*width;
        mid[j]=step.mid(y[j]);
        top[j]=step.linear_c(y[j]);
    }
    for (int i=first; i<radix; ++i) {
        I x=factor*node.b+i*width;
        auto a=step.low(x), d=step.linear_b(x);
        for (int j=first; j<radix; ++j) {
            auto b=step.mixed(x,width,y[j],T);
            if (feasible(a,b,mid[j],d,top[j])) out.push_back({node.id,x,y[j]});
        }
    }
}

void verify(int limit) {
    const auto family=types();
    small(family);
    vector<Node> stack;
    for (size_t i=0; i<family.size(); ++i) stack.push_back({int(i),0,0});
    std::uint64_t checked=0;
    I T=1;
    for (int d=0; d<=limit && !stack.empty(); ++d,T*=10) {
        const I unit=100000*T;
        // Split each decade first into halves, then fifths.
        for (int w : {5,1}) {
            if (w==5 && d==0) continue;
            int factor=(d==0 || w==5) ? 10 : 1;
            int radix=(d==0 ? 10 : (w==5 ? 2 : 5));
            checked+=std::uint64_t(stack.size())*(d ? radix*radix : 81);
            require(stack.size() < std::numeric_limits<int>::max());
            vector<Node> next;
#ifdef _OPENMP
#pragma omp parallel
#endif
            {
                vector<Node> local;
                DigitBounds digits{unit,d,{}};
#ifdef _OPENMP
#pragma omp for schedule(dynamic,32)
#endif
                for (int n=0; n<int(stack.size()); ++n) {
                    refine(family,stack[n],T,digits,w,factor,radix,local);
                }
#ifdef _OPENMP
#pragma omp critical
#endif
                next.insert(next.end(),local.begin(),local.end());
            }
            stack=std::move(next);
        }
        if (d>=5) for (const auto& node : stack) {
            if (family[node.id].match(node.b) && square_end(end_term(node.b))) {
                std::cout<<"Unresolved b endpoint "<<node.b<<" at "<<d<<std::endl;
                throw std::runtime_error("Endpoint requires further inspection");
            }
        }
        std::cout<<d<<" "<<stack.size()<<" "<<checked<<std::endl;
    }
    require(stack.empty());
}
}
#ifndef CUBIC_TESTING
int main(int argc, char** argv) {
    try {
        verify(argc>1 ? std::stoi(argv[1]) : 1500);
        std::cout<<"No survivors."<<std::endl;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
#endif
