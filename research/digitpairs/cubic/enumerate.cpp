// Integer interval search for a cubic triangular index with a repeated leading digit.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstddef>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include <gmpxx.h>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {
using Z = mpz_class;
using std::string;
using std::vector;

// The signed digit differences telescope. Their absolute differences
// written as a decimal word are the contribution to the output.
int rep(int n, int sign) {
    int p = (n % 9 + 9) % 9;
    return p == 0 && sign < 0 ? 9 : p;
}

int mod(const Z& n, int m) {
    return static_cast<int>(mpz_fdiv_ui(n.get_mpz_t(), m));
}

Z edge(const Z& n, int r) {
    int p = rep(r - mod(n, 9), sgn(n));
    Z carry = (p + n - r) / 9;
    Z weight = 1, result = 0;
    while (carry != 0) {
        carry += p;
        int a = mod(carry, 10);
        carry = (carry - a) / 10;
        result += weight * std::abs(a - r);
        weight *= 10;
        r = a;
    }
    return result + weight * std::abs(p - r);
}

// The constant coefficient of 10^4 (8D+1) divided by 8.
Z constant(const Z& b) {
    Z y = edge(125 * (b*b - 9), 0);
    return 1250 + 10000 * (y / 10000);
}

bool square(const Z& n) {
    return mpz_perfect_square_p(n.get_mpz_t()) != 0;
}

struct Range {
    Z lo, hi;
    Range() = default;
    Range(Z l, Z h) : lo(std::move(l)), hi(std::move(h)) {
        assert(lo > 0 && lo <= hi);
    }
};

struct Bands {
    Range span;
    // One or two subintervals. They exclude a gap at a decimal carry.
    Range piece[2];
    int count;
    Bands() : count(0) {}
    explicit Bands(Range r) : span(r), piece{std::move(r), Range()}, count(1) {}
};

// Lexicographically minimize or maximize the string of differences
// along digit strings in [a,b], with preceding digit p. At a tie for
// the largest digit, both continuations must be tested.
string extremum(const string& a, const string& b, int p, bool largest,
                size_t pos = 0, bool left = true, bool right = true) {
    string s;
    s.reserve(a.size() - pos);
    for (; pos < a.size(); ++pos) {
        if (!left && !right) {
            size_t n = a.size() - pos;
            if (!largest) return s + string(n, '0');
            s += static_cast<char>('0' + std::max(p, 9-p));
            return s + string(n-1, '9');
        }
        int u = left ? a[pos] - '0' : 0;
        int v = right ? b[pos] - '0' : 9;
        int x;
        if (u == v) x = u;
        else if (!largest) x = std::clamp(p, u, v);
        else if (std::abs(u-p) == std::abs(v-p)) {
            s += static_cast<char>('0' + std::abs(u-p));
            string s1 = extremum(a, b, u, true, pos+1, left, false);
            string s2 = extremum(a, b, v, true, pos+1, false, right);
            return s + std::max(s1, s2);
        } else x = std::abs(u-p) > std::abs(v-p) ? u : v;
        s += static_cast<char>('0' + std::abs(x-p));
        left &= x == u;
        right &= x == v;
        p = x;
    }
    return s;
}

string digits(const Z& n, size_t length) {
    string s = n.get_str();
    assert(n >= 0 && s.size() <= length);
    return string(length - s.size(), '0') + s;
}

struct Level {
    int depth;
    Z scale;
    Z top;
    Level(int d, const Z& t) : depth(d), scale(t), top(100000*t) {}
    Bands read(int p, const Z& low, const Z& high, int sign = 1, int slack = 0) const {
        assert(0 < low && low <= high && high < top);
        Z u = p*top;
        Z v = u;
        if (sign > 0) { u += low; v += high; }
        else { u -= high; v -= low; }
        assert(u > 0 && v < 9*top);
        string a = digits((u-1)/9, depth+5);
        string b = digits(v/9, depth+5);
        Bands result;
        auto add = [&](const string& start, const string& end) {
            Z m = 10 * Z(extremum(start, end, p, false), 10);
            Z n = 10 * Z(extremum(start, end, p, true), 10) + 10;
            // A subinterval can contain complete strings slightly outside
            // the input interval. Use the signed bound only when needed.
            if (n < low) return;
            result.piece[result.count++] = Range(std::max(m, low)-slack, n+slack);
        };
        size_t k = 0;
        while (k < a.size() && a[k] == b[k]) ++k;
        if (k < a.size() && b[k]-a[k] == 1) {
            size_t n = a.size()-k-1;
            add(a, a.substr(0,k+1)+string(n,'9'));
            add(b.substr(0,k+1)+string(n,'0'), b);
        } else add(a,b);
        assert(result.count);
        result.span = result.piece[0];
        if (result.count == 2) {
            result.span.lo = std::min(result.span.lo, result.piece[1].lo);
            result.span.hi = std::max(result.span.hi, result.piece[1].hi);
        }
        return result;
    }
};

// Return whether a power of ten belongs to [a/b, c/d].
// All four arguments are strictly positive.
bool possible_ratio(Z a, Z b, Z c, Z d) {
    if (a > b) {
        do {
            b *= 10;
            d *= 10;
        } while (b < a);
    } else {
        while (10*a <= b) {
            a *= 10;
            c *= 10;
        }
    }
    return c >= d;
}

bool spacing(const Range& a, const Range& b, const Range& d, const Range& e) {
    return possible_ratio(e.lo*b.lo*b.lo, d.hi*d.hi*a.hi, e.hi*b.hi*b.hi, d.lo*d.lo*a.lo);
}

// If the output polynomial is a square, the middle coefficient c
// equals b^2/(4a) + 2eb/d. Each summand has known monotonicity.
bool middle(const Range& a, const Range& b, const Range& c,
            const Range& d, const Range& e) {
    if ((4*a.hi*c.hi - b.lo*b.lo)*d.hi < 8*a.hi*e.lo*b.lo) return false;
    if ((4*a.lo*c.lo - b.hi*b.hi)*d.lo > 8*a.lo*e.hi*b.hi) return false;
    return true;
}

bool allowed(const Bands& a, const Bands& b, const Bands& c, const Bands& d, const Bands& e) {
    if (!spacing(a.span, b.span, d.span, e.span) ||
        !middle(a.span, b.span, c.span, d.span, e.span)) return false;
    if (a.count+b.count+c.count+d.count+e.count == 5) return true;
    for (int i=0; i<a.count; ++i)
    for (int j=0; j<b.count; ++j)
    for (int k=0; k<d.count; ++k)
    for (int l=0; l<e.count; ++l) {
        if (!spacing(a.piece[i], b.piece[j], d.piece[k], e.piece[l])) continue;
        for (int m=0; m<c.count; ++m)
            if (middle(a.piece[i], b.piece[j], c.piece[m], d.piece[k], e.piece[l])) return true;
    }
    return false;
}

struct Shape {
    int a, s, t, br, cr;
    int p4, p3, p2, p1, p0;
    Shape(int A, int S, int T, int B, int C)
        : a(A), s(S), t(T), br(B), cr(C) {
        assert((a+br+cr)%3 == 0);
        p4 = 125*a*a%9;
        p3 = rep(p4 + 250*a*cr, s);
        p2 = rep(p3 + 250*a*br, 1);
        p1 = rep(p2 + 125*cr*cr, s*t);
        p0 = rep(p1 + 250*br*cr, 1);
        assert((p0 + 125*br*br)%9 == 0);
    }
    bool accepts(const Z& b) const {
        return mod(b, 2) && mod(b*s, 9) == br;
    }
};

struct Box {
    int shape;
    Z b, c;
};

struct Profile {
    const Shape& p;
    const Level& L;
    Bands fourth(const Z& c) const {
        return L.read(p.p4, 250*p.a*c, 250*p.a*(c+1), p.t);
    }
    Bands third(const Z& b) const {
        return L.read(p.p3, 250*p.a*b, 250*p.a*(b+1), p.s);
    }
    Bands second(const Z& c) const {
        return L.read(p.p2, 125*c*c / L.scale, (125*(c+1)*(c+1)+L.scale-1)/L.scale);
    }
    Bands first(const Z& b, const Z& c) const {
        return L.read(p.p1, 250*b*c / L.scale,
                      (250*(b+1)*(c+1)+L.scale-1)/L.scale, p.s*p.t);
    }
    Bands zeroth(const Z& b) const {
        return L.read(p.p0, 125*b*b / L.scale - 1,
                      (125*(b+1)*(b+1)+L.scale-1)/L.scale, 1, 1);
    }
};

vector<Shape> patterns() {
    vector<Shape> patterns;
    for (int a : {2,4,8}) for (int s : {1,-1}) for (int t : {1,-1})
    for (int b=0;b<9;++b) for (int c=0;c<9;++c)
        if ((a+b+c)%3 == 0) patterns.emplace_back(a,s,t,b,c);
    return patterns;
}

// Integer b is fixed. The leading digits of c after normalization
// still vary, and its exponent is unrestricted.
Bands rational(const Z& x, const Z& q) {
    return Bands(Range(x / q, (x+q-1) / q));
}

vector<Z> fixed_step(const Shape& p, const Z& b, const Z& base, const Z& constant_term,
                     const vector<Z>& current, int d, const Z& ten) {
    Level L(d,ten);
    Profile f{p,L};
    const Bands d0 = rational(ten*constant_term, base*base);
    const Bands d3 = rational(ten*edge(250*p.a*p.s*b,p.p2), base);
    vector<Z> next;
    for (const Z& parent : current) for (int i=d ? 0 : 1; i<10; ++i) {
        Z c = 10*parent+i;
        const auto d1 = L.read(p.p1, 250*b*c / base, (250*b*(c+1)+base-1)/base, p.s*p.t);
        if (allowed(d0,d1,f.second(c),d3,f.fourth(c))) next.push_back(std::move(c));
    }
    return next;
}

bool short_cases(const vector<Shape>& shapes) {
    int count=0, pairs=0, steps=0;
    Z T=1;
    for (int k=1;k<100000;k+=2) {
        if (k>=T*10) T*=10;
        Z d0 = constant(k);
        if (!square(8*d0)) continue;
        ++count;
        for (int j=0;j<(int)shapes.size();++j) {
            const Shape& p=shapes[j];
            if (!p.accepts(k)) continue;
            ++pairs;
            vector<Z> current{0};
            Z scale=1;
            for (int d=0;!current.empty();++d,scale*=10) {
                if (d>100) {
                    std::cout<<"short survivor "<<j<<" "<<k<<" "<<current.size()
                             <<" "<<current.front()<<std::endl;
                    return false;
                }
                steps=std::max(steps,d+1);
                current=fixed_step(p,k,T,d0,current,d,scale);
            }
        }
    }
    std::cout<<"short "<<count<<" "<<pairs<<" "<<steps<<std::endl;
    return true;
}

void split(const vector<Shape>& shapes, const Box& parent, const Level& L,
           vector<Box>& out) {
    const Shape& p = shapes[parent.shape];
    Profile f{p,L};
    int start = L.depth ? 0 : 1;
    std::array<Bands,10> d2,d4;
    std::array<Z,10> C;
    for (int j=start;j<10;++j) {
        C[j] = 10*parent.c+j;
        d2[j] = f.second(C[j]);
        d4[j] = f.fourth(C[j]);
    }
    for (int i=start;i<10;++i) {
        Z b = 10*parent.b+i;
        Bands d0=f.zeroth(b),d3=f.third(b);
        for (int j=start;j<10;++j) {
            Bands d1=f.first(b,C[j]);
            if (allowed(d0,d1,d2[j],d3,d4[j]))
                out.push_back({parent.shape,b,C[j]});
        }
    }
}

bool search(int limit) {
    const auto shapes = patterns();
    if (!short_cases(shapes)) return false;
    vector<Box> boxes;
    for (int j=0;j<(int)shapes.size();++j) boxes.push_back({j,0,0});
    Z scale = 1;
    unsigned long long checked = 0;
    for (int d=0; d<=limit && !boxes.empty(); ++d, scale*=10) {
        Level L(d,scale);
        int n=1;
#ifdef _OPENMP
        n=omp_get_max_threads();
#endif
        vector<vector<Box>> slots(n);
        checked += boxes.size()*(d ? 100 : 81);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic,8)
#endif
        for (int i=0; i<(int)boxes.size(); ++i) {
            int id=0;
#ifdef _OPENMP
            id=omp_get_thread_num();
#endif
            split(shapes,boxes[i],L,slots[id]);
        }
        boxes.clear();
        for (const auto &s : slots) boxes.insert(boxes.end(),s.begin(),s.end());
        long count=0;
        std::map<int,int> hist;
        for (const auto& x : boxes) {
            const auto& p=shapes[x.shape];
            ++hist[x.shape];
            if (d >= 5 && p.accepts(x.b) && square(8*constant(x.b))) {
                std::cout<<"unresolved endpoint "<<d<<" "<<x.shape<<" "<<x.b<<" "<<x.c<<std::endl;
                ++count;
            }
        }
        std::cout<<d<<" "<<boxes.size()<<" "<<hist.size()<<" "<<count<<" "<<checked;
        if (hist.size()<=10) for (auto [j,k] : hist) std::cout<<" "<<j<<"="<<k;
        std::cout<<std::endl;
        if (count) return false;
    }
    return boxes.empty();
}
}

#ifndef CUBIC_TESTING
int main(int argc, char** argv) {
    if (!search(argc>1 ? std::atoi(argv[1]) : 1500)) {
        std::cerr<<"There are unresolved boxes."<<std::endl;
        return 1;
    }
    std::cout<<"All boxes eliminated."<<std::endl;
}
#endif
