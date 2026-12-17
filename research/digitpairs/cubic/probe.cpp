// Exercise the interval enclosures with exact, deliberately varied inputs.
#define CUBIC_TESTING
#include "enumerate.cpp"
#include "verify.cpp"

#include <random>

namespace {
std::mt19937_64 rng(20261217);
int random_below(int n) {
    return int(rng()%n);
}

Z ten(int e) {
    require(e>=0);
    Z a;
    mpz_ui_pow_ui(a.get_mpz_t(),10,e);
    return a;
}

Z word_difference(const string& s) {
    Z result=0;
    for (size_t i=1; i<s.size(); ++i) {
        result*=10;
        result+=std::abs(s[i-1]-s[i]);
    }
    return result;
}

void greedy() {
    for (int k=0; k<12000; ++k) {
        int width=random_below(200), a=random_below(1000000-width);
        int p=random_below(10);
        string left=digits(a,6), right=digits(a+width,6);
        Z low=1000000, high=0;
        for (int i=a; i<=a+width; ++i) {
            Z y=word_difference(std::to_string(p)+digits(i,6));
            low=std::min(low,y);
            high=std::max(high,y);
        }
        require(I(extremum(left,right,p,false),10)==low);
        require(I(extremum(left,right,p,true),10)==high);
    }
    std::cout<<"12000 digit intervals agree with direct enumeration."<<std::endl;
}

void known_squares() {
    for (int j=0; j<7000; ++j) {
        I a=1+random_below(100000), b=1+random_below(100000), c=1+random_below(100000);
        // The square is (4*(a + bX + cX^2))^2. Change each degree's
        // decimal scale exactly as in the proposed normalized equations.
        std::array<I,5> f{2*a*a,4*a*b,2*b*b+4*a*c,4*b*c,2*c*c};
        int u=random_below(13), v=random_below(13), w=random_below(13);
        std::array<int,5> shift{2*v,v+w,2*w,u+v,u+w};
        std::array<Cover,5> s;
        std::array<Bands,5> t;
        for (size_t i=0; i<5; ++i) {
            f[i] *= ten(24-shift[i]);
            s[i].add(f[i],f[i]);
            t[i]=Bands(Range(f[i],f[i]));
        }
        require(feasible(s[0],s[1],s[2],s[3],s[4]));
        require(allowed(t[0],t[1],t[2],t[3],t[4]));
        for (int i : {2,4}) {
            auto u1=s;
            auto v1=t;
            u1[i]=Cover();
            u1[i].add(f[i]+1,f[i]+1);
            v1[i]=Bands(Range(f[i]+1,f[i]+1));
            require(!feasible(u1[0],u1[1],u1[2],u1[3],u1[4]));
            require(!allowed(v1[0],v1[1],v1[2],v1[3],v1[4]));
        }
    }
    std::cout<<"7000 synthetic squares retained and 14000 mutations rejected."<<std::endl;
}

bool inside(const Bands& bands, const I& value, const I& denom) {
    for (int i=0; i<bands.count; ++i) {
        const auto& e=bands.piece[i];
        if (e.lo*denom <= value && value <= e.hi*denom) return true;
    }
    return false;
}

bool inside(const Cover& cover, const I& value, const I& denom) {
    for (int i=0; i<cover.n; ++i) {
        const auto& e=cover.v[i];
        if (e.l*denom <= value && value <= e.h*denom) return true;
    }
    return false;
}

// Both ends of a decade, random interiors and deliberate zero tails.
I pick(int exponent, int residue, int sign, int mode, bool odd) {
    I base=ten(exponent);
    I n=base;
    if (mode==1) n=10*base-20;
    if (mode>=2) n+=base*(1+random_below(8900))/1000;
    if (mode==2 && !odd) {
        for (int d=1; d<=9; ++d) if (remainder(sign*base*d,9)==residue) return base*d;
    }
    while (remainder(sign*n,9)!=residue || (odd && n%2==0)) ++n;
    require(n<10*base);
    return n;
}

void one_profile(const Type& p, const I& B, const I& C, int alpha, int beta, int gamma) {
    Shape shape(p.A,p.sb,p.sc,p.rb,p.rc);
    require(shape.accepts(B) && p.match(B));
    require(remainder(p.sc*C,9)==p.rc);
    const std::array<int,5> leads{shape.p0,shape.p1,shape.p2,shape.p3,shape.p4};
    require(p.before==leads);
    I a=p.A*ten(alpha), b=p.sb*B, c=p.sc*C;
    std::array<I,5> n{125*(b*b-9),250*b*c,125*c*c,250*a*b,250*a*c};
    std::array<I,5> F;
    for (int i=0; i<5; ++i) {
        int r=i ? leads[i-1] : 0;
        require(preceding(n[i],r)==leads[i]);
        F[i]=edge(n[i],r);
        require(literal(n[i],r)==F[i]);
        require(abs(n[i])<=F[i] && edge(10*n[i],r)==10*F[i]);
    }
    F[0]=constant(b);
    require(F[0]==end_term(b));
    I X=ten(2*std::max({alpha,beta,gamma})+12);
    I y=a*X*X*X+c*X+b;
    require((y*y-9)%72==0);
    I m=(y*y-9)/72, z=0;
    for (int i=4; i>=0; --i) z=z*X+F[i];
    require(10000*(8*word_difference(m.get_str())+1)==8*z);
    const std::array<I,5> denominator{
        ten(2*beta),ten(beta+gamma),ten(2*gamma),ten(alpha+beta),ten(alpha+gamma)};
    // Include extra precision beyond gamma, so the right repeating
    // digit, both possible carry directions, and short suffixes occur.
    for (int d : {0,1,2,5,beta,beta+3}) {
        I T=ten(d), unit=100000*T;
        Level L(d,T);
        Profile prof{shape,L};
        DigitBounds db{unit,d,{}};
        I x=B*T/ten(beta), y0=C*T/ten(gamma);
        auto check=[&](int i, const Bands&first_bound, const Cover&second_bound) {
            I t=F[i]*T;
            require(inside(first_bound,t,denominator[i]));
            require(inside(second_bound,t,denominator[i]));
        };
        Step sp{p,T,db,1};
        check(2,prof.second(y0),sp.mid(y0));
        check(4,prof.fourth(y0),sp.linear_c(y0));
        I scale=ten(beta);
        check(1,L.read(shape.p1,250*B*y0/scale,positive_ceil(250*B*(y0+1),scale),p.sb*p.sc),
              sp.mixed(B,0,y0,scale));
        I head=edge(250*p.A*b,shape.p2);
        check(3,rational(T*head,scale),exact_scaled(T*head,scale));
        check(0,rational(T*F[0],scale*scale),exact_scaled(T*F[0],scale*scale));
        if (beta<5 || d>beta) continue;
        check(0,prof.zeroth(x),sp.low(x));
        check(1,prof.first(x,y0),sp.mixed(x,1,y0,T));
        check(3,prof.third(x),sp.linear_b(x));
        if (d==0) continue;
        I l=x-x%5, v=y0-y0%5;
        Step wide{p,T,db,5};
        require(inside(wide.low(l),T*F[0],denominator[0]));
        require(inside(wide.mixed(l,5,v,T),T*F[1],denominator[1]));
        require(inside(wide.mid(v),T*F[2],denominator[2]));
        require(inside(wide.linear_b(l),T*F[3],denominator[3]));
        require(inside(wide.linear_c(v),T*F[4],denominator[4]));
    }
}

void profiles() {
    int count=0;
    for (const auto& p : types()) {
        for (int beta : {2,4,5,6,9,13,19,30}) {
            for (int mode=0; mode<4; ++mode) {
                int alpha = random_below(12), gamma = 2+random_below(20);
                I B=pick(beta,p.rb,p.sb,mode,true);
                I C=pick(gamma,p.rc,p.sc,mode,false);
                one_profile(p,B,C,alpha,beta,gamma);
                ++count;
            }
        }
        for (int B=1; B<100; B+=2) {
            if (!p.match(B)) continue;
            for (int C=1; C<=15; ++C) if (remainder(p.sc*C,9)==p.rc) {
                one_profile(p,B,C,random_below(5),B<10 ? 0 : 1,C<10 ? 0 : 1);
                ++count;
            }
        }
    }
    std::cout<<count<<" profiles agree with decimal inputs and all interval bounds."<<std::endl;
}

} // namespace

int main() {
    (void)search;
    (void)verify;
    greedy();
    known_squares();
    profiles();
}
