// Independent verifier for the (5,9) sign calculation.
// Compile with -std=c++20 -O3 -ftrapv or use the supplied verify_signs.py.
// This file does not include any search code.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = int64_t;
using Wide = __int128_t;
using Vec = array<Z,3>;
using Mat = array<Vec,3>;

namespace {
int q, step_id;
void require(bool ok, const char* why) {
    if (!ok) throw runtime_error("q=" + to_string(q) + " step=" +
                                 to_string(step_id) + " " + why);
}

Z mod(Z x, Z m) { Z t=x%m; return t<0 ? t+m : t; }
int get(istream &f, int lo, int hi) {
    int v;
    require(bool(f >> v) && lo <= v && v <= hi, "missing or invalid number");
    return v;
}
void finish(istream &f) {
    f >> ws;
    require(f.eof() && !f.bad(), "unexpected data at end");
}
Vec neg(Vec a) { return {-a[0],-a[1],-a[2]}; }
Z dot(Vec a, Vec b) { return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]; }
Vec cross(Vec a, Vec b) {
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
Z content(Vec a) { return gcd(a[2],gcd(a[0],a[1])); }
Z norm(Vec a) { return 21*a[0]*a[0]+35*a[1]*a[1]+15*a[2]*a[2]; }
Mat times(const Mat &a, const Mat &b) {
    Mat r{};
    for (int i=0;i<3;i++)
        for (int j=0;j<3;j++)
            for (int k=0;k<3;k++) r[i][j]+=a[i][k]*b[k][j];
    return r;
}

struct Isometry {
    Z d;
    Mat m;
    explicit Isometry(istream &f) {
        d=get(f,1,q);
        require(q%d==0,"denominator does not divide the modulus");
        for (auto &v:m) for (auto &x:v) x=get(f,-2*d,2*d);
        constexpr Vec w{21,35,15};
        for (int i=0;i<3;i++) for (int j=0;j<3;j++) {
            Z x=0;
            for (int k=0;k<3;k++) x+=w[k]*m[k][i]*m[k][j];
            require(x==(i==j ? d*d*w[i] : 0),"wrong Gram matrix");
        }
    }
    // For search rules the row signs are implicit. In a cycle they are explicit.
    Mat apply(const Mat &a, bool implicit) {
        Mat b=times(m,a);
        const Vec period{2,6,14};
        for (int i=0;i<3;i++) {
            for (auto &x:b[i]) {
                require(x%d==0,"nonintegral action");
                x/=d;
            }
            auto matches = [&] {
                for (int j=0;j<3;j++) if ((b[i][j]-a[i][j])%period[i]) return false;
                return true;
            };
            if (!matches() && implicit && i) {
                m[i]=neg(m[i]);
                b[i]=neg(b[i]);
            }
            require(matches(),"wrong orientation");
        }
        return b;
    }
};

// A spherical polygon is recorded by the rays through its corners, in
// positive cyclic order. 'next' is the inward normal to the outgoing edge.
// For adjacent inward normals a,b the corner is a x b, up to positive scale.
// All the normals have magnitude <= 2*q in each coordinate.
struct Corner { Vec ray, next; };
using Polygon = vector<Corner>;
struct Pair { Vec v,w; };
using Clauses = vector<Pair>;
constexpr int both=3;
int signs(const Polygon &s, Vec a) {
    int m=0;
    for (auto &v:s) {
        Z x=dot(a,v.ray);
        m |= int(x>0)+2*int(x<0);
        if (m==both) break;
    }
    require(m!=0,"zero normal or flat cone");
    return m;
}
Polygon cut(const Polygon &s, Vec h) {
    // The caller has already checked for rays of both strict signs.
    Polygon t;
    t.reserve(s.size()+1);
    Z a=dot(h,s[0].ray);
    for (size_t i=0; i<s.size(); i++) {
        const auto &v=s[i];
        Z b=dot(h,s[i+1==s.size()?0:i+1].ray);
        if (a>0) {
            t.push_back(v);
            if (b<0) t.push_back({cross(v.next,h),h});
        } else if (a<0) {
            if (b>0) t.push_back({cross(h,v.next),v.next});
        } else {
            require(b!=0,"overlapping edges");
            t.push_back({v.ray,b<0 ? h : v.next});
        }
        a=b;
    }
    require(t.size()>=3,"degenerate clipping result");
    return t;
}

// Is there a direction in the interior satisfying, for each i,
// (v_i . x > 0 OR w_i . x > 0)? These are open conditions. We can choose
// a witness off every dividing plane, so full-dimensional pieces suffice.
bool feasible(Polygon s, const Clauses &c, size_t start) {
    for (size_t i=start;i<c.size();i++) {
        Vec v=c[i].v,w=c[i].w;
        int a=signs(s,v);
        if (a==1) continue;
        int b=signs(s,w);
        if (b==1) continue;
        if (a==2 && b==2) return false;
        if (a==both && b==both) {
            if (feasible(cut(s,v),c,i+1)) return true;
            s=cut(s,neg(v));
            b=signs(s,w);
            if (b==2) return false;
            if (b==both) s=cut(s,w);
        } else s=cut(s,a==2 ? w : v);
    }
    return true;
}
bool excludes(const Clauses &c) {
    for (int x:{-1,1}) for (int y:{-1,1}) for (int z:{-1,1}) {
        Vec a{x,0,0}, b{0,y,0}, e{0,0,z};
        if (x*y*z<0) swap(a,b);
        if (feasible({{a,e},{b,a},{e,b}},c,0)) return false;
    }
    return true;
}

Z bezout(Z a, Z b, Z &x, Z &y) {
    if (!b) { x=1; y=0; return a; }
    Z g=bezout(b,a%b,y,x);
    y-=a/b*x;
    return g;
}
vector<int> inverse;
vector<char> alive;
int index_of(int i,int j) {
    require(i>=0 && i<q && i%4==2 && j>=0 && j<q && j%2==1, "bad cell");
    return (i/4)*(q/2)+j/2;
}
int normal(int i,int j) {
    require(i%2==0 && j%2==1, "invalid parity");
    if (i%4==2) return index_of(i,j);
    Z x=1-5*i, y=6*i-1;
    Z u=inverse[mod(-6*x+5*y,q)];
    require(u,"nonunit after reflection");
    return index_of(mod((y-x)*u,q),mod(j*u,q));
}
Mat basis(int s) {
    Z i=4*(s/(q/2))+2, j=2*(s%(q/2))+1;
    return Mat{{{1-5*i,-5*q,0},{6*i-1,6*q,0},{j,0,q}}};
}

int64_t projected;
void project(const Mat &b, int ti=-1, int tj=-1) {
    Vec H{},U{},W=b[2];
    for (int k=0;k<3;k++) {
        H[k]=6*b[0][k]+5*b[1][k];
        U[k]=b[0][k]+b[1][k];
    }
    Z inv=inverse[mod(H[0],q)];
    require(inv,"bad image chart");
    Z u=mod(U[0]*inv,q), w=mod(W[0]*inv,q);
    Z a=mod(U[1]-u*H[1],q), c=mod(W[1]-w*H[1],q);
    Z e=mod(U[2]-u*H[2],q), f=mod(W[2]-w*H[2],q);
    // The image slopes are in (u,w) + <(a,c),(e,f)> modulo q.
    // Find positive m,k and r so m A = 0 and k B = r A.
    // We verify the relations themselves, so minimality does not matter.
    Z x,y,s,t;
    Z g=bezout(bezout(a,c,x,y),q,s,t);
    x*=s; y*=s;
    Z v=mod(x*e+y*f,q);
    Z h=q*g;
    Z m=q/g;
    Z k=lcm(g/gcd(g,v),lcm(h/gcd(h,v*a-g*e),h/gcd(h,v*c-g*f)));
    Z r=k*v/g;
    require(m>0 && 0<k && k<=q && m*a%q==0 && m*c%q==0 &&
            (k*e-r*a)%q==0 && (k*f-r*c)%q==0, "incomplete projection");
    projected+=m*k;
    for (int j=0;j<k;j++) {
        int i0=u, j0=w;
        for (int i=0;i<m;i++) {
            if (alive[normal(i0,j0)]) {
                require(ti==i0 && tj==j0, "image can reach a live cell");
            }
            i0+=a; if (i0>=q) i0-=q;
            j0+=c; if (j0>=q) j0-=q;
        }
        u=(u+e)%q;
        w=(w+f)%q;
    }
}

// At each refinement, only children of living cells can be inhabited.
void stage(int modulus, const string &prefix) {
    int last=q;
    q=modulus;
    step_id=0;
    require(q%60==0 && q<=14400 && (!last || q%last==0), "invalid refinement");
    vector<char> fresh(q*q/8,1);
    if (last) for (int t=0;t<int(fresh.size());t++) {
        int i=(4*(t/(q/2))+2)%last, j=(2*(t%(q/2))+1)%last;
        fresh[t]=alive[(i/4)*(last/2)+j/2];
    }
    alive.swap(fresh);
    inverse.assign(q,0);
    for (int i=1;i<q;i++) {
        Z a,b;
        if (bezout(i,q,a,b)==1) {
            inverse[i]=mod(a,q);
            require(i*inverse[i]%q==1,"wrong inverse");
        }
    }
    ifstream in(prefix+to_string(q)+".txt");
    get(in,q,q);
    int size=get(in,1,100000);
    vector<Isometry> moves;
    for (int i=0;i<size;i++) moves.emplace_back(in);
    int geometric=0, transfers=0;
    projected=0;
    Clauses c;
    for (;;) {
        int id=get(in,-1,int(alive.size())-1);
        if (id<0) break;
        step_id++;
        require(alive[id],"cell is no longer live");
        Mat a=basis(id);
        int k=get(in,0,size-1);
        if (k) {
            Isometry m=moves[k];
            project(m.apply(a,true));
            transfers++;
        } else {
            c.clear();
            int count=get(in,1,200);
            for (int s=0;s<count;s++) {
                Isometry m=moves[get(in,0,size-1)];
                m.apply(a,true);
                c.push_back({m.m[1],m.m[2]});
            }
            require(excludes(c),"open direction survives");
            geometric++;
        }
        alive[id]=0;
    }
    finish(in);
    cout << q << " geometry " << geometric << " transfers " << transfers
         << " projections " << projected << " remaining "
         << count(alive.begin(),alive.end(),1) << endl;
}

// A cycle has at most two edges. Its (unreduced) denominator is at most
// q^2. Products of two entries are safe in 64 bits. Use 128 for the
// determinant. The primitive axes and optional witnesses are checked
// against an explicit small bound before evaluating their norms.
set<Z> fixed_norms, eligible;
void fixed(const Mat &p, Z d, istream &in) {
    require((p[0][0]+p[1][1]+p[2][2])%d!=0, "integral trace");
    Vec u=cross(p[0],p[1]);
    Wide volume=0;
    for (int k=0;k<3;k++) volume+=Wide(u[k])*p[2][k];
    require(volume==Wide(d)*d*d, "reflected product");
    Mat h=p;
    for (int i=0;i<3;i++) h[i][i]-=d;
    Vec a{};
    for (int i=0;i<3 && a==Vec{};i++) a=cross(h[i],h[(i+1)%3]);
    Z g=content(a);
    require(g>0,"rank below two");
    for (Z &x:a) {
        x/=g;
        require(-5000<=x && x<=5000, "unusually large axis");
    }
    for (auto row:h) require(dot(row,a)==0,"not a fixed axis");
    Z n=norm(a);
    fixed_norms.insert(n);
    if (n%840==599) {
        eligible.insert(n);
        Vec w;
        for (auto &x:w) x=get(in,-5000,5000);
        require(norm(w)==n && content(w)==1 && mod(w[0],2)==1 &&
                mod(w[1],6)==1 && mod(w[2],14)==5 &&
                w[1]<=1 && w[2]<=5, "exceptional norm lacks a valid witness");
    }
}

int read_cell(istream &f) {
    int i=get(f,0,q-1), j=get(f,0,q-1);
    return index_of(i,j);
}
void endgame(string path) {
    ifstream in(path);
    int cycles=get(in,0,10000);
    int two=0;
    for (int i=0;i<cycles;i++) {
        step_id++;
        int n=get(in,1,2);
        if (n==2) two++;
        Mat p{{{1,0,0},{0,1,0},{0,0,1}}};
        Z d=1;
        int start=-1, next=-1;
        for (int j=0;j<n;j++) {
            int id=read_cell(in);
            if (!j) start=id;
            else require(id==next,"broken path");
            require(alive[id],"obsolete cycle");
            int a=get(in,0,q-1), b=get(in,0,q-1);
            next=index_of(a,b);
            Isometry m(in);
            project(m.apply(basis(id),false),a,b);
            p=times(m.m,p);
            d*=m.d;
        }
        require(next==start,"open cycle");
        fixed(p,d,in);
        alive[start]=0;
    }
    int n=get(in,0,int(alive.size()));
    for (int i=0;i<n;i++) {
        step_id++;
        int id=read_cell(in);
        require(alive[id],"obsolete tail");
        Isometry m(in);
        project(m.apply(basis(id),false));
        alive[id]=0;
    }
    finish(in);
    require(count(alive.begin(),alive.end(),1)==0,"incomplete proof");
    cout << cycles << " cycles (" << two << " of length two), "
         << fixed_norms.size() << " distinct axis norms, "
         << eligible.size() << " eligible norms, " << n << " tails" << endl;
    cout << "All cells checked." << endl;
}
}

int main(int argc, char **argv) {
    try {
        if (argc!=3) throw runtime_error("usage: check TRACE_PREFIX CYCLES_FILE");
        for (int modulus:{60,120,240,720,1440,7200,14400}) stage(modulus,argv[1]);
        endgame(argv[2]);
        return 0;
    } catch (const exception &e) {
        cerr << "Rejected: " << e.what() << endl;
        return 1;
    }
}
