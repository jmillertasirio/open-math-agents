// Trace generator for the (7,5,9) sign theorem.
// Run check.cpp on the resulting files. Correctness depends only on the checker.
// Search order is deterministic. We cache two of the three prime factors and
// keep one live image per candidate rule. A dead image wakes just its watchers.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <tuple>
#include <vector>
using namespace std;
using I=long long;
using J=__int128;
constexpr I limit=1LL<<49;
I rem(I a,I b){return (a%b+b)%b;}
I gcd3(I a,I b,I c){return gcd(a,gcd(b,c));}
J gcd128(J a,J b){if(a<0)a=-a;if(b<0)b=-b;while(b){J c=a%b;a=b;b=c;}return a;}
I narrow(J a){assert(-limit<a&&a<limit);return I(a);}
struct V {
    I x,y,z;
    bool operator==(const V&a)const{return x==a.x&&y==a.y&&z==a.z;}
    bool operator!=(const V&a)const{return !(*this==a);}
    bool operator<(const V&a)const{return tie(x,y,z)<tie(a.x,a.y,a.z);}
    V operator-()const{return {-x,-y,-z};}
    V operator+(V a)const{return {x+a.x,y+a.y,z+a.z};}
    V operator-(V a)const{return {x-a.x,y-a.y,z-a.z};}
    V operator*(I a)const{return {x*a,y*a,z*a};}
    V operator/(I a)const{return {x/a,y/a,z/a};}
    bool div(I a)const{return x%a==0&&y%a==0&&z%a==0;}
    V sign()const{return *this< -*this?-*this:*this;}
    V norm()const{I t=gcd3(x,y,z);return t>1?*this/t:*this;}
    I absmax()const{return max({abs(x),abs(y),abs(z)});}
    J dot(V a)const{return J(x)*a.x+J(y)*a.y+J(z)*a.z;}
    bool zero()const{return !(x||y||z);}
};
V mix(V a,J A,V b,J B){
    J x=A*a.x+B*b.x,y=A*a.y+B*b.y,z=A*a.z+B*b.z;
    J d=gcd128(x,gcd128(y,z));
    assert(d);
    return {narrow(x/d),narrow(y/d),narrow(z/d)};
}
ostream&operator<<(ostream&o,V a){return o<<'('<<a.x<<','<<a.y<<','<<a.z<<')';}
const V X{1,0,0},Y{0,1,0},Z{0,0,1},ZERO{};
struct M {
    V u,v,w;
    bool operator==(const M&a)const{return u==a.u&&v==a.v&&w==a.w;}
    bool operator<(const M&a)const{return tie(u,v,w)<tie(a.u,a.v,a.w);}
};
ostream&operator<<(ostream&o,M m){return o<<m.u<<m.v<<m.w;}
struct Lattice {
    int a,b,d;
    M mat()const{return {{1-5*a,-5*b,0},{6*a-1,6*b,0},{d,0,b}};}
    V normalize(V t)const{
        return {6*b*t.x+(1-6*a)*t.y-6*d*t.z,5*b*t.x+(1-5*a)*t.y-5*d*t.z,t.z};
    }
};
int Q;
vector<int>inv;
struct Pair{V v,w;};
struct Rule{M N;int d;};
vector<Rule> rules;
using Point=pair<int,int>;
vector<V> cols(int p,I D){
    vector<V> L;
    I n=p*D*D;
    for(I i=0;21*i*i<=n;++i){
        for(I j=0;21*i*i+35*j*j<=n;++j){
            I r=n-21*i*i-35*j*j;
            I k=sqrt(r/15);
            if(k*k*15!=r)continue;
            for(I y:{j,-j}){
                if((!j||!i)&&y<0)continue;
                L.push_back({i,y,k});if(k&&(i||j))L.push_back({i,y,-k});
                if(!j)break;
            }
        }
    }
    return L;
}
J dotw(V x,V y){return J(21)*x.x*y.x+J(35)*x.y*y.y+J(15)*x.z*y.z;}
V crossw(V x,V y){return {5*(x.y*y.z-x.z*y.y),3*(x.z*y.x-x.x*y.z),7*(x.x*y.y-x.y*y.x)};}
map<int,vector<M>>database;
vector<M> alle(int d){
    set<M>S;
    auto U=cols(21,d);
    auto V0=cols(35,d);
    for(V x:U)for(V y:V0){
        if(dotw(x,y))continue;
        V w=crossw(x,y);
        if(!w.div(7*d))continue;
        w=w/(7*d);
        assert(dotw(w,w)==15LL*d*d);
        if(gcd(gcd3(x.x,x.y,x.z),gcd(gcd3(y.x,y.y,y.z),gcd(d,gcd3(w.x,w.y,w.z))))>1)continue;
        for(int a:{1,-1})for(int b:{1,-1}){
            M A{V{x.x,a*y.x,b*w.x}.sign(),V{x.y,a*y.y,b*w.y}.sign(),V{x.z,a*y.z,b*w.z}.sign()};
            S.insert(A);
        }
    }
    return {S.begin(),S.end()};
}
void init(int q){
    Q=q;inv.assign(q,0);
    for(int i=1;i<q;++i)for(int j=1;j<q;++j)if(i*j%q==1)inv[i]=j;
    rules.clear();
    for(int d=1;d<=q;d++)if(q%d==0){
        if(!database.count(d))database[d]=alle(d);
        for(auto N:database[d]){
            if(((6*N.u.y-5*N.u.x)*(q/d))%2||(N.u.z*(q/d))%2)continue;
            if(((6*N.v.y-5*N.v.x)*(q/d))%6||(N.v.z*(q/d))%6)continue;
            if(((6*N.w.y-5*N.w.x)*(q/d))%2||(N.w.z*(q/d))%2)continue;
            rules.push_back({N,d});
        }
    }
    cerr<<"Q "<<Q<<" rules "<<rules.size()<<endl;
}
V act(V a,M A){return A.u*a.x+A.v*a.y+A.w*a.z;}
using Ray=V;
using Cone=vector<Ray>;
bool cut(Cone&R,V h){
    if(R.empty())return false;
    bool has=false,neg=false;
    for(V x:R){
        J a=h.dot(x);
        if(a>=0)has=true;else neg=true;
    }
    if(!has)return false;
    if(!neg)return true;
    Cone S;
    Ray prev=R.back();
    J z=h.dot(prev);
    for(V t:R){
        J y=h.dot(t);
        if(y>0&&z<0)S.push_back(mix(prev,y,t,-z));
        if(y<0&&z>0)S.push_back(mix(prev,-y,t,z));
        if(y>=0)S.push_back(t);
        prev=t;z=y;
    }
    if(S.size()==2&&S[0]==S[1])S.pop_back();
    R=move(S);
    return !R.empty();
}
bool possible(const Cone&R,V a){
    for(V x:R)if(a.dot(x)>0)return true;
    return false;
}
V combine(const Cone&R){
    V x{};
    for(V p:R)x=x+p;
    return x.norm();
}
V away(const Cone&R,const vector<Pair>&P,int i,vector<V>&strict){
    for(V a:strict)if(!possible(R,a))return ZERO;
    if(R.size()<3) return ZERO;
    for(;i<(int)P.size();++i){
        auto a=P[i].v,b=P[i].w;
        if(!possible(R,a)||!possible(R,b))continue;
        for(V h:{-a,-b}){
            Cone S=R;
            if(cut(S,h)){
               strict.push_back(h);
               auto r=away(S,P,i+1,strict);
               strict.pop_back();
               if(!r.zero())return r;
            }
        }
        return ZERO;
    }
    return combine(R);
}
V check(const vector<Pair>&P){
    for(int j:{1,-1})for(int k:{-1,1})if(j<0||k<0)for(int i:{1,-1}){
        vector<V> strict={X*i,Y*j,Z*k};
        Cone R=strict;
        V r=away(R,P,0,strict);
        if(!r.zero()){
            return r;
        }
    }
    return ZERO;
}

string show(M x){
    ostringstream b;
    for(V v:{x.u,x.v,x.w})b<<' '<<v.x<<' '<<v.y<<' '<<v.z;
    return b.str();
}

Point normal(int i,int j){
    if(i%4==2)return {i,j};
    I a=inv[rem(60*i-11,Q)];
    assert(a);
    return {rem((11*i-2)*a,Q),rem(j*a,Q)};
}
int state(int i,int j){return i/4*(Q/2)+j/2;}
Point key(int s){return {4*(s/(Q/2))+2,2*(s%(Q/2))+1};}
double cpu(){return double(clock())/CLOCKS_PER_SEC;}

int denom;vector<vector<int>> cached;
int cidx(int i,int j){return (i%denom)/4*(denom/2)+(j%denom)/2;}
vector<Point> local(int p,int q,const Rule& r){
   auto [N,d]=r;
   int m=gcd(q,d);
   int h=p==2?4:1,k=p==2?2:1;
   vector<Point> S;
   for(int i=h/2;i<q;i+=h)for(int j=k/2;j<q;j+=k){
       V x{1-5*i,6*i-1,j};
       bool ok=true;
       for(V a:{N.u,N.v,N.w}){
           I v=a.x*x.x+a.y*x.y+a.z*x.z;
           if(p==2?(v-m)%(2*m):v%m){ok=false;break;}
       }
       if(ok)S.emplace_back(i,j);
   }
   return S;
}
void record(int q){
   init(q);
   int r2=1,r3=1,r5=1;
   while(q%2==0)r2*=2,q/=2;
   while(q%3==0)r3*=3,q/=3;
   while(q%5==0)r5*=5,q/=5;
   assert(q==1&&r2%4==0);
   int a=min(r3,r5); // cache smaller odd factor
   denom=r2*a;int p=(a==r3?3:5);
   int inv2=0;
   if(a>1)while((inv2*r2)%a!=1)inv2++;
   auto both=[&](int x,int y)->int{return x+r2*rem((y-x)*inv2,a);};
   cached.clear();cached.resize(denom*denom/8);
   long long tot=0;
   for(int k=0;k<(int)rules.size();++k){
       auto U=local(2,r2,rules[k]);
       if(!U.size())continue;
       auto V=local(p,a,rules[k]);
       tot+=(long long)U.size()*V.size();
       for(auto [i,j]:U)for(auto [h,k1]:V)
           cached[cidx(both(i,h),both(j,k1))].push_back(k);
   }
   cout<<"cached "<<tot<<"/"<<cached.size()<<" avg="<<double(tot)/cached.size()<<" time "<<cpu()<<endl;
}

struct Search {
   int t;
   Lattice L; M A;
   vector<int> ids;
   vector<M> R;
   Search(int s):t(s),L{key(t).first,Q,key(t).second},A(L.mat()){}
   bool get(int k,M&B){
      auto& r=rules[k];auto&N=r.N;int d=r.d;
      auto dot=[&](V a){return a.x*A.u.x+a.y*A.v.x+a.z*A.w.x;};
      if(dot(N.u)%d||dot(N.v)%d||dot(N.w)%d)return false;
      auto x=act(N.u,A);
      if(!(x-A.u*d).div(2*d))return false;
      auto y=act(N.v,A);
      if(!(y-A.v*d).div(6*d)){y=-y;if(!(y-A.v*d).div(6*d))return false;}
      auto z=act(N.w,A);
      if(!(z-A.w*d).div(14*d)){z=-z;if(!(z-A.w*d).div(14*d))return false;}
      B={x/d,y/d,z/d};
      return true;
   }
   void candidates(){
       ids.reserve(28);R.reserve(28);
       for(int k:cached[cidx(L.a,L.d)]){
          M B;
          if(get(k,B)){ R.push_back(B);ids.push_back(k); }
       }
       assert(R.size()&&R[0]==A);
   }
   bool direct(){
       vector<Pair>P;
       P.reserve(R.size());
       for(int i=0;i<int(R.size());i++){
           auto B=R[i];
           V v=L.normalize(B.v).norm(),w=L.normalize(B.w).norm();
           P.push_back({v,w});
       }
       return check(P).zero();
   }
};

struct Arc{int from,id,next;};
ofstream trace;
struct Solver {
   vector<int> score;
   vector<char> checked;
   vector<vector<int>> pending;
   int best=0;long long scan=0,measure=0;
   long long cost=0;
   void ticket(int i,int add){
       if(checked[i])return;
       int j=score[i]+=add;
       if(int(pending.size())<=j)pending.resize(j+1);
       pending[j].push_back(i);
       best=max(best,j);
   }
   void subscribe(int j,int i,int from,int id,bool last){
       link[j]={from,last?-id:id,head[i]};
       head[i]=j;
       if(last)ticket(i,1);
   }
   int n,q,ng=0,njump=0;
   vector<int> head;
   vector<Arc> link;
   vector<int> dead;
   vector<char> valid;
   int visit=0;
   Solver(int q_,int oldq,vector<char>&old):q(q_),head(q*q/8,-1),valid(q*q/8,1){
       record(q);
       n=q*q/8;score.assign(n,0);checked.assign(n,0);
       for(int i=0;i<n;i++)if(oldq){
           auto [a,b]=key(i);
           valid[i]=old[(a%oldq)/4*(oldq/2)+b%oldq/2];
       }
       auto count=std::count(valid.begin(),valid.end(),1);
       cout<<q<<" cells "<<n<<" after reduction "<<count<<" time "<<cpu()<<endl;
       link.reserve(min(600000000LL,1LL*count*(q>4000?27:19)));
   }
   int target(const M&x,bool &last){
      M t{x.u+x.v,x.u*6+x.v*5,x.w};
      int u=rem(t.u.x*inv[rem(t.v.x,Q)],Q),w=rem(t.w.x*inv[rem(t.v.x,Q)],Q);
      auto norm=[&](int x,int y){auto [a,b]=normal(x,y);return state(a,b);};
      int s=-1;last=false;
      int a=rem(t.u.y-u*t.v.y,Q), b=rem(t.u.z-u*t.v.z,Q);
      int c=rem(t.w.y-w*t.v.y,Q), d=rem(t.w.z-w*t.v.z,Q);
      int g=gcd(Q,gcd(gcd(a,b),gcd(c,d)));
      int D=gcd(Q*g,a*d-b*c);
      int m=Q/gcd(Q,gcd(a,c)),k=Q*Q/D/m;
      for(int j=0;j<k;j++){
         int X=u,Y=w;
         for(int i=0;i<m;i++){
            int f=norm(X,Y);
            if(valid[f]){if(s<0)s=f;else return s;}
            X+=a;Y+=c;if(X>=Q)X-=Q;if(Y>=Q)Y-=Q;
         }
         u+=b;w+=d;if(u>=Q)u-=Q;if(w>=Q)w-=Q;
      }
      if(s<0)cost+=m*k;
      last=true;return s;
   }
   void drop(int t,int id){
       if(id){++njump;trace<<t<<' '<<id<<'\n';}
       else ++ng;
       valid[t]=0;
       if(head[t]>=0)dead.push_back(t);
   }
   void propagate(){
       while(dead.size()){
          int t=dead.back();dead.pop_back();
          for(int a=head[t];a!=-1;){
             auto &r=link[a];
             int j=a;
             a=r.next;
             if(!valid[r.from])continue;
             Search S(r.from);M B;
             int d=abs(r.id);
             assert(S.get(d,B));
             bool single;
             int z=target(B,single);++visit;
             if(z<0)drop(r.from,d);
             else subscribe(j,z,r.from,d,single);
          }
       }
   }
   void progress(int i){
      cout<<"done "<<i<<" g "<<ng<<" i "<<njump<<" links "<<link.size()<<" visits "<<visit<<" time "<<cpu()<<endl;
   }
   void solve(){
      trace<<q<<' '<<rules.size()<<'\n';
      for(auto [N,d]:rules)trace<<d<<show(N)<<'\n';
      vector<pair<int,bool>> T;
      for(int i=0;i<n;i++){
          if(!valid[i])continue;
          Search S(i);
          S.candidates();
          T.clear();
          int id=0;
          for(int a=1;a<int(S.R.size());++a){
              bool single;
              int v=target(S.R[a],single);
              if(v<0){id=S.ids[a];break;}
              T.emplace_back(v,single);
          }
          if(id)drop(i,id);
          else {
             for(int a=0;a<int(T.size());a++)if(T[a].first!=i){
                int j=link.size();link.emplace_back();
                subscribe(j,T[a].first,i,S.ids[a+1],T[a].second);
             }
             ticket(i,0);
          }
          propagate();
      }
      progress(n);
      for(;;){
          while(best>=0&&pending[best].empty())--best;
          if(best<0)break;
          int t=pending[best].back();pending[best].pop_back();
          if(!valid[t]||checked[t]||score[t]!=best)continue;
          if(best){
             int j=0;
             for(int k=head[t];k!=-1;k=link[k].next){
                 auto&r=link[k];
                 if(r.id<0&&valid[r.from])++j;
             }
             if(j<best){score[t]=j;ticket(t,0);continue;}
          }
          checked[t]=1;++scan;
          Search S(t);S.candidates();
          if(!S.direct())continue;
          trace<<t<<" 0 "<<S.ids.size();
          for(int a:S.ids)trace<<' '<<a;
          trace<<'\n';
          measure+=S.ids.size();
          drop(t,0);
          propagate();
      }
      trace<<"-1\n";
      cout<<q<<" left "<<count(valid.begin(),valid.end(),1)<<" G "<<ng<<" I "<<njump<<" decisions "<<scan<<" volume "<<cost<<" geo "<<measure<<" time "<<cpu()<<endl;
   }
};
int main(int argc,char**argv){
    if(argc!=2){cerr<<"usage: search TRACE_PREFIX\n";return 1;}
    int previous=0;
    vector<char> survivors;
    for(int q:{60,120,240,720,1440,7200,14400}){
        string name=string(argv[1])+to_string(q)+".txt";
        trace.open(name);
        if(!trace){cerr<<"Cannot write "<<name<<endl;return 2;}
        Solver s(q,previous,survivors);
        s.solve();
        trace.close();
        if(!trace){cerr<<"Error writing "<<name<<endl;return 2;}
        survivors.swap(s.valid);
        previous=q;
    }
}
