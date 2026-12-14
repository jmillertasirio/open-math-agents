#include <cassert>
#include <bits/stdc++.h>
using namespace std;
#include "poly.hpp"
using Z=long long;
using V=poly::Vec;
Z dot(V a,V b){return poly::dot(a,b);}
V mul(V a,Z k){return {a[0]*k,a[1]*k,a[2]*k};}
Z content(V a){return gcd(a[0],gcd(a[1],a[2]));}
V sign(V a){return max(a,mul(a,-1));}
struct Move{
 int d;
 V x,y,z;
 auto operator<=>(const Move&)const=default;
};
ostream& operator<<(ostream&o,V a){return o<<a[0]<<" "<<a[1]<<" "<<a[2];}
ostream& operator<<(ostream&o,Move m){return o<<m.d<<" "<<m.x<<" "<<m.y<<" "<<m.z;}
bool nine;
V W;
Z weighted(V a,V b){return W[0]*a[0]*b[0]+W[1]*a[1]*b[1]+W[2]*a[2]*b[2];}
vector<V> columns(int i,Z d){
 Z n=W[i]*d*d;
 vector<V> r;
 int st=i?5:1;
 for(Z a=0;W[0]*a*a<=n;a+=st)for(Z c=0;W[0]*a*a+W[2]*c*c<=n;c+=nine?7:1){
   Z u=n-W[0]*a*a-W[2]*c*c;
   Z b=sqrt(u/W[1]);
   if(W[1]*b*b!=u)continue;
   r.push_back({a,b,c});
   if(a&&b)r.push_back({a,-b,c});
   if(c&&(a||b)){r.push_back({a,b,-c});if(a&&b)r.push_back({a,-b,-c});}
 }
 return r;
}
int Q;
vector<Move>M;
void matrices(){
 set<Move> setM;
 for(int d=1;d<=Q;d++)if(Q%d==0){
   auto Y=columns(1,d);
   for(V a:columns(0,d))for(V b:Y){
      if(weighted(a,b))continue;
      V c=mul(poly::cross(a,b),W[2]);
      bool ok=true;
      for(int i=0;i<3;i++)if(c[i]%(W[i]*d))ok=false;else c[i]/=W[i]*d;
      if(!ok)continue;
      assert(weighted(c,c)==W[2]*d*d);
      if(gcd(d,gcd(content(a),gcd(content(b),content(c))))>1)continue;
      for(int j:{1,-1})for(int k:{1,-1}){
        Move m{d,sign({a[0],j*b[0],k*c[0]}),sign({a[1],j*b[1],k*c[1]}),sign({a[2],j*b[2],k*c[2]})};
        assert(m.y[0]%3==0&&m.y[2]%3==0);
        if(d%3&&(m.y[1]-d)%3){assert((m.y[1]+d)%3==0);m.y=mul(m.y,-1);}
        if(nine){
          assert(m.z[0]%7==0&&m.z[1]%7==0);
          if((m.z[2]-d)%7){assert((m.z[2]+d)%7==0);m.z=mul(m.z,-1);}
        }
        setM.insert(m);
      }
   }
 }
 M.assign(setM.begin(),setM.end());
 auto it=find(M.begin(),M.end(),Move{1,{1,0,0},{0,1,0},{0,0,1}});
 if(it!=M.end())iter_swap(M.begin(),it);
 assert(M[0].d==1);
}
