#include "matrices.hpp"
struct Map{
 int d;
 V a,b,c;
 auto operator<=>(const Map&)const=default;
};
ostream& operator<<(ostream&o,Map m){return o<<m.d<<" "<<m.a<<" "<<m.b<<" "<<m.c;}
vector<Map> items;
void powers(int p,int q){
    Q=q*p;M.clear();matrices();
    items.clear();
    for(auto m:M){
       int d=m.d/gcd(2*p,m.d);
       auto f=[&](V x,int t){
         V v=mul(V{2*x[0],x[0]+x[1],2*x[2]},d*p);
         assert(vdiv(v,t*m.d));
         return divv(v,t*m.d);
       };
       auto a=f(m.x,1),b=f(m.y,1),c=f(m.z,2);
       assert(b[0]%7==0&&b[2]%7==0&&(b[1]-d*p)%7==0);
       assert(b[2]%2==0&&c[0]%3==0&&c[1]%3==0);
       items.push_back({d,a,b,c});
    }
}
using S=tuple<int,int,int>;
void test(int p,int hi,bool save){
   int last=1;vector<S> live={{0,0,0},{0,0,1}};
   ofstream out;
   if(save)out.open("sign"+to_string(p)+".dat");
   for(int q=1;q<=hi;q*=3){
      powers(p,q);
      int total=0,lowest=100000,mx=0,sum=0,kept=0;
      vector<S> remain;
      for(auto [r,s,k]:live)for(int x=r;x<q;x+=last)for(int y=s;y<q;y+=last){
         vector<Map>T;
         vector<poly::Pair>G;
         V v{x,y,1};
         for(auto m:items){
            int d=m.d;
            if(k?m.b[1]%2==0:m.b[0]%2==0)continue;
            if(dot(m.a,v)%d||dot(m.b,v)%d||dot(m.c,v)%d)continue;
            assert(q%d==0);
            if(q==d&&(m.c[0]%3||m.c[1]%3))continue;
            if((dot(m.c,v)/d-p)%3)m.c=mul(m.c,-1);
            assert((dot(m.c,v)/d-p)%3==0);
            G.push_back({m.b,m.c});T.push_back(m);
         }
         lowest=min(lowest,int(G.size()));mx=max(mx,int(G.size()));sum+=G.size();total++;
         if(!poly::excludes(G)){
             remain.emplace_back(x,y,k);
         }else if(save){
             if(T.size()>40){
                vector<int>L(T.size());iota(L.begin(),L.end(),0);
                mt19937 u(1970);
                shuffle(L.begin(),L.end(),u);
                vector<Map> W;vector<poly::Pair>P;
                for(auto i:L){
                   W.push_back(T[i]);P.push_back(G[i]);
                   if(P.size()%16==0&&P.size()>=32&&poly::excludes(P))break;
                }
                T.swap(W);
             }
             out<<q<<" "<<x<<" "<<y<<" "<<k<<" "<<T.size();
             for(auto b:T)out<<" "<<b;
             out<<"\n";
         }
      }
      cout<<p<<" q "<<q<<" size "<<total<<" deg "<<lowest<<"/"<<sum/double(total)<<"/"<<mx
          <<" left "<<remain.size()<<" cpu "<<cpu()<<endl;
      live=move(remain);
      if(live.empty())break;
      last=q;
   }
   if(!live.empty())cerr<<"unresolved "<<p<<" "<<live.size()<<endl;
}
int main(int argc,char**argv){
 eight=1;W={21,15,70};
 int hi=atoi(argv[1]);
 for(int i=2;i<argc;i++)test(atoi(argv[i]),hi,true);
}
