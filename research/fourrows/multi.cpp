#include "matrices.hpp"
int main(int argc,char**argv){
    nine=atoi(argv[1])==9;
    W=nine?V{21,35,15}:V{3,5,15};
    int top=atoi(argv[2]);
    for(int j=3;j<argc;j++){
        int p=atoi(argv[j]);
        ofstream f((nine?"nona":"hexa")+to_string(p)+".dat");
        using Cell=pair<int,int>;
        vector<Cell>live{{1,1}};
        int last=2,total=0;
        for(int D : {1,2,6,12,36,72,144}){
            if(D>top)break;
            M.clear();Q=p*D;matrices();
            vector<int>L(M.size());iota(L.begin(),L.end(),0);
            mt19937 u(1631);shuffle(L.begin(),L.end(),u);
            int q=(nine?2:4)*D;
            vector<Cell>todo;
            for(auto [v,w]:live)for(int x=v;x<q;x+=last)for(int z=w;z<q;z+=last){
                if(q>=4 && x%4!=1)continue;
                V t{x,1,z};
                vector<poly::Pair>G;
                vector<Move>T;
                for(int i:L){
                   auto m=M[i];
                   int d=m.d/gcd(m.d,p);
                   auto odd=[&](V r){return (dot(r,t)-d)%(2*d)==0;};
                   if(!odd(m.x)||!odd(m.y)||!odd(m.z))continue;
                   if((dot(m.y,t)-m.d)%(6*d))m.y=mul(m.y,-1);
                   assert((dot(m.y,t)-m.d)%(6*d)==0);
                   if(!nine&&(dot(m.z,t)-m.d*z)%(4*d))m.z=mul(m.z,-1);
                   if(!nine)assert((dot(m.z,t)-m.d*z)%(4*d)==0);
                   int a=p*d/m.d;
                   Move b{d,mul(m.x,a),mul(m.y,a),mul(m.z,a)};
                   G.push_back({b.y,b.z});
                   T.push_back(b);
                   if(T.size()%24==0&&poly::excludes(G))break;
                }
                if(!poly::excludes(G)){todo.emplace_back(x,z);continue;}
                ++total;
                f<<q<<" "<<x<<" "<<z<<" "<<T.size();
                for(auto m:T)f<<" "<<m;
                f<<"\n";
            }
            last=q;
            live.swap(todo);
            if(live.empty())break;
        }
        if(live.size())cout<<"unresolved "<<p<<" size "<<M.size()<<" left "<<live.size()<<" solved "<<total<<endl;
        else cout<<"ok "<<p<<" q "<<last<<" solved "<<total<<endl;
    }
}
