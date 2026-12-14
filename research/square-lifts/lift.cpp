#include "matrices.hpp"
int main(int argc,char**argv){
    eight=0;W={1,1,5};
    for(int j=1;j<argc;j++){
        int p=atoi(argv[j]);
        M.clear();Q=p;matrices();
        ofstream f("hex"+to_string(p)+".dat");
        for(int k=0;k<4;k++){
            V t{1+2*(k%2),1+2*(k/2),1};
            vector<poly::Pair>G;
            vector<Move>T;
            vector<int>L(M.size());iota(L.begin(),L.end(),0);
            mt19937 u(1999);
            shuffle(L.begin(),L.end(),u);
            for(int i:L){
               auto m=M[i];
               if((dot(m.z,t)-m.d)%4)m.z=mul(m.z,-1);
               int a=p/m.d;
               Move b{1,mul(m.x,a),mul(m.y,a),mul(m.z,a)};
               G.push_back({b.x,b.z});G.push_back({b.y,b.z});T.push_back(b);
               if(T.size()%12==0&&poly::excludes(G))break;
            }
            if(!poly::excludes(G)){cerr<<"unresolved "<<p<<" "<<k<<endl;return 1;}
            f<<k<<" "<<T.size();
            for(auto m:T)f<<" "<<m;
            f<<"\n";
        }
    }
}
