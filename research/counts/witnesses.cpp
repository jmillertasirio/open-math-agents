// Check selected reported witnesses by scanning the two monotone lists for
// each square. This program uses neither polynomial multiplication nor GMP.
// g++ -O3 -std=c++20 witnesses.cpp -o witnesses && ./witnesses first.txt
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = std::int64_t;

i64 direct(i64 n) {
    std::vector<i64> pentagonal, hexagonal;
    for (i64 a=0, step=1; a<=n; a+=step, step+=3) pentagonal.push_back(a);
    for (i64 a=0, step=1; a<=n; a+=step, step+=4) hexagonal.push_back(a);
    i64 count=0;
    for (i64 x=0; x*x<=n; ++x) {
        const i64 target=n-x*x;
        i64 y=0, z=static_cast<i64>(hexagonal.size())-1;
        while (y<static_cast<i64>(pentagonal.size()) && z>=0) {
            i64 s=pentagonal[y]+hexagonal[z];
            count += (s==target);
            y += (s<=target);
            z -= (s>=target);
        }
    }
    return count;
}

int main(int argc, char** argv) {
    if (argc<2) throw std::runtime_error("witnesses first.txt [k ...]");
    std::ifstream in(argv[1]);
    if (!in) throw std::runtime_error("cannot read file");
    std::vector<i64> first(1,-1);
    i64 k, n, freq;
    while (in>>k>>n>>freq) {
        if (k!=static_cast<i64>(first.size()) || n< -1 || n>1000000000)
            throw std::runtime_error("malformed table");
        first.push_back(n);
    }
    auto check = [&](i64 index) {
        i64 a=first.at(index);
        if (a<0 || direct(a)!=index) throw std::runtime_error("incorrect or missing witness");
        std::cout<<"a("<<a<<") = "<<index<<"\n";
    };
    if (argc>2) {
        for (int i=2; i<argc; ++i) check(std::stoll(argv[i]));
    } else {
        for (int index : {1,2,100,1000,3780,3838,3839,5000,8000,10000,11349,12224}) check(index);
    }
}
