#include <numeric>
#include <climits>
#include "Index.hpp"
#include <omp.h>
namespace subsets {
using namespace std;
using I = int64_t;
constexpr int H = 1, Age = 7;
#ifdef HIGH_STEPS
constexpr int B = 32, MaxMark = 6, MaxD = 64;
#else
constexpr int B = 64, MaxMark = 4, MaxD = 32;
#endif
const int MaxSize = (1 << (MaxMark - 1)) * (2 + H * MaxD);
int D, S, Flags, Sign, Peak, last, width, Size, first, stepSize;
int V[1 << MaxMark], loc[(1 << MaxMark) + 1], bits[MaxSize], capped[1 << MaxMark];
string path;
template <class T> struct Slots : vector<T> {
    Slots() : vector<T>(Size) {}
};
int at(int u) {
    return loc[u];
}
string source() {
    return path;
}
void parameters(int argc, char **argv) {
    assert(argc >= 4);
    D = abs(stoi(argv[1]));
    Sign = stoi(argv[1]) < 0 ? -1 : 1;
    Peak = 1 + ((D == 11 && Sign > 0) || (D == 13 && Sign < 0));
    int nmax = layers::Max;
    stepSize = stoi(argv[2]);
    assert((B == 64 ? 9 : 33) <= D && D <= MaxD && stepSize > 0 && B % stepSize == 0);
    width = bit_ceil((unsigned)((nmax + 2 * D - 1) / (2 * D)));
    last = bit_width((unsigned)width);
    first = 2 * D + 13;
    Flags = argc - 3;
    assert(1 <= Flags && Flags <= MaxMark);
    S = 1 << Flags;
    path = "A" + to_string(Sign * D);
    for (int j = 0; j < Flags; j++) {
        int a = stoi(argv[3 + j]);
        assert(a > 0 && a < D && (!j || a >= V[1 << (j - 1)]));
        V[1 << j] = a;
        path += "_" + to_string(a);
    }
    for (int i = 0; i < S; i++) {
        if (i)
            V[i] = V[i & -i] + V[i & (i - 1)];
        loc[i + 1] = loc[i] + 1 + H * V[i];
        assert(loc[i + 1] <= MaxSize);
        for (int p = loc[i]; p < loc[i + 1]; p++)
            bits[p] = popcount((unsigned)i);
        if (!i)
            continue;
        capped[i] = D;
        for (int p = 1; p < D; p++) {
            bool ok = true;
            for (int a = 1; a < S; a *= 2)
                if ((i & a) && 12 % gcd(D, p * V[a]) == 0)
                    ok = false;
            if (ok) {
                capped[i] = p;
                break;
            }
        }
    }
    Size = at(S);
    assert(V[S - 1] == D - 1 && Size <= MaxSize);
}
} // namespace subsets
#include "../bridge/Sampler.hpp"
#include "Refine.hpp"
int main(int argc, char **argv) {
    bounds::start_rounding();
    omp_set_num_threads(1);
    subsets::parameters(argc, argv);
    subsets::compute();
    subsets::diff = subsets::Box{};
    subsets::run(14, 4, subsets::stepSize);
    bounds::check_rounding();
}
