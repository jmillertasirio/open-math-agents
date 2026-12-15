#include "Buckets.hpp"
using namespace blocks;
template <int S> void solve(int K, int c, int d, int b, int *marks) {
    array<int, S> a;
    copy_n(marks, S, a.begin());
    for (int v : a)
        assert(1 <= v && v < c);
    int L = c - accumulate(a.begin(), a.end(), 0);
    assert(2 * L > c && K >= L && K / L <= 2048);
    Calc<S> s(K, c, d, b, a);
    s.run();
    s.output(
        [](int m, int gr, int r, Z v) { cout << m << " " << gr << " " << r << " " << v << "\n"; });
}
int main(int argc, char **argv) {
    assert(6 <= argc && argc <= 11);
    int K = stoi(argv[1]), c = stoi(argv[2]), d = stoi(argv[3]), b = stoi(argv[4]), a[6]{};
    assert(1 <= K && K <= 65536 && 3 <= c && c <= 1024 && d >= 2 && d <= 256 && b >= 1 &&
           b <= 16384);
    for (int i = 5; i < argc; i++)
        a[i - 5] = stoi(argv[i]);
    cout.exceptions(ios::badbit | ios::failbit);
    void (*p[])(int, int, int, int, int *) = {solve<1>, solve<2>, solve<3>,
                                              solve<4>, solve<5>, solve<6>};
    p[argc - 6](K, c, d, b, a);
    cout.flush();
}
