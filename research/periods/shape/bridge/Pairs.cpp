#include <array>
#include <algorithm>
#include <iomanip>
#define main weighted_main
#include "../../compact/weighted.cpp"
#undef main
// Dense weighted table for pairs of required border positions, up to n/4.
int main(int argc, char **argv) {
    assert(argc == 3);
    n = stoi(argv[1]);
    assert(n > 0 && n <= 4096 && n % 4 == 0);
    target = n;
    start = omp_get_wtime();
    init();
    build_dir();
    for (int lo = 1; lo <= n;) {
        int x = min(n, lo * 3 / 2);
        cerr << "Base " << lo << "-" << x << " @" << (omp_get_wtime() - start) << endl;
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); j++)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    int M = n / 4;
    int band = 64;
    ofstream bin;
    bin.exceptions(ios::badbit | ios::failbit);
    bin.open(argv[2], ios::binary);
    cout << "m count charge height pairs" << endl;
    for (int x = 0; x <= M; x += band) {
        int end = min(M + 1, x + band);
        vector<vector<Value>> one(end - x);
#pragma omp parallel for schedule(dynamic)
        for (int m = x; m < end; m++) {
            auto &a = one[m - x];
            a.resize((m + 1) * (m + 2) / 2);
            for (int b = 0; b <= m; b++) {
                for (int c = 0; c <= b; c++) {
                    auto z = wquery(m, push(push(0, b), c));
                    a[b * (b + 1) / 2 + c] = z;
                }
            }
        }
        for (int m = x; m < end; m++) {
            auto &a = one[m - x];
            auto at = [&](int b, int c) {
                if (b < c)
                    swap(b, c);
                return a[b * (b + 1) / 2 + c];
            };
            auto val = at(0, 0);
            W h = 0, t = 0, pp = 0;
            for (int b = 0; b <= m; b++) {
                auto v = at(b, b);
                if (b < m)
                    h += v.c;
                assert(v.c == at(b, 0).c && v.s == at(b, m).s);
                W sum = 0;
                for (int c = 0; c <= m; c++) {
                    auto z = at(b, c);
                    assert(z.c >= 0 && z.c <= val.c);
                    sum += sign(c) * z.c;
                    if (c < b && b < m)
                        pp += z.c;

                    t += z.c;
                }
                assert(v.s == sum);
            }
            assert(t == 2 * pp + 3 * h + val.c);
            cout << m << " " << val.c << " " << val.s << " " << narrow(h) << " " << narrow(pp);
            cout << "\n";
            bin.write(reinterpret_cast<const char *>(a.data()), a.size() * sizeof(Value));
        }
        cout.flush();
        cerr << "Pairs " << end - 1 << " @" << omp_get_wtime() - start << endl;
    }
    bin.close();
}
