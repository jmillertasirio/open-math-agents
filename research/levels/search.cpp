// Construct affine upper and lower witnesses on intervals of orders.
// Each entry will be checked independently by Lean.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace std;
int choose2(int x) {
    return x * (x - 1) / 2;
}
struct Item {
    int offset, code;
    bool operator<(const Item &v) const { return offset < v.offset; }
};
struct Candidate {
    int dist, lost, code;
};
int main(int argc, char **argv) {
    int last = argc > 1 ? atoi(argv[1]) : 1024;
    int firstD = argc > 2 ? atoi(argv[2]) : 3;
    if (last <= 0 || last > 30000 || firstD < 3 || firstD > 65534)
        return 2;
    vector<vector<Item>> lines(last + 1);
    for (int x = 0; choose2(x) <= last; x++)
        for (int y = 0; choose2(x) + choose2(y) <= last; y++)
            for (int z = 0;; z++) {
                int n = choose2(x) + choose2(y) + choose2(z);
                if (n > last)
                    break;
                lines[n].push_back(
                    {x + y + z + choose2(y) + 2 * choose2(z), x + 256 * y + 65536 * z});
            }
    // A stable ordering also fixes the choice among equal witnesses.
    for (auto &v : lines)
        stable_sort(v.begin(), v.end());
    long long cnt = 0, ns = 0;
    int mx = 0;
    for (int q = 0; q <= last; q++) {
        int parts = 0;
        for (int d = firstD;;) {
            vector<Candidate> L, U;
            // The greatest possible intercept on level q-j is less
            // than 2q + 3 sqrt(2q) + 6.
            for (int j = 0; j <= q && j * d <= 2 * q + 768 + d; j++) {
                const auto &v = lines[q - j];
                auto w = lower_bound(v.begin(), v.end(), Item{d * j, 0});
                // A smaller gap helps at every greater d with the same slope.
                if (w != v.end() && w->offset == d * j) {
                    L.push_back({j, 0, w->code});
                    w = upper_bound(w, v.end(), Item{d * j, 0});
                } else if (w != v.begin() && d * j - w[-1].offset <= d - 2) {
                    L.push_back({j, d * j - w[-1].offset, w[-1].code});
                }
                if (w != v.end() && w->offset - d * j < d)
                    U.push_back({j, w->offset - d * j, w->code});
            }
            const int forever = 1000000;
            int maxdiff = -1, a = -1, b = -1;
            for (auto A : L)
                for (auto B : U) {
                    int h = d - 1 - A.lost - B.lost;
                    if (h < 0)
                        continue;
                    int cap = forever;
                    if (A.dist > 1)
                        cap = min(cap, (d - 2 - A.lost) / (A.dist - 1));
                    if (B.dist)
                        cap = min(cap, (B.lost - 1) / B.dist);
                    if (A.dist > B.dist + 1)
                        cap = min(cap, h / (A.dist - B.dist - 1));
                    if (cap > maxdiff) {
                        maxdiff = cap;
                        a = A.code;
                        b = B.code;
                    }
                }
            if (maxdiff < 0) {
                fprintf(stderr, "No pair at %d %d\n", q, d);
                return 2;
            }
            printf("%d %d %d %d %d\n", q, d, maxdiff == forever ? 0 : d + maxdiff, a, b);
            parts++;
            cnt++;
            if (maxdiff == forever)
                break;
            assert(maxdiff < 65535 - d);
            if (maxdiff == 0)
                ns++;
            d += maxdiff + 1;
        }
        mx = max(mx, parts);
        if (q % 512 == 0 || q == last)
            fprintf(stderr, "q=%d intervals=%lld singles=%lld max=%d\n", q, cnt, ns, mx);
    }
}
