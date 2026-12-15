// Negative coefficients for the first signed families whose step divides 12.
#define IMPORT_CAPPED
#include "Bounded.cpp"
#undef IMPORT_CAPPED
#include <string>
namespace pulses {
using Row = vector<W>;
using Columns = vector<Row>;
string show(W x) {
    assert(x >= 0);
    string s;
    do {
        s += char('0' + x % 10);
        x /= 10;
    } while (x);
    reverse(s.begin(), s.end());
    return s;
}
void solve() {
    const int K = 2 * N;
    double start = omp_get_wtime();
    Columns hist(7, Row(K + 1));
    for (int k = 13; k <= K; k += 2)
        hist[1][k] = read((k - 13) / 2);
    for (int d : {2, 3, 4, 6}) {
#pragma omp parallel
        {
            Row h(K + 1);
#pragma omp for schedule(dynamic, 4)
            for (int m = 0; m <= K / (d + 1); m++) {
                int i = (d + 1) * m, r = K - i;
                if (d <= 3) {
                    for (int x = 0; x <= m && x * (d - 1) <= r; x++)
                        h[i + x * (d - 1)] += query(m, m - x);
                } else {
                    for (int x = 0; x <= m && x * (d - 1) <= r; x++) {
                        int last = min(m, r - (d - 2) * x);
                        for (int y = x; y <= last; y++) {
                            I a = query(m, m - x, m - y);
                            auto pair = [&](int p, int q) {
                                int left = p * x + q * y, right = p * y + q * x;
                                if (left <= r)
                                    h[i + left] += a;
                                if (y != x && right <= r)
                                    h[i + right] += a;
                            };
                            if (d == 4)
                                pair(2, 1);
                            else {
                                pair(3, 2);
                                pair(4, 1);
                            }
                        }
                    }
                }
            }
#pragma omp critical
            {
                for (int i = 0; i <= K; i++)
                    hist[d][i] += h[i];
            }
        }
        cerr << "histogram " << d << " in " << omp_get_wtime() - start << endl;
    }
    // The negative family at step six uses pulses at multiples of six.
    for (int m = 0; 7 * m <= K; m++)
        for (int x = 0; x <= m && 7 * m + 5 * x <= K; x++)
            hist[5][7 * m + 5 * x] += query(m, m - x);
    for (int i = 1; i <= K; i++) {
        cout << i << "\t" << show(hist[1][i]);
        for (int d : {2, 3, 4, 6}) {
            W s = 0;
            for (int j = d; j <= 12; j += d) {
                if (i >= j + 1)
                    s += hist[d][i - j - 1];
                if (d == 6 && i >= j)
                    s += hist[5][i - j];
            }
            cout << "\t" << show(s);
        }
        cout << "\n";
    }
    cout.flush();
}
} // namespace pulses
int main(int argc, char **argv) {
    assert(argc == 4);
    prepare(argc, argv);
    pulses::solve();
}
