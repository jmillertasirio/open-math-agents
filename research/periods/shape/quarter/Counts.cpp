// Upper bounds on T and on two adjacent residue counts of borders. See README.md.
#include "../bridge/Tables.hpp"

namespace quarter {
using namespace counts;
using bounds::Big;
using checkpoint::upper;

constexpr int Direct = 8192, Border = 4096;
struct Input {
    vector<R> cumulative, initial, residue;
    void read(const char *table, const char *steps, const char *single) {
        std::ifstream file(table);
        std::string line;
        assert(std::getline(file, line));
        vector<I> freq{1};
        Big sum = 1;
        cumulative.push_back(1);
        for (int i = 1; i <= Direct; i++) {
            I n, a;
            assert(file >> n >> a && n == i && a > 0);
            assert(std::getline(file, line));
            freq.push_back(a);
            sum += a;
            cumulative.push_back(upper(sum));
        }
        assert(!(file >> line));
        std::ifstream column(steps);
        assert(std::getline(column, line));
        initial.push_back(1);
        sum = 1;
        for (int m = 1; m <= 2 * Direct; m++) {
            int index;
            assert(column >> index && index == m);
            Big s = 0;
            for (int d = 1; d <= 15; d++) {
                assert(column >> line && !line.empty() && line.size() <= 25);
                Big a = 0;
                for (char digit : line) {
                    assert('0' <= digit && digit <= '9');
                    a = 10 * a + (digit - '0');
                }
                s += a;
            }
            if (m <= Direct)
                assert(s <= freq[m]);
            sum += s;
            initial.push_back(upper(sum));
        }
        assert(!(column >> line));
        std::ifstream in(single);
        Big marked[5]{}, full[5]{};
        for (int m = 0; m <= Border; m++) {
            int n;
            assert(in >> n && n == m);
            R d = 0;
            auto update = [&]() {
                for (int r = 0; r < 5; r++) {
                    Big x = marked[r] - marked[(r + 1) % 5];
                    d = max(d, upper(x < 0 ? -x : x));
                    x += full[(r + 1) % 5] - full[r];
                    d = max(d, upper(x < 0 ? -x : x));
                }
            };
            for (int i = 0; i <= m; i++) {
                I x;
                assert(in >> x && x >= 0 && x <= freq[m]);
                if (!i || i == m)
                    assert(x == freq[m]);
                marked[i % 5] += x;
            }
            // Full cumulative counts. For the proper version remove every
            // full border down through length zero in the corresponding residues.
            full[m % 5] += freq[m];
            update();
            residue.push_back(d);
        }
        assert(!(in >> line));
    }
};

// Given a forced proper mark, at most one lies above m/2 after a singleton.
// Bound all proper marks in the repeated-run case.
R forced(int i) {
    return min(rows[i].extra[1], steps::result[i].H[0][1]);
}
void bounds_table(const Input &v) {
    static_assert(Last == 36 && steps::cut[0] == 2 && steps::cut[1] == 3 && steps::cut[14] == 16);
    vector<array<R, 2>> high(levels + 1);
    high[0] = {1, 1};
    array<R, 2> main{}, worst = high[0];
    constexpr int Depth = Last - 1;
    R integral[Depth + 1]{};
    std::cout << "power\tcount_ceil_1e6\tresidue_ceil_1e6\n";
    for (int i = 1; i <= levels; i++) {
        const auto &row = rows[i], &prev = rows[i - 1];
        I n = row.n, m = prev.n;
        R den = prev.scale.lo;
        auto &rate = high[i];
        for (int j = Depth; j >= 0; j--) {
            I d = I(4) << j;
            int r = pos(n / (d - 1)), b = pos(2 * n / (2 * d - 1));
            assert(b <= r && r < i);
            R t = n / (d - 1) <= Direct ? v.cumulative[n / (d - 1)] : high[r][0] * rows[r].scale.hi;
            R u = t + min(forced(r), forced(b) + rows[r].extra[0] + rows[r].group[0][1]);
            if (j < Depth)
                u += integral[j + 1] / R(d);
            else
                assert(d > n + 1 && !r);
            integral[j] += u * (n - m);
        }
        for (int k = 0; k < 2; k++) {
            auto &exact = k ? v.residue : v.cumulative;
            if (n < I(exact.size())) {
                for (I y = m + 1; y <= n; y++) {
                    rate[k] = max(rate[k], exact[y] / phi(y).lo);
                    main[k] += exact[(y - 1) / 2];
                }
                continue;
            }
            assert(m >= I(exact.size()) - 1);
            int h = pos(n / 2);
            assert(rows[h - 1].n == m / 2 && rows[h].n == n / 2);
            R g = main[k];
            main[k] += max(high[h][k], high[h - 1][k]) * (row.scale.hi - den);
            R e = min(row.extra[0], 1 + steps::result[i].H[0][0]);
            if (k)
                e += forced(i) + rows[h].total[0];
            else
                e = min(e, 1 + integral[0] / 2 + steps::result[i].H[1][0]);
            rate[k] = max(g / den, main[k] / row.scale.lo) + e / den;
        }
        if (Direct < n && n <= 2 * Direct) {
            R b = 0;
            for (I y = m + 1; y <= n; y++) {
                R a = v.initial[y] + steps::result[i].H[14][0];
                b = max(b, a / phi(y).lo);
            }
            rate[0] = min(rate[0], b);
        }
        for (int k = 0; k < 2; k++)
            worst[k] = max(worst[k], rate[k]);
        if (!(n & (n - 1))) {
            assert(worst[0] < 7 && worst[1] < 30);
            std::cout << std::countr_zero(uint64_t(n)) << '\t' << I(ceil(worst[0] * 1000000))
                      << '\t' << I(ceil(worst[1] * 1000000)) << std::endl;
        }
        bounds::check_rounding();
    }
}
} // namespace quarter
int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "Usage: Counts results.tsv steps.tsv borders.txt\n";
        return 2;
    }
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    bounds::start_rounding();
    checkpoint::prices();
    quarter::Input v;
    v.read(argv[1], argv[2], argv[3]);
    quarter::bounds_table(v);
    bounds::check_rounding();
}
