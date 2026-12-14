// Direct checks at small sizes. No expansion of signs by the count recurrence.
#include "SmallSteps.hpp"
#include <map>
#include <tuple>
using namespace bounds;

namespace audit {
constexpr int Exact = 144, Top = 704;
struct Sums {
    I count = 0, full = 0, proper = 0, height = 0, hFull = 0, square = 0, twos = 0, borders = 0;
};
inline Sums exact[Exact + 1];
inline I words = 0, tests = 0, projections = 0, smallCores = 0;
inline int stack[Top + 1], prefix[Top + 1];

// For a fixed tail compare every actual instruction path through step 15
// to the multiset obtained from the profiles with compressed prefix ranks.
using Key = std::tuple<int, int, int>;
using Hist = std::map<Key, int>;
void patterns(int m, int h, int p) {
    Hist predicted, real;
    for (const auto &t : small::patterns) {
        auto assign = [&](auto &&self, int slot, int i, int u) -> void {
            if (slot == t.slots) {
                predicted[{t.coeff[0], t.length, u}]++;
                return;
            }
            for (int j = i; j <= h; j++)
                self(self, slot + 1, j + 1, u + t.coeff[slot + 1] * prefix[j]);
        };
        assign(assign, 0, 1, 0);
    }
    int vals[32] = {}, slopes[32] = {};
    for (int l = 0; l < h; l++)
        vals[l] = stack[l];
    vals[h] = p;
    slopes[h] = 1;
    std::map<vector<int>, I> seen;
    auto walk = [&](auto &&self, int len, int total, int step) -> void {
        int q = vals[len - 1];
        if (step > 1) {
            ++projections;
            ++real[{step, len - h, total - m - step * p}];
            vector<int> core(slopes + h + 1, slopes + len);
            int sum = 0;
            I cap = 1;
            for (int s = 0; s < int(core.size()); s++) {
                int x = core[s];
                if (x > sum) {
                    assert(x == sum + 1);
                    cap *= h + 1;
                } else {
                    int y = 0;
                    for (int j = s - 1; j >= 0 && y < x; j--)
                        y += core[j];
                    assert(y == x && (x == core[s - 1] || x % core[s - 1]));
                }
                sum += x;
            }
            assert(sum == step - 1);
            assert(++seen[core] <= cap);
        }
        int x = 0, a = 0;
        for (int i = len - 1; i >= 0; i--) {
            x += vals[i];
            a += slopes[i];
            if (step + a > 15)
                break;
            if (x == q || x % q) {
                vals[len] = x;
                slopes[len] = a;
                self(self, len + 1, total + x, step + a);
            }
        }
    };
    walk(walk, h + 1, m + p, 1);
    assert(real == predicted);
    ++tests;
}

void all(int m = 0, int h = 0, int charge = 1, bool free = false, bool second = false) {
    auto &u = exact[m];
    I proper = charge - (1 - 2 * (m % 2));
    u.count++;
    u.full += charge;
    u.proper += proper;
    u.height += h;
    u.hFull += h * charge;
    u.square += charge * charge;
    if (second) {
        ++u.twos;
        u.borders += proper;
    }
    ++words;
    if (m <= 11) {
        for (int i = 1; i <= h; i++)
            prefix[i] = prefix[i - 1] + stack[h - i];
        patterns(m, h, m + 1);
        patterns(m, h, m + 4);
    }
    auto prepend = [&](int p, bool fresh) {
        stack[h] = p;
        all(m + p, h + 1, charge + (1 - 2 * ((m + p) % 2)), fresh, free && !fresh);
    };
    for (int p = m + 1; m + p <= Exact; p++)
        prepend(p, true);
    if (h) {
        int p = 0, q = stack[h - 1], rank = 0;
        for (int i = h - 1; i >= 0; i--) {
            p += stack[i];
            if (p > q && p % q == 0)
                continue;
            if (p > q) {
                ++rank;
                assert(p > m - q && 2 * p > m && (2 * (h - 1) - rank) * p >= m * (h - 1));
            }
            if (m + p <= Exact)
                prepend(p, false);
        }
        assert(rank == h - m / q);
    }
}

struct Pair {
    I n = 0, height = 0;
};
inline Pair bySize[Top + 1][10];
// Enumerate whole runs with a remembered excluded position. For the last
// run, a following switch may use precisely the prefixes that go beyond it,
// excluding the prefix used in its construction.
void runs(int m, int h, int f, int first, int unavailable) {
    auto extend = [&](int gap, int used, bool fresh) {
        for (int k = 1; m + k * gap <= Top; k++) {
            int n = m + k * gap, t = h + k, s = f + int(fresh);
            stack[t - 1] = gap;
            ++smallCores;
            auto &z = bySize[n][s];
            z.n++;
            z.height += t - 1;
            // No fresh gap or further switch fits for a length over 2*Top/3.
            if (3 * n <= 2 * Top)
                runs(n, t, s, k, used);
        }
    };
    extend(m + 1, 0, true);
    if (!h)
        return;
    int p = first * stack[h - 1];
    if (2 * m > Top && m + p >= Top)
        return;
    for (int j = 1; j <= h - first; j++) {
        p += stack[h - first - j];
        if (m + p > Top)
            break;
        if (j != unavailable)
            extend(p, first + j, false);
    }
}

void verify(const char *charge, const char *step2) {
    start_rounding();
    for (int i = 0; i <= 3; ++i)
        small::generate(i, {small::Form{1, 0, 0, 0}});
    all();
    std::ifstream f(charge), s(step2);
    std::string title;
    assert(std::getline(f, title) && std::getline(s, title));
    for (int m = 0; m <= Exact; m++) {
        const auto &u = exact[m];
        I a, b, c, d, e, g, j, k, p, q;
        assert(f >> a >> b >> c >> d >> e >> g >> j);
        assert(a == m && b == u.count && c == u.full && d == u.proper && e == u.height &&
               g == u.hFull && j == u.square);
        assert(s >> k >> p >> q);
        assert(k == m && p == u.twos && q == u.borders);
    }
    std::cout << words << " lists, " << tests << " tails and free gaps, " << projections
              << " projected instructions.\n"
              << std::flush;
    runs(0, 0, 0, 0, 0);
    cores::build();
    Pair cumul[10] = {};
    for (int i = 1; cores::table[i].m <= Top; ++i) {
        const auto &cell = cores::table[i];
        for (int m = int(cores::table[i - 1].m) + 1; m <= cell.m; m++)
            for (int l = 1; l <= 9; l++) {
                cumul[l].n += bySize[m][l].n;
                cumul[l].height += bySize[m][l].height;
            }
        for (int l = 1; l <= 9; ++l) {
            auto z = cell.total[l];
            assert(z.number >= cumul[l].n && z.height >= cumul[l].height);
            if (cell.m <= cores::Small)
                assert(z.number == cumul[l].n && z.height == cumul[l].height);
        }
    }
    check_rounding();
    std::cout << smallCores << " minimal coefficient lists. All checks passed.\n";
}
} // namespace audit
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    audit::verify(argv[1], argv[2]);
}
