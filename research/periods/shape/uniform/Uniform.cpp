// Reuse the finite induction with improved signed inputs. See README.md.
#include "../discrete/Inputs.hpp"
#include "../discrete/LargeSteps.hpp"
#include "../discrete/Moments.hpp"
#include "../discrete/Signs.hpp"
#include "../discrete/SmallSteps.hpp"

namespace bounds {
constexpr I Split = 3 * Base;
static_assert(small::Direct == 11520 && Split == 23040);
inline Signs point(int i) {
    I n = grid[i], lo = grid[i - 1];
    Mass charge{};
    Signs penalty{};
    if (n <= small::Direct || (n > Split && n <= 2 * cores::Limit)) {
        charge = small::loss(lo, n);
    } else if (n <= Split) {
        // The two exact subfamilies in partial() in verify.py are omitted here.
        assert(lo >= small::Direct);
        charge = cores::loss(n);
        for (const auto &t : small::patterns) {
            bool two = t.coeff[0] == 2;
            if (!two || t.slots)
                charge.add(small::pattern(n, t, two));
        }
        penalty = {0.125L, 0.09375L};
    } else {
        charge.p = charge.q = large::loss(n);
        for (const auto &t : small::patterns)
            if (t.coeff[0] == 2)
                charge.add(small::pattern(n, t));
    }
    int r = pos(n / 2);
    assert(grid[r - 1] == lo / 2 && grid[r] == n / 2);
    Signs ans{};
    for (int j = 0; j < 2; j++) {
        R c = min(rows[r - 1].lower[j], rows[r].lower[j]);
        R error = (j ? charge.q : charge.p) / rows[r - 1].ph.lo;
        ans[j] = plus_lo(c, -(error + penalty[j]));
        assert(ans[j] > 1 + j);
    }
    return ans;
}
} // namespace bounds

int main(int argc, char **argv) {
    using namespace bounds;
    if (argc != 5) {
        std::cerr << "Usage: Uniform census.tsv charge.tsv step2.tsv charges.tsv\n";
        return 2;
    }
    start_rounding();
    make_grid();
    data(argv[2]);
    height_data(argv[1]);
    small::prepare(argv[3]);
    large::setup();
    // Step two has exactly the minimum run sizes with j = 0 or j = 1.
    for (int j : {0, 1}) {
        auto &v = large::entries[j];
        assert(!v.empty() && v.front().index == large::denominator[j] && v.front().count == 1);
        v.erase(v.begin());
    }
    assert(grid[pos(small::Direct)] == small::Direct && grid[pos(Split)] == Split);
    Signs floor[22]{};
    std::ifstream tab(argv[4]);
    std::string line;
    assert(std::getline(tab, line));
    I endpoint = Base;
    for (int e = 13; e <= 21; e++) {
        I lo, hi, p, q;
        assert(tab >> lo >> hi >> p >> q);
        assert(lo == endpoint && hi == I(1) << e && 2237000 <= p && p <= q && 3168000 <= q &&
               q <= 3300000);
        floor[e] = {ratio_lo(R(p), 1e6L), ratio_lo(R(q), 1e6L)};
        endpoint = hi;
    }
    assert(!(tab >> line));
    std::cout << "left_exclusive\tright_inclusive\tplus_floor_1e6\tminus_floor_1e6"
                 "\tproper_floor_1e6\tcomplement_floor_1e6\n";
    Signs worst{100, 100}, single = worst;
    endpoint = Base;
    for (int i = 0; i < int(rows.size()); i++) {
        auto &v = rows[i];
        I n = v.n;
        propagate(i);
        primitives(i);
        cost(i);
        lower(i);
        if (i < int(cores::powers.size()))
            cores::power_row(i);
        if (n > Base) {
            if (n <= (I(1) << 21)) {
                int e = int(std::bit_width(uint64_t(n - 1)));
                assert(13 <= e && e <= 21 && grid[i - 1] >= max(I(Base), I(1) << (e - 1)));
                for (int j = 0; j < 2; j++)
                    v.lower[j] = max(v.lower[j], floor[e][j]);
            }
            Signs h = point(i);
            for (int j = 0; j < 2; j++) {
                worst[j] = min(worst[j], v.lower[j]);
                single[j] = min(single[j], h[j]);
            }
            if (!(n & (n - 1)) || n == small::Direct || n == Split) {
                std::cout << endpoint << '\t' << n;
                for (auto pair : {worst, single})
                    for (R u : pair) {
                        assert(0 < u && u < 100);
                        std::cout << '\t' << I(times_lo(u, 1e6L));
                    }
                std::cout << std::endl;
                worst.fill(100);
                single.fill(100);
                endpoint = n;
            }
        }
        check_rounding();
    }
    assert(endpoint == End);
}
