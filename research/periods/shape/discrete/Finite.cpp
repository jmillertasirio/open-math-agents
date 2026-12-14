#include "Inputs.hpp"
#include "LargeSteps.hpp"
#include "Moments.hpp"
#include "Signs.hpp"
#include "SmallSteps.hpp"

namespace bounds {
inline Signs pointwise(int i) {
    const auto &v = rows[i];
    I n = v.n, m = rows[i - 1].n;
    if (n <= Base) {
        Signs y{1000, 1000};
        for (I x = m + 1; x <= n; x++) {
            R p = price((x - 1) / 2).hi;
            for (int j = 0; j < 2; j++)
                y[j] = min(y[j], ratio_lo(proper[x][j], p));
        }
        return y;
    }
    int r = pos(n / 2);
    assert(grid[r - 1] == m / 2 && grid[r] == n / 2);
    Mass charge{};
    if (n <= 2 * cores::Limit)
        charge = small::loss(m, n);
    else
        charge.p = charge.q = large::loss(n);
    Signs y{};
    for (int j = 0; j < 2; j++) {
        R c = min(rows[r - 1].lower[j], rows[r].lower[j]);
        R error = (j ? charge.q : charge.p) / rows[r - 1].ph.lo;
        y[j] = plus_lo(c, -error);
        if (!(y[j] > 0)) {
            std::cerr << "lower bound at " << n << ", side " << j << ", base " << c << ", cost "
                      << error << '\n';
        }
        assert(y[j] > 0);
    }
    return y;
}
} // namespace bounds
int main(int argc, char **argv) {
    using namespace bounds;
    if (argc != 4) {
        std::cerr << "Usage: discrete census.tsv charge.tsv step2.tsv\n";
        return 2;
    }
    start_rounding();
    make_grid();
    data(argv[2]);
    height_data(argv[1]);
    small::prepare(argv[3]);
    large::setup();
    std::cout << "max_length\tplus_floor_1e6\tminus_floor_1e6\tcount_ceil_1e6"
              << "\tproper_floor_1e6\tcomplement_floor_1e6\n";
    Signs worst{1000, 1000}, single = worst;
    R mass = 0;
    for (int i = 0; i < int(rows.size()); i++) {
        auto &v = rows[i];
        I n = v.n;
        propagate(i);
        primitives(i);
        cost(i);
        lower(i);
        if (i < int(cores::powers.size()))
            cores::power_row(i);
        if (n > B) {
            Signs y = pointwise(i);
            for (int j = 0; j < 2; j++) {
                if (n >= End / 2)
                    assert(v.lower[j] >= 1);
                worst[j] = min(worst[j], v.lower[j]);
                single[j] = min(single[j], y[j]);
            }
            mass = max(mass, v.total[0].a / rows[i - 1].ph.lo);
            if ((n & (n - 1)) == 0) {
                assert(mass < 1e10L);
                auto fixed = [](R x) {
                    assert(0 < x && x < 1001);
                    return I(times_lo(x, 1e6L));
                };
                std::cout << n << '\t' << fixed(worst[0]) << '\t' << fixed(worst[1]) << '\t'
                          << I(std::ceil(mass * 1e6L)) << '\t' << fixed(single[0]) << '\t'
                          << fixed(single[1]) << std::endl;
                worst.fill(1000);
                single.fill(1000);
                mass = 0;
            }
        }
        check_rounding();
    }
    for (int j = 0; j < 2; j++)
        assert(ratio_lo(rows.back().main[j], rows.back().ph.hi) >= 1);
    check_rounding();
}
