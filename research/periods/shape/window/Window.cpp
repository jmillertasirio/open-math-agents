// Directed upper bounds for costs, in millionths of Phi(k/8).
#include "First.hpp"
#include <iostream>
namespace prices {
void report() {
    cout << "power\tmotion\tfull\tforced\tstep3\tstep4\tstep5\tstep6\tstep7\tstep8\tstep9to31\thigh"
            "er\todd_extra\teven_total\todd_total\n";
    for (int l = 24; l < 36; l++) {
        int left = at(I(1) << l);
        array<R, 14> upper{};
        for (int i = left + 1; i <= left + W; i++) {
            Profile v = first(grid[i]);
            // The negatives are eleven units apart. One excess can realize at most one.
            v.d[32] = many(grid[i], 32, 0);
            R low = counts::phi(grid[i - 1] / 8).lo;
            R mid = 0;
            for (int j = 9; j <= 31; j++)
                mid += v.d[j];
            array<R, 14> f = {v.motion, v.full, v.proper, v.d[3], v.d[4],  v.d[5],
                              v.d[6],   v.d[7], v.d[8],   mid,    v.d[32], v.odd};
            for (int j = 0; j <= 10; j++)
                f[12] += f[j];
            f[13] = f[12] + v.odd;
            for (int j = 0; j < 14; j++) {
                assert(f[j] >= 0);
                upper[j] = max(upper[j], f[j] / low);
            }
            assert(upper[12] * 10 < 33 && upper[13] < 6);
        }
        cout << l;
        for (R v : upper)
            cout << '\t' << I(ceil(v * 1000000));
        cout << endl;
        bounds::check_rounding();
    }
}
} // namespace prices
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Usage: Window census.tsv ages.tsv borders.txt forms.txt\n";
        return 2;
    }
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    bounds::start_rounding();
    counts::prepare(argv[1], argv[2]);
    steps::build();
    movement::read(argv[3]);
    movement::build();
    prices::prep();
    std::ifstream forms(argv[4]);
    prices::read(forms);
    prices::doK(forms);
    for (int d = 7; d <= 8; d++)
        prices::A[d] = prices::reson(d);
    prices::report();
    bounds::check_rounding();
}
