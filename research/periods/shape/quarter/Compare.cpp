// One more doubling for the first 31 steps. Extend the movement by a further doubling.
#define LONG_MOTION
#include "../bridge/Displacement.hpp"
#include "../window/First.hpp"

namespace quarter {
using namespace prices;
I upper(R v) {
    assert(v >= 0 && v < 1000);
    return I(ceil(v * 1000000));
}
void check(const char *borders, const char *forms, const char *shift) {
    marker::prep();
    movement::read(borders);
    shift_bounds::mread(shift);
    shift_bounds::read();
    shift_bounds::one(borders);
    shift_bounds::slots();
    shift_bounds::compute(shift_bounds::price);
    static_assert(shift_bounds::Power == 35);
    for (int i = 0; i <= shift_bounds::Levels; i++)
        for (int j = 0; j < 2; j++)
            movement::wv[j][i] = shift_bounds::wv[j][i];
    ifstream input(forms);
    read(input);
    doK(input);
    for (int d = 7; d <= 8; d++)
        A[d] = reson(d);

    cout << "level\tmotion\tfirst31_even\tfirst31_odd\tstep32_up\tforced_quarter\n";
    for (int l = 24; l <= 37; l++) {
        array<R, 5> worst{};
        for (int cell = 1; cell <= 256; cell++) {
            I delta = I(1) << (l - 8), n = (256 + cell) * delta;
            R den = counts::phi((n - delta) / 8).lo;
            int m = at(n / 8);
            assert(m <= shift_bounds::Levels);
            R motion = 3 * movement::wv[1][m];
            worst[0] = max(worst[0], motion / den);
            worst[4] = max(worst[4], many(n / 4, 2, 0) / den);
            if (l < 37) {
                Profile v = first(n);
                R even = motion + v.full + v.proper;
                for (int d = 3; d <= 31; d++)
                    even += v.d[d];
                worst[1] = max(worst[1], even / den);
                worst[2] = max(worst[2], (even + v.odd) / den);
                if (l < 36)
                    worst[3] = max(worst[3], many(n, 32, 0) / den);
            }
        }
        bounds::check_rounding();
        cout << l;
        for (int j = 0; j < 5; j++) {
            if ((j == 3 && l >= 36) || ((j == 1 || j == 2) && l == 37))
                cout << "\t-";
            else
                cout << "\t" << upper(worst[j]);
        }
        cout << endl;
    }
}
} // namespace quarter
int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "Usage: Compare borders.txt forms.txt shift.txt\n";
        return 2;
    }
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    bounds::start_rounding();
    quarter::check(argv[1], argv[2], argv[3]);
    bounds::check_rounding();
}
