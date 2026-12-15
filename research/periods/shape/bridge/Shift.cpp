#include "Displacement.hpp"
namespace shift_bounds {
void solve() {
    compute(price);
    vector<array<R, 2>> result;
    for (int i = 0; i <= Levels; i++) {
        result.push_back({wv[0][i], wv[1][i]});
        if (i >= at(1 << 13) && !(i % 256))
            cout << grid[i] << "  " << 3 * wv[1][i] / counts::phi(grid[i]).lo << "\n";
    }
    checkpoint::save("shift.bin", result);
}
} // namespace shift_bounds
int main(int argc, char **argv) {
    assert(argc == 3);
    using namespace shift_bounds;
    bounds::start_rounding();
    prep();
    mread(argv[2]);
    read();
    one(argv[1]);
    slots();
    solve();
    bounds::check_rounding();
}
