#include "Subsets.hpp"
#include "RunBounds.hpp"
int main() {
    bounds::start_rounding();
    using namespace subsets;
    prepare();
    auto table = prices(18, 5, 1, [](int, I, I, R current) { return current; });
    checkpoint::save(("subset" + to_string(D) + ".bin").c_str(), table);
    bounds::check_rounding();
}
