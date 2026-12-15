// Distinguished rows already have larger exact envelope samples.
#define SHORT_RANGE
#include "../bridge/Subsets.hpp"
#include "Refine.hpp"
int main() {
    bounds::start_rounding();
    subsets::run(18, 5, 1);
    bounds::check_rounding();
}
