// Two finite conditions on the interval [k^2,3k^2).
// The first uses the largest k displacements. The second uses only edges
// internal to the interval, even if two exits have the same destination.
#include "Practical.h"
#include <limits>

namespace {
using namespace PracticalTree;

void check(const Table &table, U k, std::vector<U> &terminal) {
    U low = k * k, high = 3 * low;
    U vertex = 0, inside = 0, largest = 0, peak = 0;
    std::vector<U> histogram(1);
    struct Part {
        U size = 0, span = 0;
    };
    std::vector<Part> parts(1);
    __uint128_t moment = 0, total = 0;
    for (U p = table.previous(high - 1); p >= low; p = table.previous(p - 1)) {
        ++vertex;
        U q = table.least(p);
        assert(table.contains(q));
        U d = q - p;
        assert(d < margin);
        if (d >= histogram.size())
            histogram.resize(d + 1);
        ++histogram[d];
        moment += d * d;
        total += d;
        // Retain the final vertex *inside* the interval.
        U last = q >= high ? p : terminal[q % margin];
        if (q < high)
            ++inside;
        assert(p <= last && last < high && high - last < margin);
        terminal[p % margin] = last;
        U i = high - last;
        if (i >= parts.size())
            parts.resize(i + 1);
        ++parts[i].size;
        parts[i].span += d;
        if (parts[i].size > largest || (parts[i].size == largest && i > peak)) {
            largest = parts[i].size;
            peak = i;
        }
    }
    U needed = k, top_sum = 0, threshold = 0;
    for (U d = histogram.size() - 1; d && needed; --d) {
        const U take = std::min(histogram[d], needed);
        top_sum += take * d;
        needed -= take;
        if (!needed)
            threshold = d;
    }
    U excess = 0;
    for (U d = threshold + 1; d < histogram.size(); ++d)
        excess += histogram[d] * (d - threshold);
    assert(excess + k * threshold == top_sum);
    assert(vertex && largest);
    assert(moment <= std::numeric_limits<U>::max() && total <= moment);
    std::cout << k << '\t' << vertex << '\t' << vertex - inside << '\t'
              << high - peak << '\t' << vertex - largest << '\t'
              << histogram.size() - 1 << '\t' << threshold << '\t' << excess << '\t'
              << top_sum << '\t' << U(moment) << '\t' << U(total) - parts[peak].span
              << '\t' << (top_sum < low) << '\t' << (vertex - largest <= k)
              << '\n' << std::flush;
}
} // namespace

int main(int argc, char **argv) {
    assert(argc == 2);
    auto last = std::stoull(argv[1]);
    assert(1 <= last && last <= 180000);
    using namespace PracticalTree;
    Table table(3 * last * last + margin);
    std::vector<U> terminal(margin);
    std::vector<U> scales;
    for (U i = 1; i <= last; i *= 2) {
        scales.push_back(i);
        if (i >= 4 && i + i / 2 <= last)
            scales.push_back(i + i / 2);
    }
    if (scales.back() != last)
        scales.push_back(last);
    std::cout << "k\tvertices\tparts\tlargest_part_ends\toutside\tmax_gap\tthreshold"
                 "\texcess\ttop_sum\tsum_squares\toutside_gap_sum\tH1\tH2_witness\n";
    for (U k : scales)
        check(table, k, terminal);
}
