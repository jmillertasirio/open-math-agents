// The same age, height and projected-list bounds used by the previous window.
#include "Tables.hpp"
int main(int argc, char **argv) {
    assert(argc == 3);
    bounds::start_rounding();
    counts::prepare(argv[1], argv[2]);
    steps::build();
    checkpoint::save("moments.bin", counts::rows);
    checkpoint::save("basic.bin", steps::result);
    const auto &t = bounds::cores::table;
    std::vector<checkpoint::Core> entries;
    for (size_t i = 1; i < t.size(); i++) {
        const auto &g = t[i];
        int64_t d = t[i - 1].m + 2;
        if (d > 1 << 20)
            break;
        for (int f = 1; f <= g.f; f++) {
            auto z = g.factors[f];
            if (z == steps::Z{})
                continue;
            assert(f <= 20);
            for (auto v : z)
                assert(v >= 0 && std::isfinite(v));
            entries.push_back({std::max(d, int64_t(1) << f), f, z});
        }
    }
    std::ofstream out("profiles.bin", std::ios::binary);
    int n = entries.size();
    checkpoint::put(out, &n, 1);
    checkpoint::put(out, entries.data(), n);
    out.close();
    assert(out);
    std::cout << counts::rows.size() << " cumulative rows and " << entries.size()
              << " projection weights\n";
    bounds::check_rounding();
}
