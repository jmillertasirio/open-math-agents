#pragma once
#include "Index.hpp"
#include "../bridge/RunBounds.hpp"
namespace subsets {
void run(int depth, int lineDepth, int stride) {
    layers::Index feed;
    feed.open("layer4.bin");
    string key = "A" + to_string(Sign * D);
    for (int j = 1; j < S; j *= 2)
        key += "_" + to_string(V[j]);
    ifstream f(key + ".peak");
    assert(f);
    array<vector<I>, 19> direct;
    for (auto &row : direct) {
        int m;
        f >> m;
        assert(f && m >= 0 && m <= 1537);
        row.resize(m + 1);
        for (auto &x : row)
            f >> x;
        assert(f && row[0] == 0 && is_sorted(row.begin(), row.end()));
    }
    f >> ws;
    assert(f.eof());
    auto full = [&](int mask, I C, I n, R current) {
        if (Sign < 0 || mask == S - 1 || popcount(unsigned(S - 1 - mask)) > 3)
            return current;
        array<int, 3> a{};
        int b = 0;
        for (int j = 1; j < S; j *= 2)
            if (!(j & mask))
                a[b++] = V[j];
        return feed.free_upper(D, C, n, a, current);
    };
    auto prefix = [&](int p, I n, R current) {
        const auto &row = direct.at(p);
        if (n >= I(row.size()))
            return current;
        return min(current, R(row[n]));
    };
    prepare();
    auto table = prices(depth, lineDepth, stride, full, prefix);
    assert(table.back().n * 2 * D >= layers::Max);
    checkpoint::save((key + ".bin").c_str(), table);
}
} // namespace subsets
