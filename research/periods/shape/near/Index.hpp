// Prices for a signed difference, a pair of designated marks, or part
// of a second expansion. Endpoints refer to the unnormalized argument.
#pragma once
#include "../bridge/Marked.hpp"
#include <map>
namespace layers {
using namespace marker;
using Pair = array<R, 2>;
constexpr int Max = 1 << 18, last = 1024 + 8 * 256;
enum Role { Delta, Odd, Designated, Inner, Free };
struct Key {
    int role, d, e, w;
    // For a free extension keep the actual residual weights.
    array<int, 3> weight{};
    auto operator<=>(const Key &) const = default;
};
struct Index {
    map<Key, vector<Pair>> rows;
    void write(const string &file) {
        ofstream f(file, ios::binary);
        int n = rows.size();
        checkpoint::put(f, &n, 1);
        for (auto &[k, v] : rows) {
            assert(v.size() == last + 1);
            checkpoint::put(f, &k, 1);
            checkpoint::put(f, v.data(), v.size());
        }
        f.close();
        assert(f);
    }
    void open(const string &file) {
        ifstream f(file, ios::binary);
        int n;
        checkpoint::get(f, &n, 1);
        assert(n >= 1 && n <= 512);
        for (int i = 0; i < n; i++) {
            Key k;
            checkpoint::get(f, &k, 1);
            auto &v = rows[k];
            assert(v.empty());
            v.resize(last + 1);
            checkpoint::get(f, v.data(), v.size());
            for (int j = 1; j <= last; j++)
                for (int t = 0; t < 2; t++)
                    assert(isfinite(v[j][t]) && v[j][t] >= v[j - 1][t] && v[j - 1][t] >= 0);
        }
        assert(f.peek() == char_traits<char>::eof());
    }
    R free_upper(int d, I c, I n, array<int, 3> a, R current) const {
        if (n * c > Max)
            return current;
        I p = c / (2 * d);
        assert(has_single_bit(uint64_t(p)) && c == 2 * d * p);
        int w = c - (d - 1) + a[0] + a[1] + a[2];
        if (w >= c)
            return current;
        Key k{Free, d, int(countr_zero(uint64_t(p))), w, a};
        auto it = rows.find(k);
        if (it == rows.end())
            return current;
        auto &v = it->second[steps::lookup(n * c)];
        return min(current, max(v[0], v[1]));
    }
};
} // namespace layers
