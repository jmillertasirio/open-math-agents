// Checkpoints of prices on independent-mark families.
#pragma once
#include "Index.hpp"
#include <set>
#include <sstream>
namespace estimates {
using namespace std;
using steps::I, steps::R;
struct Entry {
    I n;
    R value;
};
struct Profile {
    int coeff;
    vector<int> weights;
    vector<Entry> pre;
    string key(int d) const {
        string name = "A" + to_string(coeff > 0 ? d : -d);
        for (auto i = weights.rbegin(); i != weights.rend(); i++)
            name += "_" + to_string(*i);
        return name;
    }
    R price(int d, I n) const {
        I q = (n + 2 * d - 1) / (2 * d);
        auto it =
            lower_bound(pre.begin(), pre.end(), q, [](const Entry &e, I q) { return e.n < q; });
        assert(it != pre.end());
        return it->value * abs(coeff);
    }
    void load(int d) {
        ifstream file(key(d) + ".bin", ios::binary);
        assert(file);
        while (file.peek() != char_traits<char>::eof()) {
            Entry z;
            checkpoint::get(file, &z, 1);
            assert(isfinite(z.value) && z.value >= 0);
            if (pre.empty())
                assert(z.n == 0 && z.value == 0);
            else
                assert(z.n > pre.back().n && z.value >= pre.back().value);
            pre.push_back(z);
        }
        assert(!pre.empty() && pre.back().n * 2 * d >= layers::Max);
        if (d == 7 || d == 8 ||
            ((d == 16 || d == 32) && int(weights.size()) == int(bit_width(unsigned(d))) - 1)) {
            assert(coeff == 1);
            ifstream alt("subset" + to_string(d) + ".bin", ios::binary);
            for (auto &x : pre) {
                Entry y;
                checkpoint::get(alt, &y, 1);
                assert(x.n == y.n && y.value >= 0);
                x.value = min(x.value, y.value);
            }
        }
    }
};
struct Families {
    vector<Profile> part[256];
    void read(int lo, int hi, bool total = false) {
        assert(lo >= 7 && hi <= (total ? 128 : 64) && (lo >= 32 || !total));
        set<string> chosen;
        if (!total) {
            ifstream jobs("compute.txt");
            assert(jobs);
            string s;
            while (getline(jobs, s)) {
                replace(s.begin(), s.end(), ' ', '_');
                assert(chosen.insert("A" + s).second);
            }
            for (auto [d, v] : {pair(7, vector<int>{4, 2}), pair(8, vector<int>{4, 2, 1})})
                if (lo <= d && d <= hi) {
                    part[d].push_back({1, v, {}});
                }
        }
        ifstream in(total ? "total-weights.txt" : "signed-weights.txt");
        assert(in);
        int d, k, c;
        while (in >> d >> k >> c) {
            assert(9 <= d && d <= 128 && k >= 1 && k <= 7 && c);
            Profile x{c, vector<int>(k), {}};
            for (int &v : x.weights)
                in >> v;
            assert(in && accumulate(x.weights.begin(), x.weights.end(), 0) == d - 1);
            assert(is_sorted(x.weights.rbegin(), x.weights.rend()) && x.weights.back() > 0);
            if (total)
                assert(c > 0);
            if (lo <= d && d <= hi)
                part[d].push_back(move(x));
        }
        assert(in.eof());
        for (int i = lo; i <= hi; i++) {
            assert(!part[i].empty());
            for (auto &r : part[i]) {
                if (chosen.contains(r.key(i)))
                    r.load(i);
                else
                    assert(i >= 32);
            }
        }
    }
    R value(int d, I n) const {
        R y = 0;
        assert(!part[d].empty());
        for (auto &r : part[d])
            y += r.price(d, n);
        return y;
    }
};
} // namespace estimates
