#pragma once
#include "Bound.hpp"
namespace forest {
#ifdef BANDS
constexpr int lastRoot = 64;
#else
constexpr int lastRoot = 11;
#endif
using Roots = std::array<R, lastRoot + 1>;
struct Plan {
    int lo, hi, a, b;
    vector<Job> jobs;
    Plan(int k) {
        ifstream f("plan" + to_string(k));
        int n;
        f >> lo >> hi >> n;
        assert(f && hi == k && lo >= 0 && lo < hi && hi <= maxN && n > 0);
        a = at(lo);
        b = at(hi);
        assert(at(lo + 1) == a + 1 && at(hi + 1) == b + 1);
        jobs.resize(n);
        for (auto &q : jobs) {
            int t, s;
            f >> q.cut >> t;
            assert(f && t >= 1 && t <= 10 && q.cut >= -1 && q.cut <= 32 && q.cut != 1);
            q.d.resize(t);
            for (int &v : q.d) {
                f >> v;
                assert(f && v >= 1 && v <= maxN);
            }
            assert(q.d.front() <= lastRoot);
            f >> q.coef >> s;
            assert(f && q.coef != 0 && s >= 0 && s <= slots && (q.cut == 0 || s <= 3));
            q.b.resize(s);
            for (int &v : q.b) {
                f >> v;
                assert(f && v >= 1 && v <= maxN);
            }
            assert(q.d.back() > accumulate(q.b.begin(), q.b.end(), 0));
        }
        f >> ws;
        assert(f.eof());
    }
};
} // namespace forest
