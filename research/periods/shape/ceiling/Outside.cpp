// Two adverse equations with first free gap P greater than a specified limit.
#define IMPORT_RANKS
#include "../near/Tuned.cpp"
#undef IMPORT_RANKS
#include <omp.h>
namespace outside {
using namespace ranks;
string amount(R y) {
    assert(0 <= y && y < 0x1p100L);
    __int128_t v = __int128_t(ceil(y));
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
void run(int L, I n) {
    assert(L >= 16 && n >= 8192 && n <= 65536);
    prepare();
    int end = lookup(n);
    assert(counts::rows[end].n == n);
    jobs[0].read(32, 128, true);
    ifstream in("later-weights.txt");
    assert(in);
    int d, k, c;
    while (in >> d >> k >> c) {
        assert(d >= 129 && d <= 255 && k >= 1 && k <= F && c > 0);
        Profile row{c, vector<int>(k), {}};
        for (int &x : row.weights)
            in >> x;
        assert(in && row.weights.back() > 0 && is_sorted(row.weights.rbegin(), row.weights.rend()));
        assert(accumulate(row.weights.begin(), row.weights.end(), 0) == d - 1);
        jobs[0].part[d].push_back(move(row));
    }
    assert(in.eof());
    for (int d = 32; d <= 255; d++)
        assert(!jobs[0].part[d].empty());
#pragma omp parallel
    {
        bounds::start_rounding();
#pragma omp for schedule(dynamic, 1)
        for (int d = 32; d <= 255; d++)
            if (d * (L + 1) <= n)
                solve(d, 0, L, end);
        bounds::check_rounding();
    }
    // Also price the profiles left when the largest power in each of
    // steps 48, 64, and 128 is treated directly.
    for (int d : {48, 64, 128}) {
        auto &a = jobs[0].part[d];
        int u = d == 48 ? 5 : d == 64 ? 6 : 7;
        auto take = erase_if(a, [u](const Profile &x) { return int(x.weights.size()) == u; });
        assert(take == (d == 48 ? 5u : 1u));
        full[0][d].swap(full[1][d]);
        if (d * (L + 1) <= n)
            solve(d, 0, L, end);
        full[0][d].swap(full[1][d]);
    }
    cout.exceptions(ios::badbit | ios::failbit);
    for (int i = first; i <= end; i++) {
        cout << counts::rows[i].n;
        for (int d = 32; d <= 255; d++) {
            R y = full[0][d][i];
            cout << "\t" << amount(y);
        }
        for (int d : {48, 64, 128}) {
            R y = full[1][d][i];
            cout << "\t" << amount(y);
        }
        cout << "\n";
    }
    cout.flush();
}
} // namespace outside
int main(int argc, char **argv) {
    assert(argc == 3);
    bounds::start_rounding();
    outside::run(std::stoi(argv[1]), std::stoi(argv[2]));
    bounds::check_rounding();
}
