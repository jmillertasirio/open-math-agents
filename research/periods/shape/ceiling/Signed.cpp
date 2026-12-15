// Adverse contributions for each number of independent choices.
#define IMPORT_RANKS
#include "../near/Tuned.cpp"
#undef IMPORT_RANKS
namespace ranks {
string stringceil(R x) {
    assert(isfinite(x) && x >= 0 && x < 0x1p110L);
    __int128_t t = __int128_t(ceil(x));
    string s;
    do {
        s += char('0' + t % 10);
        t /= 10;
    } while (t);
    reverse(s.begin(), s.end());
    return s;
}
void report() {
    prepare();
    jobs[1].read(7, 64);
    int end = lookup(65536);
    for (int d = 7; d <= 64; d++) {
        auto all = std::move(jobs[1].part[d]);
        for (int f = 1; f <= 6; f++) {
            auto &b = jobs[1].part[d];
            b.clear();
            for (auto &r : all)
                if (int(r.weights.size()) == f)
                    b.push_back(r);
            if (b.empty())
                continue;
            full[1][d].fill(0);
            solve(d, 1, 0, end);
            for (int i = first; i <= end; i++)
                cout << d << "\t" << f << "\t" << counts::rows[i].n << "\t"
                     << stringceil(full[1][d][i]) << "\n";
        }
    }
    cout.flush();
}
} // namespace ranks
int main() {
    bounds::start_rounding();
    std::cout.exceptions(std::ios::badbit | std::ios::failbit);
    ranks::report();
    bounds::check_rounding();
}
