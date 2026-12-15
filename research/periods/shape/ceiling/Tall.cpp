// Parts with d>=256 and a lower bound on the free gap.
#define IMPORT_TALL
#include "../bridge/Ranks.cpp"
#undef IMPORT_TALL
int main(int argc, char **argv) {
    assert(argc == 2);
    int floor = std::stoi(argv[1]);
    assert(16 <= floor && floor <= 256);
    using namespace ranks;
    bounds::start_rounding();
    prepare();
    ifstream f("profiles.bin", ios::binary);
    int count;
    checkpoint::get(f, &count, 1);
    assert(0 < count && count < 100000);
    vector<Core> v(count);
    checkpoint::get(f, v.data(), v.size());
    assert(f.peek() == char_traits<char>::eof());
    for (auto &r : v)
        if (r.d >= 256 && r.d <= 4096)
            charge(r, floor);
    cout.exceptions(ios::badbit | ios::failbit);
    for (int i = low; i <= lookup(65536); i++) {
        auto n = counts::rows[i].n;
        R x = tail[i] + n + 1;
        assert(0 <= x && x < 0x1p62L);
        R y = 2 * cap[i][4];
        assert(y > 0 && y < 0x1p62L);
        cout << n << "\t" << int64_t(ceil(x)) << "\t" << int64_t(ceil(y)) << "\n";
    }
    cout.flush();
    bounds::check_rounding();
}
