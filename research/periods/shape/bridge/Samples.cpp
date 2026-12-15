// Convert conditional weighted pairs to three families of finite input tables.
#include "Peaks.hpp"
#include <numeric>
namespace sample {
using bounds::Big;
using checkpoint::put, checkpoint::get;
using Row = vector<Value>;
int ix(int i, int j) {
    return i * (i + 1) / 2 + j;
}
int at(int i, int j) {
    return i >= j ? ix(i, j) : ix(j, i);
}
int sign(int i) {
    return 1 - 2 * (i & 1);
}
void single_peak(ofstream &out, int m, const vector<I> &v, const vector<I> &free) {
    Peak s;
    I sum = 0;
    for (I x : v) {
        assert(x >= 0 && sum < INT64_MAX - x);
        sum += x;
    }
    assert(Big(sum) * (1 + m / 8) < INT64_MAX);
    for (int k = 0; k <= 1; k++) {
        vector<I> suff(m + 2);
        for (int j = m; j >= 1; j--) {
            I x = v[j] - (k ? free[j == m ? 0 : j] : 0);
            assert(x >= 0);
            suff[j] = suff[j + 1] + sign(j) * x;
        }
        for (int i = 0; i < Q; i++) {
            auto u = suff;
            s.run(m, 0, i, 4 << i, k, u);
        }
    }
    put(out, &s, 1);
}
void pair_peak(ofstream &out, int m, const Row &v) {
    Peak r;
    for (int b = 0; b < 2; b++) {
        vector<I> x[Q];
        for (int i = 0; i < Q; i++)
            x[i].resize(((4 << i) + 1) * m + 1);
        vector<I> a(m + 2);
        for (int y = 0; y <= m; y++) {
            for (int j = m; j >= 1; j--) {
                Value w = v[at(j, y)];
                I u = b ? w.s : w.a;
                a[j] = a[j + 1] + sign(j) * u;
            }
            for (int i = 0; i < Q; i++) {
                I *dest = x[i].data() + y * (4 << i);
                for (int j = 1; j <= m; j++)
                    dest[j] += a[j];
            }
        }
        for (int i = 0; i < Q; i++)
            r.run(m, 1, i, 4 << i, b, x[i]);
    }
    put(out, &r, 1);
}
void pairs(ifstream &f, ifstream &w, ofstream &out, ofstream &charges, ofstream &fifths, int m,
           const vector<I> &v, const vector<I> &free) {
    static vector<Row> small(S / 2 + 1);
    static Row removed(ix(S + 1, 0));
    if (m & 1) {
        auto &b = small[m / 2];
        for (size_t i = 0; i < b.size(); i++) {
            removed[i].a += b[i].a;
            removed[i].s += b[i].s;
        }
        Row().swap(b);
    }
    Row p(ix(m + 1, 0));
    get(f, p.data(), p.size());
    int check;
    w >> check;
    assert(check == m);
    Big sum = 0;
    for (int i = 0; i <= m; i++) {
        Value t;
        w >> t.a >> t.s;
        assert(w && t.a == v[i] && t.a == p[ix(i, i)].a && t.s == p[ix(i, i)].s && free[i] <= v[0]);
        Big s = 0;
        for (int j = 0; j <= m; j++) {
            Value y = p[at(i, j)];
            assert(y.a >= 0 && y.a <= v[i] && -Big(y.a) * (m + 1) <= y.s &&
                   y.s <= Big(y.a) * (m + 1));
            s += sign(j) * y.a;
            sum += y.a;
        }
        assert(s == t.s);
    }
    assert(sum * (m + 10) < INT64_MAX);
    Row both(p.size());
    Row counts[2];
    for (int r = 2; r <= 4; r++) {
        for (auto &a : counts)
            a.assign((r + 1) * m + 1, {});
        for (int i = 0, b = 0; i <= m; i++)
            for (int j = 0; j <= i; j++, b++) {
                Value x = p[b], u = i < m ? removed[b] : removed[ix(j == m ? 0 : j, 0)];
                Value y{x.a - u.a, x.s - u.s - sign(m) * u.a};
                assert(0 <= y.a && y.a <= x.a && -Big(y.a) * (m + 1) <= y.s &&
                       y.s <= Big(y.a) * (m + 1));
                both[b] = {x.a, y.a};
                int c = sign(i) + sign(j);
                auto add = [&](int t) {
                    auto &a = counts[0][t];
                    auto &b = counts[1][t];
                    a.a += x.a;
                    a.s += x.s + c * x.a;
                    b.a += y.a;
                    b.s += y.s + c * y.a;
                };
                add(r * i + j);
                if (i != j)
                    add(i + r * j);
            }
        for (const auto &a : counts)
            put(charges, a.data(), a.size());
    }
    pair_peak(out, m, both);
    fifth::Rank rank;
    vector<I> row(m + 4);
    for (int u = 0; u <= m; u++) {
        for (int j = 0; j <= m; j++)
            row[j] = p[at(u, j)].a;
        rank.one(m, u, row.data());
    }
    put(fifths, &rank, 1);
    if (m <= S / 2)
        small[m] = move(p);
}
void run(char **argv) {
    ifstream h(argv[1]), w(argv[2]), f(argv[3], ios::binary);
    ofstream out("movement.bin", ios::binary), charges("signed.bin", ios::binary),
        fifths("fifth.bin", ios::binary);
    vector<I> free(B + 1);
    vector<vector<I>> one(B + 1);
    for (int m = 0; m <= B; m++) {
        if (m & 1) {
            int k = m / 2;
            for (int j = 0; j <= k; j++)
                free[j] += one[k][j];
        }
        int n;
        h >> n;
        assert(n == m);
        auto &v = one[m];
        v.resize(m + 1);
        for (I &x : v)
            h >> x;
        assert(h && v[0] == v[m]);
        single_peak(out, m, v, free);
        if (m <= S)
            pairs(f, w, out, charges, fifths, m, v, free);
    }
    assert(f.peek() == char_traits<char>::eof());
    h >> ws;
    assert(h.eof());
    out.close();
    charges.close();
    fifths.close();
    assert(out && charges && fifths);
    cout << "Checked all signed pair marginals through " << S << ", computed peaks through " << B
         << "\n";
}
} // namespace sample
int main(int argc, char **argv) {
    assert(argc == 4);
    sample::run(argv);
}
