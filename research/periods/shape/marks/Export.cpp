// Keep all orders of the blocked marked recurrence while each head is live.
#define main small_main
#include "../../compact/compact.cpp"
#undef main
#include "Layout.hpp"
namespace marked {
struct Output {
    ofstream file;
    int level;
    Size rows = 0, cells = 0;
    Output(const string &key, int l) : level(l) {
        file.exceptions(ios::badbit | ios::failbit);
        file.open(name(key, l), ios::binary);
        Header h{identifier, n, l};
        file.write(reinterpret_cast<const char *>(&h), sizeof(h));
    }
    void store(int b, int c, int d) {
        Id id = d;
        if (c)
            id = dir[id].child + c;
        if (b)
            id = dir[id].child + b;
        const auto &v = dir.at(id);
        assert(v.b == b && dir.at(v.tail).b == c && dir.at(dir.at(v.tail).tail).b == d);
        assert(v.end == end(n, b, c, d) && v.end > 2 * b && ((v.level == 3) == (level == 3)));
        encode(id);
    }
    void encode(Id id) {
        const auto &v = dir.at(id);
        int b = v.b;
        if (level == 4) {
            assert(v.level >= 4 && v.cut < v.end);
            file.write(reinterpret_cast<const char *>(&id), sizeof(id));
            file.write(reinterpret_cast<const char *>(&v.b), sizeof(v.b));
            file.write(reinterpret_cast<const char *>(&v.end), sizeof(v.end));
        }
        int m0 = 2 * b + 1;
        Integer line[Max];
        Size peak = 0;
        for (int m = m0; m <= v.end; m++) {
            I x = m <= v.cut ? lookup(id, m) : front.at(v.temp + m);
            assert(x > 0);
            line[m - m0] = x;
            peak = max(peak, Size(x));
        }
        // Store every element in the row with the fewest common bytes.
        int width = (bit_width(peak) + 7) / 8;
        char encoded[8 * Max + 1];
        encoded[0] = char(width);
        int at = 1;
        for (int m = m0; m <= v.end; m++) {
            memcpy(encoded + at, &line[m - m0], 8);
            at += width;
        }
        file.write(encoded, at);
        rows++;
        cells += v.end - 2 * b;
    }
    void head(int b) {
        for (int k = level == 2 ? 0 : 3; k <= level; k++) {
            block(n, b, k, [&](int c, int d) { store(b, c, d); });
        }
    }
    void finish() {
        Size pad = 0;
        file.write(reinterpret_cast<const char *>(&pad), 8);
        file.close();
        cerr << level << " : " << rows << " rows, " << cells << " values\n";
    }
};
void export_counts(const string &key) {
    target = 2 * n / 3;
    init();
    build_dir();
    Output pairs(key, 2), triples(key, 3), deep(key, 4);
    for (const auto &v : dir)
        assert(v.level < 4 || v.cut < v.end);
    for (int lo = 1; lo <= target;) {
        int x = min(target, 3 * lo / 2);
        cerr << "Base " << lo << " to " << x << " @" << omp_get_wtime() - start << endl;
#pragma omp parallel for schedule(dynamic, 64)
        for (Id j = 0; j < base_order.size(); j++)
            apply<false>(base_order[j], lo, x);
        lo = x + 1;
    }
    Size visited = 0;
    for (int b = n / 3; b >= 0; b--) {
        for (int k = 7; k >= 0; k--) {
            auto u = batches[b][k];
            if (u.first == u.last)
                continue;
#pragma omp parallel for schedule(dynamic, 32) if (u.last - u.first >= 128)
            for (Id j = u.first; j < u.last; j++) {
                Id id = order[j];
                apply<true>(id, dir[id].cut + 1, n);
            }
            if (k >= 4)
                for (Id j = u.first; j < u.last; j++)
                    deep.encode(order[j]);
            visited += u.last - u.first;
        }
        pairs.head(b);
        triples.head(b);
        if (b % 50 == 0)
            cerr << "head " << b << " rows " << visited << " @" << omp_get_wtime() - start << endl;
    }
    assert(visited == order.size());
    assert(pairs.rows + triples.rows + deep.rows == dir.size());
    pairs.finish();
    triples.finish();
    deep.finish();
}
} // namespace marked
int main(int argc, char **argv) {
    assert(argc == 4);
    start = omp_get_wtime();
    n = stoi(argv[1]);
    assert(16 <= n && n <= marked::maxBudget);
    cout.exceptions(ios::badbit | ios::failbit);
    marked::export_counts(argv[2]);
    shape("starts.tsv", argv[3]);
    results();
    cout.flush();
    cerr << "finished in " << omp_get_wtime() - start << " seconds" << endl;
}
