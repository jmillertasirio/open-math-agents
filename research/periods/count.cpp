// A005434, exact integer experiments with the recurrence in Count.lean.
// Build with g++ -std=c++17 -O3 -o count count.cpp
// This program provides independent numerical evidence. The formal
// verification uses the different, untrusted generator in generate.py.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Count = std::int64_t;
using Wide = __int128;

// Length is capped at 4096. Each sum has at most 4096 terms, each
// Möbius weight has absolute value at most 4096, and all recursively
// returned counts fit in a signed 64-bit word. Use 128 bits for sums.
Count narrow(Wide x) {
    if (x < std::numeric_limits<Count>::min() || x > std::numeric_limits<Count>::max())
        throw std::overflow_error("value outside the signed 64-bit range");
    return static_cast<Count>(x);
}

// Positive required borders, in strictly decreasing order. Length 0
// is present in every border set. Exhausting the buffer is an error.
struct Borders {
    std::array<std::uint16_t, 15> a{};
    int largest() const { return a[0]; }
    bool operator==(const Borders &other) const { return a == other.a; }
    void pop() {
        std::move(a.begin() + 1, a.end(), a.begin());
        a.back() = 0;
    }
    void add(int r) {
        if (r == 0) return;
        for (auto i = a.begin(); i != a.end(); ++i) {
            if (*i == r) return;
            if (*i < r) {
                if (a.back()) throw std::length_error("too many required borders");
                std::move_backward(i, a.end() - 1, a.end());
                *i = static_cast<std::uint16_t>(r);
                return;
            }
        }
        throw std::length_error("too many required borders");
    }
};

struct Hash {
    std::size_t operator()(const Borders &s) const {
        std::uint64_t h = 1;
        for (auto i : s.a) {
            if (!i) break;
            h = h * 0x9e3779b97f4a7c15ULL + i;
        }
        h ^= h >> 27;
        h *= 0x94d049bb133111ebULL;
        return h ^ (h >> 31);
    }
};

struct Row {
    std::vector<Count> answers;
    Wide partial = 0;
};

class Spectrum {
    std::vector<int> M;
    std::unordered_map<Borders, Row, Hash> rows;
    std::uint64_t calls = 0, states = 0;
public:
    explicit Spectrum(int n) : M(n + 2) {
        M[1] = 1;
        for (int i = 1; i <= n; ++i)
            for (int j = i + i; j <= n; j += i)
                M[j] -= M[i];
        for (int i = 1; i <= n; ++i) M[i] += M[i-1];
    }

    Count count(int n, Borders s = {}) {
        ++calls;
        if (s.largest() > n) throw std::logic_error("invalid required border");
        if (!n) return 1;
        if (s.largest() == n) s.pop();
        int b;
        while ((b = s.largest()) * 2 >= n) {
            int p = n - b;
            s.pop();
            int left = s.largest();
            // Contract repeatedly, stopping before the next contraction
            // would pass a remaining mark or leave length less than p.
            int steps = std::min(n / p - 1, (n - left) / p);
            n -= steps * p;
            if (n == left) s.pop();
            s.add(n - p);
        }
        Row &row = rows[s];  // Rehash preserves references to elements.
        int idx = n - 2*b - 1;
        while (int(row.answers.size()) <= idx) {
            int m = 2*b + 1 + int(row.answers.size());
            ++states;
            // On changing length, the free sum grows only at odd lengths.
            if (m % 2 == 1) row.partial += count(m/2, s);
            Wide ans = row.partial;
            for (int d = 1; 2*d <= m; ++d) {
                int mult = M[m/(2*d)];
                if (!mult) continue;
                Borders t = s;
                int len = (d > b) ? d + m % d : m - d;
                t.add(len - d);
                ans += Wide(mult) * count(len, t);
            }
            if (ans <= 0 || int(row.answers.size()) != m - 2*b - 1)
                throw std::logic_error("invalid state in count recurrence");
            row.answers.push_back(narrow(ans));
        }
        return row.answers[idx];
    }

    Wide shift(int n, int d) {
        Borders b;
        b.add(n % d);
        return Wide(M[n/(2*d)]) * count(d + n % d, b);
    }

    void stats() const {
        std::cerr << " rows=" << rows.size() << " states=" << states
                  << " calls=" << calls << std::endl;
    }
};

Wide change(const std::vector<Count> &v, int n) {
    return Wide(v[n]) - v[n-1] - v[n-12] + v[n-13];
}

int main(int argc, char **argv) try {
    const bool marked = argc == 3 && std::string(argv[2]) == "--marks";
    if (argc != 2 && !marked)
        throw std::invalid_argument("usage: count N [--marks]");
    std::size_t digits;
    int N = std::stoi(argv[1], &digits);
    if (digits != std::string(argv[1]).size() || N < 1 || N > (marked ? 24 : 4096))
        throw std::invalid_argument("use 1..4096, or 1..24 for --marks");
    Spectrum s(N);
    if (marked) {
        for (int n = 0; n <= N; ++n)
            for (int j = 0; j <= n; ++j)
                for (int i = 0; i <= j; ++i) {
                    Borders b;
                    b.add(i);
                    b.add(j);
                    std::cout << n << ' ' << i << ' ' << j << ' ' << s.count(n, b) << '\n';
                }
        return 0;
    }
    std::vector<Count> A{1}, D{0}, R{0};
    auto start = std::chrono::steady_clock::now();
    std::cout << "k\ta\tD\tR\tdelta\tgap\tH1_slack\tH2_slack\n";
    bool fail = false;
    for (int k = 1; k <= N; ++k) {
        A.push_back(s.count(k));
        Wide large = 0, small = 0;
        for (int i = 0; 2*i < k; ++i) large += A[i];
        for (int d = k/4 + 1; 2*d <= k; ++d) large += s.shift(k,d);
        for (int d = 1; 6*d <= k; ++d) small += s.shift(k,d);
        D.push_back(narrow(large));
        R.push_back(narrow(small));
        if (large + small != A[k]) throw std::logic_error("band sum mismatch");
        std::cout << k << '\t' << A[k] << '\t' << D[k] << '\t' << R[k] << '\t'
                  << A[k] - A[k-1];
        if (k >= 14) {
            Wide gap = change(A,k);
            Wide h1 = 2 * change(D,k) - A[(k-1)/4];
            Wide h2 = 2 * change(R,k) + A[(k-1)/4];
            std::cout << '\t' << narrow(gap) << '\t' << narrow(h1) << '\t' << narrow(h2);
            if (gap <= 0 || h1 <= 0 || h2 < 0) {
                std::cerr << "Inequality failed at n = " << k-13 << std::endl;
                fail = true;
            }
        } else {
            std::cout << "\tNA\tNA\tNA";
        }
        std::cout << '\n';
        if (k % 100 == 0 || k == N) {
            std::cout.flush();
            std::cerr << k << " " << std::chrono::duration<double>(
                std::chrono::steady_clock::now() - start).count() << "s";
            s.stats();
        }
    }
    return fail ? 1 : 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 2;
}
