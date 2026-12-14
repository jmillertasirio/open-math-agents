// Height and alternating border sums, by direct enumeration of gap lists.
// All lengths include the empty and full periods. A list of h positive gaps
// at length n has exactly h proper borders (including zero if n > 0).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using I = std::int64_t;
constexpr int cap = 1024;
struct Tally {
    I count = 0, charge = 0, square = 0, absolute = 0;
    void add(int s, int dir = 1) {
        count += dir;
        charge += dir * s;
        absolute += dir * std::abs(s);
        square += dir * s * s;
    }
    void add(const Tally &s) {
        count += s.count;
        charge += s.charge;
        square += s.square;
        absolute += s.absolute;
    }
};

struct Search {
    int n;
    std::vector<std::vector<Tally>> forced, fresh;
    int gaps[cap + 1] = {};
    explicit Search(int n)
        : n(n), forced(n + 1, std::vector<Tally>(n + 1)), fresh(n + 1, std::vector<Tally>(n + 2)) {}
    // Process all possible gaps p preceding the current tail.
    // s includes the full length m of that tail.
    void visit(int m, int h, int s) {
        const int rest = n - m;
        if (h) {
            int q = gaps[h - 1];
            int p = 0;
            for (int i = h; i > 0;) {
                p += gaps[--i];
                if (p > rest)
                    break;
                if (p == q || p % q != 0) {
                    int a = p + m;
                    forced[h + 1][a].add(s);
                    if (p <= n - a) {
                        gaps[h] = p;
                        visit(a, h + 1, s + 1 - 2 * (a % 2));
                    }
                }
            }
        }
        // All p > m contribute once, with no change to the proper charge.
        if (m < rest) {
            fresh[h + 1][2 * m + 1].add(s);
            fresh[h + 1][n + 1].add(s, -1);
            // The next gap will be at least p. Only these p can extend.
            for (int p = m + 1; p <= rest / 2; ++p) {
                gaps[h] = p;
                visit(m + p, h + 1, s + 1 - 2 * ((m + p) % 2));
            }
        }
    }
    void run() {
        visit(0, 0, 1);
        std::cout << "n\th\tcount\tcharge\tsquare\tabsolute\n0\t0\t1\t0\t0\t0\n";
        for (int i = 1; i <= n; ++i) {
            for (int h = 1; h <= i; ++h) {
                fresh[h][i].add(fresh[h][i - 1]);
                Tally r = fresh[h][i];
                r.add(forced[h][i]);
                if (r.count)
                    std::cout << i << '\t' << h << '\t' << r.count << '\t' << r.charge << '\t'
                              << r.square << '\t' << r.absolute << '\n';
            }
        }
        if (!std::cout)
            throw std::runtime_error("output failed");
    }
};
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2)
        throw std::invalid_argument("usage: census LENGTH");
    std::size_t end;
    int n = std::stoi(argv[1], &end);
    if (end != std::string(argv[1]).size() || n < 1 || n > cap)
        throw std::invalid_argument("use 1..1024");
    const auto start = std::chrono::steady_clock::now();
    Search(n).run();
    std::cerr << std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count()
              << " s\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
