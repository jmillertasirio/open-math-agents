// Use the exact marked-border recurrence in the companion experiment.
#define main marked_border_program
#include "../count.cpp"
#undef main

int main(int argc, char **argv) try {
    if (argc != 2)
        throw std::invalid_argument("usage: starts MAX_LENGTH");
    std::size_t last;
    int n = std::stoi(argv[1], &last);
    if (last != std::string(argv[1]).size() || n < 1 || n > 2048)
        throw std::invalid_argument("use 1..2048");
    Spectrum s(n);
    std::vector<Count> totals(n + 1), two(n + 1), three(n + 1), charge(n + 1), height(n + 1);
    for (int m = 0; 3 * m + 2 <= n; ++m) {
        totals[m] = s.count(m);
        for (int u = 0; u <= m; ++u) {
            int b = m - u;
            Borders marks;
            marks.add(b);
            Count x = s.count(m, marks);
            if (u > 0) {
                height[m] = narrow(Wide(height[m]) + x);
                charge[m] = narrow(Wide(charge[m]) + (b % 2 ? -x : x));
            }
            int j = 3 * m + 2 + u, k = 4 * m + 3 + 2 * u;
            if (j <= n)
                two[j] = narrow(Wide(two[j]) + x);
            if (k <= n)
                three[k] = narrow(Wide(three[k]) + x);
        }
    }
    std::cout << "n\tstep2\tstep3\tcount\tcharge\theight\n";
    for (int i = 0; i <= n; ++i) {
        std::cout << i << '\t' << two[i] << '\t' << three[i];
        if (3 * i + 2 <= n)
            std::cout << '\t' << totals[i] << '\t' << charge[i] << '\t' << height[i];
        else
            std::cout << "\t-\t-\t-";
        std::cout << '\n';
    }
    if (!std::cout)
        throw std::runtime_error("output failed");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
