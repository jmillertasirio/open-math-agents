// Propagate the least starting value of each branch along increasing edges.
// Memory for pending edges depends on the longest step, not on the length of a path.
#include "Practical.h"

namespace {
using namespace PracticalTree;

struct Slot {
    U birth = 0;
    U incoming = 0;
};

void sweep(U top, const std::string &reference, const std::string &trace) {
    Table table(top + 2 * margin);
    std::vector<Slot> queue(margin);
    Joins results;
    U births = 0, finished = 0, practical = 0;
    U paths = 0, edges = 0, root = 0, funnels = 0, last = 0, previous = 0;
    High width, targets, indegree, spacing;
    std::ifstream data;
    if (reference != "-") {
        data.open(reference);
        assert(data);
    }
    std::ofstream events;
    if (trace != "-") {
        events.open(trace, std::ios::binary);
        assert(events);
    }
    auto record = [&](U p, U j) {
        if (p <= top) {
            results.join(p, j);
            if (events.is_open()) {
                const U pair[] = {p, j};
                assert(events.write(reinterpret_cast<const char *>(pair), sizeof(pair)));
            }
            if (j > p)
                ++finished;
        }
    };
    for (U p = 1; p <= top + margin; p += (p == 1 ? 1 : 2)) {
        if (!table.contains(p))
            continue;
        auto &arrivals = queue[p % margin];
        const U x = arrivals.birth ? arrivals.birth : p;
        if (p <= top) {
            ++practical;
            if (x == 1) {
                ++root;
                if (data.is_open() && root <= 10000) {
                    U i, v;
                    assert((data >> i >> v) && i == root && v == p);
                }
            }
            indegree.add(arrivals.incoming, p);
            assert(previous >= p || p == 1);
            if (previous <= p) {
                assert(x == 1);
                if (last)
                    spacing.add(p - last, last);
                last = p;
                ++funnels;
            }
            if (!arrivals.birth)
                ++births;
            else {
                assert(arrivals.birth < p);
                record(p, p);
            }
        }
        if (arrivals.birth) {
            assert(edges >= arrivals.incoming && paths);
            edges -= arrivals.incoming;
            --paths;
        }
        arrivals = {};
        U q = table.least(p);
        assert(q - p < margin);
        previous = std::max(previous, q);
        if (p <= top)
            results.successor(p, q);
        ++edges;
        auto &next = queue[q % margin];
        ++next.incoming;
        if (next.birth) {
            // These paths first meet at q. Only the older label continues.
            assert(x != next.birth);
            record(std::max(x, next.birth), q);
            next.birth = std::min(x, next.birth);
        } else {
            next.birth = x;
            ++paths;
        }
        if (p <= top) {
            width.add(edges, p);
            targets.add(paths, p);
        }
        if (p >= top && finished + 1 == births)
            break;
    }
    assert(finished + 1 == births);
    assert(results.vertices == practical && results.leaves == births);
    if (data.is_open()) {
        std::string token;
        assert(root >= 10000 && !(data >> token) && data.eof());
    }
    if (events.is_open()) {
        events.close();
        assert(events);
    }
    results.report(top);
    std::cout << "root_vertices\t" << root << '\n';
    std::cout << "funnels\t" << funnels << '\n';
    std::cout << "last_funnel\t" << last << '\n';
    spacing.report("longest_completed_funnel_interval");
    indegree.report("max_incoming");
    width.report("max_crossing_edges");
    targets.report("max_distinct_targets");
}
} // namespace

int main(int argc, char **argv) {
    assert(argc == 4);
    auto top = std::stoull(argv[1]);
    assert(2 <= top && top <= 100000000000ULL);
    sweep(top, argv[2], argv[3]);
}
