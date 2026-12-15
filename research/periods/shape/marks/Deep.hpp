// Support four or more marks. See README.md for the child map.
#pragma once
#include "Archive.hpp"
#include <array>
namespace marked {
struct Deep : Archive {
    using Marks = std::array<int, 8>;
    using Id = uint32_t;
    File four;
    std::vector<Id> child;
    std::vector<Size> where;
    Id first = 0;
    Deep(const std::string &key, int budget) : Archive(key, budget) {
        four.open(key, n, 4);
        // Suffix-first traversal, one level at a time, as in compact.cpp.
        Id count = 1, used = 0;
        auto layer = [&](auto &&self, int left, int hi, int a, int b) -> void {
            int lo = a + b + 1, limit = (hi - 2) / 3;
            if (left) {
                for (int c = lo; c <= limit; c++)
                    self(self, left - 1, (hi + c) / 2, c, a);
            } else {
                if (lo <= limit) {
                    assert(count < UINT32_MAX - Id(limit - lo));
                    if (child.size() <= used)
                        child.resize(used + 1);
                    child[used] = count - Id(lo);
                    count += limit - lo + 1;
                }
                used++;
            }
        };
        for (int i = 0; i < 8; i++) {
            if (i == 4)
                first = used;
            Id prev = count;
            layer(layer, i, n, 0, 0);
            assert(prev == used);
        }
        assert(count == used && count >= first);
        where.resize(count - first);
        for (Id i = first; i < count; i++) {
            assert(four.off + 16 < four.bytes);
            Id id;
            uint16_t b, last;
            memcpy(&id, four.data + four.off, 4);
            memcpy(&b, four.data + four.off + 4, 2);
            memcpy(&last, four.data + four.off + 6, 2);
            four.off += 8;
            assert(first <= id && id < count && !where[id - first]);
            assert(b >= 1 && last > 2 * b && last <= n);
            where[id - first] = four.next(last - 2 * b);
        }
        four.check();
    }
    // Strictly decreasing canonical positive marks, with 2*a[0]<m.
    Integer exact(int m, int k, const Marks &a) const {
        if (k <= 3)
            return get(m, k ? a[0] : 0, k >= 2 ? a[1] : 0, k >= 3 ? a[2] : 0);
        Id id = 0;
        int hi = n;
        for (int i = k - 1; i >= 0; i--) {
            assert(a[i] > (i + 1 < k ? a[i + 1] : 0) + (i + 2 < k ? a[i + 2] : 0));
            assert(3 * a[i] + 2 <= hi && id < child.size());
            id = child[id] + Id(a[i]);
            hi = (hi + a[i]) / 2;
        }
        assert(m > 2 * a[0] && m <= hi && id - first < where.size());
        Size pos = where[id - first];
        assert(pos);
        return four.at(pos, m - 2 * a[0] - 1);
    }
    // Largest mark first, repetitions allowed.
    Integer many(int m, int len, Marks a) const {
        assert(0 <= len && len <= 8 && m >= 0);
        int k = 0;
        for (int i = 0; i < len; i++) {
            assert(0 <= a[i] && a[i] <= m && (i == 0 || a[i] <= a[i - 1]));
            if (a[i] && a[i] != m && (!k || a[i] != a[k - 1]))
                a[k++] = a[i];
        }
        if (!m)
            return 1;
        while (k && 2 * a[0] >= m) {
            int p = m - a[0], i = 1;
            while (i < k && a[i] >= p) {
                p = gcd(p, m - a[i]);
                i++;
            }
            if (p == 1)
                return 1;
            int r = m % p, write = 0;
            m = p + r;
            while (i < k && a[i] > r)
                a[write++] = a[i++];
            if (r && (i == k || a[i] != r))
                a[write++] = r;
            while (i < k)
                a[write++] = a[i++];
            k = write;
        }
        // Attach successive larger marks to a canonical tail.
        int j = k;
        for (int i = k - 1; i >= 0; i--) {
            int v = a[i];
            if (j + 1 < k && a[j] + a[j + 1] >= v) {
                int p = v - a[j++];
                while (j < k && a[j] >= p) {
                    p = gcd(p, v - a[j]);
                    j++;
                }
                a[--j] = v - p;
            }
            a[--j] = v;
        }
        if (j) {
            k -= j;
            for (int i = 0; i < k; i++)
                a[i] = a[j + i];
        }
        return exact(m, k, a);
    }
};
} // namespace marked
