// Direct indexing of blocked counts. Only the requested orders are mapped.
#pragma once
#include "Layout.hpp"
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <numeric>
namespace marked {
struct File {
    const unsigned char *data = nullptr;
    Size bytes = 0, off = sizeof(Header);
    File() = default;
    File(const File &) = delete;
    File &operator=(const File &) = delete;
    ~File() {
        if (data) {
            int ok = munmap(const_cast<unsigned char *>(data), bytes);
            assert(ok == 0);
        }
    }
    void open(const std::string &key, int n, int level) {
        assert(!data);
        int fd = ::open(name(key, level).c_str(), O_RDONLY);
        assert(fd >= 0);
        struct stat info{};
        int ok = fstat(fd, &info);
        assert(ok == 0 && info.st_size >= 24 && info.st_size < (int64_t(1) << 41));
        bytes = info.st_size;
        const void *p = mmap(nullptr, bytes, PROT_READ, MAP_PRIVATE, fd, 0);
        assert(p != MAP_FAILED);
        data = static_cast<const unsigned char *>(p);
        ok = close(fd);
        assert(ok == 0);
        Header h;
        memcpy(&h, data, sizeof(h));
        assert(h.id == identifier && h.n == n && h.order == level);
    }
    Size next(int length) {
        assert(length >= 1 && off + 8 < bytes);
        int w = data[off++];
        assert(w >= 1 && w <= 8);
        Size id = (off << 3) | (w - 1);
        off += w * length;
        return id;
    }
    void check() const {
        assert(off + 8 == bytes);
    }
    Integer at(Size id, int i) const {
        unsigned short shift = (7 - (id & 7)) * 8;
        Size x;
        memcpy(&x, data + (id >> 3) + i * (1 + (id & 7)), 8);
        Integer y = Integer((x << shift) >> shift);
        assert(y > 0);
        return y;
    }
};
struct Head {
    Size single = 0;
    std::vector<Size> pairs;
    std::vector<uint32_t> triples;
};
struct Archive {
    File two, three;
    int n;
    std::vector<Head> dir;
    std::vector<Size> pos;
    std::vector<uint16_t> gcd_table;
    int stride;
    Archive(const std::string &key, int budget, bool deep = true) : n(budget) {
        assert(n >= 16 && n <= maxBudget);
        two.open(key, n, 2);
        if (deep)
            three.open(key, n, 3);
        dir.resize(1 + n / 3);
        for (int b = n / 3; b >= 0; b--) {
            auto &u = dir[b];
            for (int k = 0; k <= 2; k++)
                block(n, b, k, [&](int c, int) {
                    auto id = two.next(end(n, b, c) - 2 * b);
                    if (!c)
                        u.single = id;
                    else
                        u.pairs.push_back(id);
                });
            if (!deep)
                continue;
            if (end(n, b, b, b) > 2 * b)
                u.triples.resize(b);
            block(n, b, 3, [&](int c, int d) {
                if (d == firstThree(n, b, c))
                    u.triples.at(c) = uint32_t(pos.size()) - d;
                assert(uint32_t(u.triples[c] + d) == pos.size());
                pos.push_back(three.next(end(n, b, c, d) - 2 * b));
            });
        }
        two.check();
        if (deep)
            three.check();
        stride = n / 3 + 2;
        gcd_table.resize(stride * stride);
        for (int i = 0; i < stride; i++)
            for (int j = 0; j <= i; j++) {
                gcd_table[i * stride + j] = gcd_table[j * stride + i] = uint16_t(std::gcd(i, j));
            }
    }
    int gcd(int a, int b) const {
        assert(a > 0 && b > 0);
        return a < stride && b < stride ? gcd_table[a * stride + b] : std::gcd(a, b);
    }
    Integer get(int m, int a = 0, int b = 0, int c = 0) const {
        assert(m > 2 * a && m <= end(n, a, b, c) && a >= 0 && b >= 0 && c >= 0);
        const auto &h = dir[a];
        int i = m - 2 * a - 1;
        if (!b)
            return two.at(h.single, i);
        assert(a > b + c && b > c);
        if (!c)
            return two.at(h.pairs[b - firstTwo(n, a)], i);
        assert(b < int(h.triples.size()));
        uint32_t id = h.triples[b] + c;
        assert(id < pos.size());
        return three.at(pos[id], i);
    }
    // Sorted, possibly coincident marks. The empty and full marks are redundant.
    Integer count(int m, int a = 0, int b = 0, int c = 0) const {
        assert(m >= a && a >= b && b >= c && c >= 0);
        if (!m)
            return 1;
        if (b == c)
            c = 0;
        if (a == b) {
            b = c;
            c = 0;
        }
        if (a == m) {
            a = b;
            b = c;
            c = 0;
        }
        while (2 * a >= m) {
            int p = m - a;
            if (b >= p) {
                p = gcd(p, m - b);
                b = c;
                c = 0;
                if (b >= p) {
                    p = gcd(p, m - b);
                    b = 0;
                }
            }
            if (p == 1)
                return 1;
            int r = m % p;
            m = p + r;
            if (!r || r == b || r == c) {
                a = b;
                b = c;
                c = 0;
            } else if (r > b)
                a = r;
            else if (r > c) {
                a = b;
                b = r;
            } else {
                a = b;
                b = c;
                c = r;
            }
        }
        if (c && a <= b + c) {
            b = a - gcd(a - b, a - c);
            c = 0;
        }
        return get(m, a, b, c);
    }
    Integer any(int m, int a, int b = 0, int c = 0) const {
        if (a < b)
            std::swap(a, b);
        if (b < c)
            std::swap(b, c);
        if (a < b)
            std::swap(a, b);
        return count(m, a, b, c);
    }
};
} // namespace marked
