#pragma once
namespace poly {
using Vec = std::array<long long, 3>;
using Z = long long;
Vec neg(Vec a) {
    return {-a[0], -a[1], -a[2]};
}
Vec cross(Vec a, Vec b) {
    return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
}
Z dot(Vec a, Vec b) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
void require(bool e, const char *) {
    assert(e);
}
struct Corner {
    Vec ray, next;
};
using Polygon = vector<Corner>;
struct Pair {
    Vec v, w;
};
using Clauses = vector<Pair>;
constexpr int both = 3;
int signs(const Polygon &s, Vec a) {
    int m = 0;
    for (auto &v : s) {
        Z x = dot(a, v.ray);
        m |= int(x > 0) + 2 * int(x < 0);
        if (m == both)
            break;
    }
    require(m != 0, "zero normal or flat cone");
    return m;
}
Polygon cut(const Polygon &s, Vec h) {
    // The caller has already checked for rays of both strict signs.
    Polygon t;
    t.reserve(s.size() + 1);
    Z a = dot(h, s[0].ray);
    for (size_t i = 0; i < s.size(); i++) {
        const auto &v = s[i];
        Z b = dot(h, s[i + 1 == s.size() ? 0 : i + 1].ray);
        if (a > 0) {
            t.push_back(v);
            if (b < 0)
                t.push_back({cross(v.next, h), h});
        } else if (a < 0) {
            if (b > 0)
                t.push_back({cross(h, v.next), v.next});
        } else {
            require(b != 0, "overlapping edges");
            t.push_back({v.ray, b < 0 ? h : v.next});
        }
        a = b;
    }
    require(t.size() >= 3, "degenerate clipping result");
    return t;
}

// Is there a direction in the interior satisfying, for each i,
// (v_i . x > 0 OR w_i . x > 0)? These are open conditions. We can choose
// a witness off every dividing plane, so full-dimensional pieces suffice.
bool feasible(Polygon s, const Clauses &c, size_t start) {
    for (size_t i = start; i < c.size(); i++) {
        Vec v = c[i].v, w = c[i].w;
        int a = signs(s, v);
        if (a == 1)
            continue;
        int b = signs(s, w);
        if (b == 1)
            continue;
        if (a == 2 && b == 2)
            return false;
        if (a == both && b == both) {
            if (feasible(cut(s, v), c, i + 1))
                return true;
            s = cut(s, neg(v));
            b = signs(s, w);
            if (b == 2)
                return false;
            if (b == both)
                s = cut(s, w);
        } else
            s = cut(s, a == 2 ? w : v);
    }
    return true;
}
bool excludes(const Clauses &c) {
    for (int x : {-1, 1})
        for (int y : {-1, 1})
            for (int z : {-1, 1}) {
                Vec a{x, 0, 0}, b{0, y, 0}, e{0, 0, z};
                if (x * y * z < 0)
                    swap(a, b);
                if (feasible({{a, e}, {b, a}, {e, b}}, c, 0))
                    return false;
            }
    return true;
}

} // namespace poly
