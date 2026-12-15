// Checkpoints are temporary, local to one build with the same type layout throughout.
#pragma once
#include "../window/Steps.hpp"
#include <type_traits>
#include <utility>
namespace checkpoint {
template <class T> void put(std::ostream &out, const T *p, size_t n) {
    static_assert(std::is_trivially_copyable_v<T>);
    out.write(reinterpret_cast<const char *>(p), sizeof(T) * n);
    assert(out);
}
template <class T> void get(std::istream &in, T *p, size_t n) {
    static_assert(std::is_trivially_copyable_v<T>);
    in.read(reinterpret_cast<char *>(p), sizeof(T) * n);
    assert(in);
}
template <class T> void save(const char *file, const std::vector<T> &x) {
    std::ofstream out(file, std::ios::binary);
    put(out, x.data(), x.size());
    out.close();
    assert(out);
}
template <class T> void load(const char *file, std::vector<T> &x, int n) {
    std::ifstream in(file, std::ios::binary);
    x.resize(n);
    get(in, x.data(), x.size());
    assert(in.peek() == std::char_traits<char>::eof());
}
inline long double upper(bounds::Big n) {
    if (n < 0)
        return -bounds::int_lo(-n);
    return (long double)(uint64_t(n >> 64)) * 0x1p64L + (long double)(uint64_t(n));
}
inline long double lower(bounds::Big n) {
    return -upper(-n);
}
struct Core {
    int64_t d;
    int f;
    steps::Z weight;
};
inline void small() {
    load("moments.bin", counts::rows, counts::levels + 1);
    for (int i = 0; i <= counts::levels; i++)
        assert(steps::lookup(counts::rows[i].n) == i);
}
inline void prices() {
    small();
    load("tight.bin", steps::result, counts::levels + 1);
}
} // namespace checkpoint
