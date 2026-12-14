#pragma once
#include "Sizes.hpp"
#include <algorithm>
#include <bit>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mpfr.h>
#include <vector>
// Use with -frounding-math -ffp-contract=off. See the accompanying note.
#ifdef __FAST_MATH__
#error Fast math is incompatible with directed rounding
#endif
namespace periods {
using R = long double;
static_assert(FLT_RADIX == 2 && LDBL_MANT_DIG >= 64 && LDBL_MAX_EXP >= 16000);
using std::max;
using std::min;
using std::vector;
struct Box {
    R lo, hi;
};
inline R divlo(R a, R b) {
    return -((-a) / b);
}
inline R mullo(R a, R b) {
    return -((-a) * b);
}
inline R addlo(R a, R b) {
    return -((-a) - b);
}
inline Box enclosure(R a) {
    return {a, a};
}
inline Box ratio(R a, R b) {
    assert(b > 0);
    return {divlo(a, b), a / b};
}
inline Box product(Box a, Box b) {
    assert(a.lo >= 0 && b.lo >= 0);
    return {mullo(a.lo, b.lo), a.hi * b.hi};
}
inline Box divide(Box a, Box b) {
    assert(a.lo >= 0 && b.lo > 0);
    return {divlo(a.lo, b.hi), a.hi / b.lo};
}
inline Box plus(Box a, Box b) {
    return {addlo(a.lo, b.lo), a.hi + b.hi};
}
inline R scaled(R a, Box b) {
    return a >= 0 ? a * b.hi : a * b.lo;
}
inline void setup() {
    assert(std::fesetround(FE_UPWARD) == 0);
    std::feclearexcept(FE_ALL_EXCEPT);
    volatile R a = 1, b = 3;
    assert(divlo(a, b) < a / b);
    assert(addlo(a, std::ldexp(1.L, -180)) == a);
    assert(a + std::ldexp(1.L, -180) > a);
    assert(mullo(a / b, a / b) < (a / b) * (a / b));
}
inline void check_flags() {
    assert(std::fegetround() == FE_UPWARD);
    assert(!std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW));
}

using MonoFn = int (*)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
// All transcendental evaluations used in bounds go through MPFR.
inline R direct(R x, MonoFn f, mpfr_rnd_t mode) {
    mpfr_t a;
    mpfr_init2(a, 96);
    assert(mpfr_set_ld(a, x, MPFR_RNDN) == 0);
    f(a, a, mode);
    R v = mpfr_get_ld(a, mode);
    mpfr_clear(a);
    assert(std::isfinite(v));
    return v;
}
inline R up(R x, MonoFn fn) {
    return direct(x, fn, MPFR_RNDU);
}
inline R down(R x, MonoFn fn) {
    return direct(x, fn, MPFR_RNDD);
}
inline Box mono(Box x, MonoFn fn) {
    return {down(x.lo, fn), up(x.hi, fn)};
}
inline Box decrease(Box x, MonoFn fn) {
    return mono({-x.hi, -x.lo}, fn);
}
inline Box fgeom(Box x) {
    return divide(enclosure(1), mono(x, mpfr_expm1));
}
inline Box dyadic(int a, int d) {
    if (a % d == 0)
        return enclosure(std::ldexp(1.L, a / d));
    return mono(ratio(a, d), mpfr_exp2);
}
// e^t times the product over the powers of two.
inline Box normalizer(Box x) {
    assert(x.lo > 0);
    Box z = mono(x, mpfr_exp);
    while (x.lo < 64) {
        auto b = decrease(x, mpfr_expm1);
        z = divide(z, {-b.hi, -b.lo});
        x = product(x, enclosure(2));
    }
    z.hi *= 1 + 0x1p-58L;
    return z;
}
inline R seconds() {
    return R(std::clock()) / CLOCKS_PER_SEC;
}
} // namespace periods
