import Mathlib

namespace DigitPairs

/-- Binary modular powering with enough steps for n < 2^k. -/
def binary (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | k+1, n =>
    let a := binary m k (n/2)
    (a*a*10^(n%2))%m

theorem binary_pow (m k n : ℕ) (hn : n < 2^k) : binary m k n = 10^n%m := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, binary, pow_zero]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [binary,ih (n/2) (by omega)]
    have ha : 10^(n/2)%m ≡ 10^(n/2) [MOD m] := Nat.mod_mod _ _
    apply ((ha.mul ha).mul_right (10^(n%2))).trans
    rw [←pow_add,←pow_add, show n/2+n/2+n%2 = n by omega]

theorem power_iff (m k n : ℕ) (hn : n < 2^k) :
    (10 : ZMod m)^n = 1 ↔ binary m k n = 1%m := by
  rw [binary_pow m k n hn]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.ModEq] using
    ZMod.natCast_eq_natCast_iff (10^n) 1 m

theorem factors_next {q : ℕ} (hq : q.Prime) (hd : q ∣ 56598312) :
    q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 127 ∨ q = 599 := by
  change q ∣ 2^3 * (3 * (31 * (127 * 599))) at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 599)] at hd
  exact hd.imp_left fun h => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (hq.dvd_of_dvd_pow h)

theorem order_next : orderOf (10 : ZMod 56598313) = 56598312 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
  · rw [power_iff _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    rw [Ne, power_iff 56598313 26 (56598312 / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
    rcases factors_next hq hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem next_width {w : ℕ} (h : 56598313 ∣ 10^w-1) : 56598312 ∣ w := by
  have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr h
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hh
  rw [←order_next]
  exact orderOf_dvd_of_pow_eq_one hh

end DigitPairs
