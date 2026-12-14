import DoubleTop
import Quadratic

/-!
# Twice the square of the order and a square-root correction

For all m ≥ 4, represent every nonnegative n up to
2m² + 2⌊√m⌋ − 1. The proof uses just the five affine tables.
-/

namespace Levels.Consecutive

open OeisA160324

theorem quotient_bound {q d t : ℕ} (hd : 3 ≤ d)
    (h : d * q + t + 1 ≤ 2 * (d + 1)^2 + 2 * Nat.sqrt (d + 1)) :
    q < 2 * d + 6 := by
  have v : Nat.sqrt (d + 1) < d := by
    by_contra! n
    nlinarith only [hd, Nat.sqrt_le (d + 1), Nat.pow_le_pow_left n 2,
      Nat.mul_le_mul_left d hd]
  by_contra! bad
  nlinarith only [h, v, Nat.zero_le t, Nat.mul_le_mul_left d bad]

theorem twice_quotient {q d t : ℕ} (hd : 3 ≤ d) (ht : t < d)
    (h : d * q + t + 1 ≤ 2 * (d + 1)^2 + 2 * Nat.sqrt (d + 1)) :
    Reach q d (d * q + t) := by
  have u := quotient_bound hd h
  by_cases small : q < 30000
  · exact effective hd (by omega) t ht
  obtain ⟨x, y, z, a, b⟩ := Twice.levels q d t (by omega) (by omega) (Or.inr h) ht
  change d * q + t ≤ Sum d x.val y.val z.val + (d - 2) at b
  exact ⟨x.val, y.val, z.val, by omega, by omega, by omega, a, by omega⟩

theorem twice_range (m n : ℕ) (hm : 4 ≤ m) (hn : n + 1 ≤ 2 * m^2 + 2 * Nat.sqrt m) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have s : d * (n / d) + n % d = n := Nat.div_add_mod _ _
  have t := twice_quotient (q := n / d) (by omega : 3 ≤ d) (Nat.mod_lt n (by omega))
    (by rwa [s])
  rw [s] at t
  exact answer (solve t)

end Levels.Consecutive
