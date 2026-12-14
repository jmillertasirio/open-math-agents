import Quadratic
import Orders
import D2

/-!
# Sun's fourth conjecture on an explicit region

For every order, the verified region includes all n from 0 to one
billion and the full quadratic range 2n ≤ 3m² + 2m − 6.
-/

namespace Levels.Consecutive

open OeisA160324

theorem checked {d n : ℕ} (h : 2 ≤ d) (k : n ≤ 1000000000) : Solved d n := by
  by_cases small : d = 2
  · subst d
    exact Sweep.D2.checked n (Nat.zero_le _) (by omega)
  by_cases start : n < Sweep.lo d
  · exact below (by omega) (Or.inl start)
  have b : d < 33334 := by
    unfold Sweep.lo at start
    split at start <;> omega
  exact Sweep.checked d (by omega) b n (by omega) (by omega)

theorem conjecture4_range (m : ℕ) (hm : 2 < m) (n : ℕ)
    (hn : n ≤ 1000000000 ∨ 2 * n + 6 ≤ 3 * m^2 + 2 * m) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  by_cases b : n ≤ 1000000000
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    exact answer (checked (by omega) b)
  have h : 4 ≤ m := by
    by_contra! bad
    have u : m = 3 := by omega
    subst m
    norm_num at hn
    omega
  exact quadratic m n h (by omega)

end Levels.Consecutive
