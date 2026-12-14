import TwiceRange
import Bridges

/-!
# A uniform coefficient greater than two

For m ≥ 4 the condition 49n ≤ 100m² suffices. Divide first by d = m−1.
When the quotient is above 2d+3, divide by d+1 as well. The latter
quotient is the upper level in the bridge lemma.
-/

namespace Levels.Consecutive

open OeisA160324

variable {q d t : ℕ}

theorem supply (q d : ℕ) : Twice.Source q d (Reach q d) := by
  intro x y z u lev eq n lo hi
  have a := index_bound x
  have b := index_bound y
  have c := index_bound z
  have f : Sum d x y z = u := by rw [unpack]; exact eq
  change T x + T y + T z ≤ q at lev
  exact ⟨x, y, z, by omega, by omega, by omega, by omega, by omega⟩

theorem improved_quotient (hd : 3 ≤ d) (ht : t < d)
    (h : 49 * (d * q + t) ≤ 100 * (d + 1)^2) : Reach q d (d * q + t) := by
  have limit : 49 * q ≤ 100 * d + 234 := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < d)
    nlinarith only [h, hd, Nat.zero_le t]
  by_cases small : q < 30000
  · exact effective hd (by omega) t ht
  by_cases easy : q ≤ 2 * d + 3
  · obtain ⟨x, y, z, a, b⟩ :=
      Twice.levels q d t (by omega) (by omega) (Or.inl easy) ht
    change d * q + t ≤ Sum d x.val y.val z.val + (d - 2) at b
    exact ⟨x.val, y.val, z.val, by omega, by omega, by omega, a, by omega⟩
  obtain ⟨s, r, e, hr⟩ : ∃ s r, (d + 1) * s + r = d * q + t ∧ r < d + 1 :=
    ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
  have fit : 49 * s ≤ 100 * (d + 1) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < d + 1)
    nlinarith only [h, e, Nat.zero_le r]
  have start : 2 * d ≤ s := by
    by_contra! bad
    nlinarith only [e, hr, Nat.mul_le_mul_left (d + 1) (show s + 1 ≤ 2 * d by omega),
      Nat.mul_le_mul_left d (show 2 * d + 4 ≤ q by omega), Nat.zero_le t]
  have hl : s + 1 ≤ q := by
    by_contra! bad
    nlinarith only [e, ht, start, Nat.zero_le r, Nat.mul_le_mul_left d (show q ≤ s by omega)]
  have high : 29997 ≤ s := by
    by_contra! bad
    have g := Nat.mul_le_mul_left (d + 1) (show s ≤ 29996 by omega)
    have j := Nat.mul_le_mul_left d (show 30000 ≤ q by omega)
    nlinarith only [g, j, e, hr, Nat.zero_le t, (show 10000 ≤ d by omega)]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  rw [Nat.succ_mul] at e
  exact Twice.bridge (supply q d) (by omega) hl fit start _ (by omega) (by omega)

theorem improved_range (m n : ℕ) (hm : 4 ≤ m) (hn : 49 * n ≤ 100 * m^2) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have s : d * (n / d) + n % d = n := Nat.div_add_mod _ _
  have t := improved_quotient (q := n / d) (by omega : 3 ≤ d) (Nat.mod_lt n (by omega))
    (by rwa [s])
  rw [s] at t
  exact answer (solve t)

end Levels.Consecutive
