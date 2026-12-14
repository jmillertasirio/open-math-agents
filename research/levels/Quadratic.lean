import From0
import From1
import From2
import From3
import Higher
import Reduction
import Bundle

/-!
# An explicit quadratic bound for Sun's polygonal-sum question

This covers every m ≥ 4 and every n with 2n ≤ 3m² + 2m − 6.
In particular it includes the exact coefficient 3/2 for all m ≥ 4.
-/

namespace Levels.Consecutive

open OeisA160324 OMA.R_OeisA160324_conjecture4_R1_H2_R2

theorem finite : Finite.Section 0 4096 3 :=
  Finite.merge (Finite.merge Finite.From0.checked Finite.From1.checked)
    (Finite.merge Finite.From2.checked Finite.From3.checked)

theorem effective {q d : ℕ} (hd : 3 ≤ d)
    (h : 2 * q ≤ 3 * d + 7 ∨ q < 4096 ∨ (q < 30000 ∧ 334 ≤ d)) (t : ℕ) (ht : t < d) :
    Reach q d (d * q + t) := by
  by_cases e : q < 4096
  · exact finite q d t (by omega) e hd ht
  by_cases v : q < 30000
  · have u : 334 ≤ d := by omega
    exact Finite.Higher.checked q d t (by omega) v u ht
  obtain ⟨x, y, z, a, b⟩ := Bands.quadratic_levels q d t (by omega) hd (by tauto) ht
  change d * q + t ≤ Sum d x.val y.val z.val + (d - 2) at b
  exact ⟨x.val, y.val, z.val, by omega, by omega, by omega, a, by omega⟩

theorem solve {q d n : ℕ} (h : Reach q d n) : Solved d n := by
  obtain ⟨a, b, c, _, _, _, s, r⟩ := h
  exact ⟨a, b, c, n - Sum d a b c, by omega, by omega⟩

theorem below {d n : ℕ} (hd : 3 ≤ d) (h : n < Sweep.lo d ∨ 2 * n < 3 * d^2 + 8 * d) :
    Solved d n := by
  let q := n/d
  have lo : d * q ≤ n := Nat.mul_div_le _ _
  have de : d * q + n % d = n := Nat.div_add_mod _ _
  have good : 2 * q ≤ 3 * d + 7 ∨ q < 4096 ∨ (q < 30000 ∧ 334 ≤ d) := by
    rcases h with a|a
    · unfold Sweep.lo at a
      split at a
      · exact Or.inr (Or.inl (Nat.lt_of_mul_lt_mul_left (lo.trans_lt a)))
      exact Or.inr (Or.inr ⟨Nat.lt_of_mul_lt_mul_left (lo.trans_lt a), by omega⟩)
    left
    by_contra! bad
    have v : 3 * d + 8 ≤ 2 * q := by omega
    nlinarith only [lo, a, Nat.mul_le_mul_left d v]
  have t := solve (effective hd good (n % d) (Nat.mod_lt n (by omega)))
  rwa [de] at t

theorem answer {d n : ℕ} (s : Solved d n) :
    ∃ x y z r : ℕ, r ≤ (d + 1) - 3 ∧
      n = polygonalNumber (d + 1 + 1) x + polygonalNumber (d + 1 + 2) y +
        polygonalNumber (d + 1 + 3) z + r := by
  obtain ⟨x, y, z, r, a, e⟩ := s
  exact ⟨x, y, z, r, by omega, e⟩

theorem quadratic (m n : ℕ) (h : 4 ≤ m)
    (e : 2 * n + 6 ≤ 3 * m^2 + 2 * m) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  apply answer
  apply below (by omega)
  right
  nlinarith only [e]

theorem levels (q d : ℕ) (hd : 3 ≤ d)
    (g : 2 * q ≤ 3 * d + 7 ∨ q < 4096 ∨ (q < 30000 ∧ 334 ≤ d)) (t : Fin d) :
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ d * q + t.val ∧ d * q + t.val ≤ s + (d - 2) := by
  obtain ⟨x, y, z, a, b, c, f, u⟩ := effective hd g t.val t.isLt
  exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, f, by
    change d * q + t.val ≤ Sum d x y z + (d - 2)
    omega⟩

end Levels.Consecutive
