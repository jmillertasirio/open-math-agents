import Billion
import Initial

/-!
# The remaining part of the fixed-quotient question

Only the strip on odd points above one billion and outside the
quadratic range remains. The reverse direction proves the equivalence
including the two bounds on j.
-/

namespace Levels.Consecutive

open OeisA160324 OMA.R_OeisA160324_conjecture4_R1_H2_R2

def Remaining : Prop :=
  ∀ q d t : ℕ, 30000 ≤ q → 3 ≤ d → 3 * d + 7 < 2 * q → t < d →
    1000000000 < d * q + t →
    ∃ j : ℕ,
      2 * (q - j) ≤ (d * j + t)^2 ∧
      j * (d + 2) ≤ 2 * q + 3 * Nat.sqrt (2 * q) + d + 1 ∧
      ∃ a b c : ℤ, -1 ≤ a ∧ -1 ≤ b ∧ -1 ≤ c ∧
        a^2 + b^2 + c^2 + 8 * (j : ℤ) = 8 * (q : ℤ) + 3 ∧
        let w := b^2 + 2 * c^2 + 4 * (a + b + c) + 9
        w ≤ 8 * ((d * j + t : ℕ) : ℤ) ∧
        8 * ((d * j + t : ℕ) : ℤ) + 16 ≤ w + 8 * (d : ℤ)

theorem remaining_iff : OMA.R_OeisA160324_conjecture4_R1.H2 ↔ Remaining := by
  constructor
  · intro target q d t hq hd fit ht _
    exact Bands.to_band hd ht (target q ⟨d, by omega⟩ hd ⟨t, ht⟩)
  intro tail
  apply OMA.R_OeisA160324_conjecture4_R1_H2_R2.main initial_range
  intro q d t hq hd fit ht
  by_cases b : 1000000000 < d * q + t
  · exact tail q d t hq hd fit ht b
  apply Bands.to_band hd ht
  have h : d * q + t < d * (q + 1) := by rw [Nat.mul_succ]; omega
  obtain ⟨x, y, z, a, c, f, g, e⟩ :=
    bounded_indices hd h (checked (by omega) (by omega))
  exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, g, by
    change d * q + t ≤ Sum d x y z + (d - 2)
    omega⟩

end Levels.Consecutive
