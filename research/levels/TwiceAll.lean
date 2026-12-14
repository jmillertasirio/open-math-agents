import Improved
import Remaining

/-!
# The verified range and the remaining question
-/

namespace Levels.Consecutive

open OeisA160324 OMA.R_OeisA160324_conjecture4_R1_H2_R2

theorem sun_range (m : ℕ) (hm : 2 < m) (n : ℕ)
    (hn : n ≤ 1000000000 ∨ 49 * n ≤ 100 * m^2) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  by_cases h : n ≤ 1000000000
  · exact conjecture4_range m hm n (Or.inl h)
  have h₄ : 4 ≤ m := by
    by_contra! v
    have e : m = 3 := by omega
    subst m
    change n ≤ 1000000000 ∨ 49 * n ≤ 100 * 3^2 at hn
    omega
  exact improved_range m n h₄ (by omega)

theorem twice_square (m : ℕ) (hm : 2 < m) (n : ℕ) (hn : n ≤ 2 * m^2) :
    ∃ x y z r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x + polygonalNumber (m + 2) y +
        polygonalNumber (m + 3) z + r := by
  exact sun_range m hm n (Or.inr (by omega))

def Tail : Prop :=
  ∀ q d t : ℕ, 30000 ≤ q → 3 ≤ d → t < d → 1000000000 < d * q + t →
    100 * (d + 1)^2 < 49 * (d * q + t) →
    ∃ j : ℕ,
      2 * (q - j) ≤ (d * j + t)^2 ∧
      j * (d + 2) ≤ 2 * q + 3 * Nat.sqrt (2 * q) + d + 1 ∧
      ∃ a b c : ℤ, -1 ≤ a ∧ -1 ≤ b ∧ -1 ≤ c ∧
        a^2 + b^2 + c^2 + 8 * (j : ℤ) = 8 * (q : ℤ) + 3 ∧
        let w := b^2 + 2 * c^2 + 4 * (a + b + c) + 9
        w ≤ 8 * ((d * j + t : ℕ) : ℤ) ∧
        8 * ((d * j + t : ℕ) : ℤ) + 16 ≤ w + 8 * (d : ℤ)

theorem tail_iff : OMA.R_OeisA160324_conjecture4_R1.H2 ↔ Tail := by
  constructor
  · intro target q d t hq hd ht _ v
    have k : d < 3 * q := by
      by_contra! bad
      nlinarith only [ht, v, Nat.mul_le_mul_left d bad, Nat.zero_le (d^2)]
    exact Bands.to_band hd ht (target q ⟨d, k⟩ hd ⟨t, ht⟩)
  intro tail
  apply remaining_iff.mpr
  intro q d t hq hd fit ht big
  by_cases g : 100 * (d + 1)^2 < 49 * (d * q + t)
  · exact tail q d t hq hd ht big g
  obtain ⟨x, y, z, a, b, c, f, u⟩ := improved_quotient (q := q) hd ht (by omega)
  exact Bands.to_band hd ht ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, f, by
    change d * q + t ≤ Sum d x y z + (d - 2)
    omega⟩

end Levels.Consecutive
