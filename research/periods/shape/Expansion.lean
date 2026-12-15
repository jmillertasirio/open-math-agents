import Catalogue

/-!
# A finite identity for expanding marked series

The geometric sum begins at one. The same cutoff can be reused for
the old marked series in every term. Equality is asserted for every
coefficient through that cutoff.
-/

namespace Gaps
namespace Borders
open Finset Script Polynomial

variable {R : Type*} [CommRing R] {α : Type} [Fintype α] [DecidableEq α]

def series (b d : ℕ) (z : R) := ∑ q ∈ range b, z^(d*(q+1))

def layer (b d c : ℕ) (w : α → ℕ) (z : R) :=
  ∑ s ∈ templates d, ∑ U ∈ (univ : Finset α).powerset, ∑ t : Choices U s.height,
    ∑ J ∈ s.links.powerset, (-1:R)^J.card * series b (stride s c w t) z *
      marked b (c+stride s c w t) (child s c w t J) z

def expansion (b c : ℕ) (w : α → ℕ) (z : R) :=
  1 + ∑ d ∈ Icc 1 b, layer b d c w z

theorem interchange {β : Type*} (b : ℕ) (u : Finset β) (g : List ℕ → ℕ → β → R) :
    ∑ l ∈ tails b, ∑ q ∈ range b, ∑ i ∈ u, g l q i =
    ∑ i ∈ u, ∑ l ∈ tails b, ∑ q ∈ range b, g l q i := by
  have e (l : List ℕ) :
      ∑ q ∈ range b, ∑ i ∈ u, g l q i = ∑ i ∈ u, ∑ q ∈ range b, g l q i :=
    sum_comm
  simp only [e]
  rw [sum_comm]

theorem by_step (b d c : ℕ) (w : α → ℕ) (z : R) :
    ∑ l ∈ tails b, ∑ q ∈ range b, ∑ s ∈ plans d l.length,
      row c w z ((s.lift l).eval q) = layer b d c w z := by
  simp only [plans_row,layer]
  rw [interchange]
  apply sum_congr rfl
  intro s _
  rw [interchange]
  apply sum_congr rfl
  intro U _
  rw [interchange]
  apply sum_congr rfl
  intro t _
  rw [interchange]
  apply sum_congr rfl
  intro J _
  simp only [branch,series,marked,mul_sum,sum_mul]

omit [DecidableEq α] in
theorem high_row {b c n : ℕ} (w : α → ℕ) (hc : 0 < c) (h : n ≤ b)
    (l : List ℕ) (e : b < l.sum) : (row c w (X : Polynomial R) l).coeff n = 0 := by
  have v : l.sum ≤ c*l.sum := by
    simpa using Nat.mul_le_mul_right l.sum (show 1 ≤ c from hc)
  rw [row,coeff_X_pow_mul',if_neg (by omega)]

/-- For arbitrary labelled marks, the marked series agrees through degree
b with the sum of the empty term and its first-free-gap expansion. -/
theorem identity (b c n : ℕ) (w : α → ℕ) (hc : 0 < c) (h : n ≤ b) :
    (marked b c w (X : Polynomial R)).coeff n =
      (expansion b c w (X : Polynomial R)).coeff n := by
  have a : [] ∈ tails b := mem_tails.mpr ⟨trivial,Nat.zero_le _⟩
  rw [marked,← add_sum_erase _ _ a,empty_row,expansion,coeff_add,coeff_add]
  congr 1
  rw [finsetSum_coeff,nonempty_sum b _ (high_row w hc h)]
  simp only [← by_step,finsetSum_coeff]

end Borders
end Gaps
