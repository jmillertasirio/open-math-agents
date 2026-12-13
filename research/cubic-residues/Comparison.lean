import Density

namespace CubicResidues
open Finset

theorem commonPart {α : Type} [CommMonoid α] (f : ℕ → α) (s t : Finset ℕ) :
    (∏ p ∈ s, f p) = (∏ p ∈ s \ t, f p) * (∏ p ∈ s ∩ t, f p) := by
  have eq : s \ (s ∩ t) = s \ t := by ext; simp
  simpa only [eq] using (prod_sdiff (f:=f) (inter_subset_left (s₁:=s) (s₂:=t))).symm

/-- Exchange the primes missing from a finite initial set for larger primes.
The exchange can only increase the product of the weights. -/
theorem compareWeights (s t : Finset ℕ) (B : ℕ)
    (small : ∀ p ∈ t, p < B) (large : ∀ p ∈ s \ t, B ≤ p)
    (len : s.card ≤ t.card) :
    (∏ p ∈ t, weight p) ≤ ∏ p ∈ s, weight p := by
  have card : (s \ t).card ≤ (t \ s).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have a : (∏ p ∈ t \ s, weight p) ≤ (weight B)^(t \ s).card := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => weightNonneg p)
      (fun p h => weightMono (small _ (mem_sdiff.mp h).1).le)
  have b : (weight B)^(s \ t).card ≤ ∏ p ∈ s \ t, weight p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => weightNonneg B) (fun p h => weightMono (large p h))
  have c := pow_le_pow_of_le_one (weightNonneg B) (weightLe B) card
  rw [commonPart weight t s, commonPart weight s t,inter_comm t s]
  exact mul_le_mul_of_nonneg_right (a.trans (c.trans b))
    (prod_nonneg fun p _ => weightNonneg p)

/-- A set with at least one more element has product of squares at least
that of the initial set times B squared. -/
theorem compareSize (s t : Finset ℕ) (B : ℕ) (bp : 1 ≤ B)
    (small : ∀ p ∈ t, p < B) (large : ∀ p ∈ s \ t, B ≤ p)
    (len : t.card < s.card) :
    B^2 * (∏ p ∈ t, p^2) ≤ ∏ p ∈ s, p^2 := by
  have card : (t \ s).card+1 ≤ (s \ t).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have a : (∏ p ∈ t \ s, p^2) ≤ (B^2)^(t \ s).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => by
      have := small p (mem_sdiff.mp h).1
      gcongr)
  have b : (B^2)^(s \ t).card ≤ ∏ p ∈ s \ t, p^2 := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => by
      have := large p h
      gcongr)
  have c := Nat.pow_le_pow_right (show 0 < B^2 by positivity) card
  rw [pow_succ'] at c
  rw [commonPart (fun p => p^2) t s,commonPart (fun p => p^2) s t,inter_comm t s,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ a).trans (c.trans b))

end CubicResidues
