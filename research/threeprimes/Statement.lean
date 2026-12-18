import Results

/-! The conclusion as finiteness of a set, without division in the polygonal formula. -/

namespace ThreePrimes
open Finset

/-- A direct formulation of the exception set. Multiplying the formula by
two and moving the linear term to the left avoids truncated division. -/
def exceptions (s : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ¬ ∃ y k : ℕ,
    (0 < y ∧ ∀ m : ℕ, m ≤ y → ∃ d ⊆ y.divisors, ∑ i ∈ d, i = m) ∧
      2*n+(s-4)*k = 2*y+(s-2)*k^2}

theorem polygonal_identity {s : ℕ} (hs : 3 < s) (k : ℕ) :
    2*(k*((s-2)*k-(s-4))/2)+(s-4)*k = (s-2)*k^2 := by
  have hl : k*((s-2)*k-(s-4))+(s-4)*k = (s-2)*k^2 := by
    by_cases hk : k = 0
    · simp [hk]
    have h : s-4 ≤ (s-2)*k :=
      le_trans (by omega : s-4 ≤ s-2) (Nat.le_mul_of_pos_right _ (by omega))
    rw [mul_comm (s-4) k,← mul_add,Nat.sub_add_cancel h]
    ring
  have he : 2 ∣ k*((s-2)*k-(s-4)) := by
    apply Nat.dvd_of_mod_eq_zero
    have h := congrArg (· % 2) hl
    rw [Nat.add_mod,Nat.mul_mod (s-4),Nat.mul_mod (s-2),sq,Nat.mul_mod k k] at h
    have h1 : (s-4)%2 = (s-2)%2 := by omega
    rw [h1] at h
    rcases Nat.mod_two_eq_zero_or_one k with hk|hk <;> rw [hk] at h <;> simp at h <;> omega
  rw [Nat.mul_div_cancel' he,hl]

theorem finite_set {s : ℕ} (hs : 3 < s) (h : FiniteExceptions s) :
    (exceptions s).Finite := by
  obtain ⟨T,hT⟩ := h
  apply (Set.finite_Iio T).subset
  intro n hn
  change n < T
  by_contra! hge
  obtain ⟨y,k,hy,he⟩ := hT n hge
  exact hn.2 ⟨y,k,hy,by rw [he,mul_add,add_assoc,polygonal_identity hs]⟩

open scoped Classical in
/-- Somu and Tran's conjectured domain, with the counterexamples counted
among eligible side counts below X. -/
theorem main (k : ℕ) :
    ∃ N, ∀ X ≥ N, k * #{s ∈ range X |
      (3 < s ∧ s % 12 ≠ 0 ∧ s % 12 ≠ 4) ∧ ¬ (exceptions s).Finite}
      ≤ #{s ∈ range X | 3 < s ∧ s % 12 ≠ 0 ∧ s % 12 ≠ 4} := by
  classical
  obtain ⟨N,hN⟩ := relative_density k
  refine ⟨N,fun X hx => ?_⟩
  have ht := hN X hx
  refine le_trans (le_trans ?_ ht) (card_le_card ?_)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro s hs
  obtain ⟨hs,hc,hf⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,hc,fun h => hf (finite_set hc.1 h)⟩
  intro s hs
  exact mem_filter.mpr (mem_filter.mp hs)

end ThreePrimes
