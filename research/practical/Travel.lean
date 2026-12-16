import Blocks

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- Number of actual rises of size at least h+2 in the first t steps. -/
noncomputable def longCount (h m t : ℕ) :=
  ∑ i ∈ Finset.range t, long h (a^[i] m)

lemma sum_blocks {h m n t : ℕ} (hh : 4 ≤ h) (hm : 4 ≤ m) (hn : period h^2 ≤ n)
    (low : ∀ i, i < t → a^[i] m < 2*n) :
    Drift.height n * block h (a^[t] m) ≤
      Drift.height n * block h m + 89090*n * longCount h m t := by
  induction t with
  | zero => simp [longCount]
  | succ t ih =>
    have a₁ := ih (fun i hi => low i (by omega))
    have a₂ := block_step hh (Drift.above_four hm t) hn (low t (by omega))
    rw [Function.iterate_succ_apply']
    rw [longCount] at a₁ ⊢
    rw [Finset.sum_range_succ, mul_add (89090*n)]
    omega

/-- At the first crossing of 3n/2 from a start at most n, many rises
must exceed h+1. Intermediate halvings are allowed. -/
theorem travel {h m n t : ℕ} (hh : 4 ≤ h) (hm : 4 ≤ m) (mn : m ≤ n)
    (hn : period h^2 ≤ n) (low : ∀ i, i < t → 2*a^[i] m < 3*n)
    (high : 3*n ≤ 2*a^[t] m) :
    Drift.height n ≤ 356360 * longCount h m t := by
  have a₁ := sum_blocks hh hm hn (fun i hi => by have := low i hi; omega)
  have h₁ : 4*period h ≤ n := by
    have hp : 4 ≤ period h := hh.trans ((cutoff_large _).le.trans (period_large _))
    exact (Nat.mul_le_mul_right _ hp).trans (by rw [← sq]; exact hn)
  have h₂ : block h m ≤ n := (block_bounds h m).1.trans mn
  have h₃ : a^[t] m < block h (a^[t] m) + period h := (block_bounds _ _).2
  have h₄ : n + 4*block h m ≤ 4*block h (a^[t] m) := by omega
  have h₅ := Nat.mul_le_mul_left (Drift.height n) h₄
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
  linarith only [h₅,a₁]

/-- The estimate also applies to an arbitrary later time, by going
back to the first crossing. -/
theorem many_rises {h m n : ℕ} (hh : 4 ≤ h) (hm : 4 ≤ m) (mn : m ≤ n)
    (hn : period h^2 ≤ n) (reach : ∃ t, 3*n ≤ 2*a^[t] m) :
    ∃ t, 3*n ≤ 2*a^[t] m ∧ Drift.height n ≤ 356360 * longCount h m t := by
  let t := Nat.find reach
  have high : 3*n ≤ 2*a^[t] m := Nat.find_spec reach
  have low : ∀ i, i < t → 2*a^[i] m < 3*n :=
    fun i hi => lt_of_not_ge (Nat.find_min reach hi)
  exact ⟨t,high,travel hh hm mn hn low high⟩

/-- In particular, any path escaping to infinity has arbitrarily
many rises above each fixed threshold. -/
theorem escape_rises {m : ℕ} (hm : 4 ≤ m) (esc : ∀ N, ∃ t, N ≤ a^[t] m)
    {h : ℕ} (hh : 4 ≤ h) (c : ℕ) : ∃ t, c ≤ longCount h m t := by
  let n := m + period h^2 + (356360*c)^24
  have lb : 356360*c ≤ Drift.height n :=
    (Nat.le_nthRoot_iff (by decide : 24 ≠ 0)).mpr (Nat.le_add_left _ _)
  obtain ⟨t,ht⟩ := esc (3*n)
  obtain ⟨s,_,e⟩ := many_rises hh hm (by unfold n; omega : m ≤ n)
    (by unfold n; omega) ⟨t,by omega⟩
  exact ⟨s,by omega⟩

end Gaps

end PracticalOrbit
