import Criterion

open OMA.S_oeis_a222603

namespace PracticalTree

theorem exact_split {p : ℕ} (hp : IsPractical p) :
    ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧ x+y = 2*(p+1) ∧
      x ≤ h p ∧ y ≤ h p := by
  let C := {u | p < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(p+1)}
  have both : 2*p ∈ C := ⟨by have := hp.1; omega, twice hp, 2, two, by omega⟩
  have best : h p ∈ C := Nat.sInf_mem ⟨_,both⟩
  obtain ⟨lt,pr,y,py,sum⟩ := best
  exact ⟨_,_,pr,py,sum,le_rfl,by omega⟩

/-- For a fixed threshold the smallest admissible extras are the
excesses used by the numerical test. -/
theorem budget_iff {k : ℕ} :
    Budget k ↔ ∃ t : ℕ, k*t + (∑ p ∈ block (k^2), (h p - (p+t))) < k^2 := by
  constructor
  · rintro ⟨t,e,cost,pairs⟩
    refine ⟨t,lt_of_le_of_lt (Nat.add_le_add_left ?_ _) cost⟩
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨u,v,hu,hv,sum,su,sv⟩ := pairs p hp
    have := (compare hu hv sum).2.2
    omega
  rintro ⟨t,cost⟩
  refine ⟨t,fun p => h p - (p+t),cost,fun p hp => ?_⟩
  obtain ⟨x,y,px,py,sum,le,le'⟩ := exact_split (mem_block.mp hp).2.2
  exact ⟨x,y,px,py,sum,by dsimp only; omega,by dsimp only; omega⟩

/-- In a chosen block, adjacent vertices receive the same label when
each vertex is labelled with its last vertex before leaving the block. -/
lemma label_equal {k : ℕ} {f : ℕ → ℕ}
    (eq : ∀ p ∈ block (k^2), h p ∈ block (k^2) → f p = f (h p))
    {A : Finset ℕ}
    (closed : ∀ p ∈ block (k^2), h p ∈ block (k^2) → (p ∈ A ↔ h p ∈ A))
    (exit_eq : ∀ p ∈ block (k^2), h p ∉ block (k^2) → f p = p)
    (p : ℕ) (hp : p ∈ block (k^2)) : p ∈ A ↔ f p ∈ A := by
  by_cases inside : h p ∈ block (k^2)
  · rw [closed p hp inside,eq p hp inside]
    exact label_equal eq closed exit_eq (h p) inside
  rw [exit_eq p hp inside]
termination_by 3*k^2-p
decreasing_by
  have := (mem_block.mp hp).2.1
  have := (step (mem_block.mp hp).2.2).1
  omega

/-- Sufficient certificate for the local partition test. -/
theorem mix_of_label {k z : ℕ} (f : ℕ → ℕ)
    (eq : ∀ p ∈ block (k^2), h p ∈ block (k^2) → f p = f (h p))
    (exit_eq : ∀ p ∈ block (k^2), h p ∉ block (k^2) → f p = p)
    (mass : ((block (k^2)).filter (fun p => f p ≠ z)).card ≤ k) :
    Mix k := by
  intro A sub left right
  by_contra! closed
  have same (p : ℕ) (hp : p ∈ block (k^2)) (hz : f p = z) : p ∈ A ↔ z ∈ A := by
    rw [label_equal eq closed exit_eq p hp,hz]
  by_cases yes : z ∈ A
  · apply right.not_ge
    refine le_trans (Finset.card_le_card ?_) mass
    intro p hp
    have hd := Finset.mem_sdiff.mp hp
    exact Finset.mem_filter.mpr ⟨hd.1,fun e => hd.2 ((same p hd.1 e).mpr yes)⟩
  apply left.not_ge
  refine le_trans (Finset.card_le_card ?_) mass
  intro p hp
  exact Finset.mem_filter.mpr ⟨sub hp,fun e => yes ((same p (sub hp) e).mp hp)⟩

end PracticalTree
