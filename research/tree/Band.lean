import Visit

open OMA.S_oeis_a222603

namespace PracticalTree

/-- A common allowance t and individual nonnegative extras. The budget
charges for t only k times, but for every extra. It suffices to find
splits, without computing the least one. -/
def Budget (k : ℕ) : Prop :=
  ∃ (t : ℕ) (e : ℕ → ℕ), k*t + (∑ p ∈ block (k^2), e p) < k^2 ∧
    ∀ p ∈ block (k^2), ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧
      x+y = 2*(p+1) ∧ x ≤ p+t+e p ∧ y ≤ p+t+e p

/-- There is a crossing edge inside the block for any partition with
more than k vertices on each side. Small components are allowed. -/
def Mix (k : ℕ) : Prop :=
  ∀ A ⊆ block (k^2), k < A.card → k < (block (k^2) \ A).card →
    ∃ p ∈ block (k^2), h p ∈ block (k^2) ∧ ¬(p ∈ A ↔ h p ∈ A)

/-- No set of at most k vertices suffices to carry a path across
the block. -/
lemma avoid {k : ℕ} (budget : Budget k) {x : ℕ}
    (hx : IsPractical x) (sx : x < k^2) {A : Finset ℕ}
    (sub : A ⊆ block (k^2)) (few : A.card ≤ k) :
    ∃ y ∈ block (k^2), y ∉ A ∧ H.Reachable x y := by
  obtain ⟨t,e,cost,pairs⟩ := budget
  refine escape (S := A) (w := fun p => t+e p) ?_ ?_ hx sx
  · intro p hp
    obtain ⟨u,v,hu,hv,eq,lu,lv⟩ := pairs p (sub hp)
    have := (compare hu hv eq).2.2
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right t few)
    (Finset.sum_le_sum_of_subset sub)) cost

/-- One successful block connects the entire earlier prefix. -/
theorem prefix_connected {k : ℕ} (cost : Budget k) (mix : Mix k)
    {x y : ℕ} (px : IsPractical x) (py : IsPractical y)
    (sx : x < k^2) (sy : y < k^2) : H.Reachable x y := by
  classical
  by_contra dis
  let A := (block (k^2)).filter (H.Reachable x)
  have sub : A ⊆ block (k^2) := Finset.filter_subset _ _
  have reach {p : ℕ} (hp : p ∈ block (k^2)) : p ∈ A ↔ H.Reachable x p :=
    ⟨fun hm => (Finset.mem_filter.mp hm).2,fun r => Finset.mem_filter.mpr ⟨hp,r⟩⟩
  have left : k < A.card := by
    by_contra! few
    obtain ⟨p,hp,out,r⟩ := avoid cost px sx sub few
    exact out ((reach hp).mpr r)
  have right : k < (block (k^2) \ A).card := by
    by_contra! few
    obtain ⟨p,hp,out,r⟩ := avoid cost py sy Finset.sdiff_subset few
    exact out (Finset.mem_sdiff.mpr ⟨hp,fun mem => dis (((reach hp).mp mem).trans r.symm)⟩)
  obtain ⟨p,hp,hq,cross⟩ := mix A sub left right
  have link := (edge (mem_block.mp hp).2.2).reachable
  apply cross
  rw [reach hp,reach hq]
  exact ⟨fun r => r.trans link,fun r => r.trans link.symm⟩

end PracticalTree
