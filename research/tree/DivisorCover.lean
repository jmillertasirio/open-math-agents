import Successor

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

def Filled (m a : ℕ) := ∀ k ≤ a, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ s.sum id = k

lemma start : Filled 1 1 := by
  intro k h
  interval_cases k
  · exact ⟨∅,Finset.empty_subset _,Finset.sum_empty⟩
  exact ⟨{1},by simp,by simp⟩

lemma separate {k a b r : ℕ} (hr : 0 < r) (small : r ≤ a+1)
    (top : k ≤ a+r*b) : ∃ i ≤ a, ∃ j ≤ b, i+r*j = k := by
  by_cases h : k/r ≤ b
  · exact ⟨k%r,by have := Nat.mod_lt k hr; omega,k/r,h,Nat.mod_add_div k r⟩
  have le := Nat.mul_le_mul_left r (le_of_not_ge h)
  have ge := Nat.div_mul_le_self k r
  rw [mul_comm (k/r)] at ge
  exact ⟨k-r*b,by omega,b,le_rfl,by omega⟩

/-- Use the unscaled divisors of n and a scaled copy of the divisors
of m. The hypothesis r ∤ n separates these two sets. -/
lemma layer {n a m b r : ℕ} (fn_ : Filled n a) (fm : Filled m b)
    (pos : 0 < m) (dv : n ∣ m) (hr : 0 < r) (small : r ≤ a+1) (no : ¬ r ∣ n) :
    Filled (r*m) (a+r*b) := by
  intro k hk
  obtain ⟨i,hi,j,hj,eq⟩ := separate hr small hk
  obtain ⟨s,ss,si⟩ := fn_ i hi
  obtain ⟨t,st,tj⟩ := fm j hj
  have dis : Disjoint s (t.image (fun z => r*z)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd'
    exact no (dvd_trans (dvd_mul_right r z) (Nat.dvd_of_mem_divisors (ss hd)))
  refine ⟨s ∪ t.image (fun z => r*z),?_,?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(Nat.mul_pos hr pos).ne'⟩
    rcases Finset.mem_union.mp hd with h|h
    · exact dvd_mul_of_dvd_right ((Nat.dvd_of_mem_divisors (ss h)).trans dv) _
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (st hz))
  rw [Finset.sum_union dis,si,Finset.sum_image (by
    intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left hr he)]
  change i+(∑ z ∈ t, r*id z) = k
  rw [← Finset.mul_sum,tj,eq]

end Cert

end PracticalTree
