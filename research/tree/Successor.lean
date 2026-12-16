import OMAStatements.S_oeis_a222603

open OMA.S_oeis_a222603

namespace PracticalTree

/-- Doubling a practical number keeps it practical. Double the
divisors for the quotient, and use 1 for an odd remainder. -/
lemma twice {p : ℕ} (hp : IsPractical p) : IsPractical (2*p) := by
  have pos : 0 < 2*p := by have := hp.1; omega
  refine ⟨pos, fun n hn => ?_⟩
  obtain ⟨s,sub,eq⟩ := hp.2 (n/2) (by omega)
  let d := s.image (fun i => 2*i)
  have sd : d ⊆ (2*p).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (sub hi)), pos.ne'⟩
  have sum : d.sum id = 2*(n/2) := by
    unfold d
    rw [Finset.sum_image (by intro x _ y _ he; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)]
    change ∑ x ∈ s, 2*id x = _
    rw [← Finset.mul_sum, eq]
  by_cases ev : n%2 = 0
  · exact ⟨d,sd,by omega⟩
  have one : 1 ∉ d := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    omega
  refine ⟨insert 1 d, Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨one_dvd _, pos.ne'⟩) sd, ?_⟩
  rw [Finset.sum_insert one, id_eq, sum]
  omega

lemma two : IsPractical 2 := by
  have one : IsPractical 1 := by
    refine ⟨by decide,fun n le => ?_⟩
    interval_cases n
    · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
    exact ⟨{1},by simp,by simp⟩
  exact twice one

/-- An exhibited pair gives an upper bound on the least choice. -/
lemma compare {p x y : ℕ} (hx : IsPractical x) (hy : IsPractical y)
    (sum : x+y = 2*(p+1)) :
    p < h p ∧ IsPractical (h p) ∧ h p ≤ max x y := by
  let C := {u | p < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(p+1)}
  have pair : max x y ∈ C := by
    rcases le_total x y with l|l
    · rw [max_eq_right l]
      exact ⟨by omega,hy,x,hx,by omega⟩
    rw [max_eq_left l]
    exact ⟨by omega,hx,y,hy,sum⟩
  have least : h p ∈ C := Nat.sInf_mem ⟨_,pair⟩
  exact ⟨least.1,least.2.1,Nat.sInf_le pair⟩

lemma step {p : ℕ} (hp : IsPractical p) :
    p < h p ∧ IsPractical (h p) ∧ h p ≤ 2*p := by
  have := hp.1
  simpa only [max_eq_left (by omega : 2 ≤ 2*p)] using
    compare (p := p) (twice hp) two (by omega)

lemma edge {p : ℕ} (hp : IsPractical p) : H.Adj p (h p) := by
  obtain ⟨lt,pr,_⟩ := step hp
  exact ⟨lt.ne,Or.inl ⟨hp,pr,lt,rfl⟩⟩

end PracticalTree
