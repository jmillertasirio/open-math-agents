import Skip
import Merge

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Record a length and a set containing the vertices below the endpoint. -/
def Trail (p t : ℕ) (xs : List ℕ) : Prop :=
  h^[xs.length] p = t ∧ ∀ z, Visits p z → z < t → z ∈ xs

lemma finish {t : ℕ} (pt : IsPractical t) : Trail t t [] := by
  refine ⟨rfl,?_⟩
  rintro _ ⟨i,rfl⟩ lt
  have := (follow pt i).2.1
  omega

lemma prepend {p q t : ℕ} {xs : List ℕ} (first : h p = q) (rest : Trail q t xs) :
    Trail p t (p::xs) := by
  refine ⟨?_,?_⟩
  · rw [List.length_cons,Function.iterate_succ_apply,first,rest.1]
  rintro z ⟨i,eq⟩ lt
  cases i with
  | zero =>
    change p = z at eq
    exact List.mem_cons.mpr (Or.inl eq.symm)
  | succ i =>
    rw [Function.iterate_succ_apply,first] at eq
    exact List.mem_cons.mpr (Or.inr (rest.2 z ⟨i,eq⟩ lt))

structure FirstMeeting (p q t i j : ℕ) : Prop where
  left : IsPractical p
  right : IsPractical q
  first : h^[i] p = t
  second : h^[j] q = t
  least : ∀ z, Visits p z → Visits q z → t ≤ z

theorem certify {p q t : ℕ} {xs ys : List ℕ} (pp : IsPractical p) (pq : IsPractical q)
    (a : Trail p t xs) (b : Trail q t ys) (dis : xs.all fun x => !ys.contains x) :
    FirstMeeting p q t xs.length ys.length := by
  refine ⟨pp,pq,a.1,b.1,?_⟩
  intro z v w
  by_contra! lt
  have d := List.all_eq_true.mp dis z (a.2 z v lt)
  simp [b.2 z w lt] at d

theorem FirstMeeting.lowerBound {p q t i j B N : ℕ} (mt : FirstMeeting p q t i j)
    (hp : p ≤ N) (hq : q ≤ N) (com : CommonBy B N) : t ≤ B := by
  obtain ⟨z,zB,all⟩ := com
  exact (mt.least z (all p hp mt.left) (all q hq mt.right)).trans zB

end Cert

end PracticalTree
