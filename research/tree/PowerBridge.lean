import Paths
import Drift

open OMA.S_oeis_a222603

namespace PracticalTree

open PracticalOrbit.Drift

/-- The graph definition permits the empty sum explicitly. -/
lemma same_practical {p : ℕ} : IsPractical p ↔ OMA.S_oeis_a198472.IsPractical p := by
  constructor
  · rintro ⟨hp,pr⟩
    exact ⟨hp,fun m _ hm => pr m hm⟩
  rintro ⟨hp,pr⟩
  refine ⟨hp,fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · exact ⟨∅,Finset.empty_subset _,Finset.sum_empty⟩
  exact pr m pos hm

/-- Both maps use exactly the same minimum. -/
theorem same_min (p : ℕ) : h p = OMA.S_oeis_a198472.q p := by
  unfold h OMA.S_oeis_a198472.q
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq,← same_practical]
  constructor
  · rintro ⟨lt,pu,r,pr,eq⟩
    have := pr.1
    exact ⟨lt,by omega,pu,by rwa [show 2*(p+1)-u = r by omega]⟩
  rintro ⟨lt,ub,pu,pr⟩
  exact ⟨lt,pu,_,pr,by omega⟩

theorem graph_gap (n : ℕ) : (h n - (n+1))^18 ≤ 144^18*(n+1)^17 := by
  rw [same_min]
  exact PracticalOrbit.q_sharp n

lemma graph_height (n : ℕ) : height (h n) ≤ height n + 8 := by
  rw [same_min]
  exact q_height n

theorem graph_growth (n i : ℕ) : height (h^[i] n) ≤ height n + 8*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := graph_height (h^[i] n)
    omega

lemma strictly {p : ℕ} (hp : IsPractical p) : StrictMono (fun i : ℕ => h^[i] p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact (step (follow hp n).1).1

/-- Find the final vertex below any higher cutoff. -/
lemma approach {B x : ℕ} (hx : IsPractical x) (low : x < B) :
    ∃ p, IsPractical p ∧ H.Reachable x p ∧ p < B ∧ B ≤ h p := by
  have ex : ∃ i, B ≤ h^[i] x := ⟨B, by have := (follow hx B).2.1; omega⟩
  have cross := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at cross
    exact low.not_ge cross
  let i := Nat.find ex - 1
  have lo : ¬ B ≤ h^[i] x := Nat.find_min ex (show i < Nat.find ex by unfold i; omega)
  rw [show Nat.find ex = i+1 by unfold i; omega,Function.iterate_succ_apply'] at cross
  exact ⟨_,(follow hx i).1,(follow hx i).2.2,lt_of_not_ge lo,cross⟩

end PracticalTree
