import Paths

open OMA.S_oeis_a222603

namespace PracticalTree

def JoinsBy (B p : ℕ) : Prop :=
  ∃ x, x < p ∧ IsPractical x ∧ ∃ z ≤ B, Visits p z ∧ Visits x z

def CommonBy (B N : ℕ) : Prop :=
  ∃ z ≤ B, ∀ p ≤ N, IsPractical p → Visits p z

lemma one : IsPractical 1 := by
  refine ⟨by decide,fun n le => ?_⟩
  interval_cases n
  · exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  exact ⟨{1},by simp,by simp⟩

/-- To compute the first common vertex, take the maximum over the
first intersections with *any* earlier path, counting 1 separately. -/
theorem common_iff_joins {B N : ℕ} (pos : 1 ≤ B) :
    CommonBy B N ↔ ∀ p ≤ N, IsPractical p → 1 < p → JoinsBy B p := by
  constructor
  · rintro ⟨z,hz,all⟩ p hp pr gt
    exact ⟨1,gt,one,z,hz,all p hp pr,all 1 (by omega) one⟩
  induction N with
  | zero =>
    exact fun _ => ⟨1,pos,fun p hp pr => False.elim (by have := pr.1; omega)⟩
  | succ n ih =>
    intro joins
    by_cases small : n = 0
    · refine ⟨1,pos,fun p hp pr => ?_⟩
      rw [show p = 1 by have := pr.1; omega]
      exact here _
    obtain ⟨t,ht,prev⟩ := ih (fun p hp => joins p (by omega))
    by_cases last : IsPractical (n+1)
    · obtain ⟨x,lt,px,u,hu,a,b⟩ := joins (n+1) le_rfl last (by omega)
      rcases ordered (prev x (by omega) px) b with tu|ut
      · refine ⟨u,hu,fun p hp pr => ?_⟩
        rcases eq_or_lt_of_le hp with rfl|l
        · exact a
        exact (prev p (by omega) pr).trans tu
      refine ⟨t,ht,fun p hp pr => ?_⟩
      rcases eq_or_lt_of_le hp with rfl|l
      · exact a.trans ut
      exact prev p (by omega) pr
    refine ⟨t,ht,fun p hp pr => prev p ?_ pr⟩
    have : p ≠ n+1 := fun e => last (e ▸ pr)
    omega

theorem common_connected {B N : ℕ} (c : CommonBy B N)
    {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) (px : IsPractical p) (py : IsPractical q) :
    H.Reachable p q := by
  obtain ⟨z,_,all⟩ := c
  exact (meet_iff px py).mp ⟨z,all p hp px,all q hq py⟩

end PracticalTree
