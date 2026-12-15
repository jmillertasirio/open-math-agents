import Changes

/-!
# Prefixes of a projected list

A prefix ending before the free gap has a linear form of its own. To
read it, append an auxiliary copy of the prefix and subtract the
formula for the previous front. This uses only linearity of the
formal expressions and needs no validity condition on the copy.
-/

namespace Gaps
namespace Script
open Finset

def initial (s : Script) (j i : ℕ) := part (s.front 0 (basis i)) j

theorem stop_weight (s : Script) (j i : ℕ) :
    (stop j s).weight i = s.initial j i + s.weight i := by
  rw [weight,front,List.sum_cons]
  rfl

theorem initial_sum (s : Script) (j : ℕ) :
    ∑ i ∈ range s.marks, s.initial j i = part s.core j := by
  have t := weight_sum (stop j s)
  simp only [stop_weight,marks,sum_add_distrib,weight_sum,core_stop,List.sum_cons] at t
  exact Nat.add_right_cancel t

theorem part_formula (s : Script) (p j : ℕ) (u : ℕ → ℕ) :
    part (s.front p u) j =
      p*part s.core j + ∑ i ∈ range s.marks, s.initial j i*u i := by
  have t := decompose (stop j s) p u
  simp only [stop_weight,front,marks,core_stop,List.sum_cons,Nat.add_mul,
    Nat.mul_add,sum_add_distrib] at t
  rw [decompose] at t
  omega

theorem initial_le (s : Script) (j i : ℕ) : s.initial j i ≤ s.weight i :=
  part_le _ _

theorem eval_lift {s : Script} {l : List ℕ} (h : s.Fit l) (q : ℕ) :
    (s.lift l).eval q =
      s.front (l.sum+1+q) (s.values l) ++ (l.sum+1+q)::l := by
  induction s with
  | empty => rfl
  | stop i s ih =>
    rw [lift,Form.eval,ih h.1,front,List.cons_append]
    have r : i ≤ (s.front (l.sum+1+q) (s.values l)).length := by
      rw [front_length]
      exact h.2.2
    rw [part_before r]
    rfl
  | reach j s ih =>
    rw [lift,Form.eval,ih h.1,front,List.cons_append]
    have e : s.front (l.sum+1+q) (reach j s|>.values l) =
        s.front (l.sum+1+q) (s.values l) := by
      apply agree
      intro i v
      simp [values,entry,v.ne]
    rw [e,← front_length s (l.sum+1+q) (s.values l),part_reach]
    simp [values,entry]

end Script
end Gaps
