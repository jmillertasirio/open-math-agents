import Cofactor

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- Only the inequalities on the displayed multipliers matter.
They need not be primes. -/
def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | m, x :: xs => decide (0 < x ∧ x ≤ 2*m) && chain (m*x) xs

lemma chain_ready {m : ℕ} {xs : List ℕ} (h : chain m xs) (pm : Ready m) :
    Ready (m*xs.prod) := by
  induction xs generalizing m with
  | nil => simpa using pm
  | cons x xs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.prod_cons,← mul_assoc]
    exact ih h.2 (pm.mul h.1.1 h.1.2)

lemma start_minus : Ready (9^35-1) := by
  let xs : List ℕ := [2,2,2,11,11,61,71,547,1093,2664097031,374857981681]
  rw [show 9^35-1 = 1*xs.prod by decide +kernel]
  exact chain_ready (by decide +kernel) ready_one

lemma start_plus : Ready (3*(9^35+1)) := by
  let xs : List ℕ := [2,3,5,5,29,1181,16493,28596961,32839661,94373861]
  rw [show 3*(9^35+1) = 1*xs.prod by decide +kernel]
  exact chain_ready (by decide +kernel) ready_one

/-- The same multiplication rule works for both signs. -/
lemma cube {c : ℕ} {x : ℤ} (hc : 0 < c) (hx : 9 ≤ x.natAbs)
    (px : Ready (c*(x^35-1).natAbs)) : Ready (c*((x^3)^35-1).natAbs) := by
  have e : (x^3)^35-1 = (x^35-1)*tri (x^35) := by unfold tri; ring
  rw [e,Int.natAbs_mul,← mul_assoc]
  refine ready_cofactor hx px ?_
  have h := Int.natAbs_add_le (x^35-1) 1
  rw [sub_add_cancel,Int.natAbs_pow] at h
  have le := Nat.le_mul_of_pos_left (x^35-1).natAbs hc
  have pos := px.1
  norm_num at h
  omega

end Runs

end PracticalOrbit
