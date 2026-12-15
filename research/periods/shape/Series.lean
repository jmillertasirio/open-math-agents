import Coefficients

/-!
# Reassembling the length counts

Multiply each spectrum of starts by the geometric sum for its step
and add the empty list. All expressions are finite. A cutoff of b
gives the correct coefficients through degree b.
-/

namespace Gaps
namespace Script
open Finset Polynomial OMA.S_oeis_a005434

variable {R : Type*} [CommRing R]

def times (d t : ℕ) (z : R) : R := ∑ i ∈ range t, z^(d*i)

theorem times_next (d t : ℕ) (z : R) : times d (t+1) z = z^d * times d t z + 1 := by
  rw [times,times,sum_range_succ',mul_sum,Nat.mul_zero,pow_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ,Nat.add_comm,pow_add]

theorem no_starts {d n : ℕ} (h : n < d) : births d n = 0 := by
  unfold births
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro s w
  obtain ⟨_,rfl,rfl⟩ := mem_starts.mp w
  exact Nat.not_lt.mpr (step_le s) h

theorem signed_total (d n b t : ℕ) (hd : 0 < d) (hb : n ≤ b) (ht : n ≤ t) :
    (total d n : R) =
      (times d t (X : Polynomial R) * spectrum d b X).coeff n := by
  induction t generalizing n with
  | zero =>
    rw [within (show n < d by omega)]
    simp [times]
  | succ t ih =>
    rw [times_next,add_mul,one_mul,mul_assoc,coeff_add,coeff_X_pow_mul',
      ← signed_births d n b hb]
    split
    next a =>
      have e : total d n = total d (n-d) + births d n := by
        simpa only [Nat.sub_add_cancel a] using increment d (n-d)
      rw [e,Nat.cast_add,ih (n-d) (by omega) (by omega)]
    next a =>
      have e := Nat.lt_of_not_ge a
      rw [within e,no_starts e,Nat.cast_zero,zero_add]

def counts (b : ℕ) (z : R) : R :=
  1 + ∑ d ∈ Icc 1 b, times d b z * spectrum d b z

theorem partition_up_to {n b : ℕ} (e : 0 < n) (h : n ≤ b) :
    a n = ∑ d ∈ Icc 1 b, total d n := by
  rw [partition e]
  apply sum_subset
  · exact fun _ w => mem_Icc.mpr ⟨(mem_Icc.mp w).1,le_trans (mem_Icc.mp w).2 h⟩
  intro d w v
  exact within (lt_of_not_ge (fun k => v (mem_Icc.mpr ⟨(mem_Icc.mp w).1,k⟩)))

/-- The coefficient of the signed expansion is the number of distinct
period sets of binary words of that length, including length zero. -/
theorem signed_counts (n b : ℕ) (h : n ≤ b) :
    (a n : R) = (counts b (X : Polynomial R)).coeff n := by
  rw [counts,coeff_add,coeff_one,finsetSum_coeff]
  have e : ∑ d ∈ Icc 1 b, (total d n : R) =
      ∑ d ∈ Icc 1 b, (times d b (X : Polynomial R) * spectrum d b X).coeff n :=
    sum_congr rfl (fun d a => signed_total d n b b (mem_Icc.mp a).1 h h)
  rw [← e]
  by_cases c : n = 0
  · subst n
    have z : ∑ d ∈ Icc 1 b, (total d 0 : R) = 0 := by
      apply sum_eq_zero
      intro d a
      rw [within (show 0 < d from (mem_Icc.mp a).1),Nat.cast_zero]
    simp [z,equality,family,generate]
  rw [if_neg c,zero_add,partition_up_to (Nat.pos_of_ne_zero c) h,Nat.cast_sum]

end Script
end Gaps
