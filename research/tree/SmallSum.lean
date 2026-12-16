import Powers

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

def weight (n j : ℕ) := if n%j = 0 then j else 0

/-- Bound recursion depth by evaluating 512 entries at a time. -/
def subtotal (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal n a i + weight n (a+i+1)

def batches (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => batches n j + subtotal n (512*j) 512

def bound (n t : ℕ) := batches n (t/512) + subtotal n (512*(t/512)) (t%512)

def allTo (n t : ℕ) := ∑ j ∈ Finset.range (t+1), weight n j

lemma row (n a i : ℕ) : allTo n a + subtotal n a i = allTo n (a+i) := by
  induction i with
  | zero => simp [subtotal]
  | succ i ih =>
    rw [subtotal,← Nat.add_assoc,ih,← Nat.add_assoc]
    unfold allTo
    rw [Finset.sum_range_succ _ (a+i+1)]

lemma batch (n j : ℕ) : batches n j = allTo n (512*j) := by
  induction j with
  | zero => simp [batches,allTo,weight]
  | succ j ih => rw [batches,ih,row,Nat.mul_succ]

lemma bound_eq (n t : ℕ) : bound n t = allTo n t := by
  rw [bound,batch,row,Nat.div_add_mod]

/-- All members of a set of positive divisors summing to t are at most
t. Even their total available sum must therefore be at least t. -/
lemma necessary {n t : ℕ} (pr : IsPractical n) (le : t ≤ n) : t ≤ bound n t := by
  obtain ⟨s,sub,sum⟩ := pr.2 t le
  have inc : s ⊆ (Finset.range (t+1)).filter (fun i => n%i=0) := by
    intro i hi
    have top : i ≤ t := (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi).trans_eq sum
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors (sub hi))⟩
  have cover := Finset.sum_le_sum_of_subset (f := id) inc
  rw [sum,Finset.sum_filter] at cover
  rw [bound_eq]
  exact cover

def misses (n t : ℕ) := decide (t ≤ n ∧ bound n t < t)

lemma impossible {n t : ℕ} (e : misses n t) : ¬ IsPractical n := by
  obtain ⟨le,lt⟩ := of_decide_eq_true e
  exact fun pr => lt.not_ge (necessary pr le)

end Cert

end PracticalTree
