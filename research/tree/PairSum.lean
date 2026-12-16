import Rough

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Include the other member of a divisor pair, except at a square. -/
def other (a d : ℕ) := if a/d = d then 0 else a/d

def pairSum (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pairSum a j + if a%(j+1) = 0 then j+1 + other a (j+1) else 0

lemma pairSum_eq {a : ℕ} (pos : 0 < a) (t : ℕ) :
    pairSum a t = ∑ d ∈ (Finset.range (t+1)).filter (fun i => a%i = 0), (d + other a d) := by
  rw [Finset.sum_filter]
  induction t with
  | zero => simp [pairSum,pos.ne']
  | succ t ih => rw [pairSum,ih,Finset.sum_range_succ _ (t+1)]

/-- Bound the sum of all divisors using only divisors up to the root. -/
lemma pair_bound {a : ℕ} (pos : 0 < a) :
    (∑ d ∈ a.divisors, d) ≤ pairSum a a.sqrt := by
  let D := (Finset.range (a.sqrt+1)).filter (fun i => a%i = 0)
  let S := a.divisors.filter (fun d => d ≤ a.sqrt)
  let T := a.divisors.filter (fun d => ¬ d ≤ a.sqrt)
  have small : S ⊆ D := by
    intro d hd
    obtain ⟨h,le⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors h)⟩
  have big (d : ℕ) (hd : d ∈ T) :
      a/d ∈ D ∧ other a (a/d) = d := by
    obtain ⟨h,gt⟩ := Finset.mem_filter.mp hd
    have dp := Nat.pos_of_mem_divisors h
    have dv := Nat.dvd_of_mem_divisors h
    have lt : a/d < d := (Nat.div_lt_iff_lt_mul dp).mpr (Nat.sqrt_lt.mp (by omega))
    have sq : a/d ≤ a.sqrt := by
      by_contra! bad
      exact (Nat.sqrt_lt.mp bad).not_ge
        ((Nat.mul_le_mul_left _ lt.le).trans_eq (Nat.div_mul_cancel dv))
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.mod_eq_zero_of_dvd (Nat.div_dvd_of_dvd dv)⟩,?_⟩
    rw [other,Nat.div_div_self dv pos.ne',if_neg lt.ne']
  have large : T.image (a / ·) ⊆ D := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    exact (big d hd).1
  have inj : Set.InjOn (a / ·) ↑T := by
    intro d hd e he eq
    exact (big d hd).2.symm.trans ((congrArg (other a) eq).trans (big e he).2)
  have eq : (∑ i ∈ T.image (a / ·), other a i) = ∑ d ∈ T, d := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun d hd => (big d hd).2)
  rw [pairSum_eq pos,Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not a.divisors (fun d => d ≤ a.sqrt)]
  change (∑ d ∈ S, d) + (∑ d ∈ T, d) ≤ _
  rw [← eq]
  exact Nat.add_le_add (Finset.sum_le_sum_of_subset small) (Finset.sum_le_sum_of_subset large)

end Cert

end PracticalTree
