import Light

/-!
# Fifth moment prices for runs of small total height
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

def charge (P : Finset (List ℕ)) := ∑ l ∈ P, fifth l
def moment (n : ℕ) := charge (pool n)
def fee (k : ℕ) := (1+(k:ℝ)/256)^5

variable {n k : ℕ} {l : List ℕ}

theorem charge_le {P Q : Finset (List ℕ)} (h : P ⊆ Q) :
    charge P ≤ charge Q :=
  sum_le_sum_of_subset_of_nonneg h (fun l _ _ => fifth_nonneg l)

theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  unfold fee
  positivity

theorem fee_bound (l : List ℕ) (k p : ℕ) :
    fifth (List.replicate k p ++ l) ≤ fee k * fifth l := by
  rw [fifth,fee,fifth,List.length_append,List.length_replicate,Nat.cast_add,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) l.length)]

theorem free_charge (n k : ℕ) :
    charge (lightFree n k) ≤ fee k * freeSum moment n k := by
  rw [lightFree,freeSum,mul_sum]
  refine (fifth_powers _ _).trans (sum_le_sum ?_)
  intro i _
  unfold moment charge
  rw [mul_sum]
  refine (sum_image_le_of_nonneg (fun y _ => fifth_nonneg y)).trans ?_
  exact sum_le_sum (fun l _ => fee_bound l k _)

theorem from_rank_charge (n k : ℕ) (l : List ℕ) :
    charge (fromRank n k l) ≤ fee k * ((ranks l k n).card : ℝ) * fifth l := by
  refine (sum_image_le_of_nonneg (fun y _ => fifth_nonneg y)).trans ?_
  refine (sum_le_sum (g:=fun _ => fee k * fifth l)
    (fun i _ => fee_bound l k _)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem switch_charge (n k : ℕ) :
    charge (lightSwitch n k) ≤
      fee k * (limit n:ℝ) * moment (2*n/(k+2)) := by
  refine (fifth_powers (base n k) (fromRank n k)).trans ?_
  have p : 0 ≤ fee k * (limit n:ℝ) :=
    mul_nonneg (fee_nonneg _) (Nat.cast_nonneg _)
  have b : charge (base n k) ≤ moment (2*n/(k+2)) :=
    charge_le (filter_subset _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b p)
  rw [charge,mul_sum]
  refine sum_le_sum (fun l v => (from_rank_charge _ _ l).trans ?_)
  have x : (ranks l k n).card ≤ limit n :=
    (count_bound _ _ _).trans ((Nat.sub_le _ _).trans (mem_filter.mp v).2)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x) (fee_nonneg _)) (fifth_nonneg _)

theorem base_length (u : l ∈ base n 1) : l.sum ≤ n := by
  have b := (mem_pool.mp (mem_filter.mp u).1).2
  omega

theorem at_cell (P : Finset (List ℕ)) (m : ℕ)
    (a : ∀ l ∈ P, Legal l) :
    ∑ l ∈ P, (if l.sum ≤ m then fifth l else 0) ≤ moment m := by
  rw [← sum_filter]
  apply charge_le
  intro l u
  obtain ⟨b,c⟩ := mem_filter.mp u
  exact mem_pool.mpr ⟨a _ b,c⟩

theorem weighted_grid (P : Finset (List ℕ)) (B n : ℕ)
    (a : ∀ l ∈ P, Legal l) :
    ∑ l ∈ P, ((fits B n l.sum).card : ℝ) * fifth l ≤
      ∑ j ∈ range B, moment (cut B n j) := by
  have h (l : List ℕ) : ((fits B n l.sum).card : ℝ) * fifth l =
      ∑ j ∈ range B, if l.sum ≤ cut B n j then fifth l else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  exact sum_le_sum (fun _ _ => at_cell P _ a)

end
end Tall
end Gaps
