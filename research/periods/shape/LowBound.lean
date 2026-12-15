import LightPrices

/-!
# Upper bound in terms of smaller fifth moments
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

variable {n B : ℕ}

theorem weighted_rank (a : 0 < B) (l : List ℕ) (v : l ∈ base n 1) :
    charge (fromRank n 1 l) ≤
      (fee 1 * (limit n:ℝ)/(B:ℝ)) * (((fits B n l.sum).card:ℝ)*fifth l) := by
  have t := rank_grid l B (base_length v)
  have b : l.length-1 ≤ limit n := (Nat.sub_le _ _).trans (mem_filter.mp v).2
  have c : (B:ℝ)*((ranks l 1 n).card:ℝ) ≤ ((fits B n l.sum).card:ℝ)*(limit n:ℝ) :=
    by exact_mod_cast t.trans (Nat.mul_le_mul_left _ b)
  have d : (0:ℝ) < B := by exact_mod_cast a
  apply le_trans (from_rank_charge _ _ _)
  apply (mul_le_mul_iff_right₀ d).mp
  calc
    _ = fee 1 * ((B:ℝ)*((ranks l 1 n).card:ℝ)) * fifth l := by ring
    _ ≤ fee 1 * (((fits B n l.sum).card:ℝ)*(limit n:ℝ)) * fifth l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
        (fee_nonneg _)) (fifth_nonneg _)
    _ = _ := by field_simp

theorem grid_charge (n : ℕ) (a : 0 < B) :
    charge (lightSwitch n 1) ≤ fee 1 * (limit n:ℝ)/(B:ℝ) *
      ∑ j ∈ range B, moment (cut B n j) := by
  have u := weighted_grid (base n 1) B n
    (fun _ v => (mem_pool.mp (mem_filter.mp v).1).1)
  have p := fee_nonneg 1
  refine (fifth_powers (base n 1) (fromRank n 1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u
    (show 0 ≤ fee 1 * (limit n:ℝ)/(B:ℝ) by positivity))
  rw [mul_sum]
  exact sum_le_sum (weighted_rank a)

def lightBound (B : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  (256:ℝ)^5 + fee 1 * freeSum f n 1 +
    fee 1 * (limit n:ℝ)/(B:ℝ) * (∑ j ∈ range B, f (cut B n j)) +
    ∑ k ∈ Icc 2 n, (fee k * freeSum f n k +
      fee k * (limit n:ℝ) * f (2*n/(k+2)))

theorem light (n : ℕ) (a : 0 < B) :
    charge (low n) ≤ lightBound B moment n := by
  refine (charge_le (cover_low n)).trans ?_
  unfold lightCover lightBound charge
  refine (fifth_union _ _).trans (add_le_add ?_ ?_)
  · refine (fifth_union _ _).trans (add_le_add ?_ (grid_charge n a))
    refine (fifth_union _ _).trans (add_le_add ?_ (free_charge n 1))
    simp [fifth]
  refine (fifth_powers _ _).trans (sum_le_sum ?_)
  intro k _
  exact (fifth_union _ _).trans (add_le_add (free_charge _ _) (switch_charge _ _))

theorem smaller (i : ℕ) (u : i ∈ range B) (t : 0 < n) :
    cut B n i < n := by
  have b := mem_range.mp u
  rw [cut,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right (by omega) t

theorem light_transfer (B : ℕ) {f : ℕ → ℝ} (t : 0 < n) (v : ∀ i < n, moment i ≤ f i) :
    lightBound B moment n ≤ lightBound B f n := by
  have p := fee_nonneg 1
  unfold lightBound
  refine add_le_add (add_le_add (add_le_add (le_refl _) ?_) ?_) (sum_le_sum ?_)
  · exact mul_le_mul_of_nonneg_left (free_le t (by decide) v) p
  · refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    exact fun i u => v _ (smaller i u t)
  intro k j
  have y := fee_nonneg k
  have a := (mem_Icc.mp j).1
  refine add_le_add (mul_le_mul_of_nonneg_left (free_le t (by omega) v) y)
    (mul_le_mul_of_nonneg_left (v _ ?_) (by positivity))
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_add]
  have b := Nat.mul_pos t (show 0 < k by omega)
  omega

end
end Tall
end Gaps
