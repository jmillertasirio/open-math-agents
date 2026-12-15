import RunBound

/-!
# The fifth moment on tall lists

Add up the bounds on the dyadic families. The scaling factors can
be different in each family. There is no restriction on the size
of the original length parameter beyond the lower cutoff.
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

def high (n : ℕ) := (pool n).filter (fun l => 64*n ≤ l.length*l.length)
def powers (n : ℕ) := (Icc 50 n.log2).filter (fun i => 4*n < 2^i*2^i)
def fifth (l : List ℕ) := ((l.length:ℝ)+256)^5

variable {n K : ℕ} {w : ℝ}

theorem power_cover (a : 2^96 ≤ n) :
    high n ⊆ (powers n).biUnion (fun i => layer (2^i) n) := by
  intro l e
  obtain ⟨h,v⟩ := mem_filter.mp e
  obtain ⟨g,u⟩ := mem_pool.mp h
  obtain ⟨i,x,b,m⟩ := distinguished g u v a
  have y := (Nat.le_log2 (show n ≠ 0 by omega)).mpr ((minimum g m).trans u)
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨x,y⟩,b⟩,mem_layer.mpr ⟨⟨g,u⟩,m⟩⟩

theorem fifth_nonneg (l : List ℕ) : 0 ≤ fifth l := by
  unfold fifth
  positivity

theorem one_power (a : 256 ≤ K) (e : 1 ≤ w) :
    ∑ l ∈ layer K n, fifth l ≤ (4*(K:ℝ))^5 * S w K n := by
  unfold S mass
  rw [mul_sum]
  refine sum_le_sum (fun l h => ?_)
  have b := (mem_layer.mp h).2.1
  have j : (l.length:ℝ)+256 ≤ 4*(K:ℝ) := by
    exact_mod_cast (show l.length+256 ≤ 4*K by omega)
  exact (pow_le_pow_left₀ (by positivity) j 5).trans
    (le_mul_of_one_le_right (by positivity) (unit e l))

theorem fifth_union (A B : Finset (List ℕ)) :
    ∑ l ∈ A ∪ B, fifth l ≤ ∑ l ∈ A, fifth l + ∑ l ∈ B, fifth l := by
  have j : ∑ l ∈ A ∩ B, fifth l ≥ 0 := sum_nonneg (fun l _ => fifth_nonneg l)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right j

theorem fifth_powers {α : Type} (P : Finset α) (F : α → Finset (List ℕ)) :
    ∑ l ∈ P.biUnion F, fifth l ≤ ∑ i ∈ P, ∑ l ∈ F i, fifth l := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P b ih =>
    rw [biUnion_insert,sum_insert b]
    exact (fifth_union _ _).trans (add_le_add_right ih _)

theorem tall_part (a : 2^96 ≤ n) (B : ℕ → ℝ)
    (h : ∀ i ∈ powers n, ∃ w, 1 ≤ w ∧ S w (2^i) n ≤ B i) :
    ∑ l ∈ high n, fifth l ≤ ∑ i ∈ powers n, (4*(↑(2^i:ℕ):ℝ))^5 * B i := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (power_cover a)
    (fun l _ _ => fifth_nonneg l))
  refine (fifth_powers _ _).trans (sum_le_sum ?_)
  intro i j
  obtain ⟨w,e,u⟩ := h i j
  have d : 256 ≤ 2^i := by
    have g := (mem_Icc.mp (mem_filter.mp j).1).1
    exact Nat.pow_le_pow_right (n:=2) (i:=8) (by decide) (by omega)
  exact (one_power d e).trans (mul_le_mul_of_nonneg_left u (by positivity))

end
end Tall
end Gaps
