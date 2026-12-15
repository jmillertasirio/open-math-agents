import Restoration

/-!
# The finite recurrence for marked tall lists

An upper bound can be verified by a single functional inequality.
The third argument in D is a count bound for the source lists.
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

def D (w : ℝ) (K : ℕ) (T f : ℕ → ℝ) (n : ℕ) :=
  (K:ℝ) * (↑(n/K) : ℝ) * T (2*n/K) * w^2 +
    freeSum f n 1 +
    (3*(K:ℝ)*w⁻¹) * f (2*n/3) +
    3*(K:ℝ) * f (5*n/8) +
    ∑ k ∈ Icc 2 n, (w^2 * freeSum f n k + 3*(K:ℝ)*w^2 * f (2*n/(k+2)))

variable {w : ℝ} {K n N k : ℕ} {T f g : ℕ → ℝ}

theorem restore (e : 1 ≤ w) (d : 0 < K) :
    S w K n ≤ D w K (fun i => (pool i).card) (S w K) n := by
  apply le_trans (monotone e (exhaust d))
  unfold cover D
  refine (mass_union e _ _).trans (add_le_add ?_ ?_)
  · refine (mass_union e _ _).trans (add_le_add ?_ (mass_late e))
    refine (mass_union e _ _).trans (add_le_add ?_ (mass_early e))
    exact (mass_union e _ _).trans (add_le_add (mass_seed e) (mass_fresh e))
  refine (mass_union_many e _ _).trans (sum_le_sum ?_)
  intro k _
  exact (mass_union e _ _).trans (add_le_add (mass_long e) (mass_other e))

theorem free_le (t : 0 < n) (b : 1 ≤ k) (v : ∀ i < n, f i ≤ g i) :
    freeSum f n k ≤ freeSum g n k := by
  refine sum_le_sum (fun u _ => v _ ?_)
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_add,Nat.mul_one]
  have a := Nat.mul_pos t b
  omega

theorem transfer (e : 1 ≤ w) (t : 0 < n) (a : ((pool (2*n/K)).card:ℝ) ≤ T (2*n/K))
    (v : ∀ i < n, f i ≤ g i) :
    D w K (fun i => (pool i).card) f n ≤ D w K T g n := by
  unfold D
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ (free_le t (by decide) v))
    ?_) ?_) (sum_le_sum ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity))
      (sq_nonneg w)
  · exact mul_le_mul_of_nonneg_left (v _ (by omega)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (v _ (by omega)) (by positivity)
  intro k j
  have u := (mem_Icc.mp j).1
  refine add_le_add (mul_le_mul_of_nonneg_left (free_le t (by omega) v)
    (sq_nonneg w)) (mul_le_mul_of_nonneg_left (v _ ?_) (by positivity))
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_add]
  have b := Nat.mul_pos t (show 0 < k by omega)
  omega

/-- It suffices to control the number of lists at the small arguments
2n/K and to bound D by the proposed function from K to N. -/
theorem comparison (e : 1 ≤ w) (d : 0 < K)
    (a : ∀ n, K ≤ n → n ≤ N → ((pool (2*n/K)).card:ℝ) ≤ T (2*n/K))
    (b : ∀ n < K, 0 ≤ f n)
    (c : ∀ n, K ≤ n → n ≤ N → D w K T f n ≤ f n) :
    ∀ n ≤ N, S w K n ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u
    by_cases t : n < K
    · rw [vanish w t]
      exact b n t
    have y := le_of_not_gt t
    have v : ∀ i < n, S w K i ≤ f i := fun i j => ih i j (by omega)
    exact (restore e d).trans ((transfer e (by omega) (a n y u) v).trans (c n y u))

end
end Tall
end Gaps
