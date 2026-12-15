import LowBound

/-!
# Sufficient conditions on numerical majorants

The proof no longer refers to a counting hypothesis about switches
or runs. The remaining hypotheses are an initial interval and
inequalities for the proposed majorants themselves.
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

/-- T bounds the source counts, M the fifth moment and f the
weighted count of a single family. -/
def Majorant (B : ℕ) (T M : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ U : ℕ → ℝ,
    lightBound B M n + (∑ i ∈ powers n, (4*(↑(2^i:ℕ):ℝ))^5 * U i) ≤ M n ∧
    ∀ i ∈ powers n, ∃ (w : ℝ) (f : ℕ → ℝ),
      1 ≤ w ∧ f n ≤ U i ∧ (∀ j < 2^i, 0 ≤ f j) ∧
        ∀ j, 2^i ≤ j → j ≤ n → D w (2^i) T f j ≤ f j

theorem smaller_source {n j i : ℕ} (t : 0 < n) (u : j ≤ n) (a : i ∈ powers n) :
    2*j/2^i < n := by
  have b := (mem_Icc.mp (mem_filter.mp a).1).1
  have k : 4 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact lt_of_lt_of_le (show 2*j < n*4 by omega) (Nat.mul_le_mul_left n k)

theorem moment_min (n : ℕ) :
    (256:ℝ)^5 * ((pool n).card:ℝ) ≤ moment n := by
  have t : ∑ _ ∈ pool n, (256:ℝ)^5 ≤ moment n := by
    apply sum_le_sum
    intro l _
    unfold fifth
    exact pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _
  rwa [sum_const,nsmul_eq_mul,mul_comm] at t

theorem induction_step {B n : ℕ} {T M : ℕ → ℝ} (a : 0 < B) (b : 2^96 < n)
    (c : ∀ i < n, M i ≤ (256:ℝ)^5 * T i) (v : Majorant B T M n)
    (ih : ∀ i < n, moment i ≤ M i) :
    moment n ≤ M n := by
  have t : 0 < n := by omega
  obtain ⟨U,u,m⟩ := v
  have r : ∀ j < n, ((pool j).card:ℝ) ≤ T j := by
    intro j d
    have g := (moment_min j).trans ((ih _ d).trans (c _ d))
    exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 256^5)).mp g
  rw [moment,pool_halves,charge]
  refine (fifth_union _ _).trans (le_trans (add_le_add ?_ ?_) u)
  · exact (light n a).trans (light_transfer B t ih)
  refine tall_part b.le U ?_
  intro i q
  obtain ⟨w,f,e,z,d,g⟩ := m i q
  refine ⟨w,e,le_trans ?_ z⟩
  refine comparison e (by positivity) ?_ d g n (le_refl _)
  exact fun j _ y => r _ (smaller_source t y q)

/-- Strong induction needs no growth assumption on either
majorant between consecutive inputs. -/
theorem all_lengths {B : ℕ} {T M : ℕ → ℝ} (a : 0 < B)
    (b : ∀ n ≤ 2^96, moment n ≤ M n)
    (c : ∀ i, M i ≤ (256:ℝ)^5 * T i)
    (v : ∀ n > 2^96, Majorant B T M n) :
    ∀ n, moment n ≤ M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n (2^96) with small|large
    · exact b n small
    exact induction_step a large (fun i _ => c i) (v n large) ih

theorem smaller_moment (n : ℕ) {j : ℕ} (a : j ≤ 5) :
    (256:ℝ)^(5-j) * (∑ l ∈ pool n, ((l.length:ℝ)+9)^j) ≤ moment n := by
  rw [mul_sum]
  refine sum_le_sum (fun l _ => ?_)
  unfold fifth
  have b : (256:ℝ) ≤ (l.length:ℝ)+256 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have d : (l.length:ℝ)+9 ≤ (l.length:ℝ)+256 := by linarith
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) b (5-j))
    (pow_le_pow_left₀ (by positivity) d j) (by positivity) (by positivity)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel a]

end
end Tall
end Gaps
