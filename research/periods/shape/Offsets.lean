import Costs

/-!
# Limiting the number of offsets

If adverse coefficients lie in an interval of width J, charges on
a sequence of exponents at least m apart are covered by those of the
first J / m + 1 offsets. Move every adverse position to the left by
the index of the first such position. This keeps the positions
distinct and can only raise their bills.
-/

namespace Gaps
namespace Borders
open Finset Polynomial

def Span (N : ℕ) (p : Polynomial ℤ) (a J : ℕ) : Prop :=
  ∀ j ≤ N, p.coeff j < 0 → a ≤ j ∧ j ≤ a+J

def Spaced (m : ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → e i + m*(j-i) ≤ e j

variable {m n N a J : ℕ} {e : ℕ → ℕ} {p : Polynomial ℤ} {u : ℕ → ℕ}

theorem adverse_range (s : Span N p a J) (h : n ≤ N) {z : ℕ}
    (t : payment p n z < 0) : z ≤ n ∧ a ≤ n-z ∧ n-z ≤ a+J := by
  unfold payment at t
  split at t
  next g => exact ⟨g,s (n-z) (by omega) t⟩
  next => omega

theorem close (s : Span N p a J) (h : n ≤ N) (hm : 0 < m) (d : Spaced m e)
    {i j : ℕ} (b : i ≤ j) (t : payment p n (e i) < 0)
    (r : payment p n (e j) < 0) : j-i ≤ J/m := by
  have y := adverse_range s h t
  have z := adverse_range s h r
  have w := d i j b
  rw [Nat.le_div_iff_mul_le hm,Nat.mul_comm]
  omega

theorem offset_sum (s : Span N p a J) (h : n ≤ N) (hm : 0 < m) (d : Spaced m e)
    (v : Covers N p u) (B : ℕ) (t : Finset ℕ) (sub : t ⊆ range B)
    (bad : ∀ i ∈ t, payment p n (e i) < 0) :
    ∑ i ∈ t, -payment p n (e i) ≤
      ∑ i ∈ range (min B (J/m+1)), bill N u (e i) := by
  rcases t.eq_empty_or_nonempty with z|w
  · rw [z,sum_empty]
    exact sum_nonneg (fun _ _ => bill_nonneg _ _ _)
  let j := t.min' w
  have k : j ∈ t := min'_mem t w
  have first : ∀ i ∈ t, j ≤ i := fun i b => min'_le _ _ b
  have within : t.image (fun i => i-j) ⊆ range (min B (J/m+1)) := by
    intro i x
    obtain ⟨r,b,rfl⟩ := mem_image.mp x
    have y := mem_range.mp (sub b)
    have z := close s h hm d (first r b) (bad j k) (bad r b)
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn (fun i => i-j) (t : Set ℕ) := by
    intro i g r f w
    have x := first i g
    have y := first r f
    change i-j = r-j at w
    omega
  calc
    _ ≤ ∑ i ∈ t, bill N u (e (i-j)) := by
      apply sum_le_sum
      intro i _
      have b := d (i-j) i (Nat.sub_le _ _)
      exact le_trans (pay_bound v h _) (bill_mono u le_rfl (by omega))
    _ = ∑ i ∈ t.image (fun i => i-j), bill N u (e i) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => bill_nonneg _ _ _)

theorem first_offsets (s : Span N p a J) (h : n ≤ N) (hm : 0 < m) (d : Spaced m e)
    (v : Covers N p u) (B : ℕ) :
    ∑ i ∈ range B, -payment p n (e i) ≤
      ∑ i ∈ range B, if i < J/m+1 then bill N u (e i) else 0 := by
  have g : ((range B).filter (fun i => i < J/m+1)) = range (min B (J/m+1)) := by
    ext i
    simp only [mem_filter,mem_range,lt_min_iff]
  rw [← sum_filter,g]
  let t := (range B).filter fun i => payment p n (e i) < 0
  apply le_trans _ (offset_sum s h hm d v B t (filter_subset _ _) (fun _ a => (mem_filter.mp a).2))
  unfold t
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split <;> omega

end Borders
end Gaps
