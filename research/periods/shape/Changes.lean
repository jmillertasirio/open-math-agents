import Series

/-!
# The contracted weights and Rowland's difference

The number of independent choices decreases by exactly the number of
contracted links. The total weight is unaffected.
-/

namespace Gaps
namespace Script
open Finset Polynomial OMA.S_oeis_a005434

variable {s : Script} {d r : ℕ} {J : Finset ℕ}

theorem root_count (h : J ⊆ s.links) :
    (roots s.marks J).card + J.card = s.marks := by
  have sub : J ⊆ range s.marks := fun _ a => mem_range.mpr (link_range (h a)).2
  exact (card_sdiff_add_card_eq_card sub).trans (card_range _)

theorem log_bound (t : s ∈ templates d) (h : J ⊆ s.links) :
    (roots s.marks J).card ≤ Nat.log 2 d := by
  have x := root_count h
  have y := power s
  rw [(mem_templates.mp t).2.2] at y
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) y
  omega

theorem mass_positive (a : r ∈ roots s.marks J) : 0 < mass s.weight s.marks J r := by
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  have w := weight_lower s (mem_range.mp b)
  have e : 0 < s.weight r := lt_of_lt_of_le (by positivity) w
  exact lt_of_lt_of_le e (single_le_sum (f := s.weight) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨b,anchor_self c⟩))

theorem mass_sum (t : s ∈ templates d) (h : J ⊆ s.links) :
    ∑ r ∈ roots s.marks J, mass s.weight s.marks J r = d-1 := by
  have b : 0 ∉ J := fun a => Nat.lt_irrefl _ (link_range (h a)).1
  have v := collapse s.weight (fun _ => 1) s.marks b
    (show Tied J (fun _ => 0) from fun _ _ => rfl)
  simp only [mul_one,weight_sum] at v
  rw [← v,← (mem_templates.mp t).2.2,Nat.add_sub_cancel]

/-- The coefficient tested by the difference inequality. -/
noncomputable def difference (b : ℕ) : Polynomial ℤ := (1-X)*(1-X^12)*counts b X

theorem change_formula (n b : ℕ) (h : n+13 ≤ b) :
    (difference b).coeff (n+13) =
      ((a (n+13) : ℤ)-a (n+12))-((a (n+1) : ℤ)-a n) := by
  rw [difference,mul_assoc,sub_mul,one_mul,sub_mul,one_mul,coeff_sub,coeff_sub,
      coeff_X_pow_mul',coeff_X_mul _ (n+12),coeff_sub,coeff_X_pow_mul']
  simp only [show 12 ≤ n+13 by omega,if_true,
    show n+13-12 = n+1 by omega,
    show 12 ≤ n+12 by omega,show n+12-12 = n by omega]
  rw [← signed_counts _ _ h,← signed_counts (n+1) b (by omega),
      ← signed_counts (n+12) b (by omega),← signed_counts n b (by omega)]
  ring

theorem positive_iff (n b : ℕ) (h : n+13 ≤ b) :
    0 < (difference b).coeff (n+13) ↔
    (a (n+1) : ℤ) - a n < (a (n+13) : ℤ) - a (n+12) := by
  rw [change_formula n b h,sub_pos]

end Script
end Gaps
