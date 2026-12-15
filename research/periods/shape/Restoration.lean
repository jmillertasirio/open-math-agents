import Mass

/-!
# Weighting each type of restoration
-/

namespace Gaps
namespace Tall
open Finset
noncomputable section

variable {K n p k i : ℕ} {l : List ℕ} {w b : ℝ}

theorem single_free (e : l.sum < p) : Rank.Single p l := by
  cases l with
  | nil => trivial
  | cons q l =>
    rw [List.sum_cons] at e
    change p ≠ q
    omega

theorem single_part (g : Legal l) (t : i ∈ Icc 1 (l.length-1)) :
    Rank.Single (part l (i+1)) l := by
  have a := mem_Icc.mp t
  have d := part_strict (positive g) (show 1 < i+1 by omega) (by omega)
  cases l with
  | nil => trivial
  | cons q l =>
    rw [part_succ,part_zero,Nat.add_zero] at d
    exact d.ne'

def freeSum (f : ℕ → ℝ) (n k : ℕ) :=
  ∑ u ∈ Icc 1 (n/k), f ((n-k*u)/(k+1))

theorem mass_loose (e : 1 ≤ w)
    (a : ∀ l p, l.sum < p → wt w (List.replicate k p ++ l) ≤ b*wt w l) :
    mass w (loose K n k) ≤ b * freeSum (S w K) n k := by
  rw [loose,freeSum,mul_sum]
  refine (mass_union_many e _ _).trans (sum_le_sum ?_)
  intro u t
  have d := (mem_Icc.mp t).1
  unfold S mass
  rw [mul_sum]
  exact mass_image e _ _ _ (fun l _ => a l _ (by omega))

theorem mass_fresh (e : 1 ≤ w) :
    mass w (loose K n 1) ≤ freeSum (S w K) n 1 := by
  simpa using (mass_loose (k:=1) (K:=K) (n:=n) (b:=1) e
    (fun l p a => by simpa using single_cost e (single_free a)))

theorem mass_long (e : 1 ≤ w) :
    mass w (loose K n k) ≤ w^2 * freeSum (S w K) n k :=
  mass_loose e (fun l _ _ => repeat_cost e _ l)

theorem mass_switches (e : 1 ≤ w) (d : 0 ≤ b)
    (P : Finset (List ℕ)) (v : P ⊆ layer K n)
    (a : ∀ l ∈ P, ∀ p, Rank.Single p l →
      wt w (List.replicate k p ++ l) ≤ b*wt w l) :
    mass w (switches k P) ≤ (3*(K:ℝ)*b) * S w K n := by
  have c : 0 ≤ 3*(K:ℝ)*b := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (monotone e v) c)
  rw [switches]
  conv_rhs => rw [mass,mul_sum]
  refine (mass_union_many e _ _).trans (sum_le_sum ?_)
  intro l u
  obtain ⟨⟨h,_⟩,m⟩ := mem_layer.mp (v u)
  unfold atSwitch
  refine (mass_image e _ _ (fun _ => b*wt w l)
    (fun i t => a l u _ (single_part h t))).trans ?_
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul]
  have g := m.1
  have j : (↑(l.length-1+1-1) : ℝ) ≤ 3*(K:ℝ) := by
    exact_mod_cast (show l.length-1+1-1 ≤ 3*K by omega)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right j (mul_nonneg d (positive_wt e l))

theorem mass_early (e : 1 ≤ w) :
    mass w (switches 1 (firstTwo K n)) ≤
      (3*(K:ℝ)*w⁻¹) * S w K (2*n/3) := by
  refine mass_switches e (by positivity) _ (filter_subset _ _) ?_
  intro l u p s
  simpa using (early_cost e s (mem_filter.mp u).2).le

theorem mass_late (e : 1 ≤ w) :
    mass w (switches 1 (layer K n)) ≤ 3*(K:ℝ) * S w K n := by
  simpa using (mass_switches (k:=1) (K:=K) (n:=n) (b:=1) e zero_le_one _
    (Subset.refl _) (fun l _ p s => by simpa using single_cost e s))

theorem mass_other (e : 1 ≤ w) :
    mass w (switches k (layer K n)) ≤ 3*(K:ℝ)*w^2 * S w K n :=
  mass_switches e (sq_nonneg w) _ (Subset.refl _) (fun l _ _ _ => repeat_cost e _ l)

end
end Tall
end Gaps
