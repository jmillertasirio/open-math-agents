import Isolated

/-!
# No polynomial recurrence, even on arithmetic progressions

For any finite list of distinct offsets, the corresponding translates
are linearly independent over the ring of complex polynomials in the
input, even after restricting the input to a progression and discarding
any finite prefix.
-/
namespace Peaks
open Finset Filter Polynomial OeisA160324

theorem side_bound {s u v J : ℕ} (h : u≠v) (l : u≤J) (r : v≤J) :
    a (s+v) ≤ around J (s+u) := by
  unfold around
  have sub (j : ℕ) (hj : 1≤j) (m : j≤J) :
      a (s+u+j)+a (s+u-j) ≤ ∑ j ∈ Icc 1 J, (a (s+u+j)+a (s+u-j)) :=
    single_le_sum (f:=fun j => a (s+u+j)+a (s+u-j)) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨hj,m⟩)
  rcases lt_or_gt_of_ne h with w|w
  · have e := sub (v-u) (by omega) (by omega)
    rw [show s+u+(v-u)=s+v by omega] at e
    omega
  have e := sub (u-v) (by omega) (by omega)
  rw [show s+u-(u-v)=s+v by omega] at e
  exact (Nat.le_add_left _ _).trans e

theorem late_peak (q b J c N : ℕ) (hq : 0<q) :
    ∃ n≥N, c*around J (q*n+b)<a (q*n+b) := by
  obtain ⟨D,hD,h⟩ := isolated q J c hq
  obtain ⟨m,g,_,r,w⟩ := h b (D^2+q*N+b) (by omega)
  obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' (show b≤ m by omega)).mp r.symm
  have z : q*n+b=m := by omega
  refine ⟨n,?_,?_⟩
  · by_contra! l
    have := Nat.mul_lt_mul_of_pos_left l hq
    omega
  rw [z]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) w

variable {ι : Type*} [Fintype ι]

theorem leading (P : ι → ℂ[X]) (h : ∃ j, P j≠0) :
    ∃ (i : ι) (c : ι → ℝ), (∀ j, 0<c j) ∧
      ∀ᶠ n : ℕ in atTop, 0 < ‖(P i).eval (n:ℂ)‖ ∧
        ∀ j, ‖(P j).eval (n:ℂ)‖ ≤ c j * ‖(P i).eval (n:ℂ)‖ := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => (P k).degree) ⟨j,mem_univ _⟩
  have e : P i ≠ 0 := by
    intro r
    have l := hi j (mem_univ _)
    rw [r,degree_zero,le_bot_iff,degree_eq_bot] at l
    exact hj l
  have g : Tendsto (fun n : ℕ => (n:ℂ)) atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [Complex.norm_natCast] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have t : Tendsto (fun n : ℕ => (n:ℂ)) atTop cofinite :=
    (Nat.cast_injective (R:=ℂ)).tendsto_cofinite.mono_left atTop_le_cofinite
  have p (k : ι) : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      ‖(P k).eval (n:ℂ)‖ ≤ c * ‖(P i).eval (n:ℂ)‖ := by
    obtain ⟨c,hc,w⟩ := (Polynomial.isBigO_cobounded_of_degree_le (hi k (mem_univ _))).exists_pos
    exact ⟨c,hc,g.eventually w.bound⟩
  choose c hc b using p
  refine ⟨i,c,hc,?_⟩
  filter_upwards [t.eventually (eventually_cofinite_not_isRoot e),eventually_all.mpr b] with n hn en
  exact ⟨norm_pos_iff.mpr hn,en⟩

theorem cancellation [DecidableEq ι] (i : ι) (p : ι → ℂ) (f : ι → ℕ) (c : ι → ℝ) (R : ℕ)
    (g : 0<‖p i‖) (h : ∀ j, ‖p j‖ ≤ c j*‖p i‖) (hc : ∀ j, 0<c j)
    (l : ∀ j, j≠i → f j≤R) (z : ∑ j, p j * f j = 0) :
    (f i:ℝ) ≤ (∑ j, c j) * R := by
  have e := sum_erase_add univ (fun k => p k*f k) (mem_univ i)
  rw [z] at e
  apply le_of_mul_le_mul_left _ g
  calc
    ‖p i‖ * (f i:ℝ) = ‖∑ j ∈ univ.erase i, p j * f j‖ := by
      rw [eq_neg_of_add_eq_zero_left e,norm_neg,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ j ∈ univ.erase i, ‖p j * (f j:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ univ.erase i, ‖p i‖ * (c j * (R:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have a' : (f j:ℝ)≤R := Nat.cast_le.mpr (l j (mem_erase.mp hj).1)
      rw [norm_mul,Complex.norm_natCast,←mul_assoc,mul_comm ‖p i‖]
      exact mul_le_mul (h j) a' (by positivity) (mul_pos (hc j) g).le
    _ ≤ ∑ j, ‖p i‖ * (c j * (R:ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_
      intro j _ _
      have := hc j
      positivity
    _ = _ := by rw [←mul_sum,←sum_mul]

theorem independent (q b : ℕ) (hq : 0<q) (f : ι → ℕ) (hf : Function.Injective f)
    (P : ι → ℂ[X]) (h : ∀ᶠ n : ℕ in atTop, ∑ j, (P j).eval (n:ℂ)*a (q*n+b+f j)=0) :
    ∀ j, P j=0 := by
  classical
  by_contra! bad
  obtain ⟨i,c,hc,w⟩ := leading P bad
  obtain ⟨N,u⟩ := eventually_atTop.mp (h.and w)
  obtain ⟨C,r⟩ := exists_nat_gt (∑ j, c j)
  obtain ⟨m,_,hm⟩ := exists_max_image univ f ⟨i,mem_univ _⟩
  obtain ⟨n,hn,g⟩ := late_peak q (b+f i) (f m) C N hq
  rw [←add_assoc] at g
  obtain ⟨eq,v,d⟩ := u n hn
  have l (j : ι) (e : j≠i) : a (q*n+b+f j)≤around (f m) (q*n+b+f i) :=
    side_bound (hf.ne e.symm) (hm i (mem_univ _)) (hm j (mem_univ _))
  have z := cancellation i (fun j => (P j).eval (n:ℂ)) (fun j => a (q*n+b+f j))
    c _ v d hc l eq
  have y := z.trans (mul_le_mul_of_nonneg_right r.le (Nat.cast_nonneg _))
  exact g.not_ge (by exact_mod_cast y)

/-- No nonzero polynomial recurrence for any arithmetic subsequence. -/
theorem no_recurrence (q b d : ℕ) (hq : 0<q) (P : Fin (d+1) → ℂ[X])
    (h : ∀ᶠ n : ℕ in atTop, ∑ j, (P j).eval (n:ℂ)*a (q*(n+j.val)+b)=0) :
    ∀ j, P j=0 := by
  refine independent q b hq (fun j => q*j.val) ?_ P ?_
  · exact fun i j e => Fin.ext (Nat.eq_of_mul_eq_mul_left hq e)
  filter_upwards [h] with n e
  simpa only [mul_add,add_right_comm (q*n)] using e

end Peaks
