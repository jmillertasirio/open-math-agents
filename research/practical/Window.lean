import Quadratic

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- A crossing argument for a finite sequence without any monotonicity. -/
lemma cross {F : ℤ → ℤ} {z m : ℤ} (hm : 0 ≤ m) (lo : F 0 < z) (hi : z ≤ F m) :
    ∃ i : ℤ, 0 ≤ i ∧ i + 1 ≤ m ∧ F i < z ∧ z ≤ F (i+1) := by
  let U := (Finset.Icc 0 m).filter (fun i => z ≤ F i)
  have hu : U.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, hi⟩⟩
  let j := U.min' hu
  obtain ⟨mem, fj⟩ := Finset.mem_filter.mp (show j ∈ U from Finset.min'_mem U hu)
  obtain ⟨j0, jm⟩ := Finset.mem_Icc.mp mem
  have pos : 0 < j := lt_of_le_of_ne j0 (by intro eq; rw [eq] at lo; omega)
  refine ⟨j-1, by omega, by omega, ?_, by simpa⟩
  by_contra! neg
  have mem' : j-1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg⟩
  have : j ≤ j-1 := Finset.min'_le U _ mem'
  omega

/-- K and P approximate the fourth and square roots of D, respectively.
Using separate powers of two avoids rounding D itself to a fourth power. -/
structure Frame (D K P : ℤ) : Prop where
  hk : 4 ≤ K
  kp : K^2 ≤ P
  pd : P*K^2 ≤ D
  dp : D ≤ P^2
  top : P^2 ≤ 2*D

variable {D K P r d b e i J : ℤ}

lemma Frame.hP (f : Frame D K P) : 0 < P := by
  have := f.hk
  exact lt_of_lt_of_le (by positivity) f.kp

lemma Frame.hD (f : Frame D K P) : 0 < D := by
  have := f.hk
  have := f.hP
  exact lt_of_lt_of_le (by positivity) f.pd

lemma choose_end (f : Frame D K P) (nd : d ≠ 0) (hd : |d| ≤ K) :
    ∃ J : ℤ, 0 ≤ J ∧ 3*P ≤ 4*|d*J| ∧ |d*J| ≤ P := by
  have h : 0 < |d| := abs_pos.mpr nd
  let J := P / |d|
  have hj : 0 ≤ J := Int.ediv_nonneg f.hP.le h.le
  refine ⟨J, hj, ?_⟩
  rw [abs_mul, abs_of_nonneg hj]
  have he : |d| * J + P % |d| = P := Int.mul_ediv_add_emod _ _
  have hrem := Int.emod_lt_of_pos P h
  have hl := Int.emod_nonneg P h.ne'
  have h4 : 4*K ≤ P := le_trans (by nlinarith [f.hk]) f.kp
  omega

/-- Coordinates of the congruence path at integer time i. -/
def R (D r d i : ℤ) := r + D*d*i
def S (D b e d i : ℤ) := b + e*i + 3*D^2*(d*i)^2

lemma abs_time (hi : 0 ≤ i) (hij : i ≤ J) (hJ : |d*J| ≤ P) : |d*i| ≤ P := by
  rw [abs_mul, abs_of_nonneg (hi.trans hij)] at hJ
  rw [abs_mul, abs_of_nonneg hi]
  exact (mul_le_mul_of_nonneg_left hij (abs_nonneg _)).trans hJ

lemma coordR (f : Frame D K P) (lo : 2*(D*P) ≤ r) (hi : r < 2*(D*P) + D)
    (ht : |d*i| ≤ P) : D*P ≤ R D r d i ∧ R D r d i ≤ 4*(D*P) := by
  have dp : D ≤ D*P := le_mul_of_one_le_right f.hD.le (by have := f.hP; omega)
  have h : |D*d*i| ≤ D*P := by
    rw [mul_assoc, abs_mul, abs_of_nonneg f.hD.le]
    exact mul_le_mul_of_nonneg_left ht f.hD.le
  rw [abs_le] at h
  unfold R
  omega

lemma coordS (f : Frame D K P) (hb : -(D^3) ≤ b) (he : 0 ≤ e)
    (hj : 0 ≤ J) (hJ : 3*P ≤ 4*|d*J|) : D^3 ≤ 2*S D b e d J := by
  have dp := f.hD
  have pp := f.hP
  have h : (3*P)^2 ≤ (4*|d*J|)^2 := by gcongr
  rw [mul_pow 4, sq_abs] at h
  unfold S
  linarith only [hb, mul_nonneg he hj, mul_le_mul_of_nonneg_left h (sq_nonneg D),
    mul_le_mul_of_nonneg_left f.dp (sq_nonneg D), show 0 ≤ D^3 by positivity]

lemma stepR (f : Frame D K P) (hd : |d| ≤ K) :
    K*|R D r d (i+1) - R D r d i| ≤ D*P := by
  have hk := f.hk
  have hp := f.hD
  rw [show R D r d (i+1) - R D r d i = D*d by unfold R; ring, abs_mul,
      abs_of_nonneg hp.le, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact le_trans (mul_le_mul_of_nonneg_left hd (by omega)) (by rw [← sq]; exact f.kp)

lemma stepS (f : Frame D K P) (hd : |d| ≤ K) (he : K*e < D^3)
    (hi : |d*i| ≤ P) (hj : |d*(i+1)| ≤ P) :
    K*(S D b e d (i+1) - S D b e d i) ≤ 7*D^3 := by
  have hk := f.hk
  have hp := f.hP
  have dp := f.hD
  have sum : |d*(i+1) + d*i| ≤ 2*P := (abs_add_le _ _).trans (by omega)
  have h : K*(d * (d*(i+1) + d*i)) ≤ 2*D := calc
    _ ≤ K*|d * (d*(i+1) + d*i)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
    _ ≤ K*(K*(2*P)) := by rw [abs_mul]; gcongr
    _ ≤ _ := by linarith only [f.pd]
  unfold S
  linarith only [he, mul_le_mul_of_nonneg_left h (sq_nonneg D)]

lemma step_product (f : Frame D K P) (hd : |d| ≤ K) (he : K*e < D^3)
    (hi : |d*i| ≤ P) (hj : |d*(i+1)| ≤ P)
    (hs : |S D b e d i| ≤ D^3) (hr : 0 ≤ R D r d (i+1))
    (hr' : R D r d (i+1) ≤ 4*(D*P)) :
    K*(R D r d (i+1) * S D b e d (i+1) - R D r d i * S D b e d i) ≤
      29*(D*P)*D^3 := by
  have hk := f.hk
  have hp := f.hP
  have dp := f.hD
  have h₁ : R D r d (i+1) * (K*(S D b e d (i+1) - S D b e d i)) ≤ 4*(D*P) * (7*D^3) :=
    (mul_le_mul_of_nonneg_left (stepS f hd he hi hj) hr).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity))
  have h₂ : K*((R D r d (i+1) - R D r d i) * S D b e d i) ≤ (D*P)*D^3 := calc
    _ ≤ K*|(R D r d (i+1) - R D r d i) * S D b e d i| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
    _ ≤ _ := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul (stepR f hd) hs (abs_nonneg _) (by positivity)
  linarith only [h₁, h₂]

end Split

end PracticalOrbit
