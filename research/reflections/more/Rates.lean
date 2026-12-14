import Total
import Classes

/-!
# Using a uniform lower bound for the Hurwitz count

It suffices to have r₃(N)/12 above √D/(5 log D), D=4N.
The class number bound is an explicit hypothesis here.
-/

namespace Multiplicity

open TriCount TriCount.Analytic Real

theorem log_short : log 219000 < 12.5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (12.5:ℝ)=(12:ℕ)*1+0.5 by norm_num,Real.exp_add,Real.exp_nat_mul]
  have a : (2.718:ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
  have b : (1.5:ℝ) ≤ exp 0.5 := by linarith only [Real.add_one_le_exp 0.5]
  exact lt_of_lt_of_le (by norm_num : (219000:ℝ)<2.718^12*1.5)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) a 12) b (by norm_num) (by positivity))

theorem log_quot {D y z : ℝ} (d : 0<D) (p : 0<y) (t : y^2 ≤ D)
    (u : log y≤z) (v : 1≤z) : log D*y ≤ 2*z*√D := by
  let x := √D/y
  have l : 1≤x := (one_le_div p).mpr (Real.le_sqrt_of_sq_le t)
  have r : 0<x := by linarith only [l]
  have e : x*y=√D := div_mul_cancel₀ _ p.ne'
  have b : log x+log y=log D/2 := by
    rw [←Real.log_mul r.ne' p.ne',e,Real.log_sqrt d.le]
  have c : log D ≤ 2*z*x := by
    linarith only [u,b,Real.log_le_sub_one_of_pos r,
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  rw [←e,←mul_assoc]
  exact mul_le_mul_of_nonneg_right c p.le

theorem start_rate {D : ℝ} {a : ℕ} (l : 48000000000≤D)
    (u : √D < 5*log D*a) : 1703 < a := by
  have d : 0<D := by linarith only [l]
  have r := log_quot d (by norm_num : (0:ℝ)<219000) (by linarith only [l])
    log_short.le (by norm_num)
  have t := Real.log_pos (show 1<D by linarith only [l])
  by_contra! e
  have f : (a:ℝ) ≤ 1703 := by exact_mod_cast e
  linarith only [r,t,u,mul_le_mul_of_nonneg_left f t.le]

theorem further_rate {D : ℝ} {a k : ℕ} (l : 12*9^k≤D)
    (u : √D < 5*log D*a) : 3^k < 6*(k+1)*a := by
  have d : 0<D := lt_of_lt_of_le (by positivity) l
  have r : (3*3^k:ℝ)^2≤D := by
    rw [mul_pow,←pow_mul,mul_comm k,pow_mul,show (3:ℝ)^2=9 by norm_num]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)≤12)
      (by positivity : (0:ℝ)≤9^k)) l
  have t : 0<log D := by
    have e := one_le_pow₀ (show (1:ℝ)≤9 by norm_num) (n:=k)
    exact Real.log_pos (by linarith only [l,e])
  have f : log (3*3^k) ≤ 1.5*((k:ℝ)+1) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith only [log_three,mul_le_mul_of_nonneg_left log_three.le
      (by positivity : (0:ℝ)≤k),Nat.cast_nonneg (α:=ℝ) k]
  have z := log_quot d (by positivity) r f (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have e : (3:ℝ)^k < 6*((k:ℝ)+1)*a := by
    apply lt_of_mul_lt_mul_left _ t.le
    have b := mul_lt_mul_of_pos_left u (by positivity : (0:ℝ)<(k:ℝ)+1)
    linarith only [z,b,show 0≤log D*((k:ℝ)+1)*a by positivity]
  exact_mod_cast e

/-- The lower bound may count imprimitive representations. -/
def Input (n : ℕ) : Prop :=
  ∃ a : ℕ, √(4*(radius n:ℝ)) < 5*log (4*(radius n:ℝ))*a ∧
    ∃ S : Finset Triple, S.card=12*a ∧ ∀ u∈S, On (radius n) u

theorem ten_large {n : ℕ} (p : Input n) (lo : 1000000000<n) : 10≤OeisA240088.a n := by
  by_contra! gap
  obtain ⟨h,r,S,t,s⟩ := p
  by_cases v : radius n<3*9^11
  · have d : (48000000000:ℝ) ≤ 4*(radius n:ℝ) := by
      exact_mod_cast (show 48000000000≤4*radius n by unfold radius; omega)
    have a := start_rate d r
    have b := all_triples (k:=10) v size21 S s
    omega
  obtain ⟨k,i,l,u⟩ := band_index (le_of_not_gt v)
  have d : (12:ℝ)*9^k≤4*(radius n:ℝ) := by
    exact_mod_cast (show 12*9^k≤4*radius n by omega)
  have a := further_rate d r
  obtain ⟨b,c,g⟩ := slow k i
  have w := all_triples u c S s
  have z := Nat.mul_le_mul_left (8*(k+1)) (show OeisA240088.a n ≤ 9 by omega)
  have m : h≤b+72*(k+1) := by omega
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ m)) (lt_trans g a)

end Multiplicity
