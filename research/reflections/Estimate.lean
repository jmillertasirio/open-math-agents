import Lower

/-!
# Constants in the class number comparison

This module checks the numerical and logarithmic estimates in the proof.
Gauss's formula and the class number results are explicit parameters.
-/

namespace TriCount.Analytic

open Real

theorem log_three : log 3 < 1.1 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (1.1:ℝ)=1+↑(5:ℕ)*0.02 by norm_num,Real.exp_add,Real.exp_nat_mul]
  have a : (2.718:ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
  have b : (1.02:ℝ) ≤ exp 0.02 := by linarith only [Real.add_one_le_exp 0.02]
  exact lt_of_lt_of_le (by norm_num : (3:ℝ)<2.718*1.02^5)
    (mul_le_mul a (pow_le_pow_left₀ (by norm_num) b _) (by positivity) (exp_pos _).le)

theorem upper_exp : exp (35.0131/2) < 42000000 := by
  apply lt_trans (Real.exp_strictMono (show (35.0131:ℝ)/2 < 17.51 by norm_num))
  rw [show (17.51:ℝ)=↑(17:ℕ)*1+↑(8:ℕ)*(0.51/8) by norm_num,
      Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  have a : exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have b := Real.exp_bound_div_one_sub_of_interval
    (show (0:ℝ)≤0.51/8 by norm_num) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul
    (pow_le_pow_left₀ (exp_pos _).le a 17) (pow_le_pow_left₀ (exp_pos _).le b 8)
    (by positivity) (by positivity)) (by norm_num)

theorem coeff {C : ℝ} (h : 2000*35.0131<C*exp (35.0131/2)) :
    1/600 < C := by
  by_contra! e
  linarith only [h,upper_exp,mul_le_mul_of_nonneg_right e (exp_pos (35.0131/2)).le]

theorem threshold {D : ℝ} {k : ℕ} (a : 15≤k) (b : 12*9^k ≤ D) :
    35.0131 < log D := by
  have c : (12:ℝ)*9^15≤D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤9) a)
      (by norm_num : (0:ℝ)≤12)).trans b
  apply (Real.lt_log_iff_exp_lt (by linarith only [c])).mpr
  rw [show (35.0131:ℝ)=↑(2:ℕ)*(35.0131/2) by norm_num,Real.exp_nat_mul]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ upper_exp (exp_pos _).le (by decide))
    (by linarith only [c])

theorem log_bound {D : ℝ} {k : ℕ} (a : 15≤k) (b : 12*9^k ≤ D) :
    600*log D*3^k ≤ 400*((k:ℝ)+1)*√D := by
  have d : 0<D := lt_of_lt_of_le (by positivity) b
  let y : ℝ := 27/8*3^k
  have pos : 0<y := by unfold y; positivity
  have yy : y ≤ √D := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ b
    unfold y
    rw [mul_pow,←pow_mul,mul_comm k,pow_mul,show (3:ℝ)^2=9 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num : ((27:ℝ)/8)^2≤12) (by positivity : (0:ℝ)≤9^k)
  have k' : (15:ℝ)≤k := by exact_mod_cast a
  have hy : log y ≤ 9/8*((k:ℝ)+1) := by
    unfold y
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (27:ℝ)/8 = 3*(9/8) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log_three,mul_le_mul_of_nonneg_left log_three.le
      (by positivity : (0:ℝ)≤k),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8),k']
  let x := √D/y
  have ax : 1 ≤ x := (one_le_div pos).mpr yy
  have xp : 0 < x := by linarith only [ax]
  have t : x*y=√D := div_mul_cancel₀ _ pos.ne'
  have u : log D ≤ (9/4*((k:ℝ)+1))*x := by
    have e : log x+log y=log D/2 := by
      rw [←Real.log_mul xp.ne' pos.ne',t,Real.log_sqrt d.le]
    linarith only [e,hy,Real.log_le_sub_one_of_pos xp,
      mul_nonneg (sub_nonneg.mpr ax) (show 0≤9/8*((k:ℝ)+1)-1 by linarith only [k'])]
  rw [←t]
  unfold y
  linear_combination 600*3^k*u

theorem enough {D C : ℝ} {k h : ℕ} (a : 15≤k) (b : 12*9^k ≤ D)
    (m : 2000*35.0131<C*exp (35.0131/2)) (c : C*√D ≤ (h:ℝ)*log D) :
    3^k < 400*(k+1)*h := by
  have t := threshold a b
  have l : 0<log D := by linarith only [t]
  have d : 0<D := lt_of_lt_of_le (by positivity) b
  have u : √D < 600*log D*(h:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right (coeff m) (Real.sqrt_pos_of_pos d),c]
  have v : (3:ℝ)^k < 400*((k:ℝ)+1)*h := by
    apply lt_of_mul_lt_mul_left _ (show 0≤600*log D by positivity)
    calc
      600*log D*3^k ≤ 400*((k:ℝ)+1)*√D := log_bound a b
      _ < 400*((k:ℝ)+1)*(600*log D*(h:ℝ)) := mul_lt_mul_of_pos_left u (by positivity)
      _ = 600*log D*(400*((k:ℝ)+1)*h) := by ring
  exact_mod_cast v

end TriCount.Analytic
