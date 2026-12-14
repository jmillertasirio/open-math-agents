import Conduct

/-!
# Effective growth of the natural-index count

A uniform estimate above the finite threshold, with a stronger
constant once the exponent in the upper bound reaches fifteen.
-/

namespace Multiplicity

open Real TriCount TriCount.Analytic

theorem length_le {D : ℝ} {k : ℕ} (d : 12*9^k≤D) :
    2*((k:ℝ)+1)<log D := by
  apply (Real.lt_log_iff_exp_lt (lt_of_lt_of_le (by positivity) d)).mpr
  rw [show 2*((k:ℝ)+1)=(↑(2:ℕ)*1)*(↑(k+1:ℕ)) by push_cast;ring,mul_comm,
    Real.exp_nat_mul,Real.exp_nat_mul]
  have p := pow_lt_pow_left₀ Real.exp_one_lt_three (exp_pos _).le (by decide : (2:ℕ)≠0)
  calc
    _ ≤ ((3:ℝ)^2)^(k+1) := pow_le_pow_left₀ (by positivity) p.le _
    _ = 9*9^k := by rw [pow_succ',show (3:ℝ)^2=9 by norm_num]
    _ < 12*9^k := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ D := d

theorem estimate_size {D : ℝ} {k : ℕ} (j : 11≤k) (l : 12*9^k≤D) :
    3*3^k*log D≤2*((k:ℝ)+1)*√D := by
  have d : 0<D := lt_of_lt_of_le (by positivity) l
  have r : (27/8*3^k:ℝ)^2≤D := by
    rw [mul_pow,←pow_mul,mul_comm k,pow_mul,show (3:ℝ)^2=9 by norm_num]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : ((27:ℝ)/8)^2≤12)
      (by positivity : (0:ℝ)≤9^k)) l
  have k' : (11:ℝ)≤k := by exact_mod_cast j
  have y : log (27/8*3^k) ≤ 9/8*((k:ℝ)+1) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (27:ℝ)/8=3*(9/8) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log_three,mul_le_mul_of_nonneg_left log_three.le
      (by positivity : (0:ℝ)≤k),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8),k']
  have t := log_quot d (by positivity) r y (by linarith only [k'])
  linarith only [t]

theorem general_rate {n a k : ℕ} {R : ℝ}
    (p : Input n) (w : radius n<3*9^(k+1)) (f : Size (2*k+1) a)
    (e : 2*((k:ℝ)+1) < log (4*(radius n:ℝ)))
    (rp : 5<R)
    (b : R*a*log (4*(radius n:ℝ)) ≤ √(4*(radius n:ℝ))) :
    (R-5)*√(4*(radius n:ℝ)) < 20*R*(log (4*(radius n:ℝ)))^2*OeisA240088.a n := by
  obtain ⟨v,lo,S,t,s⟩ := p
  have z := all_triples w f S s
  have u : (v:ℝ) ≤ a + 8*((k:ℝ)+1)*OeisA240088.a n := by
    exact_mod_cast (show v≤a+8*(k+1)*OeisA240088.a n by omega)
  have l : 0<log (4*(radius n:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have r : 0<R := by linarith only [rp]
  have m := mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ)≤5*R*log (4*(radius n:ℝ)))
  have y := mul_le_mul_of_nonneg_right e.le
    (by positivity : (0:ℝ)≤20*R*log (4*(radius n:ℝ))*OeisA240088.a n)
  linarith only [m,y,b,mul_lt_mul_of_pos_left lo r]

theorem effective {n : ℕ} (p : Input n) (lo : 1000000000<n) :
    √(4*(radius n:ℝ)) < 45*(log (4*(radius n:ℝ)))^2*OeisA240088.a n := by
  let D : ℝ := 4*radius n
  have d : 48000000000≤D := by
    unfold D
    exact_mod_cast (show 48000000000≤4*radius n by unfold radius; omega)
  have gd : 0<D := by linarith only [d]
  have l : 0<log D := Real.log_pos (by linarith only [d])
  by_cases w : radius n<3*9^11
  · have j : (12:ℝ)*9^10≤D := by linarith only [d]
    have b := log_quot gd (by norm_num : (0:ℝ)<219000) (by linarith only [d])
      log_short.le (by norm_num)
    have u : (9:ℝ)*911*log D≤√D := by linarith only [b,l]
    have a := general_rate (k:=10) p w size21 (length_le j) (by norm_num : (5:ℝ)<9) u
    linarith only [a]
  obtain ⟨k,i,j,w⟩ := band_index (le_of_not_gt w)
  have u : (12:ℝ)*9^k≤D := by
    unfold D
    exact_mod_cast (show 12*9^k≤4*radius n by omega)
  obtain ⟨a,f,t⟩ := slow k i
  have v : (6:ℝ)*((k:ℝ)+1)*a<3^k := by
    have c := Nat.mul_le_mul_left (6*(k+1)) (Nat.le_add_right a (72*(k+1)))
    exact_mod_cast (lt_of_le_of_lt c t)
  have g : (9:ℝ)*a*log D≤√D := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*((k:ℝ)+1) by positivity)
    linarith only [estimate_size i u,mul_lt_mul_of_pos_right v l]
  have c := general_rate p w f (length_le u) (by norm_num : (5:ℝ)<9) g
  linarith only [c]

theorem sparse_size (k : ℕ) (lo : 15≤k) :
    ∃ a, Size (2*k+1) a ∧ 400*(k+1)*a < 3^k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k<20
    · interval_cases k
      · exact ⟨_,size31,by decide⟩
      · exact ⟨_,size33,by decide⟩
      · exact ⟨_,size35,by decide⟩
      · exact ⟨_,size37,by decide⟩
      exact ⟨_,size39,by decide⟩
    obtain ⟨a,c,r⟩ := ih (k-5) (by omega) (by omega)
    let i := k-5
    have e : k=i+5 := by unfold i; omega
    refine ⟨a*159,?_,?_⟩
    · rw [show 2*k+1=2*(k-5)+1+10 by omega]
      exact join_size c size10
    have u : 400*(k+1)*159≤400*(i+1)*243 := by omega
    calc
      400*(k+1)*(a*159) = 400*(k+1)*159*a := by ring
      _ ≤ 400*(i+1)*243*a := Nat.mul_le_mul_right _ u
      _ = 400*(i+1)*a*243 := by ring
      _ < 3^i*243 := Nat.mul_lt_mul_of_pos_right r (by decide)
      _ = 3^k := by rw [e,pow_add]; rfl

theorem stronger {n : ℕ} (p : Input n) (lo : 3*9^15≤radius n) :
    119*√(4*(radius n:ℝ)) < 2400*(log (4*(radius n:ℝ)))^2*OeisA240088.a n := by
  obtain ⟨k,i,j,w⟩ := band_index lo
  have u : (12:ℝ)*9^k≤4*(radius n:ℝ) := by
    exact_mod_cast (show 12*9^k≤4*radius n by omega)
  have e := length_le u
  have l : 0<log (4*(radius n:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have b : ∃ a, Size (2*k+1) a ∧ 400*(k+1)*a < 3^k := by
    exact sparse_size k i
  obtain ⟨a,f,t⟩ := b
  have v : (400:ℝ)*((k:ℝ)+1)*a<3^k := by exact_mod_cast t
  have g : (600:ℝ)*a*log (4*(radius n:ℝ))≤√(4*(radius n:ℝ)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<400*((k:ℝ)+1) by positivity)
    linarith only [log_bound i u,mul_lt_mul_of_pos_right v l]
  have c := general_rate p w f e (by norm_num : (5:ℝ)<600) g
  linarith only [c]

end Multiplicity
