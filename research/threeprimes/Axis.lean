import Anchor

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Space := ℕ → Circle1

def red : ℝ →+ Circle1 := QuotientAddGroup.mk' _

theorem red_cont : Continuous red := AddCircle.continuous_mk' _
theorem red_open : IsOpenMap red := QuotientAddGroup.isOpenMap_coe
theorem red_onto : Function.Surjective red := QuotientAddGroup.mk_surjective

theorem red_zero (x : ℝ) : red x = 0 ↔ ∃ n : ℤ, x = n := by
  change (↑x : Circle1) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul,eq_comm]

theorem red_eq (x y : ℝ) : red x = red y ↔ ∃ n : ℤ, x-y = n := by
  rw [← red_zero,map_sub,sub_eq_zero]

theorem red_mul (a : ℕ) (x : ℝ) : red (a*x) = a • red x := by
  rw [← nsmul_eq_mul,map_nsmul]

variable {R L : ℕ} {x y : Space}

def Valid (R : ℕ) (x : Space) := ∀ j, R • x (j+1) = x j
def line (R : ℕ) (t : ℝ) : Space := fun j => red (t/R^j)
def OnLine (R : ℕ) (x : Space) := ∃ t, x = line R t
def RationalLine (R : ℕ) (x : Space) := ∃ n : ℕ, 0 < n ∧ OnLine R (n • x)
def Tor (x : Space) := ∃ n : ℕ, 0 < n ∧ n • x = 0

theorem line_valid (hr : 0 < R) (t : ℝ) : Valid R (line R t) := by
  intro j
  unfold line
  rw [← red_mul,pow_succ]
  congr 1
  field_simp

theorem line_sub (t u : ℝ) : line R t - line R u = line R (t-u) := by
  ext1 j
  simp [line,sub_div]

theorem line_mul (n : ℕ) (t : ℝ) : n • line R t = line R (n*t) := by
  ext1 j
  simp only [Pi.smul_apply,line,← red_mul,mul_div_assoc]

theorem Valid.sub (hx : Valid R x) (hy : Valid R y) : Valid R (x-y) := by
  intro j
  simp [smul_sub,hx j,hy j]

theorem Valid.shift (hx : Valid R x) (j k : ℕ) : R^k • x (j+k) = x j := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,← Nat.add_assoc,hx,ih]

theorem Valid.limit {z : ℕ → Space} (h : Tendsto z atTop (𝓝 x)) (hz : ∀ i, Valid R (z i)) :
    Valid R x := by
  intro j
  have ha := (tendsto_pi_nhds.mp h (j+1)).nsmul R
  simp only [hz _ j] at ha
  exact tendsto_nhds_unique ha (tendsto_pi_nhds.mp h j)

structure Scale (R : ℕ) where
  a : ℕ
  k : ℕ
  good : ∃ b : ℕ, a ∣ R^b

namespace Scale

variable (u v : Scale R)

def act (x : Space) : Space := fun j => u.a • x (j+u.k)
def val : ℝ := u.a / (R:ℝ)^u.k
def Fix (L : ℕ) := u.a ≡ R^u.k [MOD L]

def unit (R : ℕ) : Scale R := ⟨1,0,0,one_dvd _⟩
def prod : Scale R :=
  ⟨u.a*v.a,u.k+v.k,by
    obtain ⟨a,ha⟩ := u.good
    obtain ⟨b,hb⟩ := v.good
    exact ⟨a+b,by rw [pow_add]; exact Nat.mul_dvd_mul ha hb⟩⟩

theorem val_prod : (u.prod v).val = u.val*v.val := by
  simp only [prod,val,Nat.cast_mul,pow_add,div_mul_div_comm]

theorem act_prod : (u.prod v).act x = u.act (v.act x) := by
  ext1 j
  simp [prod,act,mul_smul,Nat.add_assoc]

theorem act_sub : u.act (x-y) = u.act x - u.act y := by
  ext1 j
  simp [act,smul_sub]

theorem act_add : u.act (x+y) = u.act x + u.act y := by
  ext1 j
  simp [act,smul_add]

theorem act_mul (n : ℕ) : u.act (n • x) = n • u.act x := by
  ext1 j
  simp [act,smul_comm u.a n]

theorem fixes (hu : u.Fix L) (hx : Valid R x) (hy : L • x = 0) : u.act x = x := by
  ext1 j
  rw [act,← hx.shift j u.k]
  have he : L • x (j+u.k) = 0 := congrFun hy _
  have hd (n : ℕ) : n • x (j+u.k) = (n%L) • x (j+u.k) := by
    conv_lhs => rw [← Nat.mod_add_div n L,add_smul,mul_comm L,mul_smul,he,smul_zero,add_zero]
  rw [hd,hd (R^u.k),show u.a%L = R^u.k%L from hu]

theorem valid (hx : Valid R x) : Valid R (u.act x) := by
  intro j
  simp only [act,show j+1+u.k = j+u.k+1 by omega,smul_comm R u.a,hx (j+u.k)]

theorem act_cont : Continuous u.act :=
  continuous_pi fun j => continuous_iff_continuousAt.mpr fun _ =>
    (continuous_apply (A := fun _ : ℕ => Circle1) (j+u.k)).continuousAt.tendsto.nsmul u.a

theorem act_line (t : ℝ) : u.act (line R t) = line R (u.val*t) := by
  ext1 j
  simp only [line,act,← red_mul,pow_add,val,div_eq_mul_inv,mul_inv_rev]
  congr 1
  ring

theorem clear (hx : Valid R x) : R^u.k • u.act x = u.a • x := by
  ext1 j
  simp only [Pi.smul_apply,act,smul_comm (R^u.k) u.a,hx.shift]

theorem apos (hr : 0 < R) : 0 < u.a := Nat.pos_of_dvd_of_pos u.good.choose_spec (by positivity)
theorem pos (hr : 0 < R) : 0 < u.val := div_pos (by exact_mod_cast u.apos hr) (by positivity)

end Scale
end ThreePrimes.Sol
