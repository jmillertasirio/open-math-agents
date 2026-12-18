import Exclusion

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R n : ℕ} {x y : Space}

theorem red_small {t : ℝ} (h : |t| < 1) (hx : red t = 0) : t = 0 := by
  obtain ⟨k,rfl⟩ := (red_zero t).mp hx
  have h' : |k| < 1 := by exact_mod_cast h
  have : k = 0 := by rw [abs_lt] at h'; omega
  simp [this]

theorem line_zero (hr : 1 < R) {t : ℝ} (h : line R t = 0) : t = 0 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt |t| (show (1:ℝ) < R by exact_mod_cast hr)
  have hh : |t / (R:ℝ)^j| < 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)^j)]
    exact (div_lt_one (by positivity)).mpr hj
  exact (div_eq_zero_iff.mp (red_small hh (congrFun h j))).resolve_right (by positivity)

theorem Tor.sub (h : Tor x) (h' : Tor y) : Tor (x-y) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := h'
  refine ⟨a*b,by positivity,?_⟩
  rw [smul_sub,mul_smul,mul_smul,smul_comm a b x,hv,hu,smul_zero,smul_zero,sub_self]

theorem Tor.onLine (hr : 1 < R) (h : Tor x) (hx : OnLine R x) : x = 0 := by
  obtain ⟨n,hn,he⟩ := h
  obtain ⟨t,rfl⟩ := hx
  rw [line_mul] at he
  have h0 := (mul_eq_zero.mp (line_zero hr he)).resolve_left (by positivity)
  ext1 i
  simp [line,h0]

theorem Tor.coprime (h : Tor x) (hv : Valid R x) :
    ∃ L : ℕ, 0 < L ∧ R.Coprime L ∧ L • x = 0 := by
  classical
  unfold Tor at h
  obtain ⟨hl,he⟩ := Nat.find_spec h
  refine ⟨_,hl,Nat.coprime_of_dvd ?_,he⟩
  intro p hp hd hd'
  obtain ⟨b,hb⟩ := hd'
  obtain ⟨a,ha⟩ := hd
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (show 0 < p*b by omega)
  apply Nat.find_min h (show b < Nat.find h by rw [hb]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb')
  refine ⟨hb',?_⟩
  ext1 i
  have h0 : Nat.find h • x (i+1) = 0 := congrFun he _
  rw [hb,mul_smul] at h0
  rw [Pi.smul_apply,← hv i,ha,mul_comm p,mul_smul,smul_comm b a,smul_comm b p,h0,smul_zero]
  rfl

theorem OnLine.mul (h : OnLine R x) (a : ℕ) : OnLine R (a • x) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨_,line_mul _ _⟩

theorem rational_of_diff (hr : 0 < R) (hx : Valid R x) (u v : Scale R)
    (hu : v.val < u.val) (h : OnLine R (u.act x - v.act x)) : RationalLine R x := by
  have hl : v.a*R^u.k < u.a*R^v.k := by
    unfold Scale.val at hu
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp hu
  have ht := h.mul (R^u.k*R^v.k)
  rw [smul_sub,mul_comm,mul_smul,mul_smul,smul_comm (R^v.k) (R^u.k) (v.act x),u.clear hx,v.clear hx,← mul_smul,
      ← mul_smul,mul_comm _ u.a,mul_comm _ v.a] at ht
  refine ⟨_,Nat.sub_pos_of_lt hl,?_⟩
  rw [sub_nsmul _ hl.le,← sub_eq_add_neg]
  exact ht

theorem rational_of_tor (hr : 0 < R) (hx : Valid R x) (u : Scale R)
    (hy : Tor y) (h : OnLine R (u.act x - y)) : RationalLine R x := by
  obtain ⟨L,hL,he⟩ := hy
  have ht := (h.mul L).mul (R^u.k)
  rw [smul_sub,he,sub_zero,smul_comm (R^u.k) L,u.clear hx,← mul_smul] at ht
  exact ⟨_,Nat.mul_pos hL (u.apos hr),ht⟩

end ThreePrimes.Sol
