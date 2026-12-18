import Exclusion

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {C R m K X D M : ℕ}

theorem hit_witness (hm : 0 < M) {e : ℝ} (he : 0 < e)
    (h : red (-e) = red (((X:ℝ)-K)/M)) :
    ∃ a : ℕ, (a:ℝ) = e*M ∧ X+a ≡ K [MOD M] := by
  obtain ⟨z,hz⟩ := (red_eq _ _).mp h
  let t : ℤ := K-X-z*M
  have ha : (t:ℝ) = e*M := by
    unfold t
    push_cast
    have hx := (div_eq_iff (show (M:ℝ) ≠ 0 by positivity)).mp
      (show ((X:ℝ)-K)/M = -e-z by linarith)
    linarith
  have ht : 0 ≤ t := by
    exact_mod_cast (show 0 ≤ (t:ℝ) by rw [ha]; positivity)
  refine ⟨t.toNat,?_,?_⟩
  · rw [show (t.toNat:ℝ) = t by exact_mod_cast Int.toNat_of_nonneg ht,ha]
  rw [Nat.modEq_iff_dvd]
  refine ⟨z,?_⟩
  rw [Nat.cast_add,Int.toNat_of_nonneg ht]
  unfold t
  ring

theorem miss_no_hit (hr : 0 < R) (hc : 0 < C) (hm : 0 < m) (hm' : m ≤ K)
    (hk : K < R*m) (hM : 0 < M) (hu : Miss C K X M) {v : ℝ} (hv : v*M = m) :
    ¬ Hit ((C:ℝ)*R) v (red (((X:ℝ)-K)/M)) := by
  rintro ⟨e,he,h1,h2,h3⟩
  obtain ⟨a,ha,hd⟩ := hit_witness hM he h3
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hm0 : 0 < (M:ℝ) := by positivity
  have hv' : 0 < v := by nlinarith [show (0:ℝ) < m by positivity]
  have hle : e < v := by nlinarith [one_le_mul_of_one_le_of_one_le hc' hr']
  have hke : (K:ℝ) < R*(v*M) := by rw [hv]; exact_mod_cast hk
  apply hu a _ _ _ hd
  · exact_mod_cast (show 0 < (a:ℝ) by rw [ha]; positivity)
  · have hl : (a:ℝ) < m := by rw [ha,← hv]; exact mul_lt_mul_of_pos_right hle hm0
    exact (show a < m by exact_mod_cast hl).le.trans hm'
  have hb : (C:ℝ)*K*a ≤ (M:ℝ)^2 := by
    rw [ha]
    calc
      _ ≤ (C:ℝ)*(R*(v*M))*(e*M) := by gcongr
      _ = (C:ℝ)*R*v*e*M^2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h2.le
  exact_mod_cast hb

def phase (R K X m : ℕ) := line R (((X:ℝ)-K)/m)

theorem forbid (hr : 0 < R) (hc : 0 < C) (hm : 0 < m) (hm' : m ≤ K)
    (hk : K < R*m) (u : Scale R) (hd : u.a ∣ m)
    (hu : Miss C K X (m/u.a*R^u.k)) :
    ¬ Hit ((C:ℝ)*R) u.val (u.act (phase R K X m) 0) := by
  let M := m/u.a*R^u.k
  have hM : 0 < M := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hm hd) (u.apos hr)) (pow_pos hr _)
  have hv : u.val*M = m := by
    have he : (u.a:ℝ) * ↑(m/u.a) = m := by exact_mod_cast Nat.mul_div_cancel' hd
    unfold Scale.val M
    push_cast
    field_simp
    exact he
  unfold phase
  rw [Scale.act_line,line,pow_zero,div_one]
  rw [show u.val * (((X:ℝ)-K)/m) = ((X:ℝ)-K)/M from by
    rw [← hv]; have := u.pos hr; field_simp]
  exact miss_no_hit hr hc hm hm' hk hM hu hv

theorem recover (hr : 0 < R) (hD : 0 < D) (hm : 0 < m) (hm' : m ≤ K)
    {t : ℝ} (ht : 2*(R:ℝ)^2*|t| < 1) (he : red t = (D • phase R K X m) 0) :
    ∃ Y, Close R K D Y ∧ Y ≡ D*X [MOD m] := by
  simp only [phase,line,Pi.smul_apply,pow_zero,div_one,← red_mul] at he
  obtain ⟨z,hz⟩ := (red_eq _ _).mp he
  let y : ℤ := (D:ℤ)*X+z*m
  have hy : (y:ℝ) = D*K+t*m := by
    unfold y
    push_cast
    rw [← mul_div_assoc] at hz
    have hx := (div_eq_iff (show (m:ℝ) ≠ 0 by positivity)).mp
      (show (D:ℝ)*(X-K)/m = t-z by linarith)
    linarith
  have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self t)
    (by positivity : 0 ≤ 2*(R:ℝ)^2)) ht
  have h2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs t)
    (by positivity : 0 ≤ 2*(R:ℝ)^2)) ht
  have hm0 : 0 < (m:ℝ) := by positivity
  have hm1 : (m:ℝ) ≤ K := by exact_mod_cast hm'
  have hb : 2*(R:ℝ)^2*(D*K) < 2*(R:ℝ)^2*y+K := by
    rw [hy]; linarith [mul_lt_mul_of_pos_right h2 hm0]
  have ha : 2*(R:ℝ)^2*y < 2*(R:ℝ)^2*(D*K)+K := by
    rw [hy]; linarith [mul_lt_mul_of_pos_right h1 hm0]
  have hpos : 0 ≤ y := by
    have hle : K ≤ 2*R^2*(D*K) :=
      (Nat.le_mul_of_pos_left K hD).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hle' : (K:ℝ) ≤ 2*(R:ℝ)^2*(D*K) := by exact_mod_cast hle
    have hh : (0:ℝ) < 2*(R:ℝ)^2*y := by linarith
    exact_mod_cast (pos_of_mul_pos_right hh (by positivity)).le
  refine ⟨y.toNat,?_,?_⟩
  · have ez : (y.toNat:ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hpos
    rw [← ez] at ha hb
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨-z,?_⟩
  rw [Int.toNat_of_nonneg hpos,Nat.cast_mul]
  unfold y
  ring

end ThreePrimes.Sol
