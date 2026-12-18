import LogSteps
import LineEscape

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {q r R L : ℕ} {a b : ℝ}

theorem two_powers (hq : 1 < q) (hr : 1 < r) (hc : q.Coprime r)
    (ha : 0 < a) (hb : a < b) :
    ∀ᶠ t : ℝ in atTop, ∃ i j : ℕ,
      a*t < (q:ℝ)^i*r^j ∧ (q:ℝ)^i*r^j < b*t := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 1 < (r:ℝ) := by exact_mod_cast hr
  have hb0 := ha.trans hb
  have hi (n k : ℕ) (hn : 0 < n) (_ : 0 < k) :
      (n:ℝ)*Real.log q ≠ k*Real.log r := by
    rw [← Real.log_pow,← Real.log_pow]
    intro h
    have he : (q:ℝ)^n = (r:ℝ)^k :=
      Real.log_injOn_pos (show 0 < (q:ℝ)^n by positivity) (show 0 < (r:ℝ)^k by positivity) h
    have he' : q^n = r^k := by exact_mod_cast he
    have hd := (hc.pow_right k).eq_one_of_dvd (he' ▸ dvd_pow_self q hn.ne')
    omega
  have hs := log_steps (Real.log_pos hq') (Real.log_pos hr')
    (sub_pos.mpr (Real.log_lt_log ha hb)) hi
  have ht := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [ht.eventually hs,eventually_gt_atTop 0] with t hh ht'
  obtain ⟨i,j,h1,h2⟩ := hh
  refine ⟨i,j,?_⟩
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    ← Real.log_lt_log_iff (by positivity : (0:ℝ) < (q:ℝ)^i*r^j) (by positivity),
    Real.log_mul (by positivity : (q:ℝ)^i ≠ 0) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul hb0.ne' ht'.ne']
  change Real.log (a*t) < _ at h1
  change _ < Real.log (a*t) + _ at h2
  rw [Real.log_mul ha.ne' ht'.ne'] at h2
  exact ⟨h1,by linarith⟩

theorem tune (hq : 1 < q) (hr : 1 < r) (hc : q.Coprime r)
    (hd : q ∣ R) (hd' : r ∣ R) (hl : 0 < L)
    (hq' : q.Coprime L) (hr' : r.Coprime L) (ha : 0 < a) (hb : a < b) :
    ∀ᶠ t : ℝ in atTop, ∃ m : ℕ, (∃ k : ℕ, m ∣ R^k) ∧ m ≡ 1 [MOD L] ∧
      a*t < m ∧ (m:ℝ) < b*t := by
  let N := L.totient
  have hn : 0 < N := Nat.totient_pos.mpr hl
  filter_upwards [two_powers (one_lt_pow₀ hq hn.ne') (one_lt_pow₀ hr hn.ne')
    (hc.pow N N) ha hb] with t ht
  obtain ⟨i,j,h1,h2⟩ := ht
  refine ⟨(q^N)^i*(r^N)^j,⟨N*i+N*j,?_⟩,?_,?_,?_⟩
  · rw [pow_add,pow_mul,pow_mul]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hd _) _)
      (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hd' _) _)
  · simpa [N] using ((Nat.ModEq.pow_totient hq').pow i).mul ((Nat.ModEq.pow_totient hr').pow j)
  · simpa only [Nat.cast_mul,Nat.cast_pow] using h1
  simpa only [Nat.cast_mul,Nat.cast_pow] using h2

theorem dense (s : Triple) : DenseScales s.base := by
  intro L hl hc a b ha hb
  let N := L.totient
  have hn : 0 < N := Nat.totient_pos.mpr hl
  have hR := s.big
  have h' : 1 < (s.base:ℝ)^N := one_lt_pow₀ (by exact_mod_cast hR) hn.ne'
  have hh := tune s.hq.one_lt s.hr.one_lt s.qr s.dq s.dr hl
    (hc.of_dvd_left s.dq) (hc.of_dvd_left s.dr) ha hb
  obtain ⟨k,m,hm,he,h1,h2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h').eventually hh).exists
  rw [← pow_mul] at h1 h2
  refine ⟨⟨m,N*k,hm⟩,?_,(lt_div_iff₀ (by positivity)).mpr h1,(div_lt_iff₀ (by positivity)).mpr h2⟩
  change m ≡ s.base^(N*k) [MOD L]
  rw [pow_mul]
  exact he.trans (by simpa [N] using ((Nat.ModEq.pow_totient hc).pow k).symm)

end ThreePrimes.Sol
