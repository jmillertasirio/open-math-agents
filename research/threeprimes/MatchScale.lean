import PrimeAxis

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {L R k B m : ℕ} {ε : ℝ} {x : Space}

def Match (R L : ℕ) (ε : ℝ) (x : Space) (z : Circle1) :=
  ∃ (u : Scale R) (t : ℝ), u.Fix L ∧ 1 < u.val ∧ u.val < 1+ε ∧
    |t| < ε ∧ z = u.act x 0 + red t

theorem smooth_mul {a b : ℕ} (ha : ∃ n : ℕ, a ∣ R^n) (hb : ∃ n : ℕ, b ∣ R^n) :
    ∃ n : ℕ, a*b ∣ R^n := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j,by rw [pow_add]; exact Nat.mul_dvd_mul hi hj⟩

theorem assemble (s : Triple) {t : ℝ} {z : Circle1} (hb : 0 < B)
    (hs : ∃ n : ℕ, B ∣ s.base^n) (hs' : ∃ n : ℕ, m ∣ s.base^n)
    (hp : s.p^k ≡ 1 [MOD L]) (hc : B ≡ 1 [MOD L]) (hm : m ≡ 1 [MOD L])
    (hfix : m • ((s.q*s.r)^k • x k) = (s.q*s.r)^k • x k)
    (h1 : 1*((s.p:ℝ)^k/B) < m) (h2 : (m:ℝ) < (1+ε)*((s.p:ℝ)^k/B))
    (ht : |t| < ε) (he : z = B • ((s.q*s.r)^k • x k) + red t) :
    Match s.base L ε x z := by
  have hd : s.q*s.r ∣ s.base := by rw [Triple.base,mul_assoc]; exact dvd_mul_left _ _
  let u : Scale s.base := ⟨B*m*(s.q*s.r)^k,k,smooth_mul (smooth_mul hs hs')
    ⟨k,pow_dvd_pow_of_dvd hd k⟩⟩
  have hp' := s.hp.pos
  have hq := s.hq.pos
  have hr := s.hr.pos
  have hv : u.val = (m:ℝ) / ((s.p:ℝ)^k/B) := by
    unfold u Scale.val Triple.base
    push_cast
    rw [mul_assoc (s.p:ℝ),mul_pow (s.p:ℝ)]
    field_simp
  refine ⟨u,t,?_,by rw [hv]; exact (lt_div_iff₀ (by positivity)).mpr h1,
    by rw [hv]; exact (div_lt_iff₀ (by positivity)).mpr h2,ht,?_⟩
  · change B*m*(s.q*s.r)^k ≡ s.base^k [MOD L]
    rw [Triple.base,mul_assoc s.p,mul_pow s.p]
    apply Nat.ModEq.mul_right
    exact (hc.mul hm).trans (by simpa using hp.symm)
  change z = (B*m*(s.q*s.r)^k) • x (0+k) + red t
  rw [zero_add,mul_smul,mul_smul,hfix]
  exact he

theorem tuned_size (s : Triple) (hl : 0 < L) (hc : s.base.Coprime L)
    (he : 0 < ε) (U H : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ B : ℕ, 0 < B → B ≤ U →
    ∃ m : ℕ, (∃ n : ℕ, m ∣ s.base^n) ∧ m ≡ 1 [MOD L*s.p^H] ∧
      1*((s.p:ℝ)^k/B) < m ∧ (m:ℝ) < (1+ε)*((s.p:ℝ)^k/B) := by
  have hp := s.hp.pos
  have ht := tune s.hq.one_lt s.hr.one_lt s.qr s.dq s.dr (Nat.mul_pos hl (pow_pos hp H))
    ((hc.of_dvd_left s.dq).mul_right (s.pq.symm.pow_right _))
    ((hc.of_dvd_left s.dr).mul_right (s.pr.symm.pow_right _))
    (show (0:ℝ) < 1 by norm_num) (show 1 < 1+ε by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  have hk := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < s.p by exact_mod_cast s.hp.one_lt)
  filter_upwards [hk.eventually (eventually_ge_atTop (max T 1*U))] with k h B hB hu
  apply hT
  apply (le_div_iff₀ (by positivity)).mpr
  exact le_trans (mul_le_mul (le_max_left _ _) (by exact_mod_cast hu) (by positivity)
    (by simp)) h

end ThreePrimes.Sol
