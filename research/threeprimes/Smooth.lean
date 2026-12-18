import Quadratic

namespace ThreePrimes

open PracticalPolygonal OMA.S_oeis_a373634

variable {R W t : ℕ}

theorem smooth_product (hw : IsPractical W) (hl : R ≤ W)
    (hr : 0 < R) (ht : 0 < t) (hd : ∃ a : ℕ, t ∣ R^a) :
    IsPractical (W*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t = 1
    · simpa [he] using hw
    have hp := Nat.minFac_prime he
    have hpt := Nat.minFac_dvd t
    have hpr := hp.dvd_of_dvd_pow (hpt.trans hd.choose_spec)
    have hb := (Nat.le_of_dvd hr hpr).trans hl
    obtain ⟨u,hu⟩ := hpt
    have hu' : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ ht : 0 < t.minFac*u)
    have hlt : u < t := by nlinarith [hp.one_lt]
    have hd' : u ∣ t := ⟨t.minFac,hu.trans (mul_comm _ _)⟩
    have hx := ih u hlt hu' ⟨_,hd'.trans hd.choose_spec⟩
    have hle : W*u ≤ ∑ i ∈ (W*u).divisors, i :=
      Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self _ hx.1.ne')
    have hh := hb.trans (Nat.le_mul_of_pos_right W hu')
    have hh' := practical_mul hx hp.pos (by omega)
    convert hh' using 1
    exact (congrArg (W*·) hu).trans (by ring)

def Eligible (s : Triple) (w : ℕ) (f : Curve) : Prop :=
  0 < w ∧ (∀ a, IsPractical (w*s.p^a)) ∧
  (∀ a n, ∃ u, f.val u ≡ n [MOD w*s.p^a])

namespace Triple

variable (s : Triple) {w n X K D N : ℕ} {f : Curve}

theorem good_divisor (hw : Eligible s w f) {m a : ℕ}
    (hlo : w*s.base^s.base ∣ m) (hhi : m ∣ w*s.base^a) : IsPractical m := by
  have ht := (Nat.mul_dvd_mul_left w (pow_dvd_pow_of_dvd s.dp s.base)).trans hlo
  obtain ⟨t,rfl⟩ := ht
  have hb := hw.2.1 s.base
  have hp := hw.1
  have hr := s.pos
  have hu : 0 < t := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hhi (by positivity))
  apply smooth_product hb _ hr hu
  · refine ⟨a,?_⟩
    rw [mul_assoc] at hhi
    exact (dvd_mul_left _ _).trans (Nat.dvd_of_mul_dvd_mul_left hp hhi)
  exact (Nat.lt_pow_self s.hp.one_lt).le.trans (Nat.le_mul_of_pos_left _ hp)

def floorBase (w N : ℕ) := w*s.base^s.base*s.base^N

theorem band_of_miss (hw : Eligible s w f) (hn : n ≤ f.val K)
    (hk : ∀ k < K, f.val k < n) (hu : ¬ f.represented n)
    (hx : f.val X ≡ n [MOD w*s.base^((s.base+N+(K+K))+N)])
    (hlaw : ∀ K X m : ℕ, 0 < m → m ≤ K → K < s.base*m → s.base^N ∣ m →
      (∀ a ≤ N, ∀ b : ℕ, b ∣ s.base^N → Miss (2*f.A) K X (m/b*s.base^a)) →
      ∃ Y, Close s.base K D Y ∧ Y ≡ D*X [MOD m]) :
    Band s.base K (s.floorBase w N) D X := by
  intro t ht hlo hhi
  let m := s.floorBase w N*t
  have hm : w*s.base^s.base*s.base^N ∣ m := dvd_mul_right _ _
  have hd : s.base^N ∣ m := (dvd_mul_left _ _).trans hm
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hhi)
  apply hlaw K X _ hp hlo hhi hd
  intro a ha b hb
  have hlow : w*s.base^s.base ∣ m/b*s.base^a := by
    have h := (Nat.mul_dvd_mul_left (w*s.base^s.base) hb).trans hm
    obtain ⟨u,hu⟩ := h
    have hb' := Nat.pos_of_dvd_of_pos hb (pow_pos s.pos N)
    apply dvd_mul_of_dvd_left
    refine ⟨u,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hb'
    rw [Nat.div_mul_cancel (hb.trans hd)]
    exact hu.trans (by ring)
  have hupp : m/b*s.base^a ∣ w*s.base^(s.base+N+(K+K)+N) := by
    rw [pow_add s.base _ N,← mul_assoc]
    apply Nat.mul_dvd_mul _ (Nat.pow_dvd_pow _ ha)
    apply (Nat.div_dvd_of_dvd (hb.trans hd)).trans
    rw [pow_add s.base _ (K+K),← mul_assoc,pow_add s.base _ N,← mul_assoc]
    exact Nat.mul_dvd_mul_left _ ht
  exact f.miss hn hk hu (s.good_divisor hw hlow hupp) (hx.of_dvd hupp)

end Triple
end ThreePrimes
