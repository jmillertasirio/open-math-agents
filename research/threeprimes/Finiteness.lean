import Smooth

namespace ThreePrimes
open PracticalPolygonal

theorem Curve.root_of_rational (f : Curve) {D n Y p : ℕ}
    (he : f.A*Y^2 = n*D^2 + f.B*D*Y) (hc : Nat.Coprime p D) (hp : 0 < p) :
    ∃ u, f.val u ≡ n [MOD p] := by
  let u := D^(p.totient-1)*Y
  have ht := Nat.totient_pos.mpr hp
  have hu : D*u ≡ Y [MOD p] := by
    unfold u
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht]
    simpa only [one_mul] using (Nat.ModEq.pow_totient hc.symm).mul_right Y
  refine ⟨u, Nat.ModEq.cancel_left_of_coprime (hc.pow_right 2).gcd_eq_one ?_⟩
  apply Nat.ModEq.add_right_cancel' (f.B*D*(D*u))
  calc
    _ = f.A*(D*u)^2 := by
      have := f.identity u
      linear_combination (D^2)*this
    _ ≡ f.A*Y^2 [MOD p] := (hu.pow 2).mul_left _
    _ = D^2*n + f.B*D*Y := he.trans (by rw [mul_comm n])
    _ ≡ _ [MOD p] := (hu.symm.mul_left _).add_left _

variable {s : Triple} {w D : ℕ} {f : Curve}

theorem rational_tail (hw : Eligible s w f) (hD : 0 < D) :
    ∃ T, ∀ n ≥ T, ∀ Y : ℕ, f.A*Y^2 = n*D^2 + f.B*D*Y → f.represented n := by
  obtain ⟨t,ht,hl⟩ := large_prime_block (D+w+s.p+1) (2*(s.p^2*f.A))
  let M := ∏ p ∈ t, p
  have hm : 0 < M := Finset.prod_pos fun p hp => (ht p hp).1.pos
  have cop {a : ℕ} (ha : 0 < a) (hb : a ≤ D+w+s.p) : Nat.Coprime a M := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_of_lt_prime ha.ne' (hb.trans_lt (ht p hp).2) (ht p hp).1).symm
  have hab : (s.p^2*f.A)*M ≤ ∑ d ∈ M.divisors, d := by
    have ht' := reciprocal_divisors M hm t (fun p hp => Finset.dvd_prod_of_mem id hp)
    have h : (↑(s.p^2*f.A) : ℝ) ≤ ∑ p ∈ t, (1/(p:ℝ)) := by
      push_cast at hl ⊢
      linarith
    rw [mul_comm]
    exact_mod_cast (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans ht'
  refine ⟨f.A*(w*M)^2*(s.p^2)^M,?_⟩
  intro n hn Y he
  obtain ⟨k,hk⟩ := f.root_of_rational he (cop hD (by omega)).symm hm
  exact abundant_progression f.val f.A f.apos f.growth f.compat s.p w s.hp.one_lt
    hw.1 hw.2.1 hw.2.2 M hm (cop hw.1 (by omega)) (cop s.hp.pos (by omega)) hab n hn k hk

/-- It suffices to have roots at arbitrarily high powers of these three primes. -/
theorem eventual (law : LocalLaw s.base) (hw : Eligible s w f) :
    ∃ T, ∀ n ≥ T, (∀ a : ℕ, ∃ u, f.val u ≡ n [MOD w*s.base^a]) → f.represented n := by
  obtain ⟨D,N,hD,hl⟩ := law (2*f.A) (Nat.mul_pos (by decide) f.apos)
  obtain ⟨U,hU⟩ := rational_tail hw hD
  let H := s.floorBase w N
  let B := f.A*(D+1)^2 + f.B*D*(D+1) + f.A*D^2
  let J := H + B*(s.base*H)^3
  have hh : 0 < H := by
    have := hw.1
    have := s.pos
    unfold H Triple.floorBase
    positivity
  refine ⟨max U (f.val J+1),?_⟩
  intro n hn hr
  obtain ⟨K,hk,hk'⟩ := f.cutoff n
  have hbig : J < K := f.mono.lt_iff_lt.mp ((le_max_right _ _).trans (hn.trans hk))
  have hle : H ≤ K := (Nat.le_add_right _ _).trans hbig.le
  have hb : B*(s.base*H)^3 < K := (Nat.le_add_left _ _).trans_lt hbig
  obtain ⟨X,hx⟩ := hr ((s.base+N+(K+K))+N)
  by_contra hu
  obtain ⟨Y,hy,he⟩ := s.shared hh hle (s.band_of_miss hw hk hk' hu hx hl)
  have hd := (s.combined_dvd H K).trans
    ((Nat.pow_dvd_pow s.base (show K ≤ s.base+N+(K+K)+N by omega)).trans (dvd_mul_left _ w))
  exact hu (hU n ((le_max_left _ _).trans hn) Y
    (f.rational hk hy he (hx.of_dvd hd) (s.combined_large hh hle hb)))

end ThreePrimes
