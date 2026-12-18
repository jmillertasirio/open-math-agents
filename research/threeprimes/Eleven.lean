import SplitRoot

namespace ThreePrimes

open PracticalPolygonal OMA.S_oeis_a373634

/-- Two fixed primes at which the curve is a permutation, plus any fixed
third prime at which the discriminant is a p-adic square. -/
theorem two_fixed (law : Laws) (f : Curve) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 2 ≠ p) (ha : 2*p ∣ f.A) (hb : Nat.Coprime (2*p) f.B)
    (hc : q.Coprime (2*f.A)) :
    ∃ T, ∀ n ≥ T, SquareAt q (4*f.A*n+f.B^2) → f.represented n := by
  have hq' := hc.symm.of_dvd_left ((dvd_mul_right _ _ : 2 ∣ 2*p).trans
    (ha.trans (dvd_mul_left _ 2)))
  have hpq := hc.symm.of_dvd_left ((dvd_mul_left _ _ : p ∣ 2*p).trans
    (ha.trans (dvd_mul_left _ 2)))
  let t : Triple := ⟨2,p,q,Nat.prime_two,hp,hq,
    (Nat.coprime_primes Nat.prime_two hp).mpr hp',hq',hpq⟩
  have h2 : t.p ∣ 2*p := dvd_mul_right _ _
  obtain ⟨T,hT⟩ := eventual (law t) (binary rfl (h2.trans ha) (hb.of_dvd_left h2))
  refine ⟨T,?_⟩
  intro n hn hs
  apply hT n hn
  intro a
  obtain ⟨u,hu⟩ := Curve.root ha hb (Nat.mul_pos (by decide) hp.pos) a n
  obtain ⟨v,hv⟩ := f.local_root hq hc hs a
  obtain ⟨x,_,hx⟩ := lift_congruence f.val f.compat _ _ _ _ _
    (pow_pos (Nat.mul_pos (by decide) hp.pos) a) (pow_pos hq.pos a)
    ((hq'.mul_left hpq).pow a a) hu hv
  rw [one_mul]
  change ∃ u, f.val u ≡ n [MOD (2*p*q)^a]
  rw [mul_pow]
  exact ⟨x,hx⟩

theorem eleven (law : Laws) {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) :
    ∃ T, ∀ n ≥ T, SquareAt p (72*n+49) →
      ∃ y k : ℕ, IsPractical y ∧ y + k*(9*k-7)/2 = n := by
  let f : Curve := ⟨18,7,by decide⟩
  have hc := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hd := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have ha : p.Coprime (2*f.A) := (hc.pow_right 2).mul_right (hd.pow_right 2)
  obtain ⟨T,hT⟩ := two_fixed law f Nat.prime_three hp (by decide) (by decide) (by decide) ha
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨y,k,hy,he⟩ := hT n hn hs
  refine ⟨y,2*k,hy,?_⟩
  rw [← mul_assoc 9, mul_comm 9 2, mul_assoc 2 k,Nat.mul_div_cancel_left _ (by decide)]
  exact he

end ThreePrimes
