import Leading

namespace DigitPairs

/-- Cancel the common part of the cyclic input, the cyclic output and the
period modulus. -/
structure Reduced (W B E g Q x y : ℕ) : Prop where
  gpos : 0 < g
  qpos : 0 < Q
  den : W = g*Q
  num : B = g*x
  diff : E = g*y
  minimal : ∀ p, p.Prime → p ∣ Q → ¬ (p ∣ x ∧ p ∣ y)

theorem reduce_fraction {W : ℕ} (hw : 0 < W) (B E : ℕ) :
    ∃ g Q x y, Reduced W B E g Q x y := by
  let g := Nat.gcd W (Nat.gcd B E)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hw
  have hgw : g ∣ W := Nat.gcd_dvd_left _ _
  have hgb : g ∣ B := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hge : g ∣ E := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨Q,hwq⟩ := hgw
  obtain ⟨x,hbx⟩ := hgb
  obtain ⟨y,hey⟩ := hge
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left (show 0 < g*Q by omega)
  refine ⟨g,Q,x,y,hg,hQ,hwq,hbx,hey,?_⟩
  rintro p hp hd ⟨hx,hy⟩
  have hh : g*p ∣ g := by
    apply Nat.dvd_gcd
    · exact hwq.symm ▸ Nat.mul_dvd_mul_left _ hd
    apply Nat.dvd_gcd
    · exact hbx.symm ▸ Nat.mul_dvd_mul_left _ hx
    · exact hey.symm ▸ Nat.mul_dvd_mul_left _ hy
  exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hg
    (show g*p ∣ g*1 by simpa using hh))

theorem leading_even {p g Q x H e i : ℕ} (hp : p.Prime)
    (hg : 0 < g) (hQ : 0 < Q) (hd : p ∣ Q)
    (hc : Q.Coprime 10) (hx : ¬p ∣ x)
    (he : 2 * 10^e * (g*Q) * (g*x + g*Q*H) = i^2) :
    Even (Q.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 := hc.of_dvd_left hd
  have h2 : p.Coprime 2 := h10.of_dvd_right (by decide)
  have ht : ¬ p ∣ x+Q*H := fun h => hx ((Nat.dvd_add_left (dvd_mul_of_dvd_left hd H)).mp h)
  have hu := hp.coprime_iff_not_dvd.mp (h2.mul_right (h10.pow_right e))
  have hn : x+Q*H ≠ 0 := fun h => ht (by rw [h]; exact dvd_zero p)
  have he' : 2*10^e * (g^2 * (Q*(x+Q*H))) = i^2 := by
    rw [← he]
    ring
  have hf := congrArg (padicValNat p) he'
  rw [padicValNat.mul (by positivity) (mul_ne_zero (by positivity) (mul_ne_zero hQ.ne' hn)),
    padicValNat.eq_zero_of_not_dvd hu, padicValNat.mul (by positivity) (mul_ne_zero hQ.ne' hn),
    padicValNat.pow, padicValNat.mul hQ.ne' hn, padicValNat.eq_zero_of_not_dvd ht,
    padicValNat.pow] at hf
  rw [Nat.factorization_def _ hp]
  exact ⟨padicValNat p i - padicValNat p g,by omega⟩

theorem Reduced.square {W B E g Q x y : ℕ} (R : Reduced W B E g Q x y)
    (hc : Q.Coprime 10) {e i j H J : ℕ}
    (hu : 2*10^e*W*(B+W*H) = i^2) (hv : 2*10^e*W*(E+W*J) = j^2) :
    IsSquare Q := by
  have he (p : ℕ) (hp : p.Prime) (hd : p ∣ Q) : Even (Q.factorization p) := by
    by_cases hx : p ∣ x
    · have hy := fun hy => R.minimal p hp hd ⟨hx,hy⟩
      rw [R.den, R.diff] at hv
      exact leading_even hp R.gpos R.qpos hd hc hy hv
    · rw [R.den,R.num] at hu
      exact leading_even hp R.gpos R.qpos hd hc hx hu
  have heq : (∏ p ∈ Q.primeFactors, p^Q.factorization p) = Q :=
    Nat.prod_factorization_pow_eq_self R.qpos.ne'
  conv => arg 1; rw [← heq]
  exact Finset.isSquare_prod _ fun p hp =>
    (he p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).isSquare_pow p

theorem base_properties (b : Digit) (v : List Digit) :
    0 < base (b::v) ∧ base (b::v) % 10 = 9 ∧ (base (b::v)).Coprime 10 := by
  have h : 0 < 10^v.length := by positivity
  simp only [base, List.length_cons, pow_succ]
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  rw [show (10^v.length*10-1)%10 = 9 by omega]
  decide

end DigitPairs
