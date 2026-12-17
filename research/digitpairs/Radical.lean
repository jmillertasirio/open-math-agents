import Period

namespace DigitPairs

/-- The input and output fractions share their least common denominator,
written here as Q. It is enough to test reduction one prime at a time. -/
structure Pair (Q x y : ℕ) : Prop where
  positive : 0 < Q
  decimal : Q.Coprime 10
  reduced : ∀ p, p.Prime → p ∣ Q → ¬(p ∣ x ∧ p ∣ y)
  tracks : Tracks Q x y

theorem Pair.odd {Q x y q : ℕ} (H : Pair Q x y) (hq : q.Prime) (hd : q ∣ Q) :
    Odd q := by
  apply hq.odd_of_ne_two
  rintro rfl
  exact (by decide : ¬ Nat.Coprime 2 10) (H.decimal.of_dvd_left hd)

theorem Pair.remove_multiplier {Q x y k n : ℕ}
    (H : Pair Q x y) (hk : 0 < k) (hn : 0 < n)
    (hs : ∀ q, Nat.Prime q → q ∣ Q → q ∣ 10^k-1)
    (hw : Q ∣ 10^(k*n)-1) : Q ∣ (10^k-1)*n := by
  have hx : 1 < 10^k := Nat.one_lt_pow hk.ne' (by decide)
  rw [pow_mul] at hw
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q i hq hi
  by_cases hz : i = 0
  · simp [hz]
  have hqQ := dvd_trans (dvd_pow_self q hz) hi
  have hqcop := H.decimal.of_dvd_left hqQ
  have hnq := hq.coprime_iff_not_dvd.mp (hqcop.pow_right k)
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hu : (10^k)^n-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn.ne' hx)
  have hv := (padicValNat_dvd_iff_le (p := q) hu).mp (dvd_trans hi hw)
  have hl := padicValNat.pow_sub_pow (H.odd hq hqQ) hx (hs q hq hqQ) hnq hn.ne'
  rw [one_pow] at hl
  have hac := Nat.sub_ne_zero_of_lt hx
  rw [padicValNat_dvd_iff_le (mul_ne_zero hac hn.ne'), padicValNat.mul hac hn.ne', ← hl]
  exact hv

theorem Pair.remove_prime {Q x y k p : ℕ}
    (H : Pair Q x y) (hk : 0 < k) (hp : p.Prime)
    (hs : ∀ q, Nat.Prime q → q ∣ Q → q ∣ 10^k-1)
    (hw : Q ∣ 10^(k*p)-1) : Q ∣ 10^k-1 := by
  have ha := H.remove_multiplier hk hp.pos hs hw
  by_cases hd : p ∣ Q
  · obtain ⟨h,he⟩ := hd
    rw [mul_comm] at he
    subst Q
    have hl := Nat.dvd_of_mul_dvd_mul_right hp.pos ha
    have hd := dvd_mul_left p h
    by_cases hh : p ∣ h
    · have hpos : 0 < h := Nat.pos_of_mul_pos_right H.positive
      exact H.tracks.lift hp hpos hh (H.decimal.of_dvd_left hd) (H.reduced p hp hd) hl
    · exact (hp.coprime_iff_not_dvd.mpr hh).symm.mul_dvd_of_dvd_of_dvd hl (hs p hp hd)
  · exact (hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_right ha

theorem Pair.drop {Q x y k n : ℕ}
    (H : Pair Q x y) (hk : 0 < k) (hn : 0 < n)
    (hs : ∀ q, Nat.Prime q → q ∣ Q → q ∣ 10^k-1)
    (hw : Q ∣ 10^(k*n)-1) : Q ∣ 10^k-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : n = 1
    · simpa [ho] using hw
    obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd ho
    rw [Nat.mul_comm] at hm
    have hm0 : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*p by omega)
    have hlt : m < n := by rw [hm]; nlinarith [hp.one_lt]
    apply ih m hlt hm0
    rw [hm, ← Nat.mul_assoc] at hw
    exact H.remove_prime (Nat.mul_pos hk hm0) hp (fun q hq hd =>
      (hs q hq hd).trans (Nat.pow_sub_one_dvd_pow_sub_one 10 (dvd_mul_right _ _))) hw

/-- Testing only the distinct primes of Q already determines its period. -/
theorem Pair.radical {Q x y k : ℕ} (H : Pair Q x y) (hk : 0 < k)
    (hs : ∀ q, Nat.Prime q → q ∣ Q → q ∣ 10^k-1) : Q ∣ 10^k-1 := by
  apply H.drop hk (Nat.totient_pos.mpr H.positive) hs
  have hf : Q ∣ 10^Q.totient-1 :=
    (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) :
      1 ≤ 10^Q.totient)).mp (Nat.ModEq.pow_totient H.decimal.symm).symm
  exact hf.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_left _ _))

end DigitPairs
