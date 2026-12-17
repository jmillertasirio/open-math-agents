import Radical

namespace DigitPairs

def Wieferich10 (p : ℕ) : Prop := p.Prime ∧ p^2 ∣ 10^(p-1)-1

theorem fermat {p : ℕ} (hp : p.Prime) (hc : p.Coprime 10) :
    p ∣ 10^(p-1)-1 :=
  (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm

/-- The prime argument uses only this period implication, which is
preserved by taking a least common multiple of many denominators. -/
structure Periods (Q : ℕ) : Prop where
  positive : 0 < Q
  decimal : Q.Coprime 10
  radical : ∀ {k : ℕ}, 0 < k → (∀ p, Nat.Prime p → p ∣ Q → p ∣ 10^k-1) → Q ∣ 10^k-1

theorem Pair.periods {Q x y : ℕ} (H : Pair Q x y) : Periods Q :=
  ⟨H.positive, H.decimal, fun hk => H.radical hk⟩

theorem Periods.odd {Q q : ℕ} (H : Periods Q) (hq : q.Prime) (hd : q ∣ Q) :
    Odd q := by
  apply hq.odd_of_ne_two
  rintro rfl
  exact (by decide : ¬ Nat.Coprime 2 10) (H.decimal.of_dvd_left hd)

theorem Periods.propagate {Q p a : ℕ} (H : Periods Q)
    (hp : p.Prime) (hd : p ∣ Q) (hpa : p^a ∣ Q) :
    p^a ∣ 10^(p-1)-1 ∨
      ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ p < q ∧ p ∣ q-1 := by
  by_cases he : ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ p < q ∧ p ∣ q-1
  · exact Or.inr he
  left
  let s := Q.primeFactors.erase p
  have hq (q : ℕ) (hq : q ∈ s) : q.Prime ∧ q ∣ Q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq),
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)⟩
  let n := ∏ q ∈ s, (q-1)
  have hn : 0 < n := Finset.prod_pos (fun q h => Nat.sub_pos_of_lt (hq q h).1.one_lt)
  have hc : p.Coprime n := by
    apply Nat.Coprime.prod_right
    intro q h
    apply hp.coprime_iff_not_dvd.mpr
    intro hpd
    obtain ⟨h1,h2⟩ := hq q h
    have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1.one_lt) hpd
    exact he ⟨q,h1,h2,by have := hp.pos; omega,hpd⟩
  have hh : Q ∣ 10^((p-1)*n)-1 := by
    apply H.radical (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hn)
    intro q h1 h2
    apply (fermat h1 (H.decimal.of_dvd_left h2)).trans
    apply Nat.pow_sub_one_dvd_pow_sub_one
    by_cases hm : q = p
    · rw [hm]; exact dvd_mul_right _ _
    · have hmem : q ∈ s := Finset.mem_erase.mpr
        ⟨hm,Nat.mem_primeFactors.mpr ⟨h1,h2,H.positive.ne'⟩⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hmem) _
  rw [pow_mul] at hh
  have h10 := H.decimal.of_dvd_left hd
  have hgt : 1 < 10^(p-1) := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by decide)
  have : Fact p.Prime := ⟨hp⟩
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (Nat.one_lt_pow hn.ne' hgt))).mp (hpa.trans hh)
  have hl := padicValNat.pow_sub_pow (H.odd hp hd) hgt (fermat hp h10)
    (hp.coprime_iff_not_dvd.mp (h10.pow_right _)) hn.ne'
  rw [one_pow, padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc), add_zero] at hl
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hgt), ← hl]
  exact hv

/-- A nontrivial square common denominator has a base-ten Wieferich
prime at its largest prime factor. -/
theorem Periods.greatest {Q : ℕ} (H : Periods Q)
    (hbig : 1 < Q) (hsq : IsSquare Q) :
    ∃ p : ℕ, Wieferich10 p ∧ p ∣ Q ∧ ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ p := by
  have hn : Q.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hbig.ne'
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,H.positive.ne'⟩⟩
  let p := Q.primeFactors.max' hn
  have hmem : p ∈ Q.primeFactors := Finset.max'_mem _ hn
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hd := Nat.dvd_of_mem_primeFactors hmem
  have hu (q : ℕ) (hq : q.Prime) (h : q ∣ Q) : q ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,h,H.positive.ne'⟩)
  have hs : p^2 ∣ Q := by
    obtain ⟨k,hk⟩ := hsq
    rw [hk] at hd ⊢
    have ht : p ∣ k := (hp.dvd_mul.mp hd).elim id id
    rw [sq]
    exact Nat.mul_dvd_mul ht ht
  refine ⟨p,⟨hp,?_⟩,hd,hu⟩
  rcases H.propagate hp hd hs with h | ⟨q,hq,hq',hlt,_⟩
  · exact h
  · exact (hlt.not_ge (hu q hq hq')).elim

theorem Pair.propagate {Q x y p a : ℕ} (H : Pair Q x y)
    (hp : p.Prime) (hd : p ∣ Q) (hpa : p^a ∣ Q) :
    p^a ∣ 10^(p-1)-1 ∨
      ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ p < q ∧ p ∣ q-1 :=
  H.periods.propagate hp hd hpa

theorem Pair.greatest {Q x y : ℕ} (H : Pair Q x y)
    (hbig : 1 < Q) (hsq : IsSquare Q) :
    ∃ p : ℕ, Wieferich10 p ∧ p ∣ Q ∧ ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ p :=
  H.periods.greatest hbig hsq

end DigitPairs
