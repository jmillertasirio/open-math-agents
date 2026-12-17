import Witness

namespace DigitPairs

theorem tiny_primes :
    (List.range 487).all (fun p =>
      decide (p ≤ 1) || decide (p = 3) || decide (¬p^2 ∣ 10^(p-1)-1)) = true := by
  decide +kernel

theorem tiny {p : ℕ} (hp : Wieferich10 p) (hlt : p < 487) : p = 3 := by
  have h := List.all_eq_true.mp tiny_primes p (List.mem_range.mpr hlt)
  simpa [hp.2,hp.1.one_lt.not_ge] using h

theorem sq_dvd {p Q : ℕ} (hp : p.Prime) (hd : p ∣ Q) (hs : IsSquare Q) :
    p^2 ∣ Q := by
  obtain ⟨k,hk⟩ := hs
  rw [hk] at hd ⊢
  have ht : p ∣ k := (hp.dvd_mul.mp hd).elim id id
  rw [sq]
  exact Nat.mul_dvd_mul ht ht

/-- Besides the period and square conditions, retain access to at
least one contributing pair whenever a full factor 487^2 occurs. -/
structure Joint (Q : ℕ) : Prop extends Periods Q where
  square : IsSquare Q
  proper : ¬Q ∣ 9
  realize : 487^2 ∣ Q → ∃ q x y, q ∣ Q ∧ 487^2 ∣ q ∧ Pair q x y

theorem Witness.joint {w Q x y : ℕ} (H : Witness w Q x y) : Joint Q :=
  ⟨H.periods, H.square, H.proper, fun hd => ⟨Q,x,y,dvd_refl _,hd,H.toPair⟩⟩

theorem Joint.small_support {Q : ℕ} (H : Joint Q)
    (hmax : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ 487) :
    ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487 := by
  intro p hp hd
  generalize he : 487-p = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hb := hmax p hp hd
    by_cases h : p = 487
    · exact Or.inr h
    left
    rcases H.propagate hp hd (sq_dvd hp hd H.square) with h1 | ⟨q,hq,hq',hlt,hdiv⟩
    · exact tiny ⟨hp,h1⟩ (by omega)
    have hu := hmax q hq hq'
    have ht := ih (487-q) (by omega) q hq hq' rfl
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Nat.Coprime 2 10) (H.decimal.of_dvd_left hd)
    rcases ht with rfl | rfl
    · have := hp.two_le
      omega
    · change p ∣ 2*3^5 at hdiv
      rcases hp.dvd_mul.mp hdiv with hd2 | hd3
      · have := (by decide : Nat.Prime 2).eq_one_or_self_of_dvd p hd2
        have := hp.two_le
        omega
      · exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one

theorem Joint.has_487 {Q : ℕ} (H : Joint Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487) :
    487 ∣ Q := by
  by_contra hn
  apply H.proper
  change Q ∣ 10^1-1
  apply H.radical (by decide)
  intro p hp hd
  rcases hs p hp hd with rfl | rfl
  · decide
  exact (hn hd).elim

theorem v3_upper {Q : ℕ} (hs : IsSquare Q)
    (hd : Q ∣ 10^486-1) (hQ : 0 < Q) : padicValNat 3 Q ≤ 6 := by
  have h8 : ¬ 3^8 ∣ 10^486-1 := by decide +kernel
  have hn : ¬ 3^8 ∣ Q := fun h => h8 (dvd_trans h hd)
  rw [padicValNat_dvd_iff_le hQ.ne'] at hn
  obtain ⟨k,hk⟩ := hs
  have hv : k ≠ 0 := by rintro rfl; simp [hk] at hQ
  rw [hk, padicValNat.mul hv hv] at hn ⊢
  omega

theorem Joint.bound {Q : ℕ} (H : Joint Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487) :
    Q ∣ 172896201 := by
  have hh : Q ∣ 10^486-1 := by
    apply H.radical (by decide)
    intro p hp hd
    rcases hs p hp hd with rfl | rfl <;> decide +kernel
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  have hd' := dvd_trans (dvd_pow_self p hk) hd
  change p^k ∣ 3^6*487^2
  rcases hs p hp hd' with rfl | rfl
  · have hu := (padicValNat_dvd_iff_le H.positive.ne').mp hd
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow 3 (hu.trans (v3_upper H.square hh H.positive))
  · have hu : k ≤ 2 := by
      by_contra! hf
      exact (by decide +kernel : ¬487^3 ∣ 10^486-1) ((pow_dvd_pow 487 hf).trans (hd.trans hh))
    exact dvd_mul_of_dvd_right (pow_dvd_pow 487 hu) _

theorem Witness.small_support {w Q x y : ℕ} (H : Witness w Q x y)
    (hmax : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ 487) :
    ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487 :=
  H.joint.small_support hmax

theorem Witness.has_487 {w Q x y : ℕ} (H : Witness w Q x y)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487) :
    487 ∣ Q :=
  H.joint.has_487 hs

theorem Witness.bound {w Q x y : ℕ} (H : Witness w Q x y)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Q → p = 3 ∨ p = 487) :
    Q ∣ 172896201 :=
  H.joint.bound hs

end DigitPairs
