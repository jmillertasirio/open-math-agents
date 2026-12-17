import Support

namespace DigitPairs
namespace Rotation

theorem remove_fourth {m t : ℕ} (ht : 1 ≤ t)
    (full : m ∣ t^4-1)
    (hs : ∀ q : ℕ, Nat.Prime q → q ∣ m → q ≠ 2 ∧ t ≡ 1 [MOD q]) :
    m ∣ t-1 := by
  have hc : m.Coprime ((t+1)*(t^2+1)) := by
    apply Nat.coprime_of_dvd
    intro q hq hd hm
    obtain ⟨h2,he⟩ := hs q hq hd
    have hh : (t+1)*(t^2+1) ≡ 4 [MOD q] :=
      (he.add_right 1).mul ((he.pow 2).add_right 1)
    have hf : q ∣ 4 := Nat.modEq_zero_iff_dvd.mp
      (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hm))
    have h := hq.dvd_of_dvd_pow (show q ∣ 2^2 from hf)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have eq : t^4-1 = (t-1)*((t+1)*(t^2+1)) := by
    have ht4 : 1 ≤ t^4 := Nat.one_le_pow _ _ ht
    zify [ht4, ht]
    ring
  rw [eq] at full
  exact hc.dvd_of_dvd_mul_right full

theorem fourth {m x t : ℕ} (h : t ≡ x [MOD m]) (he : x^4 ≡ 1 [MOD m]) :
    t^4 ≡ 1 [MOD m] := (h.pow 4).trans he

theorem radical_four {Q k : ℕ} (J : Joint Q) (hk : 0 < k)
    (hl : ∀ p, small p → 10^k ≡ 1 [MOD p]) (hroot : 10^k ≡ H [MOD P^2])
    (no : ∀ p, Outside p → p ∣ Q → False) : Q ∣ (10^k)^4-1 := by
  rw [← pow_mul]
  apply J.radical (Nat.mul_pos hk (by decide))
  intro q hp hd
  have he : (10^k)^4 ≡ 1 [MOD q] := by
    rcases support J no q hp hd with hs|hs
    · exact fourth (hl _ hs) (by rw [one_pow])
    subst q
    exact Nat.ModEq.of_dvd (by decide : P ∣ P^2) (fourth hroot (by decide +kernel))
  rw [pow_mul]
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))).mp he.symm

theorem no_third {Q : ℕ} (J : Joint Q)
    (no : ∀ p, Outside p → p ∣ Q → False) : ¬ P^3 ∣ Q := by
  intro hc
  have hp : P ∣ Q := dvd_trans (by decide : P ∣ P^3) hc
  rcases J.propagate prime hp hc with h | ⟨q,hq,hd,hl,_⟩
  · exact not_cube h
  have := support J no q hq hd
  unfold small at this
  unfold P at *
  omega

/-- A reduced digit pair with one exceptional factor. The complementary
factor R is fixed by a rotation that is a fourth root modulo P². -/
structure Split (k R x y : ℕ) : Prop extends Pair (P^2 * R) x y where
  coprime : Nat.Coprime (P^2) R
  fixed : 10^k ≡ 1 [MOD R]

theorem split {Q q x y k : ℕ} (J : Joint Q) (hk : 0 < k)
    (hl : ∀ p, small p → 10^k ≡ 1 [MOD p]) (hroot : 10^k ≡ H [MOD P^2])
    (no : ∀ p, Outside p → p ∣ Q → False)
    (hq : q ∣ Q) (hs : P^2 ∣ q) (pair : Pair q x y) :
    ∃ R, Split k R x y := by
  obtain ⟨R,rfl⟩ := hs
  have hc : ¬ P ∣ R := by
    intro h
    exact no_third J no (dvd_trans (show P^3 ∣ P^2*R by
      rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h) hq)
  refine ⟨R,pair,(prime.coprime_iff_not_dvd.mpr hc).pow_left 2,?_⟩
  have hr : R ∣ Q := (dvd_mul_left _ _).trans hq
  symm
  have hpos : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
  apply (Nat.modEq_iff_dvd' hpos).mpr
  apply remove_fourth hpos (hr.trans (radical_four J hk hl hroot no))
  intro p hp hd
  have he := support J no p hp (hd.trans hr)
  have hn : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 2 10) (J.decimal.of_dvd_left (hd.trans hr))
  refine ⟨hn,hl _ (he.resolve_right ?_)⟩
  rintro rfl
  exact hc hd

theorem split_K {Q q x y : ℕ} (J : Joint Q) (no : ∀ p, Outside p → p ∣ Q → False)
    (hq : q ∣ Q) (hs : P^2 ∣ q) (pair : Pair q x y) :
    ∃ R, Split K R x y :=
  split J (by decide) (fun _ => small_power) root no hq hs pair

end Rotation
end DigitPairs
