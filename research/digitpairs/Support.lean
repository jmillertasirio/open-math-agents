import Blocks

/-! Arithmetic reduction for the next prime. -/

namespace DigitPairs
namespace Rotation

abbrev P : ℕ := 56598313
abbrev K : ℕ := 395805367167210
abbrev H : ℕ := 1154745390822023

def small (p : ℕ) : Prop :=
  p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 23 ∨ p = 31 ∨
  p = 127 ∨ p = 487 ∨ p = 599

instance (p : ℕ) : Decidable (small p) := by unfold small; infer_instance

theorem prime : Nat.Prime P := by norm_num [P]

theorem lower (p q : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p 10)
    (hq : small q ∨ q = P) (hd : p ∣ q-1) : small p := by
  have h2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Nat.Coprime 2 10) hc
  rcases hq with hq | hq
  · have ht : q-1 ∣ 2^2 * 3^5 * 5 * 7 * 11 * 13 * 23 := by
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hb : 1 < q ∧ q ≤ 599 := by unfold small at hq; omega
    have hlt : p < 600 := by
      have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
      omega
    have table : (List.range 600).all (fun n : ℕ =>
        decide ((n.Prime ∧ n.Coprime 10 ∧ n ∣ 2^2 * 3^5 * 5 * 7 * 11 * 13 * 23) → small n))
          = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp table p (List.mem_range.mpr hlt))
      ⟨hp, hc, hd.trans ht⟩
  subst q
  have hf := factors_next hp hd
  unfold small
  omega

theorem support {Q : ℕ} (hq : Joint Q)
    (no : ∀ p, Outside p → p ∣ Q → False) :
    ∀ p, Nat.Prime p → p ∣ Q → small p ∨ p = P := by
  intro p hp hd
  generalize he : Q-p = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rcases hq.propagate hp hd (sq_dvd hp hd hq.square) with hh|⟨q,hu,hv,hlt,hdiv⟩
    · by_cases heq : p = P
      · exact Or.inr heq
      have h : p ≤ 487 := le_of_not_gt fun ht => no p ⟨⟨hp,hh⟩,ht,heq⟩ hd
      rcases h.eq_or_lt with h|h
      · exact Or.inl (by rw [h]; decide)
      exact Or.inl (by rw [tiny ⟨hp,hh⟩ h]; decide)
    have hle := Nat.le_of_dvd hq.positive hv
    have hq' := ih (Q-q) (by omega) q hu hv rfl
    exact Or.inl (lower p q hp (hq.decimal.of_dvd_left hd) hq' hdiv)

theorem power {m e k : ℕ} (hk : e < 2^k) :
    10^e ≡ 1 [MOD m] ↔ binary m k e = 1%m :=
  by rw [Nat.ModEq, binary_pow m k e hk]

theorem small_power {p : ℕ} (hp : small p) : 10^K ≡ 1 [MOD p] := by
  rw [power (k := 49) (by decide)]
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem root : 10^K ≡ H [MOD P^2] := by
  rw [Nat.ModEq, ← binary_pow (P^2) 49 K (by decide)]
  decide +kernel

theorem power_dvd {m e k : ℕ} (hk : e < 2^k) :
    m ∣ 10^e-1 ↔ binary m k e = 1%m := by
  have hh : 1 ≤ (10 : ℕ)^e := Nat.one_le_pow _ _ (by decide)
  exact (Nat.modEq_iff_dvd' hh).symm.trans (Nat.ModEq.comm.trans (power hk))

theorem not_cube : ¬ P^3 ∣ 10^(P-1)-1 :=
  mt (power_dvd (m := P^3) (e := P-1) (k := 26) (by decide)).mp (by decide +kernel)

end Rotation
end DigitPairs
