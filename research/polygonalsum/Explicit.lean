import TerminalBridge
import Spacing

/-!
# An explicit upper bound for A373421

All targets with at least 10,637 decimal digits have a representation.
The bound serves to make the argument effective. It is very far from
the conjectured maximum of 2671.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421

theorem quotients {X Y w : ℕ} (he : X ≡ Y [MOD w * 3^126]) (hne : X%2 ≠ Y%2) :
    X/w ≡ Y/w [MOD 3^126] ∧ X/w%2 ≠ Y/w%2 := by
  constructor
  · unfold Nat.ModEq at *
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self Y, he]
  · intro h
    have hw : X%w = Y%w := he.of_dvd (dvd_mul_right _ _)
    have hh : X/w ≡ Y/w [MOD 2] := h
    have hq := (hh.mul_left w).add_right (X%w)
    rw [Nat.div_add_mod,hw,Nat.div_add_mod] at hq
    exact hne hq

/-- One of the stable remainders is at least K/665. -/
theorem separated_strong {n K B : ℕ} (hb : Boundary n K) (bad : ¬IsRepresentable n)
    (hB : 67 ≤ B) (hl : 2^200*3^B ≤ K) (hu : K < ratioBound*3^B) :
    ∃ X d, Supply n K X ∧ K ≤ 665*d ∧ ∀ b, 67 ≤ b → b ≤ B → SmallRemainder X K b d := by
  obtain ⟨X,Y,hx,hy,he,hne⟩ := supplies n K
  obtain ⟨d,hd⟩ := stable hb hx bad hB hl
  obtain ⟨e,he'⟩ := stable hb hy bad hB hl
  by_cases hd' : K ≤ 665*d
  · exact ⟨X,d,hx,hd',hd⟩
  by_cases hv : K ≤ 665*e
  · exact ⟨Y,e,hy,hv,he'⟩
  have hg : B+126 ≤ 4*K := by
    have : B < 3^B := Nat.lt_pow_self (by decide)
    have ht : 3^B ≤ K := (Nat.le_mul_of_pos_left _ (by positivity)).trans hl
    omega
  have hdiv : 3^B*3^126 ∣ 3^(4*K) := by rw [← pow_add]; exact pow_dvd_pow _ hg
  obtain ⟨hxy,hn⟩ := quotients (he.of_dvd hdiv) hne
  obtain ⟨k,hk,hl',hu'⟩ := Terminal.select_bucket (by positivity) hl hu
  have hX := Terminal.admissible_of_small hb hx bad hB hk hl' hu' (hd B hB le_rfl) (by omega)
  have hY := Terminal.admissible_of_small hb hy bad hB hk hl' hu' (he' B hB le_rfl) (by omega)
  exact False.elim (Terminal.incompatible hk hX hY hxy hn)

/-- An effective tail bound using only integer comparisons. -/
theorem effective (n : ℕ) (hn : polygonal (665*gapThreshold) < n) :
    IsRepresentable n := by
  by_contra h
  obtain ⟨K,hb⟩ := boundary_exists n (by omega)
  have hk : 665*gapThreshold < K := by
    by_contra! hu
    exact (not_lt_of_ge (hb.2.1.trans (pentagonal_monotone hu))) hn
  have ht : 2^200*3^67 ≤ 665*gapThreshold := by decide +kernel
  obtain ⟨B,hB,hlo,hhi⟩ := last_layer (ht.trans hk.le)
  obtain ⟨X,d,hx,hd,hs⟩ := separated_strong hb h hB hlo hhi
  have hlarge : gapThreshold ≤ d := Nat.le_of_mul_le_mul_left
    (hk.le.trans hd) (by decide : 0 < 665)
  exact fine_hit_contradiction hb hx h hB hhi hd hs (fine_hit hlarge)

/-- An upper bound in decimal notation. -/
theorem decimal (n : ℕ) (hn : 10^10636 ≤ n) : IsRepresentable n := by
  have ht : polygonal (665*gapThreshold) < 10^10636 := by decide +kernel
  exact effective n (ht.trans_le hn)

end PentagonalTail
