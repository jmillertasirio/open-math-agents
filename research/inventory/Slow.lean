import Straight
import Energy

namespace Inventory

variable {s : List ℕ} {a b i : ℕ}

namespace Span

/-- Under joint unit growth the gap stays fixed, and the energy
drops by precisely that gap at each stage. -/
theorem descent (h : Span s a b) (line : ∀ j, a ≤ j → j < b → M s (j+1) = M s j + 1)
    (hai : a ≤ i) (hib : i ≤ b) :
    M s i = M s a + (i-a) ∧
    energy s i + (↑(i-a) : ℤ) * ↑(M s a - N s a) = energy s a := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨hm, hc⟩ := ih (by omega)
    have hn := h.linear hi (by omega)
    have hl := line i hi hib
    have hg := h.ready.gap
    have h1 := change_energy h hi hib hl
    refine ⟨by omega, ?_⟩
    rw [show i+1-a = i-a+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

theorem slow (h : Span s a b) (hab : a ≤ b)
    (line : ∀ j, a ≤ j → j < b → M s (j+1) = M s j + 1) :
    (b-a)*(M s a-N s a) ≤ M s a + N s a * M s a ^ 2 := by
  have hd := (h.descent line hab le_rfl).2
  have hn := nonneg s b (h.ready.later hab)
  have hu := energy_bound s a
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  omega

end Span

/-- A tie reached after d-1 unique steps has a large gap when d is large.
This keeps the final time bound quartic. -/
theorem quartic {n k m d t : ℕ}
    (hk : k = n+d) (hd : d ≤ 6*(n+1)^2 + 1)
    (pos : 1 ≤ d) (hg : k < m)
    (hm : m ≤ 2*n + d + k) (hl : 2*d ≤ m+1)
    (ht : t*(m-k) ≤ m+k*m^2) :
    t ≤ 2304*(n+1)^4 := by
  have kn : k ≤ 8*(n+1)^2 := by nlinarith
  have hkn : k^2 ≤ 64*(n+1)^4 := by
    calc
      _ ≤ (8*(n+1)^2)^2 := Nat.pow_le_pow_left kn 2
      _ = _ := by ring
  have hm3 : m ≤ 3*k := by omega
  have big : m+k*m^2 ≤ 12*k^3 := by
    have h1 : m^2 ≤ (3*k)^2 := Nat.pow_le_pow_left hm3 2
    have h2 : k ≤ k^3 := Nat.le_self_pow (by decide) _
    nlinarith [Nat.mul_le_mul_left k h1]
  have kg : k^3 ≤ 192*(n+1)^4*(m-k) := by
    by_cases hx : k ≤ 4*(n+1)
    · have he : k^3 ≤ (4*(n+1))^3 := Nat.pow_le_pow_left hx 3
      have hp : 64*(n+1)^3 ≤ 192*(n+1)^4 := by
        have : (n+1)^3 ≤ (n+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hz := Nat.le_mul_of_pos_right (192*(n+1)^4) (show 0 < m-k by omega)
      exact he.trans ((by ring : (4*(n+1))^3 = 64*(n+1)^3).le.trans (hp.trans hz))
    · have h1 : k ≤ 2*(m-k) := by omega
      calc
        k^3 = k^2*k := by ring
        _ ≤ (64*(n+1)^4) * (2*(m-k)) := Nat.mul_le_mul hkn h1
        _ = 128*(n+1)^4*(m-k) := by ring
        _ ≤ 192*(n+1)^4*(m-k) := by gcongr; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m-k by omega)
  exact (ht.trans big).trans ((Nat.mul_le_mul_left 12 kg).trans (by ring_nf; exact le_rfl))

end Inventory
