import DoubleLink

/-!
# The join from above

For an almost diagonal point, a reflection at seven gives a large
gap between the two smallest coordinates. This dispenses with the
old threshold on the middle square in this case.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l x y z a b c : ℕ}

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands.Seven

set_option maxHeartbeats 600000 in
theorem seven_gap {x y z l : ℕ} (low : 100 ≤ x) (near : z = x + 2) (same : y = x ∨ y = z)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) (op : ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6)) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a + 4 ≤ b ∧ 2 * c ≤ 5 * b ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
  obtain ⟨u, v, w, m⟩ := move (by rwa [e] : ((x^2 + y^2 + z^2) % 7 = 0 ∨
      (x^2 + y^2 + z^2) % 7 = 3 ∨
      (x^2 + y^2 + z^2) % 7 = 5 ∨
      (x^2 + y^2 + z^2) % 7 = 6))
  have N := (move_norm m).trans e
  obtain ⟨d, f, p, i, j, k⟩ := m
  have ax : ((x : ℤ) ≤ d ∧ d ≤ z) ∨ ((x : ℤ) ≤ -d ∧ -d ≤ z) := by
    omega
  have ay : ((x : ℤ) ≤ f ∧ f ≤ z) ∨ ((x : ℤ) ≤ -f ∧ -f ≤ z) := by
    omega
  rcases ax with s|s <;> rcases ay with t|t
  · clear p same e op
    exact ⟨v.natAbs, w.natAbs, u.natAbs, by omega, by omega, by omega, by omega, by omega⟩
  · clear p same e op
    exact ⟨w.natAbs, u.natAbs, v.natAbs, by omega, by omega, by omega, by omega, by omega⟩
  · clear p same e op
    exact ⟨u.natAbs, v.natAbs, w.natAbs, by omega, by omega, by omega, by omega, N⟩
  clear N j k e op
  rcases p with ⟨a, b⟩|⟨a, b⟩ <;> rcases same with g|g <;> exfalso <;> omega

theorem twice_near (h : 29996 ≤ l)
    (xy : x ≤ y) (yz : y ≤ z) (close : z = x + 2)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    Linked l := by
  obtain ⟨ox, oy, oz⟩ := odd_point e
  have same : y = x ∨ y = z := by omega
  have low : 100 ≤ x := by
    by_contra! bad
    have a : z ≤ 101 := by omega
    nlinarith only [Nat.pow_le_pow_left xy 2, Nat.pow_le_pow_left yz 2,
      Nat.pow_le_pow_left a 2, h, e]
  rcases Seven.available close same e with op|op
  · obtain ⟨a, b, c, i, j, g, m, n⟩ := seven_gap low close same e op
    have k : 40 ≤ b := by
      by_contra! bad
      have u : c ≤ 99 := by omega
      nlinarith only [Nat.pow_le_pow_left i 2, Nat.pow_le_pow_left j 2,
        Nat.pow_le_pow_left u 2, n, h]
    exact twice_down_inner (by omega) g j k (Or.inl (by omega)) n
  have g : 5 * (2 * x + 6)^2 < 8 * (8 * l + 3) := by
    nlinarith only [Nat.pow_le_pow_left xy 2, Nat.pow_le_pow_left yz 2,
      e, low, Nat.mul_le_mul_right x low]
  obtain ⟨A, B, C, i, j, size, ne⟩ := Seven.large_sum (by omega) g op
  refine ⟨A, B, C, x, y, z, i, j, ne, xy, yz, e, ?_⟩
  have f := twice_ample xy (by omega) (by omega) e
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  have gap : z^2 = x^2 + 4 * x + 4 := by rw [close]; ring
  rw [if_pos f]
  split <;> omega

end Levels.Twice

/-
# Meeting the previous level

The remaining short gap has y=x+2. At a multiple of three the top
coordinate is a unit modulo three. Its residue determines a reflection
which opens the bottom gap, with four twice_exceptional offsets from 3y.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l x y z : ℕ}

theorem twice_exceptional (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (exc : (z + 2 = 3 * y ∨ z + 4 = 3 * y ∨ z + 8 = 3 * y ∨ z + 14 = 3 * y)) :
    Linked l := by
  have low : 3 * y ≤ z + 14 := by omega
  rcases Seven.exceptional g e exc with op|op
  · obtain ⟨a, b, c, i, j, k, n⟩ := Seven.scatter hy g low m e op
    exact twice_down_inner h (by omega) j k (Or.inr i) n
  have a : 5 * (y + z + 2)^2 < 8 * (8 * l + 3) := by
    have f : x^2 + 4 * y = y^2 + 4 := by rw [←g]; ring
    nlinarith only [f, e, Nat.pow_le_pow_left low 2,
      Nat.pow_le_pow_left (show y + z + 2 ≤ 4 * y + 2 by omega) 2,
      m, hy, Nat.mul_le_mul_right y hy]
  obtain ⟨u, v, w, i, j, k, n⟩ := Seven.large_sum h a op
  refine ⟨u, v, w, x, y, z, i, j, n, by omega, by omega, e, ?_⟩
  have t := Nat.pow_le_pow_left (show y ≤ z by omega) 2
  have f := Nat.pow_le_pow_left i 2
  have o := Nat.pow_le_pow_left j 2
  have diff : y^2 = x^2 + 4 * x + 4 := by rw [←g]; ring
  split <;> split <;> omega

theorem twice_reflected_left (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (k : 2 * y ≤ z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (low : z + 10 ≤ 3 * y) (a : z % 3 = 2) :
    Linked l := by
  obtain ⟨v, f⟩ : (3 : ℤ) ∣ ((x : ℤ) + (-(y : ℤ)) + z) := by omega
  have w := reflected e (Or.inl rfl) (Or.inr rfl) f.symm
  have s : (2 * v - x).natAbs^2 + (2 * v - z).natAbs^2 + (2 * v - (-(y : ℤ))).natAbs^2 = 8 * (l + 1) + 3 := by omega
  exact twice_down_inner h (by omega) (by omega) (by omega) (Or.inl (by omega)) s

theorem twice_reflected_right (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (k : 2 * y ≤ z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (low : z + 20 ≤ 3 * y) (a : z % 3 = 1) :
    Linked l := by
  obtain ⟨v, f⟩ : (3 : ℤ) ∣ ((-(x : ℤ)) + y + z) := by omega
  have w := reflected e (Or.inr rfl) (Or.inl rfl) f.symm
  have s : (2 * v - y).natAbs^2 + (2 * v - z).natAbs^2 + (2 * v - (-(x : ℤ))).natAbs^2 = 8 * (l + 1) + 3 := by omega
  exact twice_down_inner h (by omega) (by omega) (by omega) (Or.inl (by omega)) s

theorem twice_one_step (h : 1 ≤ l) (r : (l + 1) % 3 = 0)
    (hy : 147 ≤ y) (g : x + 2 = y) (k : 2 * y ≤ z) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    Linked l := by
  by_cases v : (z + 2 = 3 * y ∨ z + 4 = 3 * y ∨ z + 8 = 3 * y ∨ z + 14 = 3 * y)
  · exact twice_exceptional h hy g m e v
  have z₁ : z % 3 = 2 ∨ z % 3 = 1 := by
    have i := mod_three x
    have j := mod_three y
    have b := mod_three z
    omega
  obtain ⟨_, oy, oz⟩ := odd_point e
  rcases z₁ with z₁|z₁
  · exact twice_reflected_left h hy g k e (by omega) z₁
  exact twice_reflected_right h hy g k e (by omega) z₁

theorem twice_link (h : 29996 ≤ l) :
    Linked l := by
  by_cases u : l % 3 = 2
  · have r : (l + 1) % 3 = 0 := by omega
    obtain ⟨a, b, c, ab, bc, ac, m, e⟩ := middle_three (by omega : 300 ≤ l + 1) (by omega)
    obtain ⟨oa, ob, oc⟩ := odd_point e
    by_cases f : 8 * (l + 1) + 22 ≤ 6 * b^2
    · by_cases j : a + 4 ≤ c
      · exact twice_down_full (by omega) ab bc j f e
      exact twice_near h ab bc (by omega) e
    obtain ⟨hy, k⟩ := twice_thin (by omega) ab m e f
    by_cases g : a + 4 ≤ b
    · exact twice_down_inner (by omega) g bc (by omega) (Or.inl (by omega)) e
    by_cases i : a = b
    · subst a
      obtain ⟨A, B, C, j, p, q, t, s⟩ := twice_equal_zero hy k m e r
      exact twice_down_full (by omega) j p q t s
    exact twice_one_step (by omega) r hy (by omega) k m e
  exact twice_upwards h u

end Levels.Twice
