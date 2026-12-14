import Reduction

/-!
# Joining levels near twice the order

The outer displacement is available if the middle triangular
number B satisfies 6B ≥ l + 2. Otherwise the largest odd
coordinate is at least twice the middle one. In that case
the two smallest coordinates sometimes suffice on their own.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l x y z a b c : ℕ}

def Linked (l : ℕ) : Prop :=
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 22 ≤ 6 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 22 ≤ 6 * b^2 then c^2 else b^2)

theorem reach_long (h : 29996 ≤ l)
    (xy : x ≤ y) (yz : y ≤ z) (gap : x < z)
    (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (n : a^2 + b^2 + c^2 = 8 * (l + 1) + 3) :
    x^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) + z^2 := by
  obtain ⟨ox, _, oz⟩ := odd_point e
  have i := Nat.pow_le_pow_left xy 2
  have j := Nat.pow_le_pow_left yz 2
  have k : 16 ≤ z := by
    by_contra! bad
    nlinarith only [h, e, i, j, Nat.pow_le_pow_left bad.le 2]
  have v : a + b + c ≤ 3 * z := by
    by_contra! bad
    nlinarith only [i, j, k, e, (lengths n).2,
      Nat.pow_le_pow_left (show 3 * z + 1 ≤ a + b + c by omega) 2]
  have d : x^2 + 16 * z ≤ z^2 + 16 * x := by
    zify at gap k ⊢
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (z : ℤ) - x by omega)
      (show (0 : ℤ) ≤ (z : ℤ) + x - 16 by omega)]
  omega

theorem return_long (h : 29996 ≤ l)
    (xy : x ≤ y) (yz : y ≤ z) (gap : x + 4 ≤ z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3)
    (n : a^2 + b^2 + c^2 = 8 * l + 3) :
    x^2 + 4 * (x + y + z + 4) ≤ 4 * (a + b + c) + z^2 := by
  have v : x + 8 ≤ a + b + c := by
    apply square_le
    by_cases small : x ≤ 20
    · nlinarith only [(lengths n).1, h, Nat.pow_le_pow_left small 2, small]
    have k : 20 ≤ x := by omega
    nlinarith only [(lengths n).1, e, Nat.pow_le_pow_left xy 2,
      Nat.pow_le_pow_left yz 2, Nat.mul_le_mul_right x k, k]
  have d : x^2 + 8 * z ≤ z^2 + 16 := by
    zify at gap ⊢
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (z : ℤ) - x - 4 by omega)
      (show (0 : ℤ) ≤ (z : ℤ) + x - 4 by omega)]
  omega

theorem twice_up_full (h : 29996 ≤ l) (xy : x ≤ y) (yz : y ≤ z) (g : x < z)
    (full : 8 * l + 22 ≤ 6 * y^2) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    Linked l := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l + 1)
  refine ⟨x, y, z, a, b, c, xy, yz, e, i, j, n, ?_⟩
  have t := reach_long h xy yz g e n
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  rw [if_pos full]
  split <;> omega

theorem twice_down_full (h : 29996 ≤ l) (xy : x ≤ y) (yz : y ≤ z) (g : x + 4 ≤ z)
    (full : 8 * (l + 1) + 22 ≤ 6 * y^2) (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    Linked l := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l)
  refine ⟨a, b, c, x, y, z, i, j, n, xy, yz, e, ?_⟩
  have t := return_long h xy yz g e n
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  rw [if_pos full]
  split <;> omega

theorem bottom_gap (g : x + 4 ≤ y) (hy : 100 ≤ y) (m : z ≤ 4 * y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (n : a^2 + b^2 + c^2 = 8 * (l + 1) + 3) :
    x^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) + y^2 := by
  have k : a + b + c + 12 ≤ 4 * y + z := by
    have i := Nat.pow_le_pow_left (show x ≤ y by omega) 2
    have j := Nat.mul_le_mul_right z m
    by_contra! bad
    zify at bad
    have t : (4 * (y : ℤ) + z - 12)^2 ≤ ((a : ℤ) + b + c)^2 := by
      apply pow_le_pow_left₀ (by omega) (by omega)
    zify at i j m hy e
    have u := (lengths n).2
    zify at u
    nlinarith only [u, t, i, j, m, hy, e, mul_le_mul_of_nonneg_right hy
      (by positivity : (0 : ℤ) ≤ y)]
  have f : x^2 + 12 * y ≤ y^2 + 4 * x + 32 := by
    zify at g hy ⊢
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (y : ℤ) - x - 4 by omega)
      (show (0 : ℤ) ≤ (y : ℤ) + x - 8 by omega)]
  omega

theorem twice_up_inner (g : x + 2 ≤ y) (yz : y ≤ z) (hy : 120 ≤ y)
    (m : 3 * z ≤ 10 * y ∨ (x + 4 ≤ y ∧ z ≤ 4 * y)) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    Linked l := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l + 1)
  refine ⟨x, y, z, a, b, c, by omega, yz, e, i, j, n, ?_⟩
  have t : x^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) + y^2 := by
    rcases m with m|⟨f, m⟩
    · exact reach_inner g hy m e n
    exact bottom_gap f (by omega) m e n
  have u := Nat.pow_le_pow_left yz 2
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  split <;> split <;> omega

theorem twice_down_inner (h : 1 ≤ l) (g : x + 4 ≤ y) (yz : y ≤ z) (hy : 40 ≤ y)
    (m : z ≤ 4 * y ∨ x + 6 ≤ y) (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    Linked l := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial h
  refine ⟨a, b, c, x, y, z, i, j, n, by omega, yz, e, ?_⟩
  have t := return_inner g hy m e n
  have u := Nat.pow_le_pow_left yz 2
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  split <;> split <;> omega

theorem twice_ample {x y z : ℕ} (xy : x ≤ y) (m : z ≤ 2 * y) (hy : 10 ≤ y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) : 8 * l + 22 ≤ 6 * y^2 := by
  have odd := (odd_point e).2.2
  by_cases low : z ≤ 10
  · nlinarith only [hy, e, Nat.pow_le_pow_left hy 2, Nat.pow_le_pow_left xy 2,
      Nat.pow_le_pow_left low 2]
  nlinarith only [e, Nat.pow_le_pow_left xy 2, low,
    Nat.pow_le_pow_left (show z + 1 ≤ 2 * y by omega) 2]

theorem twice_thin (h : 29996 ≤ l) (xy : x ≤ y) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) (fail : ¬8 * l + 22 ≤ 6 * y^2) :
    147 ≤ y ∧ 2 * y ≤ z := by
  have i := Nat.pow_le_pow_left xy 2
  have j := Nat.pow_le_pow_left m 2
  have k : 147 ≤ y := by
    by_contra! n
    nlinarith only [h, i, j, e, Nat.pow_le_pow_left (show y ≤ 146 by omega) 2]
  refine ⟨k, ?_⟩
  by_contra! n
  exact fail (twice_ample xy n.le (by omega) e)

theorem twice_equal_zero (h : 147 ≤ y) (k : 2 * y ≤ z) (m : z ≤ 3 * y)
    (e : y^2 + y^2 + z^2 = 8 * l + 3) (r : l % 3 = 0) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a + 4 ≤ c ∧ 8 * l + 22 ≤ 6 * b^2 ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
  have hz : ∃ u : ℤ, (u = y ∨ u = -(y : ℤ)) ∧ (u + u + z) % 3 = 0 := by
    by_cases q : ((y : ℤ) + y + z) % 3 = 0
    · exact ⟨y, Or.inl rfl, q⟩
    have i := mod_three y
    have j := mod_three z
    exact ⟨-(y : ℤ), Or.inr rfl, by omega⟩
  obtain ⟨u, p, t⟩ := hz
  obtain ⟨v, f⟩ := Int.dvd_iff_emod_eq_zero.mpr t
  have s := reflected e p p f.symm
  clear t r e
  rcases p with rfl|rfl
  · have n : (2 * v - z).natAbs^2 + (2 * v - y).natAbs^2 + (2 * v - y).natAbs^2 = 8 * l + 3 := by omega
    refine ⟨_, _, _, ?_, le_rfl, ?_, ?_, n⟩
    · omega
    · omega
    exact twice_ample (by omega) (by omega) (by omega) n
  refine ⟨_, _, _, le_rfl, ?_, ?_, ?_, s⟩
  · omega
  · omega
  exact twice_ample le_rfl (by omega) (by omega) s

theorem twice_equal_one (ht : 29996 ≤ l) (k : 2 * y ≤ z) (m : z < 3 * y)
    (e : y^2 + y^2 + z^2 = 8 * l + 3) (r : l % 3 = 1) :
    Linked l := by
  have f : z % 3 = 0 := by
    have i := mod_three y
    have j := mod_three z
    omega
  have d : 3 * ((z : ℤ)/3) = (y : ℤ) + (-(y : ℤ)) + z := by omega
  have w := reflected e (Or.inl rfl) (Or.inr rfl) d
  obtain ⟨_, oy, oz⟩ := odd_point e
  let v : ℤ := (z : ℤ)/3
  have s : (2 * v - y).natAbs^2 + (2 * v - z).natAbs^2 + (2 * v - (-(y : ℤ))).natAbs^2 = 8 * l + 3 := by
    dsimp only [v]
    omega
  dsimp only [v] at s
  have hz : 360 ≤ z := by
    by_contra! low
    nlinarith only [e, ht, Nat.pow_le_pow_left low.le 2,
      Nat.pow_le_pow_left (show y ≤ 179 by omega) 2]
  exact twice_up_inner (by omega) (by omega) (by omega) (by omega) s

theorem twice_upwards (h : 29996 ≤ l) (r : l % 3 ≠ 2) :
    Linked l := by
  obtain ⟨x, y, z, xy, yz, g, m, e, w⟩ := solid (by omega) r
  by_cases a : 8 * l + 22 ≤ 6 * y^2
  · exact twice_up_full (by omega) xy yz g a e
  obtain ⟨hy, k⟩ := twice_thin h xy m e a
  by_cases q : x = y
  · subst x
    by_cases b : l % 3 = 0
    · obtain ⟨A, B, C, i, j, f, n, s⟩ := twice_equal_zero hy k m e b
      exact twice_up_full (by omega) i j (by omega) n s
    exact twice_equal_one h k (by have := w rfl; omega) e (by omega)
  obtain ⟨ox, oy, _⟩ := odd_point e
  exact twice_up_inner (by omega) yz (by omega) (by omega) e

end Levels.Twice
