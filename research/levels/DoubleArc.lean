import Reduction

/-!
# Intervals at levels up to 2d + 1

The endpoint obstruction p = d forces r = 0 and the smallest
triangular number to vanish. Using index zero as well as one
then contributes exactly the two missing integers.
-/

namespace Levels.Twice

open OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands

variable {l q d : ℕ} {P : ℕ → Prop}

def Source (q d : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a b c u : ℕ,
      a.choose 2 + b.choose 2 + c.choose 2 ≤ q →
      d * (a.choose 2 + b.choose 2 + c.choose 2) +
        (a + b + c + b.choose 2 + 2 * c.choose 2) = u →
      ∀ n, u ≤ n → n + 2 ≤ u + d → P n

def Size (l H : ℕ) : Prop :=
  ∃ t : ℕ, 2 * H = t + 3 ∧ 8 * l + 3 ≤ t^2 ∧ t^2 ≤ 3 * (8 * l + 3)

theorem size {x y z H : ℕ} (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (g : 2 * H = x + y + z + 3) : Size l H :=
  ⟨x + y + z, g, lengths e⟩

theorem size_lower {H : ℕ} (h : 29995 ≤ l) (s : Size l H) : 10 ≤ H := by
  obtain ⟨t, a, b, _⟩ := s
  by_contra! e
  nlinarith only [h, b, Nat.pow_le_pow_left (show t ≤ 17 by omega) 2]

theorem compare_heights {i H F : ℕ} (h : 29995 ≤ l) (r : l ≤ i + 2)
    (s : Size l H) (v : Size i F) : 125 * H ≤ 125 * F + l := by
  obtain ⟨t, a, _, b⟩ := s
  obtain ⟨u, c, e, _⟩ := v
  have m : 30 * t ≤ l := by
    apply square_le
    nlinarith only [h, b, Nat.mul_le_mul_right l h]
  have n : 5 * t ≤ 9 * u := by
    apply square_le
    nlinarith only [h, r, b, e]
  omega

theorem height {x y z H : ℕ} (l₀ : 29995 ≤ l)
    (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (f : 2 * H = x + y + z + 3) : 65 * H ≤ l := by
  have v : 65 * (x + y + z) + 195 ≤ 2 * l := by
    by_contra! n
    have u := Nat.pow_le_pow_left (show 2 * l ≤ 65 * (x + y + z) + 195 by omega) 2
    have w : x + y + z ≤ l / 30 := by
      by_contra! b
      nlinarith only [(lengths e).2, Nat.pow_le_pow_left
        (show l ≤ 30 * (x + y + z) by omega) 2, Nat.mul_le_mul_right l l₀, l₀]
    nlinarith only [(lengths e).2, u, Nat.mul_le_mul_right l l₀, l₀,
      (show 30 * (x + y + z) ≤ l by omega)]
  omega

theorem pair {x y z : ℕ} (basis : Source q d P)
    (h : 29995 ≤ l) (hl : l ≤ q) (xy : x^2 ≤ y^2) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    ∃ H D : ℕ, 65 * H ≤ l ∧ Size l H ∧ D ≤ l ∧ x^2 + 8 * D = y^2 ∧
      (∀ n, d * l + (l + H) - D ≤ n → n + 2 ≤ d * l + (l + H) - D + d → P n) ∧
      (∀ n, d * l + (l + H) + D ≤ n → n + 2 ≤ d * l + (l + H) + D + d → P n) := by
  obtain ⟨ox, oy, oz⟩ := odd_point e
  let a := x / 2 + 1
  let b := y / 2 + 1
  let c := z / 2 + 1
  have ax : x^2 = 8 * a.choose 2 + 1 := odd_index x ox
  have by' : y^2 = 8 * b.choose 2 + 1 := odd_index y oy
  have cz : z^2 = 8 * c.choose 2 + 1 := odd_index z oz
  let D := b.choose 2 - a.choose 2
  have E : x^2 + 8 * D = y^2 := by unfold D; omega
  let H := a + b + c
  have U : 2 * H = x + y + z + 3 := by unfold H a b c; omega
  have M := height h e U
  refine ⟨H, D, M, size e U, by omega, E, ?_, ?_⟩
  · apply basis b c a _ (by omega)
    rw [show b.choose 2 + c.choose 2 + a.choose 2 = l by omega]
    unfold H
    omega
  apply basis a c b _ (by omega)
  rw [show a.choose 2 + c.choose 2 + b.choose 2 = l by omega]
  unfold H
  omega

theorem twice_sides {u p r b : ℕ}
    (h : 29996 ≤ l) (fit : l ≤ 2 * d + 1)
    (lb : l ≤ u) (hp : p + r ≤ l) (hb : 2 * p + r ≤ l) (e : l + p = 3 * b + r)
    (extra : p = d → r = 0 → P (u - 1) ∧ P (u + p - 1))
    (ap : ∀ n, u - p ≤ n → n + 2 ≤ u - p + d → P n)
    (bp : ∀ n, u + p ≤ n → n + 2 ≤ u + p + d → P n)
    (ar : ∀ n, u - r ≤ n → n + 2 ≤ u - r + d → P n)
    (br : ∀ n, u + r ≤ n → n + 2 ≤ u + r + d → P n)
    (atop : ∀ n, u - (p + r) ≤ n → n + 2 ≤ u - (p + r) + d → P n)
    (btop : ∀ n, u + (p + r) ≤ n → n + 2 ≤ u + (p + r) + d → P n) :
    let V := if l + 2 ≤ 6 * b then p + r else p
    (∀ n, u - V ≤ n → n + 2 ≤ u - min p r + d → P n) ∧
    (∀ n, u + min p r ≤ n → n + 2 ≤ u + V + d → P n) := by
  dsimp only
  split
  · rcases le_total p r with i|i
    · rw [min_eq_left i]
      exact ⟨join (join atop ar (by omega)) ap (by omega), join (join bp br (by omega)) btop (by omega)⟩
    rw [min_eq_right i]
    by_cases actual : p = d ∧ r = 0
    · obtain ⟨v, w⟩ := extra actual.1 actual.2
      constructor
      · intro n lo hi
        by_cases small : n < u - 1
        · exact ap n (by omega) (by omega)
        by_cases center : n = u - 1
        · rwa [center]
        exact ar n (by omega) hi
      intro n lo hi
      by_cases small : n < u + p - 1
      · exact br n lo (by omega)
      by_cases center : n = u + p - 1
      · rwa [center]
      exact bp n (by omega) (by omega)
    exact ⟨join (join atop ap (by omega)) ar (by omega), join (join br bp (by omega)) btop (by omega)⟩
  rw [min_eq_left (show p ≤ r by omega)]
  exact ⟨ap, bp⟩

theorem twice_arcs (basis : Source q d P)
    {x y z : ℕ} (h : 29996 ≤ l) (hl : l ≤ q) (fit : l ≤ 2 * d + 1)
    (xy : x ≤ y) (yz : y ≤ z) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    ∃ H k R : ℕ,
      2 * H = x + y + z + 3 ∧ 65 * H ≤ l ∧ Size l H ∧
      3 * k ≤ l ∧ R ≤ l ∧ x^2 + 8 * k ≤ y^2 ∧ y^2 + 8 * k ≤ z^2 ∧
      x^2 + 8 * R = (if 8 * l + 22 ≤ 6 * y^2 then z^2 else y^2) ∧
      (∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + (l + H) - k + d → P n) ∧
      (∀ n, d * l + (l + H) + k ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n) := by
  obtain ⟨ox, oy, oz⟩ := odd_point e
  let a := x / 2 + 1
  let b := y / 2 + 1
  let c := z / 2 + 1
  have ax : x^2 = 8 * a.choose 2 + 1 := odd_index x ox
  have by' : y^2 = 8 * b.choose 2 + 1 := odd_index y oy
  have cz : z^2 = 8 * c.choose 2 + 1 := odd_index z oz
  let p := b.choose 2 - a.choose 2
  let r := c.choose 2 - b.choose 2
  have i := Nat.choose_le_choose 2 (show a ≤ b by unfold a b; omega)
  have j := Nat.choose_le_choose 2 (show b ≤ c by unfold b c; omega)
  have hp : a.choose 2 + p = b.choose 2 := by unfold p; omega
  have hr : b.choose 2 + r = c.choose 2 := by unfold r; omega
  have total : a.choose 2 + b.choose 2 + c.choose 2 = l := by omega
  let H := a + b + c
  let u := d * l + (l + H)
  have f (i j k v : ℕ) (g : i.choose 2 + j.choose 2 + k.choose 2 = l)
      (w : d * l + (i + j + k + j.choose 2 + 2 * k.choose 2) = v) :
      ∀ n, v ≤ n → n + 2 ≤ v + d → P n :=
    basis i j k v (by omega) (by rwa [g])
  have A : 2 * H = x + y + z + 3 := by unfold H a b c; omega
  have B := height (by omega) e A
  let V := if l + 2 ≤ 6 * b.choose 2 then p + r else p
  have C : x^2 + 8 * V = (if 8 * l + 22 ≤ 6 * y^2 then z^2 else y^2) := by
    unfold V
    split <;> split <;> omega
  refine ⟨H, min p r, V, A, B, size e A, by omega, by unfold V; split <;> omega, by omega, by omega, C, ?_⟩
  change (∀ n, u - V ≤ n → n + 2 ≤ u - min p r + d → P n) ∧
      (∀ n, u + min p r ≤ n → n + 2 ≤ u + V + d → P n)
  have extra (m : p = d) (n : r = 0) : P (u - 1) ∧ P (u + p - 1) := by
    have g : a.choose 2 = 0 := by omega
    have low : x^2 ≤ 1^2 := by omega
    have h₀ := square_le low
    have a₀ : a = 1 := by unfold a; omega
    have zero : Nat.choose 0 2 = 0 := by decide
    constructor
    · exact f c 0 b _ (by omega) (by unfold u H; omega) _ le_rfl (by omega)
    exact f 0 c b _ (by omega) (by unfold u H; omega) _ le_rfl (by omega)
  exact twice_sides (u := u) (p := p) (r := r) (b := b.choose 2) h fit (by unfold u; omega) (by omega) (by omega) (by omega) extra
    (f b c a _ (by omega) (by unfold u H; omega))
    (f a c b _ (by omega) (by unfold u H; omega))
    (f c a b _ (by omega) (by unfold u H; omega))
    (f b a c _ (by omega) (by unfold u H; omega))
    (f c b a _ (by omega) (by unfold u H; omega))
    (f a b c _ (by omega) (by unfold u H; omega))

end Levels.Twice
