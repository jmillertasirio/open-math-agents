import Pair

open OMA.S_oeis_a198472

namespace PracticalOrbit

/-- At a midpoint z, choose the closest representative of a residue class
of possible second coordinates. -/
theorem balanced {A B z : ℕ} (hA : 1 < A) (hB : 1 < B)
    (ra : Ready (2 * A)) (rb : Ready (2 * B)) (co : B.Coprime A)
    (small : A * B < z)
    (left : z + A * B ≤ 8 * (A * A)) (right : z + A * B ≤ 8 * (B * B)) :
    ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧ x + y = 2 * z ∧
      x ≤ z + A * B ∧ y ≤ z + A * B := by
  let t := (z - A * B) / (2 * B)
  have bot : 2 * B * t ≤ z - A * B := Nat.mul_div_le _ _
  have top : z - A * B < 2 * B * t + 2 * B := by
    have h := Nat.mod_add_div (z - A * B) (2 * B)
    have := Nat.mod_lt (z - A * B) (by omega : 0 < 2 * B)
    unfold t
    omega
  rw [mul_assoc] at bot top
  obtain ⟨w, hw, wa, hwz⟩ := residue hA co (z - B * t)
  let v := t + w
  have hv : 0 < v := lt_of_lt_of_le hw (Nat.le_add_left _ _)
  have hvz : B * v ≡ z [MOD A] := by
    have h := hwz.add_left (B * t)
    rw [Nat.add_sub_of_le (show B * t ≤ z by omega), ← Nat.left_distrib] at h
    exact h
  have lower : z ≤ 2 * (B * v) + A * B := by
    have := Nat.le_mul_of_pos_right B hw
    unfold v
    rw [mul_add]
    omega
  have upper : 2 * (B * v) ≤ z + A * B := by
    have := Nat.mul_le_mul_left B wa
    unfold v
    rw [mul_add]
    rw [mul_comm B A] at this
    omega
  have bv : B * v < z := by omega
  obtain ⟨u, eu⟩ := (Nat.modEq_iff_dvd' bv.le).mp hvz
  have sum : A * u + B * v = z := by omega
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at sum; omega
  have leu : u ≤ 2 * (2 * A) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [show A * (2 * (2 * A)) = 4 * (A * A) by ring]
    omega
  have lev : v ≤ 2 * (2 * B) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B)
    rw [show B * (2 * (2 * B)) = 4 * (B * B) by ring]
    omega
  refine ⟨2 * A * u, 2 * B * v, ready_iff.mp (ra.mul hu leu), ready_iff.mp (rb.mul hv lev), ?_⟩
  rw [mul_assoc, mul_assoc 2 B]
  omega

theorem q_comp {x y n : ℕ} (px : IsPractical x) (py : IsPractical y)
    (eq : x + y = 2 * (n + 1)) :
    n < q n ∧ q n ≤ max x y ∧ IsPractical (q n) ∧ IsPractical (2 * (n + 1) - q n) := by
  let S := {k | n < k ∧ k < 2 * (n + 1) ∧ IsPractical k ∧ IsPractical (2 * (n + 1) - k)}
  have xp := px.1
  have yp := py.1
  have ms : max x y ∈ S := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact ⟨by omega, by omega, py, by rwa [show 2 * (n + 1) - y = x by omega]⟩
    rw [max_eq_left h]
    exact ⟨by omega, by omega, px, by rwa [show 2 * (n + 1) - x = y by omega]⟩
  have good : q n ∈ S := Nat.sInf_mem ⟨_, ms⟩
  exact ⟨good.1, Nat.sInf_le ms, good.2.2⟩

lemma q_ready {n : ℕ} (hn : 4 ≤ n) :
    n < q n ∧ q n < 2 * n ∧ IsPractical (q n) ∧ IsPractical (2 * (n + 1) - q n) := by
  have h : ∃ x y, 4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * (n + 1) := by
    by_cases e : n = 4
    · exact ⟨4, 6, by decide, by decide, ready_iff.mp (ready_two_pow 2),
        ready_iff.mp (ready_three_pow 1), by omega⟩
    exact pair (by omega)
  obtain ⟨x, y, hx, hy, px, py, eq⟩ := h
  obtain ⟨lt, le, ps⟩ := q_comp px py eq
  exact ⟨lt, by omega, ps⟩

theorem q_close {A B n : ℕ} (hA : 1 < A) (hB : 1 < B)
    (ra : Ready (2 * A)) (rb : Ready (2 * B)) (co : B.Coprime A)
    (lo : 3 * (A * B) + 3 ≤ n) (left : n + 1 + A * B ≤ 8 * (A * A))
    (right : n + 1 + A * B ≤ 8 * (B * B)) : 3 * q n ≤ 4 * n := by
  obtain ⟨x, y, px, py, eq, hx, hy⟩ := balanced hA hB ra rb co (by omega) left right
  obtain ⟨_, le, _⟩ := q_comp px py eq
  omega

end PracticalOrbit
