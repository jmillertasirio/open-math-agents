import Scales

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- Odd integers have odd cube roots after rescaling by any odd unit,
modulo every positive power of two. Lift one bit at a time. -/
lemma odd_cube {c z : ℤ} (hc : Odd c) (hz : Odd z) (k : ℕ) :
    ∃ u : ℤ, Odd u ∧ c * u ^ 3 ≡ z [ZMOD (2 : ℤ) ^ (k + 1)] := by
  induction k with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    simp only [one_pow, mul_one, zero_add, pow_one]
    exact (Int.odd_iff.mp hc).trans (Int.odd_iff.mp hz).symm
  | succ k ih =>
    obtain ⟨u, hu, co⟩ := ih
    let m := (2 : ℤ) ^ (k + 1)
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp co
    change z - c * u ^ 3 = m * d at hd
    have em : Even m := by
      unfold m
      rw [pow_succ]
      exact even_two.mul_left _
    rw [pow_succ _ (k + 1)]
    by_cases ed : Even d
    · obtain ⟨x, ex⟩ := ed
      exact ⟨u, hu, Int.modEq_iff_dvd.mpr ⟨x, by rw [hd, ex]; unfold m; ring⟩⟩
    have od : Odd d := Int.not_even_iff_odd.mp ed
    have odd : Odd (c * (3 * u ^ 2 + 3 * u * m + m ^ 2)) := by
      apply hc.mul
      have op : Odd (3 * u ^ 2) := (show Odd (3 : ℤ) by decide).mul hu.pow
      exact (op.add_even (em.mul_left _)).add_even (em.pow_of_ne_zero (by decide))
    refine ⟨u + m, hu.add_even em, Int.modEq_iff_dvd.mpr ?_⟩
    obtain ⟨x, hx⟩ := od.sub_odd odd
    change m * 2 ∣ z - c * (u + m) ^ 3
    refine ⟨x, ?_⟩
    linear_combination hd + m * hx

lemma odd_coprime {x : ℤ} (hx : Odd x) (n : ℕ) : IsCoprime x ((2 : ℤ) ^ n) := by
  have h : IsCoprime x (2 : ℤ) := by
    obtain ⟨k, e⟩ := hx
    exact ⟨1, -k, by rw [e]; ring⟩
  exact h.pow_right

/-- A solution in an interval of length m. -/
lemma move_residue (x y : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ r, y ≤ r ∧ r < y + m ∧ r ≡ x [ZMOD m] := by
  have le := Int.emod_nonneg (x-y) hm.ne'
  have lt := Int.emod_lt_of_pos (x-y) hm
  refine ⟨y + (x-y) % m, by omega, by omega, Int.modEq_iff_dvd.mpr ⟨(x-y) / m, ?_⟩⟩
  linear_combination -(Int.mul_ediv_add_emod (x-y) m)

lemma choose_center {k : ℕ} (hk : 0 < k) {A z : ℤ} (hA : Odd A) (hz : Odd z)
    {D : ℤ} (e : D = 2 ^ k) (W : ℤ) :
    ∃ r : ℤ, 2 * W ≤ r ∧ r < 2 * W + D ∧ Odd r ∧
      3 * A * r^3 ≡ z [ZMOD D] := by
  obtain ⟨u, hu, co⟩ := odd_cube ((show Odd (3 : ℤ) by decide).mul hA) hz (k - 1)
  rw [show k - 1 + 1 = k by omega, ← e] at co
  have pos : 0 < D := by rw [e]; positivity
  obtain ⟨r, lo, hi, rr⟩ := move_residue u (2 * W) (by positivity : 0 < D)
  have d : (2 : ℤ) ∣ D := by
    rw [e]
    exact dvd_pow_self _ (by omega)
  have od : Odd r := Int.odd_iff.mpr ((rr.of_dvd d).trans
    (show u ≡ 1 [ZMOD 2] from Int.odd_iff.mp hu))
  exact ⟨r, lo, hi, od, ((rr.pow 3).mul_left _).trans co⟩

lemma solve_congruence {u m : ℤ} (h : IsCoprime u m) (y : ℤ) :
    ∃ v : ℤ, u * v ≡ y [ZMOD m] := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨a * y, Int.modEq_iff_dvd.mpr ⟨b * y, ?_⟩⟩
  linear_combination -y * e

end Split

end PracticalOrbit
