import Dyadic

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- The exact inverse of a linear progression modulo the cube of the stride
is quadratic. The center was chosen to make the last coefficient small. -/
lemma inverse_progression {A z r D c : ℤ}
    (ha : IsCoprime A D) (hr : IsCoprime r D)
    (hc : c * A * r^3 ≡ z [ZMOD D]) :
    ∃ α β : ℤ, ∀ t : ℤ,
      A * (r + D * t) * (α + D * β * t + c * D^2 * t^2) ≡ z [ZMOD D^3] := by
  obtain ⟨α, hα⟩ := solve_congruence (m := D^3) (ha.mul_left hr).pow_right z
  obtain ⟨β, hβ⟩ := solve_congruence (m := D^2) hr.pow_right (-α)
  obtain ⟨u, eu⟩ := Int.modEq_iff_dvd.mp hc
  obtain ⟨v, ev⟩ := Int.modEq_iff_dvd.mp hα
  obtain ⟨w, ew⟩ := Int.modEq_iff_dvd.mp hβ
  have last : D ∣ c * r + β := by
    apply ((ha.mul_left hr).mul_left hr).symm.dvd_of_dvd_mul_left
    refine ⟨-u + D^2 * v - A * r * D * w, ?_⟩
    linear_combination -eu + ev - A * r * ew
  obtain ⟨y, ey⟩ := last
  refine ⟨α, β, fun t => Int.modEq_iff_dvd.mpr ⟨v + A * t * w - A * t^2 * y - c * A * t^3, ?_⟩⟩
  linear_combination ev + A * D * t * ew - A * D^2 * t^2 * ey

/-- Divide a complete system of residues into K consecutive intervals of
length L. Permit a signed step to make the new coefficient nonnegative. -/
lemma small_slope {K L : ℤ} (hp : 0 < K) (hl : 0 < L) (c : ℤ) :
    ∃ d e : ℤ, d ≠ 0 ∧ |d| ≤ K ∧ 0 ≤ e ∧ e < L ∧ e ≡ c * d [ZMOD K * L] := by
  let b := K * L
  have hb : 0 < b := mul_pos hp hl
  let f : ℤ → ℤ := fun i => (c * i % b) / L
  have map : Set.MapsTo f ↑(Finset.Icc 0 K) ↑(Finset.Ico 0 K) := by
    intro i _
    apply Finset.mem_Ico.mpr
    exact ⟨(Int.le_ediv_iff_mul_le hl).mpr (by simpa using Int.emod_nonneg (c*i) hb.ne'),
      (Int.ediv_lt_iff_lt_mul hl).mpr (Int.emod_lt_of_pos _ hb)⟩
  have card : (Finset.Ico 0 K).card < (Finset.Icc 0 K).card := by
    rw [Int.card_Ico, Int.card_Icc]
    omega
  obtain ⟨x, hx, y, hy, ne, eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  obtain ⟨x0, xk⟩ := Finset.mem_Icc.mp hx
  obtain ⟨y0, yk⟩ := Finset.mem_Icc.mp hy
  have X : c*x % b ≡ c*x [ZMOD b] := Int.emod_emod _ _
  have Y : c*y % b ≡ c*y [ZMOD b] := Int.emod_emod _ _
  have close : |c*x % b - c*y % b| < L := by
    have ex := Int.mul_ediv_add_emod (c*x % b) L
    have ey := Int.mul_ediv_add_emod (c*y % b) L
    change (c * x % b) / L = (c * y % b) / L at eq
    rw [eq] at ex
    have a := Int.emod_nonneg (c*x % b) hl.ne'
    have b₁ := Int.emod_lt_of_pos (c*x % b) hl
    have c₁ := Int.emod_nonneg (c*y % b) hl.ne'
    have d := Int.emod_lt_of_pos (c*y % b) hl
    rw [abs_lt]
    omega
  rw [abs_lt] at close
  rcases le_total (c*y % b) (c*x % b) with h | h
  · refine ⟨x-y, c*x % b - c*y % b, by omega, abs_le.mpr (by omega), by omega, by omega, ?_⟩
    rw [mul_sub]
    exact X.sub Y
  refine ⟨y-x, c*y % b - c*x % b, by omega, abs_le.mpr (by omega), by omega, by omega, ?_⟩
  rw [mul_sub]
  exact Y.sub X

/-- A short step chosen by the pigeonhole principle gives exact solutions
whose first and second differences are both controlled. -/
theorem quadratic_path {t : ℕ} (ht : 0 < t) {D K A z : ℤ}
    (hD : D = 2 ^ t) (hK : 0 < K) (dv : K ∣ D) (ha : Odd A) (hz : Odd z) (W : ℤ) :
    ∃ r d b e : ℤ, 2*W ≤ r ∧ r < 2*W + D ∧
      d ≠ 0 ∧ |d| ≤ K ∧ -(D^3) ≤ b ∧ b ≤ 0 ∧ 0 ≤ e ∧ K*e < D^3 ∧
      ∀ i : ℤ, A * (r + D * d * i) * (b + e * i + 3 * D^2 * (d*i)^2)
        ≡ z [ZMOD D^3] := by
  have pos : 0 < D := by rw [hD]; positivity
  obtain ⟨r, lo, hi, hr, co⟩ := choose_center ht ha hz hD W (show Odd (3 : ℤ) by decide)
  have ca : IsCoprime A D := by rw [hD]; exact odd_coprime ha _
  have cr : IsCoprime r D := by rw [hD]; exact odd_coprime hr _
  obtain ⟨α, β, congr⟩ := inverse_progression ca cr co
  obtain ⟨b, h₁, h₂, cb⟩ := move_residue α (-(D^3)) (by positivity : 0 < D^3)
  obtain ⟨L, eq⟩ := dv.trans (dvd_pow_self D (by decide : 3 ≠ 0))
  have hl : 0 < L := pos_of_mul_pos_right (eq ▸ (by positivity : 0 < D^3)) hK.le
  obtain ⟨d, e, nd, hd, he, el, ce⟩ := small_slope hK hl (D * β)
  rw [← eq] at ce
  refine ⟨r, d, b, e, lo, hi, nd, hd, h₁, by omega, he, ?_, ?_⟩
  · rw [eq]
    exact mul_lt_mul_of_pos_left el hK
  intro i
  have f := congr (d*i)
  rw [← mul_assoc D d i] at f
  have h := (cb.add (ce.mul_right i)).add_right (3 * D^2 * (d*i)^2)
  rw [mul_assoc (D * β) d i] at h
  exact (h.mul_left _).trans f

end Split

end PracticalOrbit
