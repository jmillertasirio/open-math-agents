import OMAReductions.R_OeisA160324_conjecture4_R1
import Mathlib

-- Reduction OeisA160324.conjecture4.R1.H2.R2
-- Credit: @jmillertasirio

/-!
Three consecutive polygonal orders up to a quadratic bound

Set d = m − 1, n = dq + t with t < d. For q ≥ 30000 prove the target
unconditionally for 2q ≤ 3d + 7. This includes 2n + 6 ≤ 3m² + 2m.
The first remaining question is a wholly finite initial range. The
second is an equivalent band on odd points of the spheres of norm
8(q−j)+3, in the complementary unbounded range. Both the upper and
lower restrictions on j are necessary, as shown in Bands.to_band.

The triangular levels come from @yuka30240's parent reduction.
PR 276776 for a descendant treats d ≥ q−2 assuming Gauss. Here the
three-square theorem is proved, and additional rotations and an
extra representation at the center extend the quadratic range.

Read Bands.sharp and Bands.crossing for the interval argument,
Bands.link for the geometry, and Bands.from_band for the final change
of variables. On a level, the six permutations give three pairs of
intervals. When the two central ones fail to meet, a second triple
joins them on the lower level. The upper level then needs only its
left component. Choosing the two triples together at adjacent levels
allows moves at 3 and 7 to resolve the short gaps.

The Legendre argument below is adapted from the merged proof
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a377224.R2.H1.lean
by @yongukpark, building on the work of @JamesSlash and @amurthy04.
-/

namespace OMA.R_OeisA160324_conjecture4_R1_H2_R2

open OeisA160324

/-- The bounded calculation. All orders and all indices are bounded as well. -/
def H1 : Prop := ∀ q : ℕ, q < 30000 → ∀ d : Fin (3 * q), 3 ≤ d.val → ∀ t : Fin d.val,
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d.val + 2) x.val + polygonalNumber (d.val + 3) y.val +
        polygonalNumber (d.val + 4) z.val
      s ≤ d.val * q + t.val ∧ d.val * q + t.val ≤ s + (d.val - 2)

/-- An odd-sphere band for orders below the quadratic range. Parity follows from the norm. -/
def H2 : Prop := ∀ q d t : ℕ, 30000 ≤ q → 3 ≤ d → 3 * d + 7 < 2 * q → t < d →
    ∃ j : ℕ,
      2 * (q - j) ≤ (d * j + t)^2 ∧
      j * (d + 2) ≤ 2 * q + 3 * Nat.sqrt (2 * q) + d + 1 ∧
      ∃ a b c : ℤ, -1 ≤ a ∧ -1 ≤ b ∧ -1 ≤ c ∧
        a^2 + b^2 + c^2 + 8 * (j : ℤ) = 8 * (q : ℤ) + 3 ∧
        let w := b^2 + 2 * c^2 + 4 * (a + b + c) + 9
        w ≤ 8 * ((d * j + t : ℕ) : ℤ) ∧
        8 * ((d * j + t : ℕ) : ℤ) + 16 ≤ w + 8 * (d : ℤ)

open MeasureTheory

namespace Bands.Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) →
      (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩

lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev

lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

end Bands.Legendre

/-
Leaving the diagonal

For odd k > 1 a representation of 3k² by three squares can be chosen
off the diagonal. Rotate (±1,1,1) by a quaternion of norm a prime
dividing k. One of the two signs works, since the half difference of
the first coordinates has absolute value strictly between 0 and p.
-/

namespace Bands

theorem split_four (p : ℕ) (h : p.Prime) :
    ∃ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = p ∧ 0 < a^2 + b^2 ∧ 0 < c^2 + d^2 := by
  have ns (n : ℕ) : n^2 ≠ p := by
    intro e
    have t := h.two_le
    rcases h.eq_one_or_self_of_dvd n (by rw [←e, sq]; exact dvd_mul_right _ _) with rfl|rfl
    · simp at e
      omega
    nlinarith
  obtain ⟨a, b, c, d, r⟩ := Nat.sum_four_squares p
  have sq4 : (a : ℤ)^2 + b^2 + c^2 + d^2 = (p : ℤ) := by exact_mod_cast r
  have t := ns a
  have u := ns b
  have v := ns c
  have w := ns d
  have first : (0 < a^2 + b^2 ∧ 0 < c^2 + d^2) ∨ (0 < a^2 + c^2 ∧ 0 < b^2 + d^2) := by omega
  rcases first with ⟨e, f⟩|⟨e, f⟩
  · exact ⟨a, b, c, d, sq4, by exact_mod_cast e, by exact_mod_cast f⟩
  exact ⟨a, c, b, d, by linarith only [sq4], by exact_mod_cast e, by exact_mod_cast f⟩

theorem prime_point (p : ℕ) (hp : p.Prime) (oddp : p % 2 = 1) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = 3 * (p : ℤ)^2 ∧ x^2 ≠ (p : ℤ)^2 := by
  obtain ⟨a, b, c, d, r, ab, cd⟩ := split_four p hp
  let k := a^2 + b^2 - c^2 - d^2
  let f (s : ℤ) := k * s + 2 * (b * c - a * d) + 2 * (b * d + a * c)
  let g (s : ℤ) := 2 * (b * c + a * d) * s + (a^2 - b^2 + c^2 - d^2) + 2 * (c * d - a * b)
  let j (s : ℤ) := 2 * (b * d - a * c) * s + 2 * (c * d + a * b) + (a^2 - b^2 - c^2 + d^2)
  have identity (s : ℤ) : (f s)^2 + (g s)^2 + (j s)^2 = (s^2 + 2) * (p : ℤ)^2 := by
    rw [←r]
    unfold f g j k
    ring
  by_cases F : (f 1)^2 = (p : ℤ)^2
  · refine ⟨f (-1), g (-1), j (-1), by simpa using identity (-1), ?_⟩
    intro G
    have diff : f 1 - f (-1) = 2 * (a^2 + b^2 - c^2 - d^2) := by unfold f k; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp F with F|F <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp G with G|G <;> omega
  exact ⟨f 1, g 1, j 1, by simpa using identity 1, F⟩

theorem off_diagonal (k : ℕ) (hk : 1 < k) (oddK : k % 2 = 1) :
    ∃ x y z : ℕ, x^2 + y^2 + z^2 = 3 * k^2 ∧ x^2 ≠ k^2 := by
  obtain ⟨p, hp, v, rfl⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have oddp : p % 2 = 1 := by
    rw [Nat.mul_mod] at oddK
    by_contra h
    rw [show p % 2 = 0 by omega, zero_mul] at oddK
    contradiction
  have pos : v ≠ 0 := by intro h; simp [h] at hk
  obtain ⟨x, y, z, e, b⟩ := prime_point p hp oddp
  refine ⟨(x * v).natAbs, (y * v).natAbs, (z * v).natAbs, ?_, ?_⟩
  · zify
    simp only [sq_abs]
    linear_combination (v : ℤ)^2 * e
  intro h
  zify at h
  rw [sq_abs, mul_pow, mul_pow] at h
  exact b (mul_right_cancel₀ (pow_ne_zero 2 (by exact_mod_cast pos : (v : ℤ) ≠ 0)) h)

end Bands

/-
Points of norm 8q+3

We sort the three odd coordinates. For q ≢ 2 modulo 3 we can change
signs so that the sum is a multiple of 3. This permits an integral
orthogonal transformation at the next step.
-/

namespace Bands

theorem rearrange (x y z : ℕ) : ∃ a b c, a ≤ b ∧ b ≤ c ∧
    ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with hy|hy
    · exact ⟨x, y, z, h, hy, by omega⟩
    rcases le_total x z with hx|hx
    · exact ⟨x, z, y, hx, hy, by omega⟩
    exact ⟨z, x, y, hx, h, by omega⟩
  rcases le_total x z with hx|hx
  · exact ⟨y, x, z, h, hx, by omega⟩
  rcases le_total y z with hy|hy
  · exact ⟨y, z, x, hy, hx, by omega⟩
  exact ⟨z, y, x, hy, h, by omega⟩

theorem perm_norm {x y z a b c : ℕ} (e :
    (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) :
    a^2 + b^2 + c^2 = x^2 + y^2 + z^2 := by
  rcases e with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|
    ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩ <;> ring

theorem odd_point {x y z q : ℕ} (h : x^2 + y^2 + z^2 = 8 * q + 3) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have one (t : ℕ) :
      (t % 2 = 1 ∧ t^2 % 8 = 1) ∨ t^2 % 8 = 0 ∨ t^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have a := Nat.mod_lt t (by decide : 0 < 8)
    interval_cases e : t % 8 <;> norm_num <;> omega
  have a := one x
  have b := one y
  have c := one z
  omega

theorem initial {q : ℕ} (hq : 1 ≤ q) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x < z ∧ x^2 + y^2 + z^2 = 8 * q + 3 := by
  obtain ⟨u, v, w, r⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree (8 * q + 3) (by omega)
  have t : ∃ a b c : ℕ, a^2 + b^2 + c^2 = 8 * q + 3 ∧ ¬(a = b ∧ b = c) := by
    by_cases h : u = v ∧ v = w
    · obtain ⟨rfl, rfl⟩ := h
      have odd := (odd_point r).1
      have pos : 1 < u := by
        by_contra! le
        have : u = 1 := by omega
        subst u
        omega
      obtain ⟨a, b, c, e, f⟩ := off_diagonal u pos odd
      refine ⟨a, b, c, by omega, ?_⟩
      rintro ⟨rfl, rfl⟩
      omega
    exact ⟨u, v, w, r, h⟩
  obtain ⟨a, b, c, e, h⟩ := t
  obtain ⟨x, y, z, xy, yz, f⟩ := rearrange a b c
  refine ⟨x, y, z, xy, yz, ?_, (perm_norm f).trans e⟩
  omega

theorem signs3 {q x y z : ℕ} (e : x^2 + y^2 + z^2 = 8 * q + 3) (hq : q % 3 ≠ 2) :
    ∃ u v : ℤ, (u = x ∨ u = -(x : ℤ)) ∧ (v = y ∨ v = -(y : ℤ)) ∧ (u + v + z) % 3 = 0 := by
  have one (a : ℕ) : (a % 3 = 0 ∧ a^2 % 3 = 0) ∨ ((a % 3 = 1 ∨ a % 3 = 2) ∧ a^2 % 3 = 1) := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt a (by decide : 0 < 3)
    interval_cases e : a % 3 <;> decide
  have s : ((x : ℤ) + y + z) % 3 = 0 ∨ ((x : ℤ) - y + z) % 3 = 0 ∨
      (-(x : ℤ) + y + z) % 3 = 0 ∨ (-(x : ℤ) - y + z) % 3 = 0 := by
    have a := one x
    have b := one y
    have c := one z
    have f : q % 3 = 0 ∨ q % 3 = 1 := by omega
    omega
  rcases s with s|s|s|s
  · exact ⟨x, y, Or.inl rfl, Or.inl rfl, s⟩
  · exact ⟨x, -(y : ℤ), Or.inl rfl, Or.inr rfl, by rwa [←sub_eq_add_neg]⟩
  · exact ⟨-(x : ℤ), y, Or.inr rfl, Or.inl rfl, s⟩
  exact ⟨-(x : ℤ), -(y : ℤ), Or.inr rfl, Or.inr rfl, by rwa [←sub_eq_add_neg]⟩

/-- Reflect a signed triple through the line generated by (1, 1, 1). -/
theorem reflected {x y z q : ℕ} (e : x^2 + y^2 + z^2 = 8 * q + 3) {u v t : ℤ}
    (hu : u = x ∨ u = -(x : ℤ)) (hv : v = y ∨ v = -(y : ℤ))
    (ht : 3 * t = u + v + z) :
    (2 * t - u).natAbs^2 + (2 * t - v).natAbs^2 + (2 * t - z).natAbs^2 = 8 * q + 3 := by
  have a : u^2 = (x : ℤ)^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hu
  have b : v^2 = (y : ℤ)^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hv
  zify at e ⊢
  simp only [sq_abs]
  linear_combination e + a + b + 4 * t * ht

end Bands

/-
A rotation at 3 controls the median

If 9 divides the norm, start with a nonconstant point all of whose
coordinates are multiples of 3. This lets us choose the signs of the
rotation to prevent an exactly diagonal output. In all cases the
largest new coordinate is at most three times the middle one.
-/

namespace Bands

theorem divided {q : ℕ} (hq : 300 ≤ q) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x < z ∧ x^2 + y^2 + z^2 = 8 * q + 3 ∧
      (9∣8 * q + 3 → 3∣x ∧ 3∣y ∧ 3∣z) := by
  by_cases h : 9∣8 * q + 3
  · obtain ⟨m, hm⟩ : ∃ m, q = 9 * m + 3 := ⟨q/9, by omega⟩
    obtain ⟨x, y, z, a, b, c, e⟩ := initial (by omega : 1 ≤ m)
    refine ⟨3 * x, 3 * y, 3 * z, by omega, by omega, by omega, ?_, fun _ => by omega⟩
    nlinarith only [e, hm]
  obtain ⟨x, y, z, a, b, c, e⟩ := initial (by omega : 1 ≤ q)
  exact ⟨x, y, z, a, b, c, e, fun k => (h k).elim⟩

theorem skew {x y z : ℕ} {u v t : ℤ} (xy : x ≤ y) (big : 3 * y < z)
    (hu : u = x ∨ u = -(x : ℤ)) (hv : v = y ∨ v = -(y : ℤ))
    (e : 3 * t = u + v + z) :
    (2 * t - u).natAbs ≤ z ∧ (2 * t - v).natAbs ≤ z ∧ (2 * t - z).natAbs ≤ z ∧
    z ≤ 3 * (2 * t - u).natAbs ∧ z ≤ 3 * (2 * t - v).natAbs := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> omega

theorem avoid_diagonal {x y z q : ℕ} {u v t : ℤ} (xy : x ≤ y)
    (big : 3 * y < z) (hu : u = x ∨ u = -(x : ℤ)) (hv : v = y ∨ v = -(y : ℤ))
    (e : 3 * t = u + v + z) (cond : 9∣8 * q + 3 → u = x ∧ v = y)
    (norm : x^2 + y^2 + z^2 = 8 * q + 3) :
    ¬((2 * t - u).natAbs = (2 * t - v).natAbs ∧ (2 * t - v).natAbs = (2 * t - z).natAbs) := by
  rintro ⟨a, b⟩
  have g : u = v ∧ 5 * u = -(z : ℤ) := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> omega
  have e₁ : x = y ∧ z = 5 * y := by omega
  have h : 9∣8 * q + 3 := by
    use 3 * y^2
    rw [←norm, e₁.1, e₁.2]
    ring
  obtain ⟨i, j⟩ := cond h
  omega

theorem middle_three {q : ℕ} (hq : 300 ≤ q) (res : q % 3 ≠ 2) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x < z ∧ z ≤ 3 * y ∧ x^2 + y^2 + z^2 = 8 * q + 3 := by
  obtain ⟨x, y, z, xy, yz, xz, norm, h⟩ := divided hq
  by_cases ok : z ≤ 3 * y
  · exact ⟨x, y, z, xy, yz, xz, ok, norm⟩
  have twist : ∃ u v : ℤ, (u = x ∨ u = -(x : ℤ)) ∧ (v = y ∨ v = -(y : ℤ)) ∧
      (u + v + z) % 3 = 0 ∧ (9∣8 * q + 3 → u = x ∧ v = y) := by
    by_cases a : 9∣8 * q + 3
    · obtain ⟨i, j, k⟩ := h a
      exact ⟨x, y, Or.inl rfl, Or.inl rfl, by omega, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨u, v, i, j, k⟩ := signs3 norm res
    exact ⟨u, v, i, j, k, fun d => (a d).elim⟩
  obtain ⟨u, v, hu, hv, r, p⟩ := twist
  obtain ⟨t, s⟩ := Int.dvd_iff_emod_eq_zero.mpr r
  have g := skew xy (lt_of_not_ge ok) hu hv s.symm
  have off := avoid_diagonal xy (lt_of_not_ge ok) hu hv s.symm p norm
  obtain ⟨a, b, c, ab, bc, w⟩ := rearrange (2 * t - u).natAbs (2 * t - v).natAbs (2 * t - z).natAbs
  refine ⟨a, b, c, ab, bc, ?_, ?_, (perm_norm w).trans (reflected norm hu hv s.symm)⟩
  all_goals omega

end Bands

/-
The exceptional proportions 1,1,3

Use another quaternion at an odd prime dividing the common factor.
For k coprime to three the two choices of sign cannot both give
triples whose absolute values are a permutation of k,k,3k.
-/

namespace Bands

theorem eleven_prime (p : ℕ) (hp : p.Prime) (a2 : p % 2 = 1) (a3 : p % 3 ≠ 0) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = 11 * (p : ℤ)^2 ∧ x^2 ≠ (p : ℤ)^2 ∧ x^2 ≠ 9 * (p : ℤ)^2 := by
  obtain ⟨a, b, c, d, r, ab, cd⟩ := split_four p hp
  let k := a^2 + b^2 - c^2 - d^2
  let f (s : ℤ) := k * s + 2 * (b * c - a * d) + 2 * (b * d + a * c)
  let g (s : ℤ) := 2 * (b * c + a * d) * s + (a^2 - b^2 + c^2 - d^2) + 2 * (c * d - a * b)
  let j (s : ℤ) := 2 * (b * d - a * c) * s + 2 * (c * d + a * b) + (a^2 - b^2 - c^2 + d^2)
  have identity (s : ℤ) : (f s)^2 + (g s)^2 + (j s)^2 = (s^2 + 2) * (p : ℤ)^2 := by
    rw [←r]
    unfold f g j k
    ring
  let P := fun v : ℤ => v^2 ≠ (p : ℤ)^2 ∧ v^2 ≠ 9 * (p : ℤ)^2
  have fail {v} (no : ¬P v) : v = p ∨ v = -(p : ℤ) ∨ v = 3 * p ∨ v = -3 * p := by
    unfold P at no
    by_cases f : v^2 = (p : ℤ)^2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with h|h <;> omega
    have g : v^2 = (3 * (p : ℤ))^2 := by
      rw [show v^2 = 9 * (p : ℤ)^2 from by by_contra a; exact no ⟨f, a⟩]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with h|h <;> omega
  by_cases e : P (f 3)
  · exact ⟨f 3, g 3, j 3, by have t := identity 3; norm_num at t; exact t, e⟩
  refine ⟨f (-3), g (-3), j (-3), ?_, ?_⟩
  · have t := identity (-3)
    norm_num at t
    exact t
  change P (f (-3))
  by_contra no
  have A := fail e
  have B := fail no
  have diff : f 3 - f (-3) = 6 * (a^2 + b^2 - c^2 - d^2) := by unfold f k; ring
  rcases A with A|A|A|A <;> rcases B with B|B|B|B <;> omega

theorem eleven (k : ℕ) (hk : 1 < k) (a2 : k % 2 = 1) (a3 : k % 3 ≠ 0) :
    ∃ x y z : ℕ, x^2 + y^2 + z^2 = 11 * k^2 ∧ x^2 ≠ k^2 ∧ x^2 ≠ 9 * k^2 := by
  obtain ⟨p, hp, v, rfl⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have p2 : p % 2 = 1 := by
    rw [Nat.mul_mod] at a2
    by_contra h
    rw [show p % 2 = 0 by omega, zero_mul] at a2
    contradiction
  have p3 : p % 3 ≠ 0 := by
    intro e
    rw [Nat.mul_mod, e, zero_mul] at a3
    exact a3 rfl
  have pos : v ≠ 0 := by intro h; simp [h] at hk
  obtain ⟨x, y, z, e, b, c⟩ := eleven_prime p hp p2 p3
  refine ⟨(x * v).natAbs, (y * v).natAbs, (z * v).natAbs, ?_, ?_, ?_⟩
  · zify
    simp only [sq_abs]
    linear_combination (v : ℤ)^2 * e
  · intro h
    zify at h
    rw [sq_abs, mul_pow, mul_pow] at h
    exact b (mul_right_cancel₀ (pow_ne_zero 2 (by exact_mod_cast pos : (v : ℤ) ≠ 0)) h)
  intro h
  zify at h
  rw [sq_abs, mul_pow, mul_pow, ←mul_assoc] at h
  exact c (mul_right_cancel₀ (pow_ne_zero 2 (by exact_mod_cast pos : (v : ℤ) ≠ 0)) h)

end Bands

/-
Avoiding the isolated triple on split levels
-/

namespace Bands

theorem strict_skew {x y z : ℕ} {u v t : ℤ} (xy : x ≤ y) (big : 3 * y < z)
    (hu : u = x ∨ u = -(x : ℤ)) (hv : v = y ∨ v = -(y : ℤ))
    (e : 3 * t = u + v + z) :
    z < 3 * (2 * t - u).natAbs ∧ z < 3 * (2 * t - v).natAbs := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> omega

set_option maxHeartbeats 600000 in
theorem solid {l : ℕ} (h : 300 ≤ l) (res : l % 3 ≠ 2) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x < z ∧ z ≤ 3 * y ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      (x = y → z = 3 * y → l % 3 = 0) := by
  obtain ⟨i, k, j, ik, kj, ij, m, n⟩ := middle_three h res
  by_cases g : i = k → j = 3 * k → l % 3 = 0
  · exact ⟨i, k, j, ik, kj, ij, m, n, g⟩
  push Not at g
  obtain ⟨rfl, rfl, r⟩ := g
  have large : 1 < i := by
    by_contra! u
    nlinarith [Nat.pow_le_pow_left u 2]
  have n₁ : 11 * i^2 = 8 * l + 3 := by nlinarith only [n]
  have r₁ : i % 3 ≠ 0 := by
    intro e
    have w : i^2 % 3 = 0 := by rw [Nat.pow_mod, e]
    omega
  have o := (odd_point n).1
  obtain ⟨a, b, c, e, ax, az⟩ := eleven i large o r₁
  obtain ⟨x, y, z, xy, yz, s⟩ := rearrange a b c
  have norm := (perm_norm s).trans (e.trans n₁)
  by_cases low : z ≤ 3 * y
  · have f : x < z := by
      by_contra! q
      have t : x = y := by omega
      have u : y = z := by omega
      rw [t, u] at norm
      omega
    refine ⟨x, y, z, xy, yz, f, low, norm, ?_⟩
    intro eq triple
    rw [eq, triple] at norm
    have v : y = i := by
      have vv : y^2 = i^2 := by nlinarith only [norm, n₁]
      nlinarith
    have t : a = i ∨ a = 3 * i := by omega
    rcases t with t|t
    · exact (ax (by rw [t])).elim
    exact (az (by rw [t]; ring)).elim
  clear s e ax az
  obtain ⟨u, v, p, q, w⟩ := signs3 norm res
  obtain ⟨t, d⟩ := Int.dvd_iff_emod_eq_zero.mpr w
  obtain ⟨A, B, C, ab, bc, f⟩ := rearrange (2 * t - u).natAbs (2 * t - v).natAbs (2 * t - z).natAbs
  have val := (perm_norm f).trans (reflected norm p q d.symm)
  have neq : A < C := by
    clear f p q w d
    by_contra! j
    have i₁ : A = B := by omega
    have i₂ : B = C := by omega
    rw [i₁, i₂] at val
    omega
  have val₂ : C < 3 * B := by
    have sz := skew xy (by omega) p q d.symm
    have lt := strict_skew xy (by omega) p q d.symm
    clear p q norm r₁ o w
    omega
  exact ⟨A, B, C, ab, bc, neq, val₂.le, val, fun _ q => (val₂.ne q).elim⟩

end Bands

/-
An integral rotation at seven

The eight possible isotropic normal directions are obtained by signs
on the first two entries of (6,3,2) and interchanging them.
-/

namespace Bands.Seven

set_option maxHeartbeats 6000000 in
theorem normals : ∀ x y z : Fin 7,
    ((x.val^2 + y.val^2 + z.val^2) % 7 = 0 ∨
      (x.val^2 + y.val^2 + z.val^2) % 7 = 3 ∨
      (x.val^2 + y.val^2 + z.val^2) % 7 = 5 ∨
      (x.val^2 + y.val^2 + z.val^2) % 7 = 6) →
    let a := (x.val : ℤ)
    let b := (y.val : ℤ)
    let c := (z.val : ℤ)
    (6 * a + 3 * b + 2 * c) % 7 = 0 ∨ (6 * a - 3 * b + 2 * c) % 7 = 0 ∨
    (-6 * a + 3 * b + 2 * c) % 7 = 0 ∨ (-6 * a - 3 * b + 2 * c) % 7 = 0 ∨
    (6 * b + 3 * a + 2 * c) % 7 = 0 ∨ (6 * b - 3 * a + 2 * c) % 7 = 0 ∨
    (-6 * b + 3 * a + 2 * c) % 7 = 0 ∨ (-6 * b - 3 * a + 2 * c) % 7 = 0 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem choose {x y z : ℕ} (op : ((x^2 + y^2 + z^2) % 7 = 0 ∨
      (x^2 + y^2 + z^2) % 7 = 3 ∨
      (x^2 + y^2 + z^2) % 7 = 5 ∨
      (x^2 + y^2 + z^2) % 7 = 6)) :
    ∃ a b : ℤ, (
    ((a = x ∨ a = -(x : ℤ)) ∧ (b = y ∨ b = -(y : ℤ))) ∨
    ((a = y ∨ a = -(y : ℤ)) ∧ (b = x ∨ b = -(x : ℤ)))) ∧ (6 * a + 3 * b + 2 * z) % 7 = 0 := by
  let j := fun t : ℕ => (⟨t % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
  have u (t : ℕ) : (j t).val^2 % 7 = t^2 % 7 := (Nat.pow_mod t 2 7).symm
  have v : (((j x).val^2 + (j y).val^2 + (j z).val^2) % 7 = 0 ∨
      ((j x).val^2 + (j y).val^2 + (j z).val^2) % 7 = 3 ∨
      ((j x).val^2 + (j y).val^2 + (j z).val^2) % 7 = 5 ∨
      ((j x).val^2 + (j y).val^2 + (j z).val^2) % 7 = 6) := by
    have a := u x
    have b := u y
    have c := u z
    omega
  have s := normals (j x) (j y) (j z) v
  dsimp only [j] at s
  rcases s with s|s|s|s|s|s|s|s
  · exact ⟨x, y, by omega, by omega⟩
  · exact ⟨x, -(y : ℤ), by omega, by omega⟩
  · exact ⟨-(x : ℤ), y, by omega, by omega⟩
  · exact ⟨-(x : ℤ), -(y : ℤ), by omega, by omega⟩
  · exact ⟨y, x, by omega, by omega⟩
  · exact ⟨y, -(x : ℤ), by omega, by omega⟩
  · exact ⟨-(y : ℤ), x, by omega, by omega⟩
  exact ⟨-(y : ℤ), -(x : ℤ), by omega, by omega⟩

theorem move {x y z : ℕ} (op : ((x^2 + y^2 + z^2) % 7 = 0 ∨
      (x^2 + y^2 + z^2) % 7 = 3 ∨
      (x^2 + y^2 + z^2) % 7 = 5 ∨
      (x^2 + y^2 + z^2) % 7 = 6)) :
    ∃ u v w : ℤ,
    ∃ a b : ℤ, (
    ((a = x ∨ a = -(x : ℤ)) ∧ (b = y ∨ b = -(y : ℤ))) ∨
    ((a = y ∨ a = -(y : ℤ)) ∧ (b = x ∨ b = -(x : ℤ)))) ∧ 7 * u = 6 * a + 3 * b + 2 * z ∧
    7 * v = 2 * a - 6 * b + 3 * z ∧ 7 * w = 3 * a - 2 * b - 6 * z := by
  obtain ⟨a, b, s, h⟩ := choose op
  obtain ⟨u, e⟩ := Int.dvd_iff_emod_eq_zero.mpr h
  refine ⟨u, 5 * u - 4 * a - 3 * b - z, -3 * u + 3 * a + b, a, b, s, e.symm, ?_, ?_⟩ <;> omega

theorem move_norm {x y z : ℕ} {u v w : ℤ} (m :
    ∃ a b : ℤ, (
    ((a = x ∨ a = -(x : ℤ)) ∧ (b = y ∨ b = -(y : ℤ))) ∨
    ((a = y ∨ a = -(y : ℤ)) ∧ (b = x ∨ b = -(x : ℤ)))) ∧ 7 * u = 6 * a + 3 * b + 2 * z ∧
    7 * v = 2 * a - 6 * b + 3 * z ∧ 7 * w = 3 * a - 2 * b - 6 * z) :
    u.natAbs^2 + v.natAbs^2 + w.natAbs^2 = x^2 + y^2 + z^2 := by
  obtain ⟨a, b, s, i, j, k⟩ := m
  have H : a^2 + b^2 = (x : ℤ)^2 + y^2 := by
    rcases s with ⟨e|e, f|f⟩|⟨e|e, f|f⟩ <;> rw [e, f] <;> ring
  zify
  simp only [sq_abs]
  have r : (7 * u)^2 + (7 * v)^2 + (7 * w)^2 = 49 * (a^2 + b^2 + (z : ℤ)^2) := by
    rw [i, j, k]
    ring
  nlinarith only [r, H]

theorem move_size {x y z : ℕ} {u v w : ℤ} (m :
    ∃ a b : ℤ, (
    ((a = x ∨ a = -(x : ℤ)) ∧ (b = y ∨ b = -(y : ℤ))) ∨
    ((a = y ∨ a = -(y : ℤ)) ∧ (b = x ∨ b = -(x : ℤ)))) ∧ 7 * u = 6 * a + 3 * b + 2 * z ∧
    7 * v = 2 * a - 6 * b + 3 * z ∧ 7 * w = 3 * a - 2 * b - 6 * z) :
    11 * z ≤ 7 * (u.natAbs + v.natAbs + w.natAbs) + 5 * (x + y) := by
  obtain ⟨a, b, s, i, j, k⟩ := m
  omega

end Bands.Seven

/-
The near-diagonal exception

For odd coordinates (k,k,k+2) or (k,k+2,k+2) at the new level,
one of the two adjacent norms permits a rotation at 7. At the new
level it separates the extreme coordinates. At the preceding level
it supplies a point of sufficiently large coordinate sum.
-/

namespace Bands.Seven

theorem adjacent {l : ℕ} (a : (8 * (l + 1) + 3) % 7 ≠ 2) :
    ((8 * (l + 1) + 3) % 7 = 0 ∨
      (8 * (l + 1) + 3) % 7 = 3 ∨
      (8 * (l + 1) + 3) % 7 = 5 ∨
      (8 * (l + 1) + 3) % 7 = 6) ∨ ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6) := by
  have t : ∀ u : Fin 7, u.val ≠ 2 →
      (u.val = 0 ∨ u.val = 3 ∨ u.val = 5 ∨ u.val = 6) ∨ ((u.val + 6) % 7 = 0 ∨
      (u.val + 6) % 7 = 3 ∨
      (u.val + 6) % 7 = 5 ∨
      (u.val + 6) % 7 = 6) := by
    decide +kernel
  rcases t ⟨(8 * (l + 1) + 3) % 7, by omega⟩ a with f|f
  · exact Or.inl f
  apply Or.inr
  have e₁ : (8 * (l + 1) + 3) % 7 + 6 ≡ 8 * l + 3 [MOD 7] := by
    apply ((Nat.mod_modEq _ _).add_right _).trans
    rw [show (8 * (l + 1) + 3) + 6 = 8 * l + 3 + 7 * 2 by ring]
    exact Nat.modEq_iff_dvd.mpr ⟨-2, by omega⟩
  dsimp only at f
  unfold Nat.ModEq at e₁
  rwa [e₁] at f

theorem available {x y z l : ℕ} (near : z = x + 2) (same : y = x ∨ y = z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    ((8 * (l + 1) + 3) % 7 = 0 ∨
      (8 * (l + 1) + 3) % 7 = 3 ∨
      (8 * (l + 1) + 3) % 7 = 5 ∨
      (8 * (l + 1) + 3) % 7 = 6) ∨ ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6) := by
  have a : (8 * (l + 1) + 3) % 7 ≠ 2 := by
    rw [←e]
    have t : ∀ j : Fin 7, (j.val^2 + j.val^2 + (j.val + 2)^2) % 7 ≠ 2 ∧
        (j.val^2 + (j.val + 2)^2 + (j.val + 2)^2) % 7 ≠ 2 := by decide +kernel
    have f := t ⟨x % 7, by omega⟩
    dsimp only at f
    have h := (Nat.mod_modEq x 7).pow 2
    have k := ((Nat.mod_modEq x 7).add_right 2).pow 2
    rcases same with same|same
    · rw [same, near]
      have c := (h.add h).add k
      unfold Nat.ModEq at c
      rw [←c]
      exact f.1
    rw [same, near]
    have c := (h.add k).add k
    unfold Nat.ModEq at c
    rw [←c]
    exact f.2
  exact adjacent a

set_option maxHeartbeats 600000 in
theorem separate_strong {x y z l : ℕ} (low : 100 ≤ x) (near : z = x + 2) (same : y = x ∨ y = z)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) (op : ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6)) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a + 4 ≤ c ∧ 2 * c ≤ 5 * b ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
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

theorem norm_bound {x y z k : ℕ} (xy : x ≤ y) (yz : y ≤ z)
    (small : x + y + z ≤ k) (axis : 4 * z ≤ 3 * k) :
    8 * (x^2 + y^2 + z^2) ≤ 5 * k^2 := by
  by_cases a : 2 * z ≤ k
  · nlinarith only [Nat.mul_le_mul_right z small, Nat.mul_le_mul_right k a,
      Nat.mul_le_mul_right y yz, Nat.mul_le_mul_right x (xy.trans yz), Nat.zero_le (k^2)]
  have b : 8 * (x^2 + y^2 + z^2) ≤ 8 * ((k - z)^2 + z^2) := by
    have v := Nat.pow_le_pow_left (show x + y ≤ k - z by omega) 2
    nlinarith only [v, Nat.zero_le (x * y)]
  apply b.trans
  zify at axis a small ⊢
  rw [show ((k - z : ℕ) : ℤ) = (k : ℤ) - z by omega]
  nlinarith only [mul_nonneg (show (0 : ℤ) ≤ 3 * (k : ℤ) - 4 * z by omega)
    (show (0 : ℤ) ≤ 4 * (z : ℤ) - k by omega)]

theorem large_sum {l k : ℕ} (h : 1 ≤ l)
    (norm : 5 * k^2 < 8 * (8 * l + 3)) (op : ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6)) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ k < a + b + c ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
  obtain ⟨x, y, z, xy, yz, _, e⟩ := initial h
  by_cases t : k < x + y + z
  · exact ⟨x, y, z, xy, yz, t, e⟩
  obtain ⟨u, v, w, m⟩ := move (by rwa [e] : ((x^2 + y^2 + z^2) % 7 = 0 ∨
      (x^2 + y^2 + z^2) % 7 = 3 ∨
      (x^2 + y^2 + z^2) % 7 = 5 ∨
      (x^2 + y^2 + z^2) % 7 = 6))
  have r := move_size m
  obtain ⟨a, b, c, ab, bc, p⟩ := rearrange u.natAbs v.natAbs w.natAbs
  refine ⟨a, b, c, ab, bc, ?_, (perm_norm p).trans ((move_norm m).trans e)⟩
  by_contra! small
  have val : 4 * z ≤ 3 * k := by omega
  have bad := norm_bound xy yz (by omega) val
  omega

set_option maxHeartbeats 700000 in
theorem exceptional {l x y z : ℕ} (g : x + 2 = y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (exc : z + 2 = 3 * y ∨ z + 4 = 3 * y ∨ z + 8 = 3 * y ∨ z + 14 = 3 * y) :
    ((8 * (l + 1) + 3) % 7 = 0 ∨
      (8 * (l + 1) + 3) % 7 = 3 ∨
      (8 * (l + 1) + 3) % 7 = 5 ∨
      (8 * (l + 1) + 3) % 7 = 6) ∨ ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6) := by
  apply adjacent
  intro a
  have t : ∀ u : Fin 7,
      (2 + 16 * u.val) % 7 ≠ (11 * u.val^2 + 8) % 7 ∧
      (2 + 28 * u.val) % 7 ≠ (11 * u.val^2 + 20) % 7 ∧
      (2 + 52 * u.val) % 7 ≠ (11 * u.val^2 + 68) % 7 ∧
      (2 + 88 * u.val) % 7 ≠ (11 * u.val^2 + 200) % 7 := by decide +kernel
  obtain ⟨f, g₁, h, i⟩ := t ⟨y % 7, by omega⟩
  dsimp only at f g₁ h i
  have s := (Nat.mod_modEq y 7).pow 2
  unfold Nat.ModEq at s
  rcases exc with b|b|b|b
  · have p : 8 * (l + 1) + 3 + 16 * y = 11 * y^2 + 8 := by
      nlinarith only [e, g, b, congrArg (fun q : ℕ => q^2) g, congrArg (fun q : ℕ => q^2) b]
    apply f
    omega
  · have p : 8 * (l + 1) + 3 + 28 * y = 11 * y^2 + 20 := by
      nlinarith only [e, g, b, congrArg (fun q : ℕ => q^2) g, congrArg (fun q : ℕ => q^2) b]
    apply g₁
    omega
  · have p : 8 * (l + 1) + 3 + 52 * y = 11 * y^2 + 68 := by
      nlinarith only [e, g, b, congrArg (fun q : ℕ => q^2) g, congrArg (fun q : ℕ => q^2) b]
    apply h
    omega
  · have p : 8 * (l + 1) + 3 + 88 * y = 11 * y^2 + 200 := by
      nlinarith only [e, g, b, congrArg (fun q : ℕ => q^2) g, congrArg (fun q : ℕ => q^2) b]
    apply i
    omega

set_option maxHeartbeats 600000 in
theorem scatter {x y z l : ℕ} (h : 147 ≤ y) (g : x + 2 = y)
    (low : 3 * y ≤ z + 14) (high : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) (op : ((8 * l + 3) % 7 = 0 ∨
      (8 * l + 3) % 7 = 3 ∨
      (8 * l + 3) % 7 = 5 ∨
      (8 * l + 3) % 7 = 6)) :
    ∃ a b c : ℕ, a + 6 ≤ b ∧ b ≤ c ∧ 40 ≤ b ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
  obtain ⟨u, v, w, m⟩ := move (by rwa [e] : ((x^2 + y^2 + z^2) % 7 = 0 ∨
      (x^2 + y^2 + z^2) % 7 = 3 ∨
      (x^2 + y^2 + z^2) % 7 = 5 ∨
      (x^2 + y^2 + z^2) % 7 = 6))
  have N := (move_norm m).trans e
  obtain ⟨d, f, p, i, j, k⟩ := m
  have ax : ((x : ℤ) ≤ d ∧ d ≤ y) ∨ ((x : ℤ) ≤ -d ∧ -d ≤ y) := by
    omega
  have ay : ((x : ℤ) ≤ f ∧ f ≤ y) ∨ ((x : ℤ) ≤ -f ∧ -f ≤ y) := by
    omega
  clear e op p
  rcases ax with s|s <;> rcases ay with t|t
  · exact ⟨v.natAbs, u.natAbs, w.natAbs, by omega, by omega, by omega, by omega⟩
  · exact ⟨u.natAbs, w.natAbs, v.natAbs, by omega, by omega, by omega, by omega⟩
  · exact ⟨v.natAbs, u.natAbs, w.natAbs, by omega, by omega, by omega, by omega⟩
  exact ⟨u.natAbs, v.natAbs, w.natAbs, by omega, by omega, by omega, N⟩

end Bands.Seven

/-
For L = 8l+3 take x ≤ y ≤ z odd with x²+y²+z² = L. The permitted
displacement (in eighths) is z²−x² if 8l+73 ≤ 9y² and y²−x² otherwise.
Two consecutive levels are joined if the sum of their displacements
absorbs four times the increase of the coordinate sum, plus sixteen.
-/

namespace Bands

variable {l x y z a b c : ℕ}

theorem lengths (e : a^2 + b^2 + c^2 = 8 * l + 3) :
    8 * l + 3 ≤ (a + b + c)^2 ∧ (a + b + c)^2 ≤ 3 * (8 * l + 3) := by
  constructor
  · nlinarith only [e, Nat.zero_le (a * b), Nat.zero_le (b * c), Nat.zero_le (a * c)]
  nlinarith only [e, sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - c)]

theorem square_le {u v : ℕ} (h : u^2 ≤ v^2) : u ≤ v := by
  nlinarith

theorem reach_full (h : 29998 ≤ l)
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

theorem return_full (h : 29998 ≤ l)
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

theorem reach_inner (gap : x + 2 ≤ y) (hy : 120 ≤ y) (m : 3 * z ≤ 10 * y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (n : a^2 + b^2 + c^2 = 8 * (l + 1) + 3) :
    x^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) + y^2 := by
  have t : 3 * (8 * (l + 1) + 3) + 14 * (3 * y + z) ≤ (3 * y + z)^2 + 49 := by
    have i := Nat.pow_le_pow_left (show x ≤ y by omega) 2
    have j := Nat.mul_le_mul_right (2 * y + 6 * z) m
    have k := Nat.mul_le_mul_right y hy
    nlinarith only [i, j, k, m, e]
  have v : a + b + c + 7 ≤ 3 * y + z := by
    have w := (lengths n).2
    by_contra! bad
    zify at w t bad hy
    nlinarith only [w, t, mul_pos
      (show (0 : ℤ) < a + b + c + 7 - (3 * y + z : ℤ) by omega)
      (show (0 : ℤ) < (a : ℤ) + b + c + 3 * y + z - 7 by omega)]
  have d : x^2 + 8 * y ≤ y^2 + 4 * x + 12 := by
    zify at gap hy ⊢
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (y : ℤ) - x - 2 by omega)
      (show (0 : ℤ) ≤ (y : ℤ) + x - 6 by omega)]
  omega

theorem return_inner (gap : x + 4 ≤ y) (hy : 40 ≤ y) (m : z ≤ 4 * y ∨ x + 6 ≤ y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3)
    (n : a^2 + b^2 + c^2 = 8 * l + 3) :
    x^2 + 4 * (x + y + z + 4) ≤ 4 * (a + b + c) + y^2 := by
  have t := (lengths n).1
  rcases m with m|m
  · have v : z + 4 ≤ a + b + c := by
      apply square_le
      nlinarith only [t, e, hy, m, Nat.mul_le_mul_right y hy, Nat.zero_le (x^2)]
    nlinarith only [v, Nat.mul_le_mul_right (x + y) gap]
  have v : z ≤ a + b + c := by
    apply square_le
    nlinarith only [t, e, hy, Nat.mul_le_mul_right y hy, Nat.zero_le (x^2)]
  nlinarith only [v, hy, Nat.zero_le x, Nat.mul_le_mul_right (x + y) m]

theorem up_full (h : 29998 ≤ l) (xy : x ≤ y) (yz : y ≤ z) (g : x < z)
    (full : 8 * l + 73 ≤ 9 * y^2) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l + 1)
  refine ⟨x, y, z, a, b, c, xy, yz, e, i, j, n, ?_⟩
  have t := reach_full h xy yz g e n
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  rw [if_pos full]
  split <;> omega

theorem down_full (h : 29998 ≤ l) (xy : x ≤ y) (yz : y ≤ z) (g : x + 4 ≤ z)
    (full : 8 * (l + 1) + 73 ≤ 9 * y^2) (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l)
  refine ⟨a, b, c, x, y, z, i, j, n, xy, yz, e, ?_⟩
  have t := return_full h xy yz g e n
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  rw [if_pos full]
  split <;> omega

theorem up_inner (g : x + 2 ≤ y) (yz : y ≤ z) (hy : 120 ≤ y)
    (m : 3 * z ≤ 10 * y) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial (by omega : 1 ≤ l + 1)
  refine ⟨x, y, z, a, b, c, by omega, yz, e, i, j, n, ?_⟩
  have t := reach_inner g hy m e n
  have u := Nat.pow_le_pow_left yz 2
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  split <;> split <;> omega

theorem down_inner (h : 1 ≤ l) (g : x + 4 ≤ y) (yz : y ≤ z) (hy : 40 ≤ y)
    (m : z ≤ 4 * y ∨ x + 6 ≤ y) (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨a, b, c, i, j, _, n⟩ := initial h
  refine ⟨a, b, c, x, y, z, i, j, n, by omega, yz, e, ?_⟩
  have t := return_inner g hy m e n
  have u := Nat.pow_le_pow_left yz 2
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  split <;> split <;> omega

theorem ample {x y z : ℕ} (xy : x ≤ y) (m : 2 * z ≤ 5 * y) (hy : 10 ≤ y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) : 8 * l + 73 ≤ 9 * y^2 := by
  nlinarith [Nat.pow_le_pow_left xy 2, Nat.pow_le_pow_left m 2]

theorem thin (h : 29998 ≤ l) (xy : x ≤ y) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * l + 3) (fail : ¬8 * l + 73 ≤ 9 * y^2) :
    147 ≤ y ∧ 13 * y ≤ 5 * z := by
  have i := Nat.pow_le_pow_left xy 2
  have j := Nat.pow_le_pow_left m 2
  have k : 147 ≤ y := by
    by_contra! n
    nlinarith only [h, i, j, e, Nat.pow_le_pow_left (show y ≤ 146 by omega) 2]
  refine ⟨k, ?_⟩
  by_contra! n
  nlinarith only [fail, e, i, Nat.pow_le_pow_left n.le 2, Nat.pow_le_pow_left k 2]

theorem mod_three (a : ℕ) :
    (a % 3 = 0 ∧ a^2 % 3 = 0) ∨ ((a % 3 = 1 ∨ a % 3 = 2) ∧ a^2 % 3 = 1) := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases e : a % 3 <;> decide

theorem equal_zero (h : 147 ≤ y) (k : 13 * y ≤ 5 * z) (m : z ≤ 3 * y)
    (e : y^2 + y^2 + z^2 = 8 * l + 3) (r : l % 3 = 0) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a + 4 ≤ c ∧ 8 * l + 73 ≤ 9 * b^2 ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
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
    exact ample (by omega) (by omega) (by omega) n
  refine ⟨_, _, _, le_rfl, ?_, ?_, ?_, s⟩
  · omega
  · omega
  exact ample le_rfl (by omega) (by omega) s

theorem equal_one (h : 147 ≤ y) (k : 13 * y ≤ 5 * z) (m : z < 3 * y)
    (e : y^2 + y^2 + z^2 = 8 * l + 3) (r : l % 3 = 1) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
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
  exact up_inner (by omega) (by omega) (by omega) (by omega) s

theorem upwards (h : 29998 ≤ l) (r : l % 3 ≠ 2) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨x, y, z, xy, yz, g, m, e, w⟩ := solid (by omega) r
  by_cases a : 8 * l + 73 ≤ 9 * y^2
  · exact up_full (by omega) xy yz g a e
  obtain ⟨hy, k⟩ := thin h xy m e a
  by_cases q : x = y
  · subst x
    by_cases b : l % 3 = 0
    · obtain ⟨A, B, C, i, j, f, n, s⟩ := equal_zero hy k m e b
      exact up_full (by omega) i j (by omega) n s
    exact equal_one hy k (by have := w rfl; omega) e (by omega)
  obtain ⟨ox, oy, _⟩ := odd_point e
  exact up_inner (by omega) yz (by omega) (by omega) e

end Bands

/-
Almost diagonal levels and their left neighbors
-/

namespace Bands

theorem near {l x y z : ℕ} (h : 29998 ≤ l)
    (xy : x ≤ y) (yz : y ≤ z) (close : z = x + 2)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨ox, oy, oz⟩ := odd_point e
  have same : y = x ∨ y = z := by omega
  have low : 100 ≤ x := by
    by_contra! bad
    have a : z ≤ 101 := by omega
    nlinarith only [Nat.pow_le_pow_left xy 2, Nat.pow_le_pow_left yz 2,
      Nat.pow_le_pow_left a 2, h, e]
  rcases Seven.available close same e with op|op
  · obtain ⟨a, b, c, i, j, g, m, n⟩ := Seven.separate_strong low close same e op
    have k : 10 ≤ b := by
      by_contra! bad
      have u : c ≤ 24 := by omega
      nlinarith only [Nat.pow_le_pow_left i 2, Nat.pow_le_pow_left j 2,
        Nat.pow_le_pow_left u 2, n, h]
    exact down_full (by omega) i j g (ample i m k n) n
  have g : 5 * (2 * x + 6)^2 < 8 * (8 * l + 3) := by
    nlinarith only [Nat.pow_le_pow_left xy 2, Nat.pow_le_pow_left yz 2,
      e, low, Nat.mul_le_mul_right x low]
  obtain ⟨A, B, C, i, j, size, ne⟩ := Seven.large_sum (by omega) g op
  refine ⟨A, B, C, x, y, z, i, j, ne, xy, yz, e, ?_⟩
  have f := ample xy (by omega) (by omega) e
  have v := Nat.pow_le_pow_left i 2
  have w := Nat.pow_le_pow_left j 2
  have gap : z^2 = x^2 + 4 * x + 4 := by rw [close]; ring
  rw [if_pos f]
  split <;> omega

end Bands

/-
Meeting the previous level

The remaining short gap has y=x+2. At a multiple of three the top
coordinate is a unit modulo three. Its residue determines a reflection
which opens the bottom gap, with four exceptional offsets from 3y.
-/

namespace Bands

variable {l x y z : ℕ}

theorem exceptional (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (exc : (z + 2 = 3 * y ∨ z + 4 = 3 * y ∨ z + 8 = 3 * y ∨ z + 14 = 3 * y)) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  have low : 3 * y ≤ z + 14 := by omega
  rcases Seven.exceptional g e exc with op|op
  · obtain ⟨a, b, c, i, j, k, n⟩ := Seven.scatter hy g low m e op
    exact down_inner h (by omega) j k (Or.inr i) n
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

theorem reflected_left (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (k : 13 * y ≤ 5 * z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (low : z + 10 ≤ 3 * y) (a : z % 3 = 2) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨v, f⟩ : (3 : ℤ) ∣ ((x : ℤ) + (-(y : ℤ)) + z) := by omega
  have w := reflected e (Or.inl rfl) (Or.inr rfl) f.symm
  have s : (2 * v - x).natAbs^2 + (2 * v - z).natAbs^2 + (2 * v - (-(y : ℤ))).natAbs^2 = 8 * (l + 1) + 3 := by omega
  exact down_inner h (by omega) (by omega) (by omega) (Or.inl (by omega)) s

theorem reflected_right (h : 1 ≤ l) (hy : 147 ≤ y) (g : x + 2 = y) (k : 13 * y ≤ 5 * z)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) (low : z + 20 ≤ 3 * y) (a : z % 3 = 1) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  obtain ⟨v, f⟩ : (3 : ℤ) ∣ ((-(x : ℤ)) + y + z) := by omega
  have w := reflected e (Or.inr rfl) (Or.inl rfl) f.symm
  have s : (2 * v - y).natAbs^2 + (2 * v - z).natAbs^2 + (2 * v - (-(x : ℤ))).natAbs^2 = 8 * (l + 1) + 3 := by omega
  exact down_inner h (by omega) (by omega) (by omega) (Or.inl (by omega)) s

theorem one_step (h : 1 ≤ l) (r : (l + 1) % 3 = 0)
    (hy : 147 ≤ y) (g : x + 2 = y) (k : 13 * y ≤ 5 * z) (m : z ≤ 3 * y)
    (e : x^2 + y^2 + z^2 = 8 * (l + 1) + 3) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  by_cases v : (z + 2 = 3 * y ∨ z + 4 = 3 * y ∨ z + 8 = 3 * y ∨ z + 14 = 3 * y)
  · exact exceptional h hy g m e v
  have z₁ : z % 3 = 2 ∨ z % 3 = 1 := by
    have i := mod_three x
    have j := mod_three y
    have b := mod_three z
    omega
  obtain ⟨_, oy, oz⟩ := odd_point e
  rcases z₁ with z₁|z₁
  · exact reflected_left h hy g k e (by omega) z₁
  exact reflected_right h hy g k e (by omega) z₁

theorem link (h : 29998 ≤ l) :
    ∃ x y z a b c : ℕ,
      x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 8 * l + 3 ∧
      a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = 8 * (l + 1) + 3 ∧
      x^2 + a^2 + 4 * (a + b + c + 4) ≤ 4 * (x + y + z) +
        (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) +
        (if 8 * (l + 1) + 73 ≤ 9 * b^2 then c^2 else b^2) := by
  by_cases u : l % 3 = 2
  · have r : (l + 1) % 3 = 0 := by omega
    obtain ⟨a, b, c, ab, bc, ac, m, e⟩ := middle_three (by omega : 300 ≤ l + 1) (by omega)
    obtain ⟨oa, ob, oc⟩ := odd_point e
    by_cases f : 8 * (l + 1) + 73 ≤ 9 * b^2
    · by_cases j : a + 4 ≤ c
      · exact down_full (by omega) ab bc j f e
      exact near h ab bc (by omega) e
    obtain ⟨hy, k⟩ := thin (by omega) ab m e f
    by_cases g : a + 4 ≤ b
    · exact down_inner (by omega) g bc (by omega) (Or.inl (by omega)) e
    by_cases i : a = b
    · subst a
      obtain ⟨A, B, C, j, p, q, t, s⟩ := equal_zero hy k m e r
      exact down_full (by omega) j p q t s
    exact one_step (by omega) r hy (by omega) k m e
  exact upwards h u

end Bands

/-
Permutations and displacements. The predicate P records which integers
are representable. Each choice of indices gives a closed interval with
d−1 elements. A strip [u,v] here denotes all integers from u to v+d−2.
-/

namespace Bands

variable {l q d : ℕ} {P : ℕ → Prop}

theorem twice (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith only [ih]

theorem index_bound (x : ℕ) : x ≤ x.choose 2 + 1 ∧ 4 * x ≤ x.choose 2 + 10 := by
  by_cases r : x ≤ 4
  · interval_cases x <;> decide
  have g : 5 ≤ x := by omega
  constructor <;> nlinarith [twice x]

theorem odd_index (x : ℕ) (o : x % 2 = 1) :
    x^2 = 8 * (x / 2 + 1).choose 2 + 1 := by
  have v := twice (x / 2 + 1)
  have s : x = 2 * (x / 2) + 1 := by omega
  rw [show x^2 = (2 * (x / 2) + 1)^2 by rw [←s]]
  nlinarith only [v]

theorem join {a b c e : ℕ}
    (f : ∀ n, a ≤ n → n + 2 ≤ b + d → P n)
    (g : ∀ n, c ≤ n → n + 2 ≤ e + d → P n)
    (h : c + 1 ≤ b + d) : ∀ n, a ≤ n → n + 2 ≤ e + d → P n := by
  intro n u v
  by_cases t : n + 2 ≤ b + d
  · exact f n u t
  exact g n (by omega) v

theorem sides {u p r b : ℕ}
    (h : 29998 ≤ l) (fit : 2 * l ≤ 3 * d + 5)
    (lb : l ≤ u) (hp : p + r ≤ l) (hb : 2 * p + r ≤ l) (e : l + p = 3 * b + r)
    (ap : ∀ n, u - p ≤ n → n + 2 ≤ u - p + d → P n)
    (bp : ∀ n, u + p ≤ n → n + 2 ≤ u + p + d → P n)
    (ar : ∀ n, u - r ≤ n → n + 2 ≤ u - r + d → P n)
    (br : ∀ n, u + r ≤ n → n + 2 ≤ u + r + d → P n)
    (atop : ∀ n, u - (p + r) ≤ n → n + 2 ≤ u - (p + r) + d → P n)
    (btop : ∀ n, u + (p + r) ≤ n → n + 2 ≤ u + (p + r) + d → P n) :
    let V := if l + 8 ≤ 9 * b then p + r else p
    (∀ n, u - V ≤ n → n + 2 ≤ u - min p r + d → P n) ∧
    (∀ n, u + min p r ≤ n → n + 2 ≤ u + V + d → P n) := by
  dsimp only
  split
  · rcases le_total p r with i|i
    · rw [min_eq_left i]
      exact ⟨join (join atop ar (by omega)) ap (by omega), join (join bp br (by omega)) btop (by omega)⟩
    rw [min_eq_right i]
    exact ⟨join (join atop ap (by omega)) ar (by omega), join (join br bp (by omega)) btop (by omega)⟩
  rw [min_eq_left (show p ≤ r by omega)]
  exact ⟨ap, bp⟩

theorem arcs (basis : ∀ a b c u : ℕ,
      a.choose 2 + b.choose 2 + c.choose 2 ≤ q →
      d * (a.choose 2 + b.choose 2 + c.choose 2) +
        (a + b + c + b.choose 2 + 2 * c.choose 2) = u →
      ∀ n, u ≤ n → n + 2 ≤ u + d → P n)
    {x y z : ℕ} (h : 29998 ≤ l) (hl : l ≤ q) (fit : 2 * l ≤ 3 * d + 5)
    (xy : x ≤ y) (yz : y ≤ z) (e : x^2 + y^2 + z^2 = 8 * l + 3) :
    ∃ H k R : ℕ,
      2 * H = x + y + z + 3 ∧ 4 * H ≤ l + 30 ∧
      3 * k ≤ l ∧ R ≤ l ∧ x^2 + 8 * k ≤ y^2 ∧ y^2 + 8 * k ≤ z^2 ∧
      x^2 + 8 * R = (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) ∧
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
  have B : 4 * H ≤ l + 30 := by
    have r₁ := index_bound a
    have r₂ := index_bound b
    have r₃ := index_bound c
    unfold H
    omega
  let V := if l + 8 ≤ 9 * b.choose 2 then p + r else p
  have C : x^2 + 8 * V = (if 8 * l + 73 ≤ 9 * y^2 then z^2 else y^2) := by
    unfold V
    split <;> split <;> omega
  refine ⟨H, min p r, V, A, B, by omega, by unfold V; split <;> omega, by omega, by omega, C, ?_⟩
  change (∀ n, u - V ≤ n → n + 2 ≤ u - min p r + d → P n) ∧
      (∀ n, u + min p r ≤ n → n + 2 ≤ u + V + d → P n)
  exact sides (u := u) (p := p) (r := r) (b := b.choose 2) h fit (by unfold u; omega) (by omega) (by omega) (by omega)
    (f b c a _ (by omega) (by unfold u H; omega))
    (f a c b _ (by omega) (by unfold u H; omega))
    (f c a b _ (by omega) (by unfold u H; omega))
    (f b a c _ (by omega) (by unfold u H; omega))
    (f c b a _ (by omega) (by unfold u H; omega))
    (f a b c _ (by omega) (by unfold u H; omega))

end Bands

/-
The gap between the central intervals. If 2l ≤ 3d+3 and the two
intervals fail to meet, the first odd coordinate is one. The level
cannot be 2 modulo three. A reflection supplies another triple whose
central intervals meet.
-/
namespace Bands

variable {l q d : ℕ} {P : ℕ → Prop}

theorem repair {y z : ℕ} (h : 29998 ≤ l) (r : l % 3 ≠ 2)
    (e : 1^2 + y^2 + z^2 = 8 * l + 3) (f : z^2 ≤ 2 * y^2 + 9) (g : 2 * y^2 ≤ z^2 + 9) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ 3 ≤ a ∧ a^2 + b^2 + c^2 = 8 * l + 3 := by
  have y₁ : 50 ≤ y := by
    by_contra! no
    nlinarith only [h, e, f, Nat.pow_le_pow_left (show y ≤ 49 by omega) 2]
  have k : y + 10 ≤ z := by
    by_contra! no
    nlinarith only [g, Nat.pow_le_pow_left no.le 2, y₁, Nat.mul_le_mul_right y y₁]
  have j : z + 10 ≤ 2 * y := by
    by_contra! no
    have o : z ≤ 2 * y := by
      by_contra! bad
      nlinarith only [f, Nat.pow_le_pow_left bad.le 2, Nat.pow_le_pow_left y₁ 2]
    nlinarith only [f, Nat.pow_le_pow_left no.le 2, y₁, o, Nat.mul_le_mul_right y y₁]
  obtain ⟨u, v, p, t, w⟩ := signs3 e r
  obtain ⟨b, B⟩ := Int.dvd_iff_emod_eq_zero.mpr w
  obtain ⟨X, Y, Z, xy, yz, s⟩ := rearrange (2 * b - u).natAbs (2 * b - v).natAbs (2 * b - z).natAbs
  have eq := (perm_norm s).trans (reflected e p t B.symm)
  have big : 3 ≤ X := by
    have n : 3 ≤ (2 * b - u).natAbs ∧ 3 ≤ (2 * b - v).natAbs ∧ 3 ≤ (2 * b - z).natAbs := by
      rcases p with p|p <;> rcases t with t|t <;> omega
    omega
  exact ⟨X, Y, Z, xy, yz, big, eq⟩

theorem lower (basis : ∀ a b c u : ℕ,
      a.choose 2 + b.choose 2 + c.choose 2 ≤ q →
      d * (a.choose 2 + b.choose 2 + c.choose 2) +
        (a + b + c + b.choose 2 + 2 * c.choose 2) = u →
      ∀ n, u ≤ n → n + 2 ≤ u + d → P n)
    {x y z H k R : ℕ}
    (h : 29998 ≤ l) (hl : l ≤ q) (fit : 2 * l ≤ 3 * d + 3)
    (e : x^2 + y^2 + z^2 = 8 * l + 3)
    (hH : 4 * H ≤ l + 30) (hk : 3 * k ≤ l)
    (p : x^2 + 8 * k ≤ y^2) (r : y^2 + 8 * k ≤ z^2)
    (left : ∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + (l + H) - k + d → P n)
    (right : ∀ n, d * l + (l + H) + k ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n) :
    ∀ n, d * l + (l + (l + 30) / 4) ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n := by
  intro n lo hi
  by_cases gap : 2 * k + 1 ≤ d
  · exact join left right (by omega) n (by omega) hi
  have odd := (odd_point e).1
  have u : x = 1 := by
    have x₁ : x^2 ≤ 5 := by omega
    have x₂ : x ≤ 2 := by
      by_contra! bad
      have x₃ := Nat.pow_le_pow_left (show 3 ≤ x by omega) 2
      omega
    omega
  subst x
  have res : l % 3 ≠ 2 := by omega
  norm_num at p
  obtain ⟨a, b, c, i, j, big, ne⟩ := repair h res e (by omega) (by omega)
  obtain ⟨F, s, V, _, size, _, _, v, w, _, A, B⟩ := arcs basis h hl (by omega) i j ne
  have f := Nat.pow_le_pow_left big 2
  have g : 2 * s + 1 ≤ d := by omega
  exact join (join A B (by omega)) right (by omega) n (by omega) hi

theorem upper {H k R : ℕ}
    (hH : 1 ≤ H) (hk : 3 * k ≤ l)
    (left : ∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + (l + H) - k + d → P n)
    (right : ∀ n, d * l + (l + H) + k ≤ n → n + 2 ≤ d * l + (l + H) + R + d → P n) :
    ∀ n, d * l + (l + H) - R ≤ n → n + 2 ≤ d * l + min l (d + 1) + d → P n := by
  intro n lo hi
  by_cases gap : 2 * k + 1 ≤ d
  · exact join left right (by omega) n lo (by omega)
  exact left n lo (by omega)

end Bands

namespace Bands
variable {l q d : ℕ} {P : ℕ → Prop}

theorem crossing (basis : ∀ a b c u : ℕ,
      a.choose 2 + b.choose 2 + c.choose 2 ≤ q →
      d * (a.choose 2 + b.choose 2 + c.choose 2) +
        (a + b + c + b.choose 2 + 2 * c.choose 2) = u →
      ∀ n, u ≤ n → n + 2 ≤ u + d → P n)
    (h : 29998 ≤ l) (hl : l + 1 ≤ q) (fit : 2 * l ≤ 3 * d + 3) :
    ∀ n, d * l + (l + (l + 30) / 4) ≤ n →
      n + 2 ≤ d * (l + 1) + min (l + 1) (d + 1) + d → P n := by
  obtain ⟨x, y, z, a, b, c, xy, yz, e, i, j, t, w⟩ := link h
  obtain ⟨H, k, R, hh, mh, mk, _, p, r, width, A, B⟩ :=
    arcs basis h (by omega) (by omega) xy yz e
  obtain ⟨F, s, V, ff, _, ms, _, _, _, span, C, D⟩ :=
    arcs basis (by omega) hl (by omega) i j t
  have low := lower basis h (by omega) fit e mh mk p r A B
  have high := upper (by omega : 1 ≤ F) ms C D
  exact join low high (by rw [Nat.mul_succ]; omega)

theorem sharp (basis : ∀ a b c u : ℕ,
      a.choose 2 + b.choose 2 + c.choose 2 ≤ q →
      d * (a.choose 2 + b.choose 2 + c.choose 2) +
        (a + b + c + b.choose 2 + 2 * c.choose 2) = u →
      ∀ n, u ≤ n → n + 2 ≤ u + d → P n)
    (h : 30000 ≤ q) (fit : 2 * q ≤ 3 * d + 7) (t : ℕ) (ht : t < d) : P (d * q + t) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ q)
  have f := crossing basis (by omega : 29998 ≤ l) (by omega) (by omega)
  by_cases g : d ≤ l
  · rw [show d * (l + 2) = d * l + d + d by ring]
    rw [Nat.mul_succ d l] at f
    exact f _ (by omega) (by omega)
  have v := crossing basis (by omega : 29998 ≤ l + 1) le_rfl (by omega)
  simp only [show d * (l + 2) = d * l + d + d by ring, Nat.mul_succ d l] at v f ⊢
  exact join f v (by omega) _ (by omega) (by omega)

end Bands

/-
For the remaining orders, j is the distance from q to the triangular
level used by the three indices. The coordinate −1 is necessary to
retain index zero. The two restrictions on j follow from the total
and the height of a triple. The converse needs only the norm and
offset constraints.
-/

namespace Bands

open OeisA160324

variable {d q t : ℕ}

theorem unpack (d x y z : ℕ) :
    polygonalNumber (d + 2) x + polygonalNumber (d + 3) y + polygonalNumber (d + 4) z =
      d * (x.choose 2 + y.choose 2 + z.choose 2) + (x + y + z + y.choose 2 + 2 * z.choose 2) := by
  simp only [polygonalNumber, ←Nat.choose_two_right]
  rw [show d + 2 - 2 = d by omega, show d + 3 - 2 = d + 1 by omega,
      show d + 4 - 2 = d + 2 by omega]
  ring

theorem realize {x y z n : ℕ} (hd : 3 ≤ d) (h : x.choose 2 + y.choose 2 + z.choose 2 ≤ q)
    (lo : d * (x.choose 2 + y.choose 2 + z.choose 2) +
      (x + y + z + y.choose 2 + 2 * z.choose 2) ≤ n)
    (hi : n + 2 ≤ d * (x.choose 2 + y.choose 2 + z.choose 2) +
      (x + y + z + y.choose 2 + 2 * z.choose 2) + d) :
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ n ∧ n ≤ s + (d - 2) := by
  have i := index_bound x
  have j := index_bound y
  have k := index_bound z
  refine ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, ?_⟩
  dsimp only
  rw [unpack]
  omega

theorem coordinate {a : ℤ} (p : -1 ≤ a) (o : a.natAbs % 2 = 1) :
    ∃ x : ℕ, a + 1 = 2 * (x : ℤ) ∧ a^2 = 8 * (x.choose 2 : ℤ) + 1 := by
  obtain ⟨x, h⟩ : ∃ x : ℕ, a + 1 = 2 * (x : ℤ) := ⟨((a + 1) / 2).toNat, by omega⟩
  refine ⟨x, h, ?_⟩
  have v := twice x
  zify at v
  rw [show a = 2 * (x : ℤ) - 1 by omega]
  nlinarith only [v]

theorem from_band (hd : 3 ≤ d)
    (witness : ∃ j : ℕ,
      2 * (q - j) ≤ (d * j + t)^2 ∧
      j * (d + 2) ≤ 2 * q + 3 * Nat.sqrt (2 * q) + d + 1 ∧
      ∃ a b c : ℤ, -1 ≤ a ∧ -1 ≤ b ∧ -1 ≤ c ∧
        a^2 + b^2 + c^2 + 8 * (j : ℤ) = 8 * (q : ℤ) + 3 ∧
        let w := b^2 + 2 * c^2 + 4 * (a + b + c) + 9
        w ≤ 8 * ((d * j + t : ℕ) : ℤ) ∧
        8 * ((d * j + t : ℕ) : ℤ) + 16 ≤ w + 8 * (d : ℤ)) :
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ d * q + t ∧ d * q + t ≤ s + (d - 2) := by
  obtain ⟨j, _, _, a, b, c, pa, pb, pc, e, lo, hi⟩ := witness
  have small : j ≤ q := by
    have v := sq_nonneg a
    have u := sq_nonneg b
    have w := sq_nonneg c
    omega
  have norm : a.natAbs^2 + b.natAbs^2 + c.natAbs^2 = 8 * (q - j) + 3 := by
    zify
    simp only [sq_abs]
    omega
  obtain ⟨oa, ob, oc⟩ := odd_point norm
  obtain ⟨x, ax, xx⟩ := coordinate pa oa
  obtain ⟨y, by', yy⟩ := coordinate pb ob
  obtain ⟨z, cz, zz⟩ := coordinate pc oc
  have sum : x.choose 2 + y.choose 2 + z.choose 2 + j = q := by omega
  have eq := congrArg (d * ·) sum
  rw [Nat.mul_add] at eq
  exact realize (x := x) (y := y) (z := z) hd (by omega) (by omega) (by omega)

theorem root_bound (x : ℕ) (h : x.choose 2 ≤ q) : x ≤ Nat.sqrt (2 * q) + 1 := by
  cases x with
  | zero => omega
  | succ x =>
    have g : x * x ≤ 2 * q := by nlinarith only [h, twice (x + 1), Nat.zero_le x]
    have s := Nat.le_sqrt.mpr g
    omega

theorem to_band (hd : 3 ≤ d) (ht : t < d)
    (hit : ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ d * q + t ∧ d * q + t ≤ s + (d - 2)) :
    ∃ j : ℕ,
      2 * (q - j) ≤ (d * j + t)^2 ∧
      j * (d + 2) ≤ 2 * q + 3 * Nat.sqrt (2 * q) + d + 1 ∧
      ∃ a b c : ℤ, -1 ≤ a ∧ -1 ≤ b ∧ -1 ≤ c ∧
        a^2 + b^2 + c^2 + 8 * (j : ℤ) = 8 * (q : ℤ) + 3 ∧
        let w := b^2 + 2 * c^2 + 4 * (a + b + c) + 9
        w ≤ 8 * ((d * j + t : ℕ) : ℤ) ∧
        8 * ((d * j + t : ℕ) : ℤ) + 16 ≤ w + 8 * (d : ℤ) := by
  obtain ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩, lo, hi⟩ := hit
  dsimp only at lo hi
  rw [unpack] at lo hi
  let L := x.choose 2 + y.choose 2 + z.choose 2
  let H := x + y + z
  have z₁ : L ≤ q := by
    by_contra! bad
    have f := Nat.mul_le_mul_left d (show q + 1 ≤ L by omega)
    rw [Nat.mul_succ] at f
    unfold L at f
    omega
  obtain ⟨j, v⟩ := Nat.exists_eq_add_of_le z₁
  have sum : d * q = d * L + d * j := by rw [v, Nat.mul_add]
  have r : H + y.choose 2 + 2 * z.choose 2 ≤ d * j + t ∧
      d * j + t + 2 ≤ H + y.choose 2 + 2 * z.choose 2 + d := by
    unfold L at sum
    unfold H
    omega
  have Hlo : 2 * L ≤ H^2 := by
    unfold L H
    nlinarith [twice x, twice y, twice z]
  have Hhi : H ≤ 3 * Nat.sqrt (2 * q) + 3 := by
    unfold L at z₁
    have i := root_bound x (by omega : x.choose 2 ≤ q)
    have k := root_bound y (by omega : y.choose 2 ≤ q)
    have g := root_bound z (by omega : z.choose 2 ≤ q)
    unfold H
    omega
  refine ⟨j, ?_, ?_, 2 * (x : ℤ) - 1, 2 * (y : ℤ) - 1, 2 * (z : ℤ) - 1,
    by omega, by omega, by omega, ?_, ?_⟩
  · have k := Nat.pow_le_pow_left (show H ≤ d * j + t by omega) 2
    omega
  · rw [Nat.mul_add, Nat.mul_comm j d]
    unfold L at v
    omega
  · unfold L at v
    have a := twice x
    have b := twice y
    have c := twice z
    zify at a b c v
    nlinarith only [v, a, b, c]
  dsimp only
  have e : (2 * (y : ℤ) - 1)^2 + 2 * (2 * (z : ℤ) - 1)^2 +
      4 * (2 * (x : ℤ) - 1 + (2 * (y : ℤ) - 1) + (2 * (z : ℤ) - 1)) + 9 =
      8 * ((H + y.choose 2 + 2 * z.choose 2 : ℕ) : ℤ) := by
    have b := twice y
    have c := twice z
    zify at b c
    unfold H
    push_cast
    nlinarith only [b, c]
  rw [e]
  omega

end Bands

namespace Bands

open OeisA160324

theorem quadratic_levels (q d t : ℕ) (h : 30000 ≤ q) (hd : 3 ≤ d)
    (fit : 2 * q ≤ 3 * d + 7) (ht : t < d) :
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ d * q + t ∧ d * q + t ≤ s + (d - 2) := by
  apply sharp (P := fun n =>
    ∃ x y z : Fin (q + 2),
      let s := polygonalNumber (d + 2) x.val + polygonalNumber (d + 3) y.val +
        polygonalNumber (d + 4) z.val
      s ≤ n ∧ n ≤ s + (d - 2)) _ h fit t ht
  intro a b c u lev e n lo hi
  rw [←e] at lo hi
  exact realize hd lev lo hi

end Bands

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture4_R1.H2 := by
  intro finite tail q d hd t
  by_cases f : q < 30000
  · exact finite q f d hd t
  by_cases r : 2 * q ≤ 3 * d.val + 7
  · exact Bands.quadratic_levels q d.val t.val (by omega) hd r t.isLt
  exact Bands.from_band hd (tail q d.val t.val (by omega) hd (by omega) t.isLt)

end OMA.R_OeisA160324_conjecture4_R1_H2_R2
