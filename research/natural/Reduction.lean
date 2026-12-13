import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1
import Mathlib

-- Reduction OeisA160324.conjecture2.R1.H1.R1.H1.R2
-- Credit: @jmillertasirio

/-!
# An ordinary square, pentagonal and hexagonal number

We prove the result unconditionally up to 10^9 and in the 23 classes of
n modulo 35 where 6n+1 is not a square modulo 35. The two remaining
hypotheses ask for Eisenstein norms in explicit sectors on the six
nonunit and six unit square residues respectively.

A primitive point of norm 12n+2 exists by the three-square theorem and
quaternion lifting. Try all 16 projections to the diagonal form, keeping
the four with the required residues. At a missed n each projection forces
a disjunction of two strict homogeneous inequalities.

If -(12n+2) is a nonzero square modulo p = 5 or 7, attach a projective
direction modulo p. Each of 51 or 92 states has two reflections of
denominator 3 and two similarities giving moves of denominator p.
The latter give eight more disjunctions. Partition the resulting cones,
discard impossible transitions by exact positive linear dependencies,
and assign ranks. All surviving cells have short axes. Both 3-reflections
transport the axes, forcing divisibility of a cross product by every
power of 3. Primitivity then forces n ≤ 26.

The packed data are checked by the kernel. No assumption about the
generator, number of cells or ranks is used for soundness. The final
section also proves the reverse implication for the sector criterion.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166). Only the three-square theorem is needed here.

open MeasureTheory

namespace Ordinary456.Legendre

/-- `k` is a sum of three squares. -/
private def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

end Ordinary456.Legendre

/- Integer vector calculations for the square, pentagonal and hexagonal problem. -/
namespace Ordinary456

private structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

private structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

private def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

private def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

private def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

private def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

private def V.zero : V := ⟨0,0,0⟩

private def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

private def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
private def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
private def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
private def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
private def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
private def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩
private def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

private def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

private def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

private def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

private def M.tr (A : M) : M := ⟨A.c₁, A.c₂, A.c₃⟩

private def red (v : V) (p : ℤ) : V := ⟨v.x%p,v.y%p,v.z%p⟩

private def norm (v : V) : ℤ := v.dot v

private def Primitive (t : V) : Prop := ∃ u : V, u.dot t = 1

theorem V.ext {x y : V} (a : x.x=y.x) (b : x.y=y.y) (c : x.z=y.z) : x=y := by
  cases x
  cases y
  simp_all

theorem sqs (v : V) : norm v=v.x^2+v.y^2+v.z^2 := by simp [norm,V.dot,sq]

theorem ev_mul (A B : M) (x : V) : (A.mul B).ev x=A.ev (B.ev x) := by
  apply V.ext <;> simp only [M.mul,M.ev,V.row,V.dot,M.c₁,M.c₂,M.c₃] <;> ring

theorem dot_row (r x : V) (A : M) : (r.row A).dot x=r.dot (A.ev x) := by
  simp only [V.dot,V.row,M.ev,M.c₁,M.c₂,M.c₃]
  ring

theorem transpose (A : M) (x v : V) : (A.ev x).dot v=x.dot (A.tr.ev v) := by
  simp only [M.ev,V.dot,M.tr,M.c₁,M.c₂,M.c₃]
  ring

theorem dot_scale (t u : V) (s : ℤ) : (t.scale s).dot u=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem right_scale (t u : V) (s : ℤ) : t.dot (u.scale s)=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem dot_add (u v t : V) : (u.add v).dot t=u.dot t+v.dot t := by
  simp only [V.dot,V.add]
  ring

theorem norm_scale (x : V) (s : ℤ) : norm (x.scale s)=s^2*norm x := by
  rw [norm,dot_scale,right_scale,norm,sq,mul_assoc]

theorem ev_scale (A : M) (d : ℤ) (x : V) : (A.scale d).ev x=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, M.scale, V.dot, V.scale] <;> ring

theorem scale_ev (A : M) (x : V) (d : ℤ) : A.ev (x.scale d)=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, V.dot, V.scale] <;> ring

theorem ev_id (x : V) : ident.ev x=x := by
  simp [ident,M.ev,V.dot]

theorem similar {A : M} {k : ℤ} (h : A.tr.mul A=ident.scale k) (x : V) :
    norm (A.ev x)=k*norm x := by
  rw [norm,transpose,←ev_mul,h,ev_scale,ev_id,right_scale,norm]

end Ordinary456

/-
A primitive integral point on every sphere of norm 12n+2.
Lift a squarefree norm by conjugation with prime-norm quaternions.
Choosing the sign of a unit coordinate keeps the point primitive.
-/
namespace Ordinary456

theorem of_sf {v : V} {m : ℕ} (e : norm v=m) (sf : Squarefree m) :
    Primitive v := by
  let d : ℤ := Int.gcd v.y v.z
  let g := Int.gcd v.x d
  have gx : (g:ℤ) ∣ v.x := Int.gcd_dvd_left _ _
  have gd : (g:ℤ) ∣ d := Int.gcd_dvd_right _ _
  have gy : (g:ℤ) ∣ v.y := gd.trans (Int.gcd_dvd_left _ _)
  have gz : (g:ℤ) ∣ v.z := gd.trans (Int.gcd_dvd_right _ _)
  have dv : (g:ℤ)*(g:ℤ) ∣ (m:ℤ) := by
    rw [←e,sqs,sq,sq,sq]
    exact dvd_add (dvd_add (mul_dvd_mul gx gx) (mul_dvd_mul gy gy)) (mul_dvd_mul gz gz)
  have one : g=1 := Nat.isUnit_iff.mp (sf g (by exact_mod_cast dv))
  let s := Int.gcdB v.x d
  refine ⟨⟨v.x.gcdA d, s*v.y.gcdA v.z, s*v.y.gcdB v.z⟩,?_⟩
  have h : (1:ℤ)=v.x*(v.x.gcdA d)+d*s := by
    rw [←Int.gcd_eq_gcd_ab]
    exact_mod_cast one.symm
  have hh : d=v.y*v.y.gcdA v.z+v.z*v.y.gcdB v.z := Int.gcd_eq_gcd_ab _ _
  simp only [V.dot]
  linear_combination -h-s*hh

theorem permute {v : V} (h : Primitive v) {p : ℤ} (hp : Prime p) :
    ∃ t, Primitive t ∧ norm t=norm v ∧ ¬p ∣ t.x := by
  obtain ⟨u,hu⟩ := h
  by_cases x : p ∣ v.x
  · by_cases y : p ∣ v.y
    · have z : ¬p ∣ v.z := by
        intro hz
        apply hp.not_dvd_one
        rw [←hu]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
          (dvd_mul_of_dvd_right hz _)
      refine ⟨⟨v.z,v.y,v.x⟩,⟨⟨u.z,u.y,u.x⟩,?_⟩,?_,z⟩
      · simp only [V.dot] at hu ⊢
        linear_combination hu
      · rw [sqs,sqs]
        ring
    refine ⟨⟨v.y,v.x,v.z⟩,⟨⟨u.y,u.x,u.z⟩,?_⟩,?_,y⟩
    · simpa only [V.dot,add_comm (u.x*v.x)] using hu
    · rw [sqs,sqs]
      ring
  exact ⟨v,⟨u,hu⟩,rfl,x⟩

theorem split_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ 0<a^2+b^2 ∧ a^2+b^2<p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have no (w : ℕ) : p ≠ w^2 := fun e => hp.prime.not_isSquare ⟨w,by rwa [←sq]⟩
  by_cases u : a^2+b^2=0
  · exact ⟨a,c,b,d,by omega,by have := no d;omega,by have := no c;omega⟩
  by_cases v : c^2+d^2=0
  · exact ⟨a,c,b,d,by omega,by have := no b;omega,by have := no a;omega⟩
  exact ⟨a,b,c,d,h,by omega,by omega⟩

private def quat (a b c d : ℤ) : M :=
  ⟨⟨a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c)⟩,
   ⟨2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b)⟩,
   ⟨2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2⟩⟩

set_option maxHeartbeats 2400000 in
theorem quat_mul (a b c d : ℤ) :
    (quat a b c d).tr.mul (quat a b c d) = ident.scale ((a^2+b^2+c^2+d^2)^2) := by
  simp only [quat,M.tr,M.mul,ident,M.scale,V.row,V.dot,M.c₁,M.c₂,M.c₃,V.scale,M.mk.injEq,V.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> ring

theorem choose_quat {p : ℕ} (hp : p.Prime) (hp2 : ¬(p:ℤ) ∣ 2) :
    ∃ A : M, A.tr.mul A=ident.scale ((p:ℤ)^2) ∧ ¬(p:ℤ) ∣ A.u.x := by
  obtain ⟨a,b,c,d,h,lo,hi⟩ := split_prime p hp
  have e : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast h
  refine ⟨quat a b c d,by rw [quat_mul,e],?_⟩
  intro hd
  have dv : (p:ℤ) ∣ 2*((a:ℤ)^2+b^2) := by
    rw [show 2*((a:ℤ)^2+b^2)=p+(quat a b c d).u.x by rw [←e]; dsimp [quat]; ring]
    exact dvd_add (dvd_refl _) hd
  have d' := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).resolve_left hp2
  exact (not_le_of_gt hi) (Nat.le_of_dvd lo (by exact_mod_cast d'))

theorem primitive_image {A : M} {v : V} {p : ℤ} (hp : Prime p)
    (id : A.tr.mul A=ident.scale (p^2)) (h : Primitive v) (nd : ¬p ∣ (A.ev v).x) :
    Primitive (A.ev v) := by
  obtain ⟨w,hw⟩ := h
  have gcd : IsCoprime (p^2) (A.ev v).x := (hp.coprime_iff_not_dvd.mpr nd).pow_left
  obtain ⟨s,t,e⟩ := gcd
  have dot : (A.ev w).dot (A.ev v)=p^2 := by
    rw [transpose,←ev_mul,id,ev_scale,ev_id,right_scale,hw,mul_one]
  refine ⟨((A.ev w).scale s).add ⟨t,0,0⟩,?_⟩
  rw [dot_add,dot_scale,dot]
  simpa [V.dot] using e

theorem primitive_mul {v : V} {p : ℕ} (hp : p.Prime) (hp2 : ¬(p:ℤ) ∣ 2)
    (h : Primitive v) : ∃ t, Primitive t ∧ norm t=(p:ℤ)^2*norm v := by
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x,px,ex,nx⟩ := permute h prime
  obtain ⟨A,id,nd⟩ := choose_quat hp hp2
  by_cases u : (p:ℤ) ∣ (A.ev x).x
  · let y : V := ⟨-x.x,x.y,x.z⟩
    have py : Primitive y := by
      obtain ⟨w,hw⟩ := px
      exact ⟨⟨-w.x,w.y,w.z⟩,by simpa [V.dot,y] using hw⟩
    have ey : norm y=norm x := by simp [sqs,y]
    refine ⟨A.ev y,primitive_image prime id py ?_,by rw [similar id,ey,ex]⟩
    intro f
    have e : (A.ev x).x-(A.ev y).x=2*(A.u.x*x.x) := by dsimp [y,M.ev,V.dot];ring
    have g := dvd_sub u f
    rw [e] at g
    exact nx ((prime.dvd_or_dvd ((prime.dvd_or_dvd g).resolve_left hp2)).resolve_left nd)
  exact ⟨A.ev x,primitive_image prime id px u,by rw [similar id,ex]⟩

theorem lift_all {v : V} (h : Primitive v) (s : ℕ) (hs : s%2=1) :
    ∃ t, Primitive t ∧ norm t=(s:ℤ)^2*norm v := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases f : s=1
    · exact ⟨v,h,by simp [f]⟩
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd f
    have hp2 : ¬(p:ℤ) ∣ 2 := by
      intro d
      have u := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp d)
      rw [u] at hps
      omega
    let k := s/p
    have e : s=p*k := (Nat.mul_div_cancel' hps).symm
    have hk : k%2=1 := by
      have : (p%2)*(k%2)%2=1 := (Nat.mul_mod p k 2).symm.trans (e ▸ hs)
      by_contra h0
      simp [show k%2=0 by omega] at this
    obtain ⟨w,pw,ew⟩ := ih k (Nat.div_lt_self (by omega) hp.one_lt) hk
    obtain ⟨t,pt,et⟩ := primitive_mul hp hp2 pw
    refine ⟨t,pt,?_⟩
    rw [et,ew,e,Nat.cast_mul]
    ring

theorem primitive_sphere (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 := by
  obtain ⟨m,s,e,sf⟩ := Nat.sq_mul_squarefree (12*n+2)
  have hs : s%2=1 := by
    by_contra h
    obtain ⟨t, rfl⟩ : ∃ t, s=2*t := ⟨s/2,by omega⟩
    have : 4*(t^2*m)=12*n+2 := by rw [←e];ring
    omega
  have hm : m%4=2 := by
    have g : s^2%4=1 := by
      rw [Nat.pow_mod]
      rcases (show s%4=1 ∨ s%4=3 by omega) with h|h <;> rw [h]
    have k := Nat.mul_mod (s^2) m 4
    rw [e,g] at k
    omega
  obtain ⟨x,y,z,h⟩ := Legendre.three_squares_squarefree m sf (by omega)
  let v : V := ⟨x,y,z⟩
  have hv : norm v=m := by rw [sqs];dsimp [v];exact_mod_cast h
  obtain ⟨t,pt,et⟩ := lift_all (of_sf hv sf) s hs
  refine ⟨t,pt,?_⟩
  rw [et,hv]
  exact_mod_cast e

end Ordinary456

/-
# Three-square coordinates and normalization

Odd coordinates come first. We may orient them so their residues modulo
four are both one higher than the third coordinate. Only two residue
vectors are then possible. We still have the two symmetries given by
interchanging the odd coordinates or negating the even coordinate.
-/

namespace Ordinary456
open OeisA160324

private def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z=n

theorem poly (k t : ℕ) :
    2*(polygonalNumber k t:ℤ)=((k-2:ℕ):ℤ)*t*((t:ℤ)-1)+2*t := by
  have h : 2*((t*(t-1)/2:ℕ):ℤ)=(t:ℤ)*((t:ℤ)-1) := by
    have f : 2*(t*(t-1)/2)=t*(t-1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
    have g : 2*((t*(t-1)/2:ℕ):ℤ)=((t*(t-1):ℕ):ℤ) := by exact_mod_cast f
    cases t with
    | zero => simp
    | succ t =>
      rw [g,Nat.add_sub_cancel]
      push_cast
      ring
  simp only [polygonalNumber,Nat.cast_add,Nat.cast_mul]
  linear_combination ((k-2:ℕ):ℤ)*h

-- Bounding the three indices adapts the merged finite proof by @Williamnowak.
theorem counted {n : ℕ} (h : Good n) : 0<OeisA160324.a n := by
  obtain ⟨x,y,z,e⟩ := h
  have p := poly 5 y
  have q := poly 6 z
  change 2*(OeisA160324.pentagonal y:ℤ)=3*(y:ℤ)*(y-1)+2*y at p
  change 2*(hexagonal z:ℤ)=4*(z:ℤ)*(z-1)+2*z at q
  have hy : y^2 ≤ OeisA160324.pentagonal y := by
    have l : (y:ℤ)≤(y:ℤ)^2 := by exact_mod_cast (by simpa [sq] using Nat.le_mul_self y : y≤y^2)
    exact_mod_cast (show (y:ℤ)^2≤(OeisA160324.pentagonal y:ℤ) by nlinarith only [p,l])
  have hz : z^2 ≤ hexagonal z := by
    have l : (z:ℤ)≤(z:ℤ)^2 := by exact_mod_cast (by simpa [sq] using Nat.le_mul_self z : z≤z^2)
    exact_mod_cast (show (z:ℤ)^2≤(hexagonal z:ℤ) by nlinarith only [q,l])
  have ux := Nat.le_sqrt'.mpr (show x^2≤n by omega)
  have uy := Nat.le_sqrt'.mpr (show y^2≤n by omega)
  have uz := Nat.le_sqrt'.mpr (show z^2≤n by omega)
  by_contra! no
  have h0 := Nat.eq_zero_of_le_zero no
  unfold OeisA160324.a at h0
  simp only [Finset.sum_eq_zero_iff,Finset.mem_range] at h0
  have g := h0 x (by omega) y (by omega) z (by omega)
  rw [if_pos e] at g
  omega

theorem squares {n : ℕ} {x u v : ℤ} (eq : 24*(n:ℤ)+4=24*x^2+u^2+3*v^2)
    (hu : u%6=5) (hv : v%4=3) (lu : -1≤u) (lv : -1≤v) : Good n := by
  let y := ((u+1)/6).toNat
  let z := ((v+1)/4).toNat
  have a : u=6*(y:ℤ)-1 := by dsimp [y];omega
  have b : v=4*(z:ℤ)-1 := by dsimp [z];omega
  rw [a,b] at eq
  have p := poly 5 y
  have q := poly 6 z
  change 2*(OeisA160324.pentagonal y:ℤ)=3*(y:ℤ)*(y-1)+2*y at p
  change 2*(hexagonal z:ℤ)=4*(z:ℤ)*(z-1)+2*z at q
  refine ⟨x.natAbs,y,z,?_⟩
  have g : (x.natAbs:ℤ)^2+(OeisA160324.pentagonal y:ℤ)+(hexagonal z:ℤ)=n := by
    rw [Int.natCast_natAbs,sq_abs]
    apply mul_left_cancel₀ (by decide : (24:ℤ)≠0)
    linear_combination -eq+12*p+12*q
  exact_mod_cast g

private def J : V := ⟨1,1,0⟩
private def K : V := ⟨3,3,2⟩

private structure Pt (n : ℕ) (t : V) : Prop where
  eqn : norm t=12*(n:ℤ)+2
  par : red t 4=J ∨ red t 4=K

theorem even_sq (t : ℤ) : t^2%4=t%2 := by
  rw [sq,Int.mul_emod]
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with e|e|e|e <;> rw [e] <;> omega

theorem sort_seed (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 ∧
    t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=0 := by
  obtain ⟨t,ht,e⟩ := primitive_sphere n
  have g := congrArg (·%4) e
  rw [sqs,Int.add_emod (t.x^2+t.y^2),Int.add_emod (t.x^2),even_sq,even_sq,even_sq] at g
  obtain ⟨w,hw⟩ := ht
  by_cases a : t.x%2=0
  · refine ⟨⟨t.z,t.y,t.x⟩,⟨⟨w.z,w.y,w.x⟩,?_⟩,?_,?_,?_,a⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  by_cases b : t.y%2=0
  · refine ⟨⟨t.x,t.z,t.y⟩,⟨⟨w.x,w.z,w.y⟩,?_⟩,?_,?_,?_,b⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  exact ⟨t,⟨w,hw⟩,e,by omega,by omega,by omega⟩

theorem turn {a c : ℤ} (ha : a%2=1) (hc : c%2=0) :
    ∃ b : ℤ, (b=a ∨ b= -a) ∧ b%4=c%4+1 := by
  by_cases h : a%4=c%4+1
  · exact ⟨a,Or.inl rfl,h⟩
  exact ⟨-a,Or.inr rfl,by omega⟩

theorem start (n : ℕ) : ∃ t, Pt n t ∧ Primitive t := by
  obtain ⟨t,⟨w,hw⟩,e,ha,hb,hc⟩ := sort_seed n
  obtain ⟨a,sa,pa⟩ := turn ha hc
  obtain ⟨b,sb,pb⟩ := turn hb hc
  refine ⟨⟨a,b,t.z⟩,⟨?_,?_⟩,?_⟩
  · rw [sqs]
    rw [sqs] at e
    rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> simpa using e
  · simp only [red,J,K,V.mk.injEq]
    omega
  · rcases sa with rfl|rfl <;> rcases sb with rfl|rfl
    · exact ⟨w,hw⟩
    · exact ⟨⟨w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩

end Ordinary456

/- Integral similarities acting on the two residue classes modulo four. -/
namespace Ordinary456

theorem red_dot {t u : V} {m : ℤ} (h : red t m = red u m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : red t m = red u m) (A : M) :
    red (A.ev t) m = red (A.ev u) m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_self (v : V) (m : ℤ) : red (red v m) m = red v m := by
  simp [red]

theorem scale2 (t : V) (s k : ℤ) : (t.scale s).scale k=t.scale (s*k) := by
  simp [V.scale,mul_assoc]

theorem red_right {t u : V} {p : ℤ} (e : red t p=red u p) (c : ℤ) :
    red (t.scale c) p=red (u.scale c) p := by
  have h : t.x ≡ u.x [ZMOD p] := congrArg V.x e
  have i : t.y ≡ u.y [ZMOD p] := congrArg V.y e
  have j : t.z ≡ u.z [ZMOD p] := congrArg V.z e
  exact V.ext (h.mul_right c) (i.mul_right c) (j.mul_right c)

theorem red_factor (t : V) {p k : ℤ} (h : k%p=1%p) : red (t.scale k) p=red t p := by
  have f : k ≡ 1 [ZMOD p] := h
  apply V.ext <;> simp only [red,V.scale]
  · simpa [Int.ModEq] using f.mul_left t.x
  · simpa [Int.ModEq] using f.mul_left t.y
  · simpa [Int.ModEq] using f.mul_left t.z

theorem red_zero (d : ℤ) (t : V) : red (t.scale d) d=V.zero := by
  simp [red,V.scale,V.zero]

theorem get_scale {d : ℤ} {t : V} (e : red t d=V.zero) :
    ∃ y : V, t=y.scale d := by
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.x%d=0 from congrArg V.x e)
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.y%d=0 from congrArg V.y e)
  obtain ⟨c,hc⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.z%d=0 from congrArg V.z e)
  exact ⟨⟨a,b,c⟩,V.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _)) (hc.trans (mul_comm _ _))⟩

theorem left_red {a b p : ℤ} (f : a ≡ b [ZMOD p]) (t : V) :
    red (t.scale a) p=red (t.scale b) p :=
  V.ext (f.mul_left _) (f.mul_left _) (f.mul_left _)

theorem red_norm {t u : V} {m : ℤ} (h : red t m=red u m) :
    norm t ≡ norm u [ZMOD m] := by
  have comm : u.dot t=t.dot u := by dsimp [V.dot];ring
  have g := red_dot h u
  rw [comm] at g
  exact (red_dot h t).trans g

theorem add_red {t u v w : V} {m : ℤ} (h : red t m=red u m) (g : red v m=red w m) :
    red (t.add v) m=red (u.add w) m := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact V.ext (x.add (congrArg V.x g)) (y.add (congrArg V.y g)) (z.add (congrArg V.z g))

theorem cancel_scale {t u : V} {d : ℤ} (h : t.scale d=u.scale d) (hd : d≠0) : t=u :=
  V.ext (mul_right_cancel₀ hd (congrArg V.x h)) (mul_right_cancel₀ hd (congrArg V.y h))
    (mul_right_cancel₀ hd (congrArg V.z h))

private def form (d : ℤ) (A : M) : Bool :=
  decide (A.tr.mul A=ident.scale (d^2)) && decide (d%2=1) &&
    (decide (red (A.ev J) 4=red (J.scale d) 4) || decide (red (A.ev J) 4=red (K.scale d) 4)) &&
    (decide (red (A.ev K) 4=red (J.scale d) 4) || decide (red (A.ev K) 4=red (K.scale d) 4))

theorem back {A : M} {d : ℤ} {t y : V} (f : form d A) (e : A.ev t=y.scale d) :
    A.tr.ev y=t.scale d := by
  simp only [form,Bool.and_eq_true,decide_eq_true_eq] at f
  apply cancel_scale (d:=d) _ (by have := f.1.1.2;omega)
  rw [←scale_ev,←e,←ev_mul,f.1.1.1,ev_scale,ev_id,scale2,sq]

theorem forward {A : M} {d : ℤ} {t y : V} {n : ℕ} (f : form d A)
    (h : Pt n t) (e : A.ev t=y.scale d) : Pt n y := by
  simp only [form,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨fa,odd⟩,fj⟩,fk⟩ := f
  have hd : d≠0 := by omega
  constructor
  · have g := similar fa t
    rw [e,norm_scale,h.eqn] at g
    exact mul_left_cancel₀ (pow_ne_zero _ hd) g
  have h4 : (d*d)%4=(1:ℤ)%4 := by
    rw [Int.mul_emod]
    rcases (show d%4=1 ∨ d%4=3 by omega) with g|g <;> rw [g] <;> decide
  have ok {a b : V} (ha : red t 4=a) (hb : red (A.ev a) 4=red (b.scale d) 4) :
      red y 4=red b 4 := by
    have l := red_ev (red_self t 4) A
    rw [ha,e,hb] at l
    have r := red_right l d
    rw [scale2,scale2,red_factor _ h4,red_factor _ h4] at r
    exact r.symm
  rcases h.par with q|q
  · rcases fj with g|g
    · exact Or.inl (ok q g)
    · exact Or.inr (ok q g)
  rcases fk with g|g
  · exact Or.inl (ok q g)
  · exact Or.inr (ok q g)

theorem unit_move {t : V} {n : ℕ} {A : M} (h : Pt n t) (f : form 1 A) : Pt n (A.ev t) :=
  forward f h (by simp [V.scale])

theorem unit_primitive {t : V} {A : M} (h : Primitive t) (f : form 1 A) : Primitive (A.ev t) := by
  obtain ⟨w,hw⟩ := h
  have b := back (t:=t) (y:=A.ev t) f (by simp [V.scale])
  exact ⟨A.ev w,by rw [transpose,b,right_scale,hw,one_mul]⟩

private def Line (p : ℤ) (t r : V) : Prop := ∃ k : ℤ, red t p=red (r.scale k) p

theorem Line.symm_map {p : ℤ} {t r : V} (h : Line p t r) (A : M) :
    Line p (A.ev t) (A.ev r) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,by rw [←scale_ev];exact red_ev h A⟩

theorem Line.trans {p : ℤ} {t r x : V} (h : Line p t r) (g : Line p r x) : Line p t x := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨l*k,?_⟩
  rw [h,red_right g,scale2]

theorem Line.divisible {p : ℤ} {t r : V} (h : Line p t r) (e : red r p=V.zero) :
    red t p=V.zero := by
  obtain ⟨k,h⟩ := h
  have f := red_right (e.trans (show V.zero=red V.zero p by simp [V.zero,red])) k
  rw [h,f]
  simp [red,V.zero,V.scale]

theorem Line.unscale {p d a : ℤ} {t r : V} (g : (d*a)%p=1%p)
    (h : Line p (t.scale d) r) : Line p t r := by
  apply Line.trans _ h
  exact ⟨a,by rw [scale2,red_factor _ g]⟩

private def Tag (p : ℤ) (t w r : V) : Prop := red t 3=w ∧ Line p t r

theorem move_p {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t) (e : Tag p t w r)
    (g : (p*b)%3=1) {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    ∃ y, Pt n y ∧ A.ev t=y.scale p ∧ red (A.tr.ev y) p=V.zero ∧
      red y 3=red ((A.ev w).scale b) 3 := by
  obtain ⟨y,eq⟩ := get_scale ((e.2.symm_map A).divisible d)
  refine ⟨y,forward f h eq,eq,by rw [back f eq,red_zero],?_⟩
  have l := red_ev (red_self t 3) A
  rw [e.1,eq] at l
  rw [red_right l b,scale2,red_factor _ (show (p*b)%3=1%3 from g)]

end Ordinary456

/-
# The two sign conditions

A test has rows r,s,h with 3r(t)^2+s(t)^2+2h(t)^2=6‖t‖².
Use u = -r(t), v = -s(t)/3 and x = h(t)/6. If n is missed,
at least one of r(t),s(t) must be strictly positive.
-/
namespace Ordinary456

private def tests : List M := [
  ⟨⟨-1,0,-1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨-1,0,-1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,1,1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩]

private def testShape (A : M) : Bool :=
  decide (A.tr.mul ⟨A.u.scale 3,A.v,A.w.scale 2⟩=ident.scale 6) &&
    [J,K].all fun x => decide (A.u.dot x%2=1) && decide (A.v.dot x%4=3) &&
                      decide (A.w.dot x%2=0)

theorem shapes : tests.all testShape := by decide +kernel

private def pass (w : V) (A : M) : Bool := decide (red (A.ev w) 3=⟨1,0,0⟩)

private def clauses (w : V) : List (V × V) :=
  (tests.filter (pass w)).map fun A => (A.u,A.v)

private def Forces (L : List (V × V)) (t : V) : Prop :=
  ∀ q ∈ L, 0<q.1.dot t ∨ 0<q.2.dot t

theorem sign_eq {A : M} (ok : testShape A) (t : V) :
    3*(A.u.dot t)^2+(A.v.dot t)^2+2*(A.w.dot t)^2=6*norm t := by
  let S : M := ⟨A.u.scale 3,A.v,A.w.scale 2⟩
  have g : A.tr.mul S=ident.scale 6 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  have e : (A.ev t).dot (S.ev t)=6*norm t := by
    rw [transpose,←ev_mul,g,ev_scale,ev_id,right_scale,norm]
  rw [←e]
  simp only [S,M.ev,V.dot,V.scale]
  ring

theorem sign_res {n : ℕ} {t : V} (pt : Pt n t) {A : M} (ok : testShape A) :
    A.u.dot t%2=1 ∧ A.v.dot t%4=3 ∧ A.w.dot t%2=0 := by
  have mem : red t 4 ∈ [J,K] := by simpa using pt.par
  have j := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  have v : A.v.dot (red t 4)%4=A.v.dot t%4 := red_dot (red_self t 4) _
  have u : A.u.dot (red t 4)%4=A.u.dot t%4 := red_dot (red_self t 4) _
  have w : A.w.dot (red t 4)%4=A.w.dot t%4 := red_dot (red_self t 4) _
  omega

theorem signs {n : ℕ} {t w : V} (pt : Pt n t) (e : red t 3=w)
    (bad : ¬Good n) : Forces (clauses w) t := by
  rintro q hq
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ha,hg⟩ := List.mem_filter.mp ha
  have ok := List.all_eq_true.mp shapes A ha
  have eq := sign_eq ok t
  rw [pt.eqn] at eq
  have r := sign_res pt ok
  have f : red (A.ev t) 3=⟨1,0,0⟩ := by
    rw [←red_ev (red_self t 3) A,e]
    exact of_decide_eq_true hg
  simp only [red,M.ev,V.mk.injEq] at f
  change 0<A.u.dot t ∨ 0<A.v.dot t
  by_contra! h
  let x := A.w.dot t/6
  let v := -(A.v.dot t/3)
  have k : A.w.dot t=6*x := by dsimp [x];omega
  have l : A.v.dot t= -3*v := by dsimp [v];omega
  apply bad
  refine squares (x:=x) (u:= -A.u.dot t) (v:=v) ?_ (by omega) (by omega) (by omega) (by omega)
  rw [k,l] at eq
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination -eq

private def pull (A : M) (q : V × V) := (q.1.row A,q.2.row A)

theorem pulled {x y : V} {L : List (V × V)} {d : ℤ} {A : M}
    (e : A.ev x=y.scale d) (hd : 0<d) (h : Forces L y) : Forces (L.map (pull A)) x := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  simp only [pull,dot_row,e,right_scale]
  exact (h z hz).imp (mul_pos hd) (mul_pos hd)

private def remote (w : V) (A : M) (b : ℤ) :=
  (clauses (red ((A.ev w).scale b) 3)).map (pull A)

theorem foreign {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t)
    (e : Tag p t w r) (bad : ¬ Good n) (g : (p*b)%3=1) (hp : 0<p)
    {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    Forces (remote w A b) t := by
  obtain ⟨y,py,eq,_,wy⟩ := move_p h e g f d
  exact pulled eq hp (signs py wy bad)

theorem Forces.join {L R : List (V × V)} {x : V} (h : Forces L x) (g : Forces R x) :
    Forces (L++R) x := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (g q)

end Ordinary456

/- Linear certificates for sign obstructions. -/
namespace Ordinary456

private def Positive (v : V) (C : List V) : Prop := ∀ r ∈ C, 0 < r.dot v

private def witness (a b c d : V) (w x y z : ℤ) : Bool :=
  decide (0 < w) && decide (0 ≤ x) && decide (0 ≤ y) && decide (0 ≤ z) &&
  decide ((((a.scale w).add (b.scale x)).add (c.scale y)).add (d.scale z) = V.zero)

theorem witness_false {a b c d : V} {w x y z : ℤ} {t : V}
    (ha : 0 < a.dot t) (hb : 0 < b.dot t) (hc : 0 < c.dot t) (hd : 0 < d.dot t)
    (h : witness a b c d w x y z) : False := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hw,hx⟩,hy⟩,hz⟩,e⟩
  have g := congrArg (fun i : V => i.dot t) e
  rw [dot_add,dot_add,dot_add,dot_scale,dot_scale,dot_scale,dot_scale] at g
  have q := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hw ha) (mul_nonneg hx hb.le))
      (mul_nonneg hy hc.le)) (mul_nonneg hz hd.le)
  rw [g] at q
  simp [V.zero,V.dot] at q

/-- Up to four indices. Use the minors or the Gram
identity to recover the integer weights, then verify them directly. -/
private def circuit (C : List V) (E : V) (w : ℕ) : Bool :=
  let a := C[w%64]?.getD E
  let b := C[(w >>> 6)%64]?.getD E
  let c := C[(w >>> 12)%64]?.getD E
  let d := C[(w >>> 18)%64]?.getD E
  if (w >>> 12)%64 = 63 then
    witness a b c d (b.dot b) (-(a.dot b)) 0 0
  else if (w >>> 18)%64 = 63 then
    let f := a.cross b
    witness a b c d ((b.cross c).dot f) ((c.cross a).dot f) (f.dot f) 0
  else
    let f := a.cross b
    let g := c.cross d
    witness a b c d |b.dot g| |a.dot g| |d.dot f| |c.dot f|

private def conflict (C : List V) (w : ℕ) : Bool :=
  match C with
  | [] => false
  | a::as => circuit (a::as) a w

theorem conflict_false {C : List V} {v : V} {w : ℕ}
    (h : Positive v C) (g : conflict C w) : False := by
  cases C with
  | nil => contradiction
  | cons E D =>
  let C := E::D
  change circuit C E w = true at g
  have ok (i : ℕ) : 0 < (C[i]?.getD E).dot v := by
    cases e : C[i]? with
    | none => exact h E (List.mem_cons_self ..)
    | some r => exact h r (List.mem_of_getElem? e)
  unfold circuit at g
  dsimp only at g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  exact witness_false (ok _) (ok _) (ok _) (ok _) g

/-- The two data fields store homogeneous inequalities and the leaf certificate. -/
private structure Cell where
  rows : List V
  code : ℕ

private def Cell.rank (c : Cell) : ℕ := c.code%32
private def Cell.lane (c : Cell) : ℕ := (c.code >>> 5)%4
private def Cell.axis (c : Cell) : V :=
  ⟨((c.code >>> 7)%64 : ℕ)-(32:ℤ), ((c.code >>> 13)%64 : ℕ)-(32:ℤ), ((c.code >>> 19)%64 : ℕ)-(32:ℤ)⟩

private structure Tree where
  nodes : ℕ
  cuts : List V
  leaves : List ℕ

private def branch (q : V × V) (i : ℕ) :=
  if i%2=0 then (q.1, some q.2) else (q.2, some q.1)

private def splitAt (F : List (V × V)) (cuts : List V) (i : ℕ) : V × Option V :=
  let q := if i<24 then
    match F[i/2]? with
    | some z => branch z i
    | none => (V.zero,none)
  else (cuts[i-24]?.getD V.zero, none)
  if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)

private def reject (q : V × Option V) (L : List V) : List V :=
  (q.1.scale (-1)) :: (q.2.toList ++ L)

theorem odd_row {n : ℕ} {t a : V} (pt : Pt n t) (e : (a.x+a.y)%2=1) :
    a.dot t≠0 := by
  have g : red t 2=red J 2 := by
    have f := pt.par
    simp only [red,J,K,V.mk.injEq] at f ⊢
    omega
  have r : a.dot t%2=a.dot J%2 := red_dot g _
  rw [show a.dot J=a.x+a.y by simp [V.dot,J],e] at r
  intro k
  rw [k] at r
  contradiction

theorem branch_forced {t : V} {F : List (V × V)} (h : Forces F t)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    (q.1.x+q.1.y)%2=1 ∧ (0<q.1.dot t ∨ Positive t q.2.toList) := by
  have aux (q : V × Option V) (g : 0<q.1.dot t ∨ Positive t q.2.toList) :
      let u := if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)
      (u.1.x+u.1.y)%2=1 ∧ (0<u.1.dot t ∨ Positive t u.2.toList) := by
    dsimp only
    split
    · exact ⟨by assumption,g⟩
    simp [Positive]
  unfold splitAt
  apply aux
  split
  · split
    next z hz =>
      have k := h z (List.mem_of_getElem? hz)
      unfold branch
      split
      · simpa [Positive] using k
      · simpa [Positive] using k.symm
    · simp [Positive]
  · simp [Positive]

theorem alternatives {n : ℕ} {t : V} {F : List (V × V)} {L : List V}
    (pt : Pt n t) (h : Forces F t) (g : Positive t L)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    Positive t (q.1::L) ∨ Positive t (reject q L) := by
  let q := splitAt F cuts i
  obtain ⟨f,b⟩ := branch_forced h cuts i
  by_cases e : 0 < q.1.dot t
  · exact Or.inl (by simpa only [Positive,List.forall_mem_cons] using And.intro e g)
  have z : 0 < (q.1.scale (-1)).dot t := by
    rw [dot_scale]
    have := odd_row pt f
    change q.1.dot t≠0 at this
    omega
  right
  have k : Positive t q.2.toList := b.resolve_left e
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact z
  exact (List.mem_append.mp hr).elim (k r) (g r)

/-- Preorder with 32-bit words. A fork holds its row selector and the
offset to the right subtree. A leaf holds a contradiction or a table index. -/
private def readCells (F : List (V × V)) (T : Tree) : ℕ → ℕ → List V → List Cell
  | 0, _, L => [⟨L,0⟩]
  | d+1, i, L =>
    let j := (T.nodes >>> (i*32))%4294967296
    if j%2=0 then
      [⟨L,if j%4=0 then (j >>> 2)*128 else T.leaves[j >>> 2]?.getD 0⟩]
    else
      let q := splitAt F T.cuts ((j >>> 1)%256)
      readCells F T d (i+1) (q.1::L) ++ readCells F T d (i+(j >>> 9)) (reject q L)

theorem covered {n : ℕ} {t : V} {F : List (V × V)}
    (pt : Pt n t) (h : Forces F t) (T : Tree) (d i : ℕ) {L : List V}
    (g : Positive t L) : ∃ c ∈ readCells F T d i L, Positive t c.rows := by
  induction d generalizing i L with
  | zero => exact ⟨_,List.mem_singleton_self _,g⟩
  | succ d ih =>
    rw [readCells]
    dsimp only
    split
    · exact ⟨_,List.mem_singleton_self _,g⟩
    let j := (T.nodes >>> (i*32))%4294967296
    rcases alternatives pt h g T.cuts ((j >>> 1)%256) with a|a
    · obtain ⟨c,hc,e⟩ := ih (i+1) a
      exact ⟨c,List.mem_append_left _ hc,e⟩
    obtain ⟨c,hc,e⟩ := ih (i+(j >>> 9)) a
    exact ⟨c,List.mem_append_right _ hc,e⟩

end Ordinary456

/-
# Rigidity along the two reflections

At each surviving cell the certificate proposes a short axis. Both
3-reflections transport the axis (up to sign) into the next axis.
Induct on the exponent to show that the cross product is divisible by
every power of 3. The two mirrors and the axis are independent modulo 3.
-/
namespace Ordinary456

private def co (A : M) : M := ⟨A.v.cross A.w, A.w.cross A.u, A.u.cross A.v⟩

theorem cross_ev (A : M) (t a : V) :
    (A.ev t).cross (A.ev a)=(co A).ev (t.cross a) := by
  apply V.ext <;> simp only [co,M.ev,V.dot,V.cross] <;> ring

theorem cross_scale (t a : V) (d e : ℤ) :
    (t.scale d).cross (a.scale e)=(t.cross a).scale (d*e) := by
  apply V.ext <;> simp only [V.scale,V.cross] <;> ring

private def mirror (g : V) : M :=
  (ident.scale 3).sub ⟨g.scale (2*g.x), g.scale (2*g.y), g.scale (2*g.z)⟩

theorem mirror_ev (g v : V) :
    (mirror g).ev v=(v.scale 3).add (g.scale (-2*g.dot v)) := by
  apply V.ext <;> simp only [mirror,M.ev,V.dot,V.scale,V.add,M.sub,V.sub,M.scale,ident] <;> ring

private def coTest (A : M) : Bool := decide (co A=A.scale 3) || decide (co A=A.scale (-3))

private def aligned (A : M) (a b : V) : Bool :=
  decide (A.ev a=b.scale 3) || decide (A.ev a=b.scale (-3))

theorem cross_step {t a y b u v : V} {A : M} {m : ℤ} (hm : m≠0)
    (ha : coTest A) (hb : aligned A a b) (e : A.ev t=y.scale 3)
    (h : t.cross a=u.scale m) (g : y.cross b=v.scale m) :
    red (A.ev u) 3=V.zero := by
  simp only [coTest,aligned,Bool.or_eq_true,decide_eq_true_eq] at ha hb
  obtain ⟨i,hi,f⟩ : ∃ i : ℤ, i*i=1 ∧ co A=A.scale (3*i) := by
    rcases ha with h|h
    · exact ⟨1,by decide,h⟩
    exact ⟨-1,by decide,by simpa using h⟩
  obtain ⟨j,k⟩ : ∃ j : ℤ, A.ev a=b.scale (3*j) := by
    rcases hb with h|h
    · exact ⟨1,h⟩
    exact ⟨-1,by simpa using h⟩
  have w := cross_ev A t a
  rw [e,k,cross_scale,g,h,f,ev_scale,scale_ev,scale2,scale2] at w
  have hv : (A.ev u).scale i=(v.scale j).scale 3 := by
    apply cancel_scale (d:=m*3) _ (by exact mul_ne_zero hm (by decide))
    rw [scale2,scale2,scale2,show i*(m*3)=m*(3*i) by ring,show j*(3*(m*3))=m*(3*(3*j)) by ring]
    exact w.symm
  have r := congrArg (fun t : V => t.scale i) hv
  simp only [scale2] at r
  rw [hi,show j*3*i=j*i*3 by ring,←scale2] at r
  simpa [V.scale] using (show red ((A.ev u).scale 1) 3=V.zero by rw [r,red_zero])

theorem mirror_zero {g v : V} (hx : g.x=1) {P : M} (f : form 1 P)
    (h : red ((P.mul (mirror g)).ev v) 3=V.zero) : g.dot v%3=0 := by
  rw [ev_mul] at h
  let w := (mirror g).ev v
  obtain ⟨y,ey⟩ := get_scale h
  have e : w=(P.tr.ev y).scale 3 := by
    have k := back (t:=w) (y:=P.ev w) f (by simp [V.scale])
    rw [ey,scale_ev] at k
    rw [show w.scale 1=w by simp [V.scale]] at k
    exact k.symm
  have hx3 := congrArg V.x e
  dsimp [w] at hx3
  rw [mirror_ev] at hx3
  simp only [V.add,V.scale,hx] at hx3
  omega

theorem orth_axis {t a u : V} {m : ℤ} (hm : m≠0) (e : t.cross a=u.scale m) :
    a.dot u=0 := by
  apply mul_left_cancel₀ hm
  rw [mul_zero,←right_scale,←e]
  simp only [V.cross,V.dot]
  ring

private def independent (g h a : V) : Bool :=
  decide (g.dot (h.cross a)%3≠0)

theorem dual_sum (g h a u : V) :
    u.scale (g.dot (h.cross a)) =
      (((h.cross a).scale (g.dot u)).add ((a.cross g).scale (h.dot u))).add
        ((g.cross h).scale (a.dot u)) := by
  apply V.ext <;> simp only [V.cross,V.scale,V.dot,V.add] <;> ring

theorem pin {g h a u : V} (ok : independent g h a)
    (e : g.dot u%3=0) (f : h.dot u%3=0) (k : a.dot u=0) :
    ∃ v : V, u=v.scale 3 := by
  obtain ⟨i,hi⟩ := Int.dvd_iff_emod_eq_zero.mpr e
  obtain ⟨j,hj⟩ := Int.dvd_iff_emod_eq_zero.mpr f
  let v := ((h.cross a).scale i).add ((a.cross g).scale j)
  have eq : u.scale (g.dot (h.cross a))=v.scale 3 := by
    rw [dual_sum,hi,hj,k]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  apply get_scale
  have d : g.dot (h.cross a)%3≠0 := of_decide_eq_true ok
  have d2 : (g.dot (h.cross a)*g.dot (h.cross a))%3=1%3 := by
    rw [Int.mul_emod]
    rcases (show g.dot (h.cross a)%3=1 ∨ g.dot (h.cross a)%3=2 by omega) with r|r <;>
      rw [r] <;> decide
  rw [←red_factor u d2,←scale2,eq,scale2,mul_comm,←scale2,red_zero]

theorem pow_vanish {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x=0 := by
  by_contra hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x.natAbs (show 1 < (3:ℕ) by decide)
  have g := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr (h k))
  rw [Int.natAbs_pow] at g
  exact Nat.not_le.mpr hk g

theorem parallel {t a : V} (h : ∀ k : ℕ, ∃ v : V, t.cross a=v.scale (3^k)) :
    t.cross a=V.zero := by
  apply V.ext <;> apply pow_vanish <;> intro k <;> obtain ⟨v,e⟩ := h k <;>
    rw [e] <;> simp only [V.scale] <;> exact dvd_mul_left _ _

theorem short {t a : V} {n : ℕ} (pt : Pt n t) (pr : Primitive t)
    (h : t.cross a=V.zero) (lo : 0<norm a) (hi : norm a≤314) : n≤26 := by
  obtain ⟨u,e⟩ := pr
  have l : t.scale (u.dot a)=(a.scale (u.dot t)).add (u.cross (t.cross a)) := by
    apply V.ext <;> simp only [V.scale,V.dot,V.add,V.cross] <;> ring
  rw [e,h,show (a.scale 1).add (u.cross V.zero)=a by simp [V.scale,V.add,V.cross,V.zero]] at l
  rw [←l,norm_scale,pt.eqn] at lo hi
  have g : 1≤(u.dot a)^2 := by
    have pos := sq_nonneg (u.dot a)
    by_contra! k
    rw [show (u.dot a)^2=0 by omega,zero_mul] at lo
    omega
  have z := mul_le_mul_of_nonneg_right g (show 0≤12*(n:ℤ)+2 by omega)
  omega

end Ordinary456

/- Tables of projective residues and instructions for normalizing a point. -/
namespace Ordinary456

private structure State where
  w : V
  r : V
  g : V
  h : V
  A : M
  B : M
  T : Tree
  l₀ : ℕ
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ

private structure Book where
  p : ℕ
  b : ℤ
  f : ℤ
  residues : List ℤ
  lines : List V
  proj : ℕ
  states : List State
  roots : ℕ

private def State.cells (s : State) (b : ℤ) : List Cell :=
  readCells (clauses s.w ++ remote s.w s.A b ++ remote s.w s.B b) s.T 32 0 []

private def Hit (B : Book) (n : ℕ) : Prop := (12*(n:ℤ)+2)%B.p∈B.residues

private def rounds (p : ℕ) : List V :=
  (List.range p).flatMap fun (x : ℕ) => (List.range p).flatMap fun (y : ℕ) =>
    (List.range p).map fun (z : ℕ) => ⟨x,y,z⟩

theorem rounds_mem (t : V) {p : ℕ} (hp : 0<(p:ℤ)) : red t p∈rounds p := by
  have aux (z : ℤ) : (z%p).toNat∈List.range p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos z hp;omega)
  refine List.mem_flatMap.mpr ⟨_,aux t.x,List.mem_flatMap.mpr ⟨_,aux t.y,
    List.mem_map.mpr ⟨_,aux t.z,?_⟩⟩⟩
  simp only [red,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]

private def residues3 : List V := (rounds 3).filter fun v => decide (norm v%3=2)

theorem mod3 {n : ℕ} {t : V} (pt : Pt n t) : red t 3∈residues3 := by
  refine List.mem_filter.mpr ⟨rounds_mem t (by decide),decide_eq_true ?_⟩
  have g : norm (red t 3)%3=norm t%3 := red_norm (red_self t 3)
  rw [g,pt.eqn]
  omega

private def projection (B : Book) (v : V) : Bool :=
  if norm v%B.p∈B.residues then
    let i := v.x.toNat+B.p*(v.y.toNat+B.p*v.z.toNat)
    let j := B.proj >>> (16*i)
    match B.lines[j%256]? with
    | none => false
    | some r =>
      decide (v=red (r.scale ((j >>> 8)%16 : ℕ)) B.p) &&
      decide (red r B.p=red (v.scale ((j >>> 12)%16 : ℕ)) B.p)
  else true

private def projects (B : Book) : Bool := (rounds B.p).all (projection B)

theorem project {B : Book} {n : ℕ} {t : V} (ok : projects B)
    (hp : 0<(B.p:ℤ)) (hit : Hit B n) (pt : Pt n t) :
    ∃ r ∈ B.lines, Line B.p t r ∧ Line B.p r t := by
  have rv : norm (red t B.p)%B.p=norm t%B.p := red_norm (red_self t B.p)
  have f := List.all_eq_true.mp ok _ (rounds_mem t hp)
  unfold projection at f
  rw [if_pos (by rw [rv,pt.eqn];exact hit)] at f
  dsimp only at f
  split at f
  · contradiction
  next r hr =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    exact ⟨r,List.mem_of_getElem? hr,⟨_,f.1⟩,⟨_,f.2.trans (red_right (red_self t B.p) _)⟩⟩

private def symmetries : List M :=
  [ident, ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩,
   ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩, ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩]

private structure Link where
  src : V × V
  code : ℕ

private def Link.P (l : Link) := symmetries[l.code%4]?.getD ident
private def Link.toState (l : Link) (B : Book) := B.states[(l.code >>> 2)%4096]?
private def Link.coeff (l : Link) := (l.code >>> 14)%64

private def links : List (V × V) → ℕ → List Link
  | [], _ => []
  | x::xs, k => ⟨x,k%1048576⟩ :: links xs (k >>> 20)

theorem has_link {x : V × V} {S : List (V × V)} (h : x∈S) (k : ℕ) :
    ∃ l ∈ links S k, l.src=x := by
  induction S generalizing k with
  | nil => contradiction
  | cons a s ih =>
    rw [links]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,List.mem_cons_self ..,rfl⟩
    obtain ⟨l,g,f⟩ := ih h (k >>> 20)
    exact ⟨l,List.mem_cons_of_mem _ g,f⟩

private def checkLink (B : Book) (l : Link) : Bool :=
  match l.toState B with
  | none => false
  | some s =>
    form 1 l.P && decide (red (l.P.ev l.src.1) 3=s.w) &&
    decide (red (l.P.ev l.src.2) B.p=red (s.r.scale l.coeff) B.p)

private structure Here (B : Book) (n : ℕ) (s : State) (t : V) : Prop where
  mem : s∈B.states
  pt : Pt n t
  tag : Tag B.p t s.w s.r

theorem link_sound {B : Book} {n : ℕ} {x : V × V} {L : List (V × V)} {k : ℕ}
    (ok : (links L k).all (checkLink B)) (hx : x∈L)
    {t : V} (h : Pt n t) (tag : Tag B.p t x.1 x.2) :
    ∃ l ∈ links L k, ∃ s, l.toState B=some s ∧ form 1 l.P ∧ Here B n s (l.P.ev t) := by
  obtain ⟨l,hl,rfl⟩ := has_link hx k
  have g := List.all_eq_true.mp ok _ hl
  unfold checkLink at g
  split at g
  · contradiction
  next s hs =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    refine ⟨l,hl,s,hs,g.1.1,List.mem_of_getElem? hs,unit_move h g.1.1,?_,
      (tag.2.symm_map l.P).trans ⟨_,g.2⟩⟩
    rw [←red_ev (red_self t 3) l.P,tag.1,g.1.2]

private def entries (B : Book) : List (V × V) := residues3.product B.lines

private def ready (B : Book) : Bool := decide (0<(B.p:ℤ)) && decide ((B.p*B.b)%3=1) &&
  decide ((3*B.f)%B.p=1%B.p) && projects B && (links (entries B) B.roots).all (checkLink B)

theorem initial {B : Book} {n : ℕ} (ok : ready B) (hit : Hit B n) :
    ∃ s t, Here B n s t ∧ Primitive t := by
  obtain ⟨t,h,p⟩ := start n
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,hr,f,_⟩ := project ok.1.2 ok.1.1.1.1 hit h
  obtain ⟨l,_,s,_,u,k⟩ := link_sound (x:=(red t 3,r)) ok.2
    (List.mem_product.mpr ⟨mod3 h,hr⟩) h ⟨rfl,f⟩
  exact ⟨s,l.P.ev t,k,unit_primitive p u⟩

end Ordinary456

/- Transport of points between projective states. -/
namespace Ordinary456

private def targets3 (s : State) (g : V) :=
  ([0,1,2] : List ℤ).map fun k => (red (s.w.add (g.scale k)) 3,(mirror g).ev s.r)

private def targetsp (B : Book) (s : State) (A : M) :=
  (B.lines.filter fun v => decide (red (A.tr.ev v) B.p=V.zero)).map fun v =>
    (red ((A.ev s.w).scale B.b) 3,v)

private def valid3 (B : Book) (s : State) (g : V) (k : ℕ) : Bool :=
  let L := links (targets3 s g) k
  decide (g.x=1) && decide (g.dot s.w%3=0) && form 3 (mirror g) &&
    L.all (checkLink B) && L.all (fun l => coTest (l.P.mul (mirror g)))

private def validp (B : Book) (s : State) (A : M) (k : ℕ) : Bool :=
  form B.p A && decide (red (A.ev s.r) B.p=V.zero) &&
    (links (targetsp B s A) k).all (checkLink B)

private def valid (B : Book) (s : State) : Bool :=
  valid3 B s s.g s.l₀ && valid3 B s s.h s.l₁ &&
    validp B s s.A s.l₂ && validp B s s.B s.l₃

private def goals (B : Book) (A : M) (L : List Link) : List (M × Cell) :=
  L.flatMap fun l =>
    match l.toState B with
    | none => []
    | some s => (s.cells B.b).map fun c => (l.P.mul A,c)

private def reach3 (B : Book) (s : State) (g : V) (k : ℕ) :=
  goals B (mirror g) (links (targets3 s g) k)

private def reachp (B : Book) (s : State) (A : M) (k : ℕ) :=
  goals B A (links (targetsp B s A) k)

private def reach (B : Book) (s : State) (i : ℕ) : List (M × Cell) :=
  if i=0 then reach3 B s s.g s.l₀
  else if i=1 then reach3 B s s.h s.l₁
  else if i=2 then reachp B s s.A s.l₂
  else reachp B s s.B s.l₃

private structure Live (B : Book) (n : ℕ) (s : State) (c : Cell) (t : V) : Prop where
  loc : Here B n s t
  mem : c∈s.cells B.b
  pos : Positive t c.rows

private structure Setup (B : Book) (n : ℕ) : Prop where
  ok : ready B
  hit : Hit B n
  paths : B.states.all (valid B)
  bad : ¬Good n

theorem land {B : Book} {s : State} {t : V} {n : ℕ} (cfg : Setup B n)
    (h : Here B n s t) : ∃ c, Live B n s c t := by
  have a := cfg.ok
  have b := List.all_eq_true.mp cfg.paths _ h.mem
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at a
  simp only [valid,validp,Bool.and_eq_true,decide_eq_true_eq] at b
  have j := signs h.pt h.tag.1 cfg.bad
  have k := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.1.2.1.1 b.1.2.1.2
  have l := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.2.1.1 b.2.1.2
  obtain ⟨c,e,f⟩ := covered h.pt ((j.join k).join l) s.T 32 0 (L:=[]) (by simp [Positive])
  exact ⟨c,h,e,f⟩

theorem on_road {B : Book} {n : ℕ} {s : State} {v : V} {L : List Link} {l : Link}
    (cfg : Setup B n) (hl : l∈L) (hs : l.toState B=some s)
    (loc : Here B n s (l.P.ev v)) {A : M} {t : V} {d : ℤ}
    (e : A.ev t=v.scale d) :
    ∃ c, Live B n s c (l.P.ev v) ∧ (l.P.mul A,c)∈goals B A L ∧
      (l.P.mul A).ev t=(l.P.ev v).scale d := by
  obtain ⟨c,m⟩ := land cfg loc
  refine ⟨c,m,List.mem_flatMap.mpr ⟨l,hl,?_⟩,by rw [ev_mul,e,scale_ev]⟩
  rw [hs]
  exact List.mem_map.mpr ⟨c,m.mem,rfl⟩

theorem go3 {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {g : V} {k : ℕ} (check : valid3 B s g k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P (mirror g),c)∈reach3 B s g k ∧
      (P.mul (mirror g)).ev t=y.scale 3 ∧ g.x=1 ∧ form 1 P ∧ coTest (P.mul (mirror g)) := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [valid3,Bool.and_eq_true,decide_eq_true_eq] at check
  have f := red_dot (red_self t 3) g
  rw [loc.tag.1] at f
  have h3 : g.dot t%3=0 := (show g.dot t%3=g.dot s.w%3 from f.symm).trans check.1.1.1.2
  obtain ⟨z,hz⟩ := Int.dvd_iff_emod_eq_zero.mpr h3
  let v := t.add (g.scale (-2*z))
  have eq : (mirror g).ev t=v.scale 3 := by
    rw [mirror_ev,hz]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  have pv := forward check.1.1.2 loc.pt eq
  let a := (-2*z)%3
  have ha : a∈([0,1,2] : List ℤ) := by simp only [List.mem_cons,List.not_mem_nil];dsimp [a];omega
  have e : red v 3=red (s.w.add (g.scale a)) 3 := by
    exact add_red (by rw [←loc.tag.1,red_self])
      (left_red (show -2*z ≡ a [ZMOD 3] from (Int.emod_emod ..).symm) _)
  have m := loc.tag.2.symm_map (mirror g)
  rw [eq] at m
  have vr := Line.unscale r.1.1.2 m
  obtain ⟨l,hl,s',hs,fp,hy⟩ := link_sound (x:=(_, _)) check.1.2
    (List.mem_map.mpr ⟨a,ha,rfl⟩) pv ⟨e,vr⟩
  obtain ⟨c,hc,he,w⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,w,check.1.1.1.1,fp,List.all_eq_true.mp check.2 _ hl⟩

theorem gop {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {A : M} {k : ℕ} (check : validp B s A k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P A,c)∈reachp B s A k ∧
      (P.mul A).ev t=y.scale B.p := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [validp,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨v,pv,eq,f,w⟩ := move_p loc.pt loc.tag r.1.1.1.2 check.1.1 check.1.2
  obtain ⟨u,hu,a,b⟩ := project r.1.2 r.1.1.1.1 cfg.hit pv
  have hg : red (A.tr.ev u) B.p=V.zero := (b.symm_map A.tr).divisible f
  obtain ⟨l,hl,s',hs,_,hy⟩ := link_sound (x:=(red ((A.ev s.w).scale B.b) 3,u)) check.2
    (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true hg⟩,rfl⟩) pv ⟨w,a⟩
  obtain ⟨c,hc,he,e⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,e⟩

theorem go {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) (i : ℕ) :
    ∃ s' c y, ∃ (A : M) (d : ℤ), Live B n s' c y ∧ (A,c)∈reach B s i ∧
      A.ev t=y.scale d ∧ 0<d := by
  have h := List.all_eq_true.mp cfg.paths _ loc.mem
  simp only [valid,Bool.and_eq_true] at h
  have hp : 0<(B.p:ℤ) := by
    have r := cfg.ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1.1.1.1
  unfold reach
  split
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h.1.1.1
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h.1.1.2
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split
  · obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h.1.2
    exact ⟨u,c,y,_,_,g,w,f,hp⟩
  obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h.2
  exact ⟨u,c,y,_,_,g,w,f,hp⟩

end Ordinary456

/-
# The finite verification

Ranks 1 to 30 specify a direction in which the next point must have
strictly lower rank. Rank zero gives a local contradiction. At rank 31
both mirrors must carry the proposed axis into the next axis, up to sign.
-/
namespace Ordinary456

private def combination (L R : List V) (A : M) := L ++ R.map (fun v => v.row A)

private def contact (c : Cell) : List (M × Cell) → ℕ → Bool
  | [], _ => true
  | (A,e)::L, w =>
    if e.rank < c.rank then contact c L w
    else ((decide (c.rank=31) && aligned A c.axis e.axis) ||
      conflict (combination c.rows e.rows A) (w%16777216)) &&
      contact c L (w >>> 24)

private def both (B : Book) (s : State) :=
  reach3 B s s.g s.l₀ ++ reach3 B s s.h s.l₁

private def checkCell (B : Book) (s : State) (c : Cell) : Bool :=
  if c.rank=0 then conflict c.rows (c.code >>> 7)
  else if c.rank=31 then
    decide (0<norm c.axis) && decide (norm c.axis≤314) && independent s.g s.h c.axis &&
    contact c (both B s) (c.code >>> 25)
  else contact c (reach B s c.lane) (c.code >>> 7)

private def checkState (B : Book) (s : State) : Bool :=
  (s.cells B.b).all (checkCell B s)

private def checked (B : Book) : Bool := B.states.all (checkState B)

end Ordinary456

/- Soundness of the orbit certificate. -/
namespace Ordinary456

theorem compatible {t y : V} {L R : List V} {A : M} {d : ℤ}
    (a : Positive t L) (b : Positive y R) (e : A.ev t=y.scale d) (hd : 0<d) :
    Positive t (combination L R A) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact a _ h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [dot_row,e,right_scale]
  exact mul_pos hd (b _ hv)

theorem inspect {L : List (M × Cell)} {c e : Cell} {A : M} {w : ℕ}
    (h : contact c L w) (ha : (A,e)∈L)
    {t : V} (ok : Positive t (combination c.rows e.rows A)) :
    e.rank < c.rank ∨ (c.rank=31 ∧ aligned A c.axis e.axis) := by
  induction L generalizing w with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨M,f⟩ := a
    rw [contact] at h
    split at h
    next p =>
      rcases List.mem_cons.mp ha with g|g
      · cases g
        exact Or.inl p
      exact ih h g
    next p =>
      obtain ⟨z,r⟩ := (Bool.and_eq_true ..).mp h
      rcases List.mem_cons.mp ha with g|g
      · cases g
        rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
        exact Or.inr (z.resolve_right (conflict_false ok))
      exact ih r g

theorem cell_ok {n : ℕ} {B : Book} {s : State} {t : V} {c : Cell}
    (ok : checked B) (live : Live B n s c t) : checkCell B s c :=
  List.all_eq_true.mp (List.all_eq_true.mp ok _ live.loc.mem) _ live.mem

theorem surviving {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) : c.rank=31 := by
  suffices aux : ∀ r : ℕ, ∀ {s t c}, Live B n s c t → c.rank=r → c.rank=31 from
    aux _ live rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s t c v e
    have h := cell_ok ok v
    unfold checkCell at h
    split at h
    · exact (conflict_false v.pos h).elim
    split at h
    · assumption
    obtain ⟨s',f,y,A,d,w,z,p,q⟩ := go cfg v.loc c.lane
    rcases inspect h z (compatible v.pos w.pos p q) with l|l
    · rw [←e] at ih
      have g := ih f.rank l w rfl
      unfold Cell.rank at l g
      omega
    exact l.1

theorem active {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    ((0<norm c.axis ∧ norm c.axis≤314) ∧ independent s.g s.h c.axis) ∧
      contact c (both B s) (c.code >>> 25) := by
  have h := cell_ok ok live
  simp only [checkCell,surviving cfg ok live,show (31:ℕ)≠0 by decide,if_false,if_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem powers {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    (k : ℕ) {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    ∃ u : V, t.cross c.axis=u.scale (3^k) := by
  induction k generalizing s t c with
  | zero => exact ⟨t.cross c.axis,by simp [V.scale]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih live
    have ne : (3:ℤ)^k≠0 := pow_ne_zero _ (by decide)
    have flag := List.all_eq_true.mp cfg.paths _ live.loc.mem
    simp only [valid,Bool.and_eq_true] at flag
    obtain ⟨⟨_,det⟩,h⟩ := active cfg ok live
    have side {g : V} {j : ℕ} (f : valid3 B s g j)
        (sub : ∀ a∈reach3 B s g j, a∈both B s) : g.dot u%3=0 := by
      obtain ⟨v,b,y,P,w,m,e,hx,fp,co⟩ := go3 cfg live.loc f
      obtain ⟨z,hz⟩ := ih w
      have a := inspect h (sub _ m) (compatible live.pos w.pos e (by decide))
      have eq : b.rank=c.rank := (surviving cfg ok w).trans (surviving cfg ok live).symm
      have f := a.resolve_left (not_lt.mpr eq.ge)
      exact mirror_zero hx fp (cross_step ne co f.2 e hu hz)
    obtain ⟨v,hv⟩ := pin det
      (side flag.1.1.1 (fun _ h => List.mem_append_left _ h))
      (side flag.1.1.2 (fun _ h => List.mem_append_right _ h)) (orth_axis ne hu)
    exact ⟨v,by rw [hu,hv,scale2,pow_succ,mul_comm]⟩

theorem fromBook {B : Book} (r : ready B) (p : B.states.all (valid B)) (h : checked B)
    {n : ℕ} (a : Hit B n) (l : 26<n) : Good n := by
  by_contra bad
  have cfg : Setup B n := ⟨r,a,p,bad⟩
  obtain ⟨s,t,loc,pr⟩ := initial r a
  obtain ⟨c,hc⟩ := land cfg loc
  obtain ⟨lo,hi⟩ := (active cfg h hc).1.1
  exact Nat.not_le.mpr l (short loc.pt pr (parallel (fun k => powers cfg h k hc)) lo hi)

end Ordinary456

/-
# Verification of the initial interval

Encode square indices in blocks. The second mask adds pentagonal numbers.
For each hexagonal offset, shift the previous mask by the successive
difference. Check all bits in the interval to the next offset.
-/
namespace Ordinary456
open OeisA160324

private def delta (i : ℕ) := 4*i+1

theorem w_succ (i : ℕ) : hexagonal (i+1)=hexagonal i+delta i := by
  have p := poly 6 i
  have q := poly 6 (i+1)
  norm_num at p q
  unfold hexagonal delta
  zify
  linarith

theorem w_mono : Monotone hexagonal :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

theorem band {b skip count blocks shifts d : ℕ} :
    let f := fun t : ℕ => t^2
    let w := hexagonal
    let pen := OeisA160324.pentagonal
    let width := delta
    let low := fun r : ℕ => (1 <<< r) - 1
    let tile := fun a : ℕ => (Nat.rec 0 (fun r t =>
      if f a ≤ f (a+r) then t ||| (1 <<< (f (a+r)-f a)) else t) : ℕ → ℕ)
    let T : ℕ → ℕ := Nat.rec 0 (fun r t =>
      let a := r*64
      t ||| (tile a 64 <<< f a))
    let P : ℕ → ℕ := Nat.rec (T blocks) (fun r t => t ||| (T blocks <<< pen (r+1)))
    let A := P shifts &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let v := low (width (b+r))
      (decide (r<skip) || (v &&& B r) == v) && h)
    ok count → ∀ n : ℕ, w (b+skip)≤n → n<w (b+count) →
      Good n := by
  intro f w pen width low tile T P A B ok
  let hit := fun n y : ℕ => ∃ t z, f t+w y+pen z=n
  have tiles (a l n : ℕ) (h : (tile a l).testBit n) : ∃ t, f t=f a+n := by
    induction l with
    | zero => exact False.elim (by simpa using (show Nat.testBit 0 n=true from h))
    | succ l ih =>
      rw [show tile a (l+1)=if f a ≤ f (a+l) then tile a l ||| (1 <<< (f (a+l)-f a))
        else tile a l from rfl] at h
      split at h
      · rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · exact ih h
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨a+l,by omega⟩
      exact ih h
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, f t=n := by
    induction l with
    | zero => exact False.elim (by simpa using (show Nat.testBit 0 n=true from h))
    | succ l ih =>
      rw [show T (l+1)=T l ||| (tile (l*64) 64 <<< f (l*64)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨t,ht⟩ := tiles (l*64) 64 (n-f (l*64)) h.2
      exact ⟨t,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, f t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts blocks n h
      exact ⟨t,0,by simpa [pen,OeisA160324.pentagonal,polygonalNumber] using ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T blocks <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (w y+n) y := by
    rw [show A=P shifts &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps shifts n h.1
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : w y+(width y+n)=w (y+1)+n := by
    rw [show w (y+1) = w y + width y from w_succ y,add_assoc]
  have pb {l n : ℕ} (h : (B l).testBit n) : ∃ y ≤ b+l, hit (w (b+l)+n) y := by
    induction l generalizing n with
    | zero => exact ⟨b,le_rfl,pa h b⟩
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ⟨_,le_rfl,pa h _⟩
      · obtain ⟨y,hy,e⟩ := ih h
        rw [jump] at e
        exact ⟨y,by omega,e⟩
  have mono : Monotone w := w_mono
  intro hc
  induction count with
  | zero =>
    intro n hn he
    have := (mono (show b+0≤b+skip by omega))
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<skip) ||
        (low (width (b+i)) &&& B i) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<w (b+i)
    · exact ih hc.2 n hn hi
    have hk : ¬i<skip := by
      intro g
      have := (mono (show b+(i+1)≤b+skip by omega))
      omega
    let r := n-w (b+i)
    have ht : r < width (b+i) := by
      have hw := jump (b+i) 0
      rw [← Nat.add_assoc] at he
      unfold r
      omega
    have low_bit : (low (width (b+i))).testBit r = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    rw [show n=w (b+i)+r by unfold r;omega]
    obtain ⟨y,_,t,z,h⟩ := pb eq
    exact ⟨t,z,y,by rw [←h];dsimp only [f,w,pen];omega⟩

theorem glue {a b c : ℕ}
    (left : ∀ n : ℕ, a≤n → n<b → Good n)
    (right : ∀ n : ℕ, b≤n → n<c → Good n) :
    ∀ n : ℕ, a≤n → n<c → Good n := by
  intro n hn hc
  rcases lt_or_ge n b with h|h
  · exact left n hn h
  exact right n h hc

end Ordinary456

/- Every integer through 10^9 for the triple (4, 6, 5). -/
namespace Ordinary456

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part0 : ∀ n : ℕ, 0≤n → n<12298320 → Good n :=
  band (b:=0) (skip:=0) (count:=2480)
    (blocks:=8) (shifts:=515) (d:=378573) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part1 : ∀ n : ℕ, 12298320≤n → n<49198240 → Good n :=
  band (b:=2437) (skip:=43) (count:=2523)
    (blocks:=14) (shifts:=866) (d:=782984) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part2 : ∀ n : ℕ, 49198240≤n → n<110699760 → Good n :=
  band (b:=4910) (skip:=50) (count:=2530)
    (blocks:=16) (shifts:=1044) (d:=1119103) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part3 : ∀ n : ℕ, 110699760≤n → n<196802880 → Good n :=
  band (b:=7393) (skip:=47) (count:=2527)
    (blocks:=18) (shifts:=1128) (d:=1591820) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part4 : ∀ n : ℕ, 196802880≤n → n<249080040 → Good n :=
  band (b:=9843) (skip:=77) (count:=1317)
    (blocks:=18) (shifts:=1128) (d:=3148903) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part5 : ∀ n : ℕ, 249080040≤n → n<307507600 → Good n :=
  band (b:=11099) (skip:=61) (count:=1301)
    (blocks:=19) (shifts:=1219) (d:=2767655) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part6 : ∀ n : ℕ, 307507600≤n → n<372085560 → Good n :=
  band (b:=12335) (skip:=65) (count:=1305)
    (blocks:=19) (shifts:=1219) (d:=3266341) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part7 : ∀ n : ℕ, 372085560≤n → n<442813920 → Good n :=
  band (b:=13596) (skip:=44) (count:=1284)
    (blocks:=21) (shifts:=1340) (d:=2564298) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part8 : ∀ n : ℕ, 442813920≤n → n<519692680 → Good n :=
  band (b:=14832) (skip:=48) (count:=1288)
    (blocks:=22) (shifts:=1406) (d:=2881984) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part9 : ∀ n : ℕ, 519692680≤n → n<560438460 → Good n :=
  band (b:=16077) (skip:=43) (count:=663)
    (blocks:=27) (shifts:=1380) (d:=2841026) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part10 : ∀ n : ℕ, 560438460≤n → n<602721840 → Good n :=
  band (b:=16699) (skip:=41) (count:=661)
    (blocks:=25) (shifts:=1398) (d:=2863796) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part11 : ∀ n : ℕ, 602721840≤n → n<646542820 → Good n :=
  band (b:=17310) (skip:=50) (count:=670)
    (blocks:=22) (shifts:=1441) (d:=3607850) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part12 : ∀ n : ℕ, 646542820≤n → n<691901400 → Good n :=
  band (b:=17939) (skip:=41) (count:=661)
    (blocks:=25) (shifts:=1631) (d:=3034400) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part13 : ∀ n : ℕ, 691901400≤n → n<738797580 → Good n :=
  band (b:=18552) (skip:=48) (count:=668)
    (blocks:=25) (shifts:=1631) (d:=3631656) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part14 : ∀ n : ℕ, 738797580≤n → n<787231360 → Good n :=
  band (b:=19171) (skip:=49) (count:=669)
    (blocks:=23) (shifts:=1827) (d:=3940879) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part15 : ∀ n : ℕ, 787231360≤n → n<837202740 → Good n :=
  band (b:=19785) (skip:=55) (count:=675)
    (blocks:=25) (shifts:=1568) (d:=4441936) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part16 : ∀ n : ℕ, 837202740≤n → n<862765030 → Good n :=
  band (b:=20399) (skip:=61) (count:=371)
    (blocks:=23) (shifts:=1827) (d:=5099025) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part17 : ∀ n : ℕ, 862765030≤n → n<888711720 → Good n :=
  band (b:=20727) (skip:=43) (count:=353)
    (blocks:=27) (shifts:=1758) (d:=3598134) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part18 : ∀ n : ℕ, 888711720≤n → n<941758300 → Good n :=
  band (b:=21037) (skip:=43) (count:=663)
    (blocks:=27) (shifts:=1463) (d:=3685155) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part19 : ∀ n : ℕ, 941758300≤n → n<968858190 → Good n :=
  band (b:=21659) (skip:=41) (count:=351)
    (blocks:=26) (shifts:=1695) (d:=3616930) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part20 : ∀ n : ℕ, 968858190≤n → n<996342480 → Good n :=
  band (b:=21957) (skip:=53) (count:=363)
    (blocks:=26) (shifts:=1695) (d:=4746606) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part21 : ∀ n : ℕ, 996342480≤n → n<1000006281 → Good n :=
  band (b:=22284) (skip:=36) (count:=77)
    (blocks:=26) (shifts:=1695) (d:=3245170) (by decide +kernel)

theorem billion (n : ℕ) (h : n≤1000000000) : Good n :=
  (glue (glue (glue (glue part0 part1) (glue part2 (glue part3 part4))) (glue (glue part5 (glue part6 part7)) (glue part8 (glue part9 part10)))) (glue (glue (glue part11 part12) (glue part13 (glue part14 part15))) (glue (glue part16 (glue part17 part18)) (glue part19 (glue part20 part21))))) n (Nat.zero_le n) (by omega)

end Ordinary456

namespace Ordinary456

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private def book5 : Book :=
  ⟨5,2,2,[1,4],[⟨0,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,2,1⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,2,4⟩,⟨1,3,1⟩,⟨1,3,2⟩,⟨1,3,3⟩,⟨1,3,4⟩,⟨1,4,2⟩,⟨1,4,3⟩],0x230b32060000000044052304320d110c00004409230e32031108000000002307320a0000000000000000000000004400440323093208110e0000440600000000110b0000440a0000000011070000440d2305320c11040000000000000000000023004404230c3205110d0000440700000000110a0000440b0000000011060000440e2308320911030000000000000000000032000000230a32070000000044082303320e11090000440c230d32041105000000002306320b00000000000000000000000011000000000000000000440100000000000000002301000000000000000032010000000000000000110144022302320211020000,
  [⟨⟨0,1,1⟩,⟨0,0,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003ffc3040030810003f202040060810000000429000008010030810000000411000010250000141b0040c100003081000000004e0000004a000004450000080d00000c1900000046000000420000003e0000003a00000036000000320000002e000004430000083900000c410000002a0000002600000435000008330000183f00001c3d0000202d03f08100000000220000001e0000001a00000016000004390000083d000000120000000e0000000a00000006000000020000043b0000083900000c370000103500001433000020310000240d03f0c100007081000051010000608100000004290000081d00000c1b03f101000000040d0000140900003c130000600100007007,[⟨2,-1,7⟩,⟨-4,-1,1⟩,⟨82,49,-55⟩,⟨53,4,35⟩,⟨-5,2,-5⟩,⟨0x6a,17,25⟩,⟨-2,-1,7⟩,⟨-106,17,25⟩,⟨-82,49,-55⟩,⟨-274,7,0xb9⟩,⟨-19,8,-5⟩],[0x68c20200000000000000000000000000000068c203f9a303f9a302680203f9a30290c203f9e409f9a303fa0409fa4409f98303ffe70868c202000000000000000000000000000000000000000000f3701f,0x1840c01c40c01c40c01c40c01a40c01840c02240c01840c02240c02440c02040c02240c01a40c01840c07ffa201840c01a40c07ffa402240c01a40c02040c01a40c01c40c02440c01e40c01a40c01e40c01c40c01840c027,0x580190000000000000000000000000000000704190604010718190604010684011f96890704010604010704010684010584011ffe686798190000000000000000000000000000000000000000000f3701f,0x1630802030801630801430802030801430801830801a308014308014308014308018308007,0x1228c07ff9201628c01228c01428c02428c07e49401828c07e49401428c01628c01c28c01228c01e28c07e59201c28c01c28c01428c01628c064,0x58408e00000000000000000000000000000071e00e58408e69c00e58408e60408ff9480e68408ffaa58068408e60408e50408e58408fffe784000000000000000000000000000000000000000000f3701f,0x58010e00000000000000000000000000000078010e58010e70010e58010e60010ff9480e68010e58010e68010e60010e50010e58010fffe784000000000000000000000000000000000000000000f3701f,0x1048e31200431400431200431448e37ff9c01600431600432600432600437ff9211600e31200431c00e31200431e00e32000e31200e31a00431c00431c00431400431600431218e362,0x2208a00e08a01008a07e48207e48207e50201208a01008a07e60207e50207ff9607ff9800e08a07ff9e07ff9e01008a01208a00e08a01408a07e48200e08a00e08a07e78207e80207e80207e70200e08a07e48c29008a07e40c081,0x48a30200000000000000000000000000000070a30250a30268a30250a30258a30278a30260a30250a30260a30258a30248a303ffe58250a302000000000000000000000000000000000000000000f3701f,0x7ff9a2fff982fe59a31828c01228c01228c01228c01228c01228c07ffa829228c07ffaa2fffa62fe7922fff9c2fff9c2fe61229228c07ff9e2fffa22fffa429428c01428c01e28c01e28c01228c01628c01228c01c28c01e28c01628c02228c07e89a2c2,0x60e08000000000000000000000000000000080e08060e08078e08060e08068e08088e08070e081fac60270e08068e08058e081fa238260e080000000000000000000000000000000000000000000f3701f,0x1600a09800a09800a0fffa20fff9e0fffa009800a09800a09800a0fff9c01a00a09600a0a000a09800a09e00a09800a09a00a0a200a09c00a0feb1809c00a09a00a09600a0aa,0x58408600000000000000000000000000000078408658c086704086584086604087fa0003f9a00bf9c00bf9c00bfa000a50c08658c087ffe784000000000000000000000000000000000000000000f3701f,0x1401021201021601027ff9427ff9421601021601021201021c01022201027ff9c01401027ff9a01401021201021601021401021801021201021401021a01021601021201021c01021401021a01021401027ea9621601021e010218010212010214010218010216010212010224,0x1000a37ff9e30e00a37ff8e28e00a31200a30e00a37ff9800e00a31e00a32000a32000a31c00a37e48a31000a305,0x7ff9417ff9210c10027e48427ff8c20c10027ff9000e10020c10027ff9400c10027ffa417ffa017e60c17ff9617ff9617e48c10c10027ff9817ff9c17ff9e10c10021a10021810021810020c10021010021010021610021410021010021810027e714142,0x2018028c18028e1802fff9c2a018028c18029018028e18028e1802fe48e18c18028c18028e18028c18028e18028c1802fff9e00c18028e1802fff9400c18028c1802fe71001e1802fe79207e68e0101802901802fff9a28e180281,0x7e6101fe30200c18407ff9218c18407ff9418c18401e08601a086009,0xe00a17e51210e00a10c00a17e48028c00a17e50029c00a11e00a11a00a108]⟩,0x804b0809d08010,0x80cb080370c034,0x802f08027080330802b10003,0xc05a0c0520c05e0c0560403e⟩,
   ⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3ffc204003081000000000e00000421005101000000041500308100000004010000101100408100003081000000040100408100004081000000000a000000060000040d0000082500000c2103f0c20400000002004081000000042d03f181000000040d00000c090040810003f081000000042100000825000018010000282900003007,[],[0x1458e42060e41858e446,0x2400432200430e00431000431c004302,0x282823a62823a428239628239428239228239628239278a39440239c28239228239e282381,0x7ff9837ffa831e20e103]⟩,0x406b0c0a10c020,0x40c60401f08024,0x1008e0c08604089040830407d,0x100b30c0a3080aa0409e0409b⟩,
   ⟨⟨0,1,1⟩,⟨1,0,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨0x30810003f0c1000060810003f181000000042500000815003081000040810000000415000008010000141b00408100003081000000040103f0810003f081000050c1000060810000000425004081000000041100000c0b0000101f0000141900001c07,[],[]⟩,0xc053040ac04028,0x40c5080270401c,0x403404030040140401004008,0x40710406d040510404d04045⟩,
   ⟨⟨0,1,1⟩,⟨1,1,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0810003f08100006081000080810000000421006081000000041d00000c1500508100000004110000140d03ffc1000000040503f0810000408100003081000000042903f0810003f0810003f1840400808100000004210000081503f0c20000000411003081000030810000308100000004290000081100000c0100001c1b0000201d0000280f00002c09,[],[]⟩,0xc04f0c09c0c00c,0x80c2080231002c,0x40710406d040510404d04045,0x100b30c0a3080aa0409e0409b⟩,
   ⟨⟨0,1,1⟩,⟨1,1,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x30810003ffc30403f0c100000000060071810000000425000008150040810000000401000010210000141b00408100003081000000040103f0810003f081000000000200408100000004110000080b00000c1f0000101900001807,[],[0xc18228c1822fe6022901822e5,0x7e48847ff9e3fff9e3fffa03fffa23fffa43fe7080fe7080fe70847ffa43fffa03fff963e3]⟩,0xc03f0c09108000,0x80c11002f08020,0x403404030040140401004008,0x1008e0c08604089040830407d⟩,
   ⟨⟨0,1,1⟩,⟨1,2,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003ffc30403f0c2040040810000000401004081000000041500000c250000101b03f141000000000200000421003081000000041100308100004081000060810003f102000000041903f101000000040d00000c09000010110000140100002007,[],[0x1200428c00428e0042920042940042900042900042900042a00042fe7842fe68428e00429000428e00428c00428c00429600429600428c0042fe4842900042fe40428c0042fe4842e2]⟩,0x805f100ad1002c,0xc0c00402b0c014,0x403404030040140401004008,0xc05a0c0520c05e0c0560403e⟩,
   ⟨⟨0,1,1⟩,⟨1,2,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3f08100006101000000000a000004110000080d03ffc1000000040503f0810003f081000081800403ffc4000000042d003081000000041100000c250030810003f0c10003f0c20403f081000000000600000419004081000000041500000c010000000200000421000014270000181f00001c2900002c0f00003009,[],[0x7ff8c0fe68008c0080a400808c00808c00808e0080a80080960080fe60809600808c00809000808e008092008081,0x1610607e90407e90401a10601610607e80e17e80407e80401c10601c10601810601a10601a58602010601858602210602410602410601e58602070602058601868601a58601a606062,0x1a0801fe30200c08018e0801a80801fe402190080182]⟩,0x10077040b104038,0xc0c70c01b04030,0x100b30c0a3080aa0409e0409b,0xc05a0c0520c05e0c0560403e⟩,
   ⟨⟨0,1,1⟩,⟨1,2,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3ffc20403f1410003ffc80400308100000004250000082100510100000004150030810000000401000014110000001e003081000000040903f0c1000000001a000004210000001603f08100000000120000041b000008150030810000000421000010010000000e0000000a0000000600000433000000020000043100000c1503f0c100000004090000140d00002c2900003407,[⟨-1,0,7⟩,⟨7,-2,-1⟩],[0x1000c29000c29400c2902002fe40e07e50837e408344,0x500384880384400384800385f9608e000000000000400384480384c5b49f,0x1028201428201028202028201028207e58a0fe39a29028201028202628201028202a28202228207e98a0fe48e2fff9601028207ff9a07e48a07e48a01228201428201228207e60e2fe78a0fe78a09028201228201228207e68a081,0x38020c60020c38020c78020c80020c00000000000038020c40020cc5b49f,0x1218202018e02230202430201230202630201c18e01430201818201430207e70c39630201630e01c30201230201e30202030201230201a30201830201230201630201230207e418362,0x1218839280239218839218239218839618239218239418839218239618239418839418239618239c18839218839e1883a018839e1823920083981883921883961883921823941883e2,0x1400830e00831000831400831600831200831200831200832200837e80837e70831000831200831000830e00830e00831800831800830e00837e50831200837e48830e00837e508362,0x7e50427e50427e50427ff8c17ff8c11010220c10227ff8e10a10220a10220a10220a10221c28427ff9810c10221010220a10220e10220a10220c10220c10220e10227e30221210221810221810220a10220c10220c10227e402201]⟩,0x40630c0a50c01c,0x100bb1000710008,0x1008e0c08604089040830407d,0xc05a0c0520c05e0c0560403e⟩,
   ⟨⟨0,1,1⟩,⟨1,2,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3ffc2040040c100005081000000041103f081000000042900000c2500610100003081000000041100308100000004090030810000408100006141000000001200608100000004190000081d00000c010000101703f081000000000e0000000a0000000600000002000004350000083300000c31008081000000041d0000141503f103000000041103f0c100000004090000200d0000342900004007,[⟨2,-1,7⟩,⟨-2,11,-35⟩,⟨-179,22,35⟩],[0xf2ae9f,0xf2ae9f,0x1e30059e30059e3005fff9c07ff985983005983005983005fffa807ffaa0183005fe71801a30059c30059c30059a3005a23005a1,0x1611401811401611401611401611407ffac07ffac07ff9c57ffa251a114018114002,0x1e0863960863920863920863960863920863a808639a08639c0863fe8183fe41219e0863fe51019a08639c0863fe4963a0086381]⟩,0xc0470c0950c004,0x80bf0800f08010,0x40710406d040510404d04045,0xc05a0c0520c05e0c0560403e⟩,
   ⟨⟨0,1,1⟩,⟨1,3,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨0x3081000040c10000000046005081000000042100000801000000420000003e0000003a00000036000000320000002e000004350000083b00000c41000010330000143f0000002a0030810000000401000008210000201500002c2b0040810003f0c1000000002603f08100000000220000001e0000001a00000016000000120000000e0000000a0000043d0000083b00000c3900001037000014350000183300001c1f000020190000242d0000280103f0810003f08100003081000060c1000040810000308100000000060000000200000431008081000000041d00000c150000100d000014290000181300001c030000202f0000242500005007,[⟨-19,8,-5⟩,⟨-1,2,7⟩,⟨-5,-22,-29⟩,⟨11,-2,35⟩,⟨43,-34,37⟩,⟨-2,11,19⟩,⟨40,-49,7⟩,⟨-4,3,5⟩,⟨-19,10,5⟩],[0x7ec8c01830407e09831a30401c30407e60c01e30407e58c02a,0x1800451a00451a00457ff9801a00451600451800451c00457e70051600451800457ffa257ff9e57ffa057ffa052200451800451600451800457e80051c00453400451a004516004503,0x682608896088684608000000000000000000000000000000000000000000000000000000702608000000000000000000000000000000f4919f,0x1a11601a11602011601a11601c11601c11602611602211601a11601c11601c11601c11601a11601c11601a11601a11601a116004,0x80021680021661c216000000000000000000000000000000000000000000000000000000680216000000000000000000000000000000f4919f,0x7ff9a37ff9c31631201a31201c31201631201e31201a31201631207ff9c01831207ff9e016312028,0x1a18402418401a18407e61407ff9c01c18401818401618401618407e60a01a18401c18407e59a01a18401418401418401418401418407ffac07ffae01418401618401418401418401a18401818401818401e184014184016184021,0x7e51842200e41800e41600e41400e41a00e41200e41800e41600e41800e41200e41a00e41400e41600e41600e41200e41200e41200e41200e41600e41200e47ff9447e4a207ff923fffa007ff9241600e41400e41600e41400e421,0x100043fff9217ff9417ff9417ff900960043fe71639000439200439e0043940043fff9017ff9a07ff9c0100043900043900043fe62807e6aa07e6aa07ff9c3fff983fff9a3fff9a3920043fe4001100043900043fffa607ffa607e4001100043900043fe60017e580101,0x7e38431610030e10031010037e50437e50437ff9607ff9807ff9801c10037ff8e01610037ff9001a10030e10037e38430e10037e58237e60237e60237ff9a37ff9637ff9837ff9831010030e10030e10030e10032410037e91200e10037e38230e10031610037e494001,0x1008c27ff901fff921fff9218e08c21008c21008c21208c20e08c21008c21608c27ff8e18e08c20e08c27e70427e80421408c27e98427ea0427ea0427e29009008c21208c21208c27e70427e70421008c21408c21608c21608c20e08c21608c20e08c21208c21408c201,0x69208c79208c59208c00000000000000000000000000000000000000000000000000000060200c000000000000000000000000000000f4919f,0x1a01432601431c01431a01431801431e01431601431c01431a01431c01431601431e01431a01431c01431601437e5a431601431601431601437ff9649601431c01437e58057ffa407ff984fffa201e49432049437e592318014321,0x6102827102825102820000000000000000000000000000000000000000000000000000005a0282000000000000000000000000000000f4919f,0x1800421800421400421600421600421800421200421800421200421200427ff9801200427ff9217ff9c01200421800421600427e504224,0x103000fe48c0fe50c0fe50c0903000fe4963143000903000923000fe29e0fff9837ff9807ff9a07ff9c0103000903000903000fe6000fe6800fe6800fe5800903000fffa80103000923000903000fff9237ff9637ffa607ffa60103000fff983103000fff9c37e516001,0x7ff8e19400617ff9019200611200617e51000e00611400610e00617e3801fff8e07e400192006128,0x7e50c17ff941903040fff9e1fffa61fe5121183040fffa41903040903040fffa41fff9037e40c1fff923143060a7]⟩,0xc073080b008034,0x80b90800b08004,0x40710406d040510404d04045,0x802f08027080330802b10003⟩,
   ⟨⟨0,1,1⟩,⟨1,3,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0810003f181000050c1000030810000000006000004210000081900000c110000100d03ffc1000000040503f0810003f0810000308100004081000000000200000421000008110030810003f1830403f0c20403f18100000004290000081d00000c130000100100001c1b0000200f00002409,[],[0x1018020e18021618027e68e20e180214180218180210180216180221,0x1460a0981800921800921800fe490082]⟩,0x100431009910008,0x100c3100170c028,0x802f08027080330802b10003,0x100b30c0a3080aa0409e0409b⟩,
   ⟨⟨0,1,1⟩,⟨1,3,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x30810003ffc3040030810003f184040050810000000425000008110040810000000401000010210000141b0040c100003081000000000a0000040d000008190000000603f08100000000020000040d03f0c10000708100008081000060c10000308100000004290000082500000c1d0000101b03f101000000040d00001809000020130000240100003007,[],[0xe10818e10819210818e1081961081961081fe28e064,0xa08418a08418e08418a00419208419208418a0041e4,0x101080fff9e27e380202]⟩,0x8067040a004014,0x40be040130400c,0x802f08027080330802b10003,0x1008e0c08604089040830407d⟩,
   ⟨⟨0,1,1⟩,⟨1,3,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨0x30810003f0c2040050810000000401005081000000041500308100000004290000101b006141000050810000000429003081000000041100308100004081000060810003f102000000041903f101000000040d00000c09000010110000140100002007,[],[]⟩,0x100570c0a90c030,0x100c40c03310018,0x403404030040140401004008,0x802f08027080330802b10003⟩,
   ⟨⟨0,1,1⟩,⟨1,4,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0810003f102040050c100000004110000080d03ffc1000000040503f0810003f0810003f0c100003081000000005e0000005a00000056000000520000004e0000004a00000046000000420000003e00000445000008410000003a0000043b0000104d0000144b00000036000000320000002e000004450000084100000c3f000024490000002a000000260000043b00000847000000220000001e0000001a000000160000044500000841000000120000000e0000000a0000000600000443000000020000044100000c3f0000103d0000143b0000203900002437000054350000583300005c310000602100006415003081000040810000000415000008010000701b0000740f00007809,[⟨4,5,3⟩,⟨20,-1,7⟩,⟨31,10,17⟩,⟨-2,1,-1⟩,⟨-19,-70,-83⟩,⟨1,20,7⟩,⟨4,-1,1⟩,⟨-10,1,-7⟩,⟨-7,-8,-7⟩,⟨17,-14,-1⟩,⟨0x67,0x122,0x79⟩,⟨15,-8,31⟩,⟨-25,14,-23⟩,⟨-4,5,-3⟩,⟨-5,2,-5⟩],[0x884181ffec04000000000000000000000000000000000000000000984180804180884180b84180b84180c04181fac88088418000000000000000000000000123ce9f,0x908785fa4c04000000000000000000000000000000000000000001fa2b0c888784908784c08784c08784c88785fb2a8c90030400000000000000000000000123ce9f,0x2219e02e19e02419e02219e07ffac1fffae1fffb21a219e02819e02219e02219e02219e02219e03019e07e90602219e07ffa802219e02219e07ea0602219e07ea8602619e07e9267ae19e02a19e02819e02419e02219e02419e03019e03019e02219e02219e03219e02219e02419e023,0x800206b80206000000000000000000000000000000000000000001f9ea08780206800206b00206b00206b80207fae98880020600000000000000000000000123ce9f,0x2229801c29802a29802029807ff9c01c298063,0x1ffec05fae584000000000000000000000000000000000000000001f9ea09fa058280a202b0a203f9e582b8a203fa058280a20200000000000000000000000123ce9f,0x1e58802058802e58801e58802458801e58807ff9e21e58802c58807ff9e07ff9e22258801e58807ffa201e58807ffa402258801e58802a58807e7a822058801e58802058802c58802c58801e58802e58801e58807eba6225,0x1ffeb82b00086000000000000000000000000000000000000000001f9c986700086780086a80086a80086b00087fac90678008600000000000000000000000123ce9f,0x1801409801409801409a01409a01409e0140fffa40fe6080980140fffa80fffaa0980140980140980140fffa00180140a4014082,0x1fa478c90260c70238c70238ca0238ca0238ca8238c70238df9a70c68238c70238dfa800dfa800dfaa00c88238c00000070260c98238cc0238cc8238cf4349f,0x1a08e07ff9e01a08e01a08e01a08e07e6a207ffaa07ffac07ffac01c08e01a08e01a08e02608e01c08e02a08e01a08e02208e07e4aa02408e01a08e02408e01a08e02608e02208e02008e01c08e01c08e01a08e01c08e01a08e02608e02808e02808e01a08e01a08e02a08e01a08e01c08e01e08e01a08e01a08e02208e02408e01a08e02008e02408e01a08e01a08e01c08e02408e02608e02808e02808e01a08e01a08e02a08e01a08e02208e021,0xc8a085fa2b84000000000000000000000000000000000000000000a80084800284880284b80284b80284c00285fac88288028400000000000000000000000123ce9f,0x7ffa612260407e8ae12060402660402060407ffac17ffa22fffae17ffa002460407ffa02a060407ffa402060407ffa602460402060402c60407ea9812260402060402260402e60402e604020604030604020604022604025,0x800203fa0b02000000000000000000000000000000000000000000900202780202800202b00202b00202b8020280020280020200000000000000000000000123ce9f,0x900809fa4308000000000000000000000000000000000000000000906088b0c088906808c0608890c088c86089fae90290080800000000000000000000000123ce9f,0xa0a682d8a682000000000000000000000000000000000000000000b0a68298a682a0a682d0a682d0a682d8a683fb2a02a0a68200000000000000000000000123ce9f,0x2629a03629a02829a02629a07ffa62b229a03629a02629a02c29a02629a02629a07ea8802829a02829a07ffa607ffb42fffb42fffb22a629a07ffaa02629a07ffac02a29a02629a03229a03629a02c29a02829a02629a02829a03429a03429a02629a02629a03629a02629a02829a023,0x1ffed82d0008a000000000000000000000000000000000000000000baa18a98818ac2618ac8008a90818aa2a18a98818a99808a00000000000000000000000123ce9f,0x7ffa002001e1ae01e1fffa002201e1fe622063,0x1e01211e01211e01211e01211e01212e01212001212001211e01211e01212a01212e01212601212e01211e01212401211e01211e01217ff9e17ffa802001212001211e01217e7a002a01212c01212c01211e01211e01217e8a401e01217e92602201211e01212601212a01212e01212401212001211e01211e01212001212a01212c01212c01211e01211e01212e01211e012120012122,0x2069809e3980fff9c07ff9a3fffa207ffa407ffa601a00e0b000e09a0180b200e0ae00e09a018083,0x7e6960a208c01408c01608c01808c01808c01408c01608c01608c07e69601a08c01408c07ff9431408c02408c02608c01608c01608c01408c07ff9601408c07ff9a07ff9c07ff9e01408c01608c07ff9807ff98001,0x2828e02028e01228e01428e01628e01628e01228e01428e01428e01828e07ff9809228e07ff9229228e02228e02428e02428e01428e07ff9607ff9229228e01848e07ff9e01428e01628e07e49401228e01e28e001,0x2620c07ff9801020c01220c01420c01420c01020c01220c01220c01620c01c20c07ff9607ff9021020c07e80402220c01220c07ff9601420c07ff9401020c01620c01c20c01a20c01420c01220c01420c01420c001]⟩,0x405b080a808024,0x80b7080030c000,0x403404030040140401004008,0x100b30c0a3080aa0409e0409b⟩,
   ⟨⟨0,1,1⟩,⟨1,4,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x3ffc20403f081000090810000808100000004250000081500408100000004110030810000000401000014210000000a0040810000408100000004150000081d00000006003081000000042503f081000040810003f1830400408100000004290000082500000c1f0000101900000002006081000000041d003081000000041103f0c100000004090000100d0000280100003407,[],[0x7e6063fe50639818239618239c1823fe6943fe6943fe5063921823921823a018239a182381,0x7e39637e69e19e18c0a018c09418c0fe61237e61237e48e31818c09218c09618c09018c081,0x1408420e08421208421208420a08420a084218084202]⟩,0xc06f100a410018,0x80ca0803b0c038,0x40710406d040510404d04045,0x1008e0c08604089040830407d⟩,
   ⟨⟨0,2,1⟩,⟨0,0,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003f0810003ffc40403f0c2040000001e0000001a000000160000001200000433000008370000000e0000000a00000006000004350000083300000c310000182d0050810000000415003081000000040d000024090000281d00002c1b0000301103ffc404005081000000041103f081000000040d0030810000a0c00403ffc1000000042500308100000004210050810000000405004081000000000200000405000008190000182900001c0b00002803,[⟨-1,-4,-1⟩,⟨-7,-8,7⟩,⟨10,5,-19⟩,⟨5,-10,-19⟩],[0x7e7901182000921000fe89417e28808a2000921000921000fe28c00c2000fe3141121000901000fe18c09210009020008c20009020008a20008e20008a1080921000a1,0x78e102e0e102000000000001ffea05ffea85ffea8498e182800182880182780182c4a89f,0x1e38401c38407ffa207ff9e17ffa002a38401c38401c38401e384038384022,0x7ff9c0fffa001c002136002125,0x784280e04280000000000000784280784280a04280784281ffeb05ffeb85ffea84c4a89f,0x7ffa407ff9c11e10a1b810a1a5,0x2808807e70222408807ff9a07e68227ff9e0fff9e02a08807e8a607e68221c08801a08801c08801a08802608803008801c08802208801c08801c08807ffaa0fffac0fffac0fffa8082,0x3008a4a008a4a008a4a408a49808a49a08a49a08a49e08a4a608a49c08a49808a49808a49808a49808a4aa08a4feba049a08a4a608a4fe80e49a08a49808a49e08a49808a49c08a49808a49a08a4fe80e4c1]⟩,0xc09e0c0130c048,0xc0770c08e08074,0x806b080630806f080671003f,0xc01e0c0160c0220c01a04002⟩,
   ⟨⟨0,2,1⟩,⟨0,1,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x308100000000060000041d0040810000000421004081000000041903ffc1000000040903f081000040c10000308100000004110030810000408100005081000000042900000821004081000000041d00408100000004150000000200308100000004110000080100001c190000240f00002805,[],[0x1a08611608617e38610c08611608611408610c08617ff9619208610c08617ff9c1fff9c1fff9e19408617ffa018c08611208610e08611008611008611a08611c08610c08611e086101,0x7e60c11a30021c300214300214300224300212300226300212300204]⟩,0x40af0402b0c050,0x40570408b0806c,0x40b1040ad040a50409d04095,0x100cb0c0c3040c4040be040b9⟩,
   ⟨⟨0,2,1⟩,⟨1,0,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨0x2a0000002600000022000004370000001e0000001a00000016000000120000000e0000043b0000083900000c37000010350000143300001c310040c100000004150040810003f081000000000a00510100000004290000081f00000c190000100103f08100003081000040810003f0c2000000040503f08100003081000000000603f1820000000425000008110050c1000040c10003f18100000004250000080500000002000004110000100300001c1f000020150000282b00002c0b0000300d,[⟨10,31,-17⟩,⟨-50,17,-31⟩,⟨-55,-94,17⟩,⟨-11,14,-13⟩,⟨-13,-62,19⟩,⟨0x136,-73,89⟩],[0x1e28201a28200e28201028201c28207e50201228200e28201228201628207e402024282001,0x7ffac1a27140fff9c183,0x1408629a08628e0862960862fe48229c08628e0862a40862a608628e086290086296086281,0x154ae9f,0x7e8964fe8964fff9849859201a59201859201859201859207ffa0023,0x1801011601017ffa0027,0x1600611c00611400612600612600611600612000611400611600611400611800611400611e00611400612400612600612600612200611400611600611400617ff9807ff9a065,0x1400c21200c27ff9401200c21600c202,0x154ae9f,0x7ff9607ff9802c,0x7e79400e30401630401430401030401030407ff9200e30407ff9607ff96022304012304001]⟩,0xc0a20c02304068,0x806f0408804054,0x403904025040210400d04009,0x4074040600405c0404804044⟩,
   ⟨⟨0,2,1⟩,⟨1,1,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003f0810003ffc4040030810000000066000000620000005e00000447000008450000005a00000056000000520000004e0000004a000000460000044b0000084900000c4700001045000014430000180d0000240b03f101000000041900002c1d000030170000341100000042004042000000042103ffc10000000409003081000000040500408100005101000000003e0000003a00000036000000320000002e00000439000008370000002a00000026000000220000001e000004410000083700000c3f0000103500001c3d0000203b0000242d0000282903f081000000001a003081000060810000000016000000120000000e0000000a000000060000043900000837000000020000043500001033000014310000182900001c05000020210000240b0000280d0000541500006403,[⟨-5,-2,-5⟩,⟨-25,-14,-23⟩,⟨-14,25,-23⟩,⟨-7,-20,1⟩,⟨-19,70,-83⟩,⟨31,-10,17⟩,⟨4,1,1⟩,⟨17,14,-1⟩,⟨85,-46,53⟩,⟨-1,2,-7⟩,⟨-8,-5,19⟩,⟨7,2,-1⟩,⟨-20,-1,-7⟩,⟨-16,-5,13⟩],[0x68e003ffe58e000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe60e58e003244e9f,0x792007ffe692000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe712692007244e9f,0x1a48c21e48c27ff9a49848c27ffa007ff9c49a00c22a00c21800c27ff9e4fff9e4a6,0x700405ffe610000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe690600405244e9f,0x120040960040920040980040920040fe58e0120040a05000fff920160040960040920040fff960120040fff98018004092004096004094004085,0x120040940040940040fe48e1140040900040960040fe5000900040900040fe7000900040fe7800fe6800fe6800900040940040940040fff9a07ff9c0144000fffa007ffa0010004096004090004094004090004092004082,0x1410809810809410809610809838808c10809010808e10809c10809a10808c10809610808e10808e1080961080fe3840921080fe3840a2,0x616086708086000000000000000000000000000000000000000000000000000000000000000000000000000000000000608086716087244e9f,0x1c29601a29601a29602029601a29602229601e29601c29601829601829601a29601829601829607ffa201c29601c29602c29602c296022,0x1ffe58e6a8304000000000000000000000000000000000000000000000000000000000000000000000000000000000000816305ffe68f244e9f,0x1410201810201810201610207ff9817e51217ff9a11410201410207e50407ff9e07ff9e01610207ffa20fff9607ffa009410207ffa409410201c10201a102014102018102016102003,0x1ffe58ff9a402000000000000000000000000000000000000000000000000000000000000000000000000000000000000590081ffe68f244e9f,0x7ff9a39801039801039e0103980103a00103fff9639a0103960103fff9e07ff983fffa00160103980103fff9a3fff9a3aa0103960103a2,0x1ffe50c60200c00000000000000000000000000000000000000000000000000000000000000000000000000000000000050200dffe60d244e9f,0x1008a07e5022fe5022fe50229008a01408a01608a01208a01608a01208a02608a01608a01608a01808a01008a01008a01208a01008a01208a01008a01408a01608a01608a01008a01408a01408a07e59201008a01608a01008a01048a07ff9001608a01408a068,0x1820c00e20c01020c00e20c01620c07ff9031220c01020c01420c01420c01020c01420c00e20c07e50e01220c01020c01020c02220c02420c01220c01420c01420c01420c01220c07e38200e20c01620c00e20c01e20c01020c00e20c07e81230e20c01220c01420c01420c00e20c01220c07e52a09420c00e20c07e38830e20c00e20c07ff9400e20c07ff9807ff9800e20c07e50207e482064,0x1a58239a51039e51039640c39440c3a24903fe6900fe71009440c39440c3fe59c37e50609840c3fffa4324,0x704003ffe80ac04002984002784003ffe88bffe88bffe80a784002a04003ffe80bffe80ab04002784002000000000001262e9f,0x2a0060fe89c1a00060a800609c0060fffa401c0060fff9c1fffa801c00609e00609e0060a40060a20060a60060fffa20aa00609c0060ac0060fecae19c0060b000609c0060a20060a40060a600609e0060aa0060ac0060a200609e0060a1,0x7ea1207e81a11e00612600617ff9c01c00617ff9a1fff9a17ffa001a00611c00611c00617ff9a02000612400611a00612800611a00612a00617ec2c11a00612e00611a00612000612200612400611c00612800612a00612000611c006121,0x2618401818407ffa007ffa801818407ffa407ffa407ffa607ffa807ffaa07ffaa01a18402018401e18402218407e60612618401818402818407ff9c19818402c18401818401e18402018402218401a18402618407ff9c1fff9e1fff9e1a1,0x7e60409e10251610257e78257e70252010257e70409610252210251e10257ff9a11810251810252210252210252210257ff9a17ff9a12210251610252610251610251810257ff9817ff9a17ff9a17ff9a01600457ff9c002,0x7ff9e47e69447ffa641479637e89612011037e60807e60802021031821032421037e90247e60807ffa2007,0x1ffe685f86a82b00103ffe705ffe704600102680102780103fa668dffe684980102980103ffe785ffe804000000000001262e9f,0x7e99037ff9c17ffa007ffa801830407ffa407ffa407ffa607ffa807ffaa07ffaa07e1a212030401e30402230407e60c12630407ff9a12830402a30401830402c30401830401e30407ff9a17ff9c17ff9c17e52632830401830401a304021,0x180140fe60a09e2940fe69c0fe61e0fe68a0fe6940fe6940a02940962940a229409e29409c0140982940fe9182a22940fff980962940a22940a42940a42940a22940962940fff9c0960140fff9e0980140962800fff9c0160140fff980fff9a0fff9a0fe796501]⟩,0x8093080030c03c,0x100670808408050,0x4074040600405c0404804044,0x100cb0c0c3040c4040be040b9⟩,
   ⟨⟨0,2,1⟩,⟨1,1,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x50c1000000000600508100000004290000081103ffc1000000040503f081000060c10000308100000004290030810000000421003081000030810003f1010000000002005081000000042d003081000000040100000c29000010150000142303f081000000042500001c1d0000280f00002c09,[],[0x1c09629c09629c0962a2096281,0xe30409c30409a3040a4304081]⟩,0xc09f0c00f0c04c,0x80530808710064,0x403904025040210400d04009,0x40b1040ad040a50409d04095⟩,
   ⟨⟨0,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x50c1000000004e03ffc10000000425003081000000042100000c1103ffc1000000040903f081000000004a00000046000000420000003e0000003a0000003600000443000000320000002e0000002a00000026000004410000083900000c35000010330000183f00001c310000203d0000243b003081000000042503f0c204003081000000002200000415000008290030810000000401004081000040c1000000001e0000001a000000160000001200000439000008370000000e0000000a0000000600000002000004390000083700000c350000103300001c3103f1430000000425000024190000281100002c2d00003c1d0000680f00006c05,[⟨11,2,35⟩,⟨-1,0,-1⟩,⟨-1,-2,7⟩,⟨-20,-7,-1⟩,⟨-10,43,-101⟩,⟨4,3,5⟩,⟨-5,22,-29⟩,⟨8,7,7⟩,⟨43,50,5⟩,⟨-19,-2,-11⟩],[0x69c003ffe906000000000000000000000000000000000000000000000000000000000000f3919f,0x700507ffe906000000000000000000000000000000000000000000000000000000000000f3919f,0x2000441a00441e00441a00441c00441800447e72007e61a02400442400441a00447e69812600442800441800441800442e00441800443000442c00441800442600441800442e004430004426004441,0x1800a3ac00a3aa00a39a00a39e00a3fe4a03fe9162fe8003fe8803fe8803fe7803aa00a39600a39a00a39c00a39600a3fffa23fffa207e58029800a39600a3fff9841600a3fffaa07ffac07ffac01800a39600a39600a3a600a3fea1e07ff9842400a3a1,0x1ffe704684002000000000000000000000000000000000000000000000000000000000000f3919f,0x1ffe70469210a000000000000000000000000000000000000000000000000000000000000f3919f,0x1e00221800221c00221800221a00221600227e69e07e59802200222200221800222200222400222600221600221600222c00221600222e00222a00221600222400221600222c00222e002224002241,0x1230601230601230607e5a801230607ffa607ffa401430601c30601e306014306001,0x1a29001229001229001629001829001229001229001a290014290012290016290001,0x796502984502000000000000000000000000000000000000000000000000000000000000f3919f,0x2620201e20202820201e20202a20201c20207ff9c27ff9e0fffa009c20207ffa001c20207ff9e0ae20202e20202a202024,0x1f9c593ffe904000000000000000000000000000000000000000000000000000000000000f3919f,0x1a18042e18042c18041c18042018041a18041818042c18041818041a18042418042c18041818041c18041a18041a18047ffa807ffa401818047ff9841818041c18041818047ff9847ffae07ffae01a18041818041818047ff9847eaa007eaa0026180421,0x1ffe702682200000000000000000000000000000000000000000000000000000000000000f3919f,0x7e51c3a200839800839a0083a400839a0083fea1a2180083980083a40083a60083980083fe91c01e0083fff983980083fff9827ffa007e798023,0x2419002619001651007ff94020190016190022190049,0x1230a01230a01230a07e58401230a07ffa607ffa401430a01c30a01e30a07ff98281,0x1000e1fff9807ff9037ff9a01000e1fe59207ff9801200e1fff9201c00e19600e181,0xe20a07ffa207ff8e2fffa400e20a01020a07e42007ff9e01820a01a20a01420a001,0x1218a09218a0fff921fe71429218a09418a09a18a09418a09c18a09e18a09818a081]⟩,0xc09b0c00b0c040,0x804f0808208048,0x403904025040210400d04009,0xc01e0c0160c0220c01a04002⟩,
   ⟨⟨0,2,1⟩,⟨1,2,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x2a03ffc100000004250030810000000421004081000000041103ffc1000000040903f08100003081000040810003f0c204003081000040810003f28200000004290000081d00000c1903f081000000040100001415000018110030810000000026000000220000001e0000001a0000001600000012000004410000000e0000000a00000006000000020000043f0000083d00000c3b000010390000183700001c35000020330000243103f144000000042503f102000000041d000030170000342d0000500f00005405,[⟨-26,-25,-7⟩,⟨-1,-2,7⟩,⟨-11,-14,13⟩,⟨38,41,95⟩,⟨-1,2,-7⟩,⟨38,85,-59⟩,⟨-26,-7,-55⟩,⟨-209,-238,95⟩,⟨4,3,5⟩],[0x1fa010a000000000000f3349f,0x2800a3a800a3a000a3a200a3a000a3fffa02a000a3fffa602200a3a3,0x78010c000000000000f3349f,0x7ffa001e60207ffa201c60207ffa6025,0x2660229c6022fffa00a06022b26022fff9e0fff9e09e60229e6022a06022fffa22fffa02cb,0x2a60207e39c09c60201c60207ffb407ffb407ffb407ffb401c60207ffa20fffaa0fffac09c60207ffb00fffb40fffb40fffb409c60201c60207ffb8081,0x2450401850402e50403050403050401850407ff9a07ff9c01850407ffa201850407ffa407ffa607ffa6002,0x2c00212e00217ff9609800211600217ffa2006,0x1600e09600e09400a0fffa407ffa6025,0x1a00c17e61037e68e17ff9607ff9a07ff9a07ff9a01258011258012448017ffa007e61037e79037e512021,0x1c18c09a18c0fe70609818c09c18c09418c09c18c09818c09418c09418c0fe79a37e78631618c09418c0a1]⟩,0x40aa040330c054,0x100431007f10044,0x100cb0c0c3040c4040be040b9,0xc01e0c0160c0220c01a04002⟩,
   ⟨⟨0,2,1⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x40c1000061010000000421004081000000041903ffc1000000040903f081000040c10000308100000004110030810000000002004081000000041d00708100000004150050810000000401000010110030810000308100000004110000082d00001c190000240f00002805,[],[0x7e7860ae1825a21825fe6860987025981825a21825a21825a21825fe8060fe8060981825fe9a259a18259c1825981825a01825981825981825fe8060a1]⟩,0x100b31003704070,0xc05b0c08a04060,0x40b1040ad040a50409d04095,0xc01e0c0160c0220c01a04002⟩,
   ⟨⟨0,2,1⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003f1030400408100000004290000081503f143040030810000000425003081000000041900000c0103f08100003081000030810003f1030403f14100000004050000000603f08100004081000000000200000415000008050030810000000401000010250000142300001c290000201b0000240b0000280d,[],[0x2830207e29831830201630201430207e58a01430201e302020302018302018302016302014302021,0x102040922040fe40409a2040902040fe50409020408e20409220408e20409020409020409a2040a1]⟩,0x80a30801710064,0x406b0c0850c05c,0x4074040600405c0404804044,0xc01e0c0160c0220c01a04002⟩,
   ⟨⟨0,2,1⟩,⟨1,3,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨0x20c100000000360000041103ffc1000000040503f08100000000320000002e0000043d0040c1000000042100000c0f0000100903f0810000308100003081000000002a000000260000043d00000815003081000000040103f08100000000220030810003f081000000001e00808100000004290000081700000c1100408100003081000000001a00000016000000120000000e0000000a00000006000000020000043b0000083900000c3700001035000014330000183100001c2900002015000024050000340d0000382f00003c2500004c0b0000501b0000541d,[⟨-1,-4,-1⟩,⟨-5,8,-19⟩,⟨17,56,-25⟩,⟨-4,-11,-5⟩,⟨8,19,-5⟩,⟨0x8c,79,0x67⟩,⟨1,0,1⟩],[0x792108812108792109f9e588000000f3f19f,0x2871201e71207ffa4025,0x2011a02611a02411a01e11a01c11a01c11a07ffa201c11a01c11a07ffa601c11a02211a01c11a07ff9e07ffa0063,0x2400622200621c00621a00621a00627ff9a19a00621a00627ffa407e7241a4006223,0x1c58a02258a02058a01858a01858a07ff9c07e39801e58a01858a01c58a07e61a064,0x1e00811600811e00817e69c02000811e00811800811600811600817ff9c01600811600817ffa001800817e42621800817ffa221600811600812200817e31801600817eaa401c00811800811a00817e51e07e51e01800811e00811600811a00811a00811600811c00817e41c243,0x160040940040fe50009600409800409c0040960040a00040940040960040fe68a07ff9e0fff9c1160040940040940040940040940040940040fffa607ffa6002,0x7e88e0fe70e2fe80e2fff9c1fe80e2fe88e2fe80e2fe80e29880e0feb920fe80e2feb9209848e0fec920fed120fed12083,0x1830607e08e07ff9601630601630600e30601030600e30607ff9607ff9800e30607ff8e30e30607ff9e02430601830601830600e306012306010306021,0x1c00221a00221200221200227ff9a21c00227e614224,0x1c40227e59207ff9a01a40221a40221240227e91409240227ff9a07ff9c01240227ff9241240227ff9a22840227e50207e61421240221640227e614221,0xe00829000828e00829000829800828e0082fff9a285,0xe1002fe38407ff9607e3840161002fe3840101002fe3842fff9607ff9807e38c0123002aa38c2fff902fffa417e60407e60407e3842921002901002a1,0x1620029a20028e20029020029020029420029c2002fe38828e20028e20028e2002a82002a02002fff902fffa42102002902002fe38829a2002a42002a1]⟩,0x100a61001f0c060,0xc0631008910058,0x4074040600405c0404804044,0x806b080630806f080671003f⟩,
   ⟨⟨0,2,1⟩,⟨1,3,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003f0810003ffc40403f0c20403f1430400708100000004250050810000000415003081000000040d000010090000141d0000181b00001c1103ffc404005081000000041103f081000000040d00000006003081000000042100308100000004190040810003f1430400000002000004290000081900000c050000180b00002403,[],[5,0x7e48e19240e1903821fe48c0903821983021fe70c081]⟩,0x80ae0802f0405c,0x404b040830404c,0x806b080630806f080671003f,0x100cb0c0c3040c4040be040b9⟩,
   ⟨⟨0,2,1⟩,⟨1,3,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x50810000000006000000020000042d004042000000042903ffc1000000041d0050c100000004190000141503ffc1000000040503f081000050c10003ffc1000000041903f08100003081000080810000808100000004250040810000000411004081000000040100001021000014170000181d0000200f00002409,[],[0x1858012458011c580118580126,0x2260251a60251c60251c60257e7180a260257e7180a460257e81809e60251e60257eb9851a602521]⟩,0x100971000710044,0x1005f100860c068,0x806b080630806f080671003f,0x40b1040ad040a50409d04095⟩,
   ⟨⟨0,2,1⟩,⟨1,3,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨0x50c1000060c10000000002006081000000042d0000082500000c1103ffc1000000040503f081000040c1000060c100004081000000042d00000825004081000001020403ffc4000000042900000815003081000000041100a1c1000030810000000421006042000000040103ffc1000000041900308100000004150000142d0000241d0000300f00003409,[],[0x1038219038219238219c3821903821a03821a23821923821923821fe79209238219a3821903821943821a1]⟩,0xc0b20c03b08074,0x80470807d08040,0x403904025040210400d04009,0x806b080630806f080671003f⟩,
   ⟨⟨0,2,1⟩,⟨1,4,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x50c100000000220000041103ffc1000000040903f081000000001e0000001a0000001600000433000008370030810003f102040060c100000000120000000e000004350000082d00608100000004150000102100001413003081000040c1000000000a0000000600000002000004330000083100000c19000010110000140100002c1d0000380f00003c05,[⟨-20,-7,-1⟩,⟨70,-19,83⟩,⟨10,31,-17⟩,⟨-5,22,-29⟩],[0x1600a09000a0fff9629400a09800a09200a09c00a09000a0a600a09000a0a800a0a400a09000a083,0x7ff9201628407ff9a09630201628401a502029,0x7ff9211020617e50c1fff9437e48020e40817e58027e60027e68027e68027e40217ff8e37e7080fe78808e20610e00617e90808e00617e9880fe3a217e68c1fe7081fe8880fe68c1fe70c1fe70c1c1,0x2c0921ae0921fe9821fea0219609219e09218b,0x2248601648602c48602e48602e48607e71807e89a19648601648601648601648607ff9e07ffa002c48601e48607ff9a07ff9a002,0x1200210c00210e00217ff9211400217e71211800210c00212200210c00212400212000217e600083,0x7ff8e01220402c,0x7ff920fff8e00c00808e0080fe38021000808c0080fe38027ff9000c1880fff900fe58c0921880fe3860961880961880fff900961880fff8e0fe61a27e38608a1880fe48608a0080fe82221e18808a188090308081,0x7ff900fe69008c10201228201210207e32211638200a882018482048]⟩,0xc0ab0c02710058,0x80730808f0c070,0x403904025040210400d04009,0x100cb0c0c3040c4040be040b9⟩,
   ⟨⟨0,2,1⟩,⟨1,4,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨0x30810003f081000070810000000026000000220000001e0000001a00000016000000120000000e000004390000000a0000043700000c3500001033000014310000182d00001c1f00408100000004290000241b0000281700002c1103ffc1000000040503f081000020c1000071810000000006000004290000080103ffc10000000415000000020040810000000425003081000000040100000c1900001c0f00002009,[⟨-4,-1,-1⟩,⟨7,-2,1⟩,⟨-5,-34,-13⟩,⟨-4,-11,-5⟩,⟨38,-53,-11⟩],[0x1008c21408c21208c21808c21608c21608c21008c20e08c20e08c21c08c27e58631408c201,0x1e28009e2800a02800a22800fe4000942800962800982800fe396090280092280092280081,0x89c008b1c008000000000001832e9f,0x902204b82204000000000001832e9f,0x2008407ffa207ffa20fffa40fea0212808402408402408402008402e084023,0x1e08017ffa407ff9c17ffa607ff9c17ff9c0fe6a007e91e02808012408012408012c08012e08011c08012008012008011c08012a08012a08011c080121,0x7ffa807ffa807ffaa07ffac07e6802fffae0266002fffa201c6002fffa009a6002fea18081,0x7ff9c07ffa0004,0x185823fe79609c5823fe7160985823fe7960a45823fe9183fe6160a858239a58239c58239c5823985823a65823fe99e3a2,0x245001a45001a65001fff9651650019a5001fff9c01e5001fff9c0165001fff9807ff98001]⟩,0x40a70401b0806c,0xc03f0c07b0803c,0x4074040600405c0404804044,0x40b1040ad040a50409d04095⟩,
   ⟨⟨1,1,0⟩,⟨0,0,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x308100004081000000000e00408100000004210000000a0000041d00408100000004150000102b0000141903f081000050c10000608100000004190030810000000411006081000050c100000000060000042d0000082900308100000000020060810000000411004081000000042d00000c290060810000308100000004290000081900001817000024270000300f00003401,[],[0x2419031e19031619031e19037e39e31819031e19031a19031a190316190302,0x7e41207ea8e01228008e280085,0x1230800e30807e41207ea8e005,0x1630219c3021983021983021943021a230219c30219430219c3021fec1c302]⟩,0xc075080760808f,0x80740c0770c08e,0x40a1040a5040a4040a010091,0xc0a70c0a20c0a30c0a610093⟩,
   ⟨⟨1,1,0⟩,⟨0,1,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3ffc20403f185040030810000000429003081000000041103f103000000040d0030810000000405000014010030810000408100000004290050c1000000041d003081000000041103f081000030810003f08100000000020000042d003081000000042503f10100000004190000101d0000142b0000182300002817,[],[0x1240029640829c4082944002964002a04082984002fe69029c408283]⟩,0x806d040560408a,0x806c040570408b,0x40380402c0401c0401004004,0x40390402d0401d0401104005⟩,
   ⟨⟨1,1,0⟩,⟨1,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003ffc504000000120030810000000421004081000000041903f14100000004010000100d0030810000000409000018050000000e003081000000041903f0810003f081000000000a0000042d003081000000042903f143000000041d0000101903f0810000000006007081000000041d00408100000000020000041d00000821003081000000042d0000141b0000181700002c2700003413,[],[0x7e3102fe5860907800923800fe3222984000a63800943800fe48a3903800fe48a3fe40e07e48c09038009e6800903800fe406083,0x1c30609448a09430609e3060963060fe51609e3060fe58c19a3060fea160fe58c1fe58c1fe68c196306084,0x7e68a21488a22440027e4a611440422840021828427e59011440a27e59017e49417e51007e59229440a22278a21428427e50a223,0x7ff9017ff9a11808810a08817ffa010a08810c08811408810c08811008810c08811608817ff9217ff9410c08810a08810e08810c088102,0x7ffa85261940981940fffae51a19409a1940a21940fe68609e1940fe6860fff9e5241940fffa057ffa257e6860981940fe78609a1940a2]⟩,0x100650805208086,0x80501006708084,0x1003b0c01f0802f0401304007,0x40390402d0401d0401104005⟩,
   ⟨⟨1,1,0⟩,⟨1,2,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003ffc30403ffca0400a10100000004250030810000000419006141000000040d03f0c1000000040500001409000018010000002200308100000004150040c1000000001e004081000000042d0000001a0000041900000c2900000016000000120000000e0000000a0000000600000002000004370000083500000c33000010310000142903f0c1000000041500001c1d00002c2300003413,[⟨-11,14,-13⟩,⟨20,-59,13⟩,⟨-1,0,-1⟩,⟨26,7,25⟩],[0x584483f90584804482584483ffe903ffe983ffe882000000000000a4369f,0x7ff9e07ffa007ffa007ff9c07ff9417ff9449411201411207e78607e92002011201411201611201411207e41611411202011202a11201611201c11201611201611201811201c11201a11201611201611201e11201611201811201c112016112016112021,0x1ffe781ffe801ffe800500184580184600184500184000000000000a4369f,0x7ff9201038a07ff9602038a01c38a01238a01238a01238a01038a01c38a01238a01238a01438a01838a01638a01238a07e68e29238a01238a023,0x7e69207ff9600e00c09a00c0fe51c01a00c09000c09200c09400c09000c0a8,0x7e38230e30a27e40c20e08c27e60237e68230e08a203,0xc20008e20008c20008e20008c2000fff90265,0x1c09037e58e09a09037e68e09209032609037ffa641409031209031409031409031609037ffa241609031209031409037e58e0e2,0x7e30220a08811e08810a08810e08810c08810a08811208810a08811408811608810e08810e088101]⟩,0xc05d0406a0c084,0x80480804f08082,0x1003a0c01e0802e0401204006,0xc0a70c0a20c0a30c0a610093⟩,
   ⟨⟨1,1,0⟩,⟨1,2,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3ffc2040000001200708100000004290030810000000421003081000000041103f1030000000409003081000000040100001805004081000000000e03f081000000000a0000040f000008010040c1000000041d0000101100308100003081000000041100308100000000060000042d0000000200000411005081000000041d0040810000308100007101000000042d03f141000000041900000c1d00001029000020230000282700003c17,[],[0x7ff9401630401230407ff9401030401030401230401030401630401630407e60e17e69207e40e07e60e17e62001630407e61e01a30407e41401c304041,0x7e79201438012248011848017e50e01448011a48011448012638017e61202a48017ff9e4fff9e4fe414102,0x101822926022901822fe8002fe8802941822a4,0x105182926102905942908082fe9a22940882a4,0x1c08659a08659a08659c08659e0865fff9c5fffa05a40865fe6865a20865fe88e09a0865fffa05fff9e1fff9c1a00865fe68e0e2]⟩,0x40610c05a0c08b,0x10044100431007f,0x40390402d0401d0401104005,0xc0a70c0a20c0a30c0a610093⟩,
   ⟨⟨1,1,0⟩,⟨1,4,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003ffc3040040c10000c18100005081000000042d000008290030810000000419006141000000040d03f0c100000004050000180900001c0103f081000030810000000006005101000000042d0000081d00000c2903f081000040c100000000020050810000408100000004010000082500000c190060810003f1830000000415004081000000040100000c1d00001c2b0000202300003013,[],[0x7ff9411608421208421208421008421608421608427e60e27e69217e68e27e60e27ff9411008421008427e62011608427e61e11a08427e40e21c084241,0x7ff922943022903022fff9228e30228e30229030228e3022943022943022fe59a0fe6102fe39c2fe59a0fe5862943022fe5862983022fe39229a3022e1]⟩,0x803d0c03e0807b,0xc070080730808f,0x1003a0c01e0802e0401204006,0x40390402d0401d0401104005⟩,
   ⟨⟨1,2,0⟩,⟨0,0,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x308100004081000040810003ffc5040000001603f08100000000120000042f0000082103f1410000000429000010250000141f0000181b00001c050000000e0000000a0000042900000006004081000000041503f0c20400408100000000020000040d0000081100000c090000140700001c03,[],[0x7e2841fff9027ff9027e3041fff8a17e58027e30427ff8a12000420a00427e5841fe48027ff8a02000420a00427e28027ff901fff901fe30027ff8a07ff9027e78027e318244,0x7ff962fff962fe38627e38627e48620e1882fe3822fe3822fe48228e0882fff9627ff962143022fe3822e4,0x7ff9618e08407e3041fff981fe3021fff9407e4021fe4821fe5041fe58418a10607e58418e10607e28418830407e4041fe404188106008084023,0xa30427ff9617ff9a17ff9c17ff9210c00420e00420c00420a00427ff94165,0x2059001840607e5901fffa047ffa447ff960e6,0x7ffa209a0120fe5920fe6120fe6120fffa409601209801209a01209401209c0120fe80009c01209e0120fe8120fe8920fe8920960120fe89209e51209a0120fe61607e51807e5920940120fe7120fe7120940120fff94014012081]⟩,0xc0110c04a0c09c,0x80100804b0809d,0x40c1040c5040c4040c0100b7,0xc08b0c0860c0870c08a1007b⟩,
   ⟨⟨1,2,0⟩,⟨0,1,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x50c1000000000600000425004081000000040903ffc1000000041503f08100003081000030810000000002004081000000040d005081000000040503f081000000041100001009000014210000181f00001c19,[],[0x164821984821944821fe71649c4821ac4821aa4821a848219a4821fe5021964821986921a1,0x1000431200430e00437e59001600432600432400432200431400437e384310004312500301]⟩,0xc0210406a0c0a0,0xc0200406b0c0a1,0x407404068040580404c04040,0x407504069040590404d04041⟩,
   ⟨⟨1,2,0⟩,⟨1,0,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨0x3f0c1000040c10003f0c1000050810003f081000000042d0000081d00000c0503ffc200000004110000140103f081000030810003f08100000000220000001e0000001a000000160000043b00000839000000120000000e000004370000000a0000043500000c33000018310000000603f0810000000405000008290030810003f1c3040000000203f1c20000000429004081000000040900000c0d00001003000014190000382f00003c210000401f00004415,[⟨2,-1,-7⟩,⟨0,-1,7⟩,⟨0,-1,-7⟩,⟨-5,-8,-19⟩,⟨-5,-8,19⟩,⟨2,-1,7⟩],[0x7e60241c08a41c08a47ff9642408a41608a42608a41e08a41630a41608a42008a41808a41808a42608a41608a41608a42808a41608a41608a41a08a41c08a41608a42008a41808a401,0x7e50841820241820247ff9242020241220242220241a20241210241220241c20241420241420242220241220241220242420241220241220241620241820241220241c202414202421,0x104af1f,0x104af1f,0x1a00649e0064a20064980064980064980064980064980064fe68e0280064aa0064980064ac0064a20064980064fe68e07e70e07e70e07ffa607ffa80180064fffaa0260064a20064a1,0x104af1f,0x1a28009e2800fff9e07ffa207ffa40182800fffa801828009a2800982800fffae01a28009a2800a228009828009a28009c2800982800982800982800ac2800982800a62800a22800a1,0x1820051620051620057e60802820051620052a20057e68807e68801620057ffa8024200520200502,0x1420031820037ff9807ff9237ff9e01220037ffa201220031420031220037ffa801a50031a50031c20031220031420031620031620031220031220032620032620032020031c200301]⟩,0x40290c052040ad,0x40280c053040ac,0x100370c01b0802b0400f04007,0x100360c01a0802a0400e04006⟩,
   ⟨⟨1,2,0⟩,⟨1,1,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003ffc50403f081000060c100005081000000042d005081000000042100000c1d00408100000004110000142903f0c1000000041900001c010060c100005101000000042500308100000004190040c10003ffc1000000041103f081000040c100000000060000042503f1020000000419007081000000000200000419004081000000040d00000c090000181f00001c150000240300003007,[],[0x141003901003e7,0x1410e31410e31e10e31610e321]⟩,0x80010c03e08091,0xc00c0c04f0c09c,0x100360c01a0802a0400e04006,0x407504069040590404d04041⟩,
   ⟨⟨1,2,0⟩,⟨1,2,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3081000030810003ffc6040030810000000012007081000000042d03f1c2000000042900000c1f000010250000142103f0c1000000041900001c050000000e0000000a0000042900308100000004190040c10003ffc1000000041103f081000000000603f102040000000200308100000004090000080d00000c190000101f0000141500001c0700002803,[],[0x7e61411a0863fe40c0fe70239c0863940863900863900863940863900863a60863980863fe6823940863900863940863a2106381,0x7e38218c08818c08819008818e08818e08818c0881a1,0x7e31001010801410801010800e10800e10807e38c021,0x1018031218031618031218037ff8e01018030e180321,0x7ffa057ff9e5205060fffa657ffa2522]⟩,0xc0050c0460c095,0x1002c0805f100ad,0x100370c01b0802b0400f04007,0xc08b0c0860c0870c08a1007b⟩,
   ⟨⟨1,2,0⟩,⟨1,2,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x1e0000001a00000016000000120000000e0000000a000004370000083500000c330000103100001409004081000000040d03ffc1000000041503f0810003ffc20403f1020000000405003081000040c100000000060040810000000002000004110000080900000c0d000010030000142300001c1f00002019,[⟨-13,-16,5⟩,⟨-8,19,-5⟩,⟨-5,-2,5⟩,⟨16,-5,-13⟩],[0x1210021c10027e38400e10021010022a100212100222,0x1030218e3021fe5021fe5021fe5880983021fe6080fe5880963021fe3821963021fe3821963021fe3821fe81030e30219630219830218e3021a83021aa3021963021983021943021fe4880983021963021fe58809a30218e302181,0x788085f96014608084a32a9f,0x7ff9801620201820207ff9e023,0x1601211a01211601217ffa807ffaa07e5002fff9449401217e59807e59807ffb001401212001211e012114012121,0x680110480111f92010a32a9f,0x140063960063920063900063fe7803900063fff903900063900063920063ac00639000639c00639a0063900063a1,0x7e4823902823922823fe6023fe4023fe4023c3]⟩,0xc01d040620c0a4,0x403810077040b1,0x407504069040590404d04041,0xc08b0c0860c0870c08a1007b⟩,
   ⟨⟨1,2,0⟩,⟨1,3,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨0x3f0c1000040c10003f0c10000000022003081000000042d004081000000042900000c1d0000100103ffc200000004110000180503f08100003081000000001e0000001a00000016000000120000000e0000043d0000000a000000060000043b000008390000103700001435000000020000043300001c3103f0c10000000419000024050040810000308100000004190050c100003081000000042503f1820403f184040050810000000421005081000000040d00000c090000101900001807000020030000481f00004c15,[⟨-5,-8,19⟩,⟨-31,-8,-15⟩,⟨41,38,95⟩,⟨4,1,1⟩,⟨3,4,5⟩,⟨-4,3,5⟩,⟨2,-1,-7⟩],[0x1230201258201230202a702014482016782012802014302012302012302012a02012a82026a82012302002,0x904018704018884018704018784018000000804018704018884018784018684018784019f9e90000000133309f,0x7ffa807ffac02000267ffb207ffb407ffb402200261c00267ec9e01e00267ffa801c00262000261a00261c00261a00262200261a00261e00261a00261c00261e00261e00261a00262000261c00261c00267e6a2022,0x241805b41805a218059c18059e1805a81805a01805a21805a21805fee1e1a01805ad,0x7ffa007ffa807ffaa01a18267ffae07ff9a67ffb207ffb201e00261a10067ffb602810067e79a01a18261a10267ff9c67ffb20fffb20fffb209a102601,0x1c09007ff9609611001611001611001611002e09001811001a11001609001811007ffa001611001611007ffa6018110016110016b9007ffaa07ffa2001,0x7ff9607ff9801411007ff9e01651007ffa007ffa207ffa201411001411002c09002c09002c090014090002,0x7ff9e01410031010037e48401010031c10031e10031010031c100310100326100328100328100310100302,0x7ff9621638809638809838809a38809c3880a03880b038809638a09e38809838809a38809638a0a43880fe88e21838809c38809e38809638a09638809e38809638809a3880963880983880fff9827ff9a27ff9a2163880983880fe60e27e68e21638809838809e3880a1]⟩,0xc031100560c0a8,0x80340c073080b0,0x100360c01a0802a0400e04006,0x40c1040c5040c4040c0100b7⟩,
   ⟨⟨1,2,0⟩,⟨1,3,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x308100003081000030810003ffc50403f1430403f141000000042d0000082900000c1f0000101b00001401004081000030810000000425000000060050810000000425003081000000041503f10204005081000051010000000002000004210000080d00000c110000100900001c0300002407,[],[0x100802920802fffa0282,0x7e50a383]⟩,0x401508066040a1,0x100081004310099,0x40c1040c5040c4040c0100b7,0x407504069040590404d04041⟩,
   ⟨⟨1,2,0⟩,⟨1,4,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0c1000040c10003f0c1000040c1000050c1000050810000000421003081000000042d00000c290000101d0000140503ffc2000000041100001c0103f081000000000603ffc1000000042900308100000004250030810003f14304004081000000000200000425004081000000040900000c0d00001003000014190000201f00002415,[],[0x1e00421800421000421800427eb1817e99017e710162,0x1c2823962823fe48a3fe50a3fe58a3a228239228239628239428239428239028239428239c2823982823942823922823942823942823a62823982823942823942823942823902823962823922823fe40a3922823a1]⟩,0x100190c06e100a5,0x80240405b080a8,0x100370c01b0802b0400f04007,0x407504069040590404d04041⟩,
   ⟨⟨2,2,0⟩,⟨0,0,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003f081000040810003f0c1000030810000000046000000420000003e0000003a00000036000000320000002e0000002a00000026000004490000084700000c450000104300001441000000220000001e0000043f000008350000203d000024330000283b00002c2100003015000034110000380b00003c07003081000000001a00000016000000120000000e0000000a000004390000083700000c35000010330000000600000431000018250030810003f0c10003f101000000000200000425003081000000040d00000c0703f0c20400408100005081000040c100000004290000081d00000c0900001019000020170000241300004001,[⟨-2,11,35⟩,⟨11,-2,5⟩,⟨0,-1,-1⟩,⟨13,-16,-5⟩,⟨-16,13,-5⟩,⟨2,7,-1⟩,⟨4,53,-35⟩,⟨-1,-2,-7⟩,⟨-1,0,1⟩,⟨-2,-1,7⟩,⟨-16,13,5⟩,⟨0,-1,1⟩,⟨13,-16,5⟩],[0x1e2903a22903a82903aa2903aa2903922903a011039c1103a029039c29039e2903a22903a82903aa1103fe48441211039229039a29039229039c2903fe49a062,0x1610800a10802010802210802210800a10801810801410801810801410801610801a10802010800c10800a10800a10800a10801210800a108014108012108062,0x1ffe50a50e10068e10050e10058e100000001ffe50bffe58a68e10058e10048e10050e10050e101f9e081f94281f96281fa0a8050e101fa858460e101f96281ffe584494400194401f9e081f9a081f9c081f9e284494401fa8590198401f92511ffe591ffe50e50e10061a40050e10058e100000001ffe50fffe58e68e10058e10048e100d4b29f,0x1200e41200e41200e41400e41600e41800e41c00e41200e41400e41a00e41400e41200e41600e41200e47ff9e01400e41800e41200e41400e41200e41800e41200e41600e41200e41200e42000e41200e42a00e41200e43000e41400e41200e41400e43200e41a00e41200e41400e41200e47e78e42600e41400e41200e41400e42a00e41800e43000e43000e41200e47e81447e60e47e60e41600e41600e41200e41600e41200e41c00e42200e421,0x1020207e40401020202820201020202e20201220201020201220203020207ff9217ff9417ff9411020207e7080a420201220201020201220202820201620202e20207ff9411020201020201020201020201220201420201620207e48401020201220201820201220201020201420207e40407ff9c01220207e48401020207e50401020201620201020201420201020207ffa00fff9607ff9601020201220201820201020207ff9011220201e202001,0xe08037ff8e01c08031c08031408030e08030e08031608030e08031808037e394063,0x7ff8c0a410a01a10a01a10207e48607e38408c10a07e4140fe39209410a07e314163,0x7e99401eb94018382018b8207ff9852638201e50207e81407e79407e89407e814043,0x261000fe6a20241000a81000ae10009ac000981000981000a41000981000ae1000b01000b01000981000a61000a21000981000a01000981000a21000fe720042,0x822204aa2205fac005fa8005faa005fac482822205fb6908826205fa0889ffe909ffe8948940849a8204894084914084000001ffe895ffe914a14084914084814085ffe892894084a14084894084914084000001ffe893ffe912a14084914084814084894084894085fac005fa2485fa4485faee04894085f9a902994085fa4485ffe90334b29f,0x2048202e48202048203848202048203e48202248202048202248204048202848202048202248202048207eb120b448202248202048202248203848202648203e48203e48202048202048202048202048202248202448202648202a48202048202248202848202248202048202448202048207ffac02248202648202048202248202048202648202048202448202048207ffb00fffa607ffa602048202248202848202048207e9ae0a248202e482021,0x2430011e40612c40617eb0011ed0617ff9e02400617e98017e90017ea0017e980163,0x1c01011c01011c01011e01012001012201017e78021c01011e01012401011e01011c01012001017e70027ffa801e01017e78021c01017e80021c01012201011c01012001011c01011c01017ff9c21c01013401011c01013a01011e01011c01011e01013c01012401011c01011e01011c01017ea1013001011e01011c01011e01013401012201013a01013a01011c01017e31e17e89017e89012001012001011c01012001011c01012601012c010101,0x262000aa2000b020009c20009a20009a2000a82000a42000a82000fe72402620009a2000b02000b22000b220009a20009a2000a220009a2000a42000fe7a2062,0x7ff9807ff9a0ce,0x2220401e20401480402450402c20402c20402c20401420401880401850401aa84016b0401420401650402220401e20401420401c20401420401e20407e51c242,0x1278e02248e02a10e07ff943fff9439210e02010e01c10e02010e01c10e01e10e02210e02810e014a8e01210e01210e01210e01a10e01210e01c10e07e598162,0x1e28e01a28e01c28e02028e02628e02828e02828e01028e01c28e02028e02628e02828e02828e01028e01e28e01a28e01028e01828e01028e01a28e07e418142]⟩,0x80370c034080cb,0xc036080350c0ca,0x80ae080ab080aa080af10093,0x40a9040ad040ac040a810091⟩,
   ⟨⟨2,2,0⟩,⟨0,1,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0c100003081000000006603f08100000000620000005e000004450000082f00000c2903ffc30000000419000014070000180303f08100003081000000005a000000560000044b0030810003f0810003f14100000000520000004e0000004a00000046000000420000003e0000003a0000044f0000084d00000c4b00000036000000320000002e0000044b0000084900000c4700001c4500002043000024410000282100002c110000300f03f0c1000000002a0000041100000026000000220000001e0000001a00000016000000120000043f0000083900000c3d0000000e0000000a000000060000043b000000020000043900000c370000103500002033000024310050c1000000042100308100000004110000300d0000380900006c250000742f0000781f00007c15,[⟨-1,-2,-7⟩,⟨-11,14,13⟩,⟨-2,5,-5⟩,⟨-8,5,19⟩,⟨-2,5,5⟩,⟨-1,-2,7⟩,⟨-11,14,-13⟩,⟨-8,5,-19⟩,⟨16,5,13⟩,⟨-2,5,-11⟩,⟨4,-1,1⟩,⟨-1,0,7⟩,⟨-5,2,-5⟩,⟨4,-1,-1⟩,⟨-5,2,5⟩,⟨-1,0,-7⟩],[0x990004a10004000000000000000000000000990004a1000400000000000000000000000104529f,0xa02108a82108000000000000000000000000a0e188a8e18800000000000000000000000104529f,0x2800e12400e12000e12600e12000e12000e12000e13200e17ffb202000e17ffa017ffb602000e12c00e12e00e12200e12400e12800e12200e12a00e12600e123,0x2401017e72a42201011c01011c01012e01017ff9c11c01017ff9c02801012a01012001012401017e532426010125,0xa12084a92084000000000000000000000000a06004a8600400000000000000000000000104529f,0x2800a12400a12600a12000a12000a13200a17ffa012000a17ffa002c00a12e00a12400a12800a12200a12a00a105,0x984182a04182000000000000000000000000980182a0018200000000000000000000000104529f,0x7ff9e52000662201461e00661e00661c00667e70051e00662800661e00661c00661c00667ff9c02000662200661c00667ff9c01c006667,0x7ff9a59c00c49e01649a00c4fe60c5983164fe60059a00c4a400c49a00c49800c49800c4fff9801c00c49e00c49800c4fff9801800c4c7,0x1e00c3fe5a431600c3fe88031600c39600c3fe98037ea0037ffa801600c3fffac07ffac07e5aa3fe8963a400c39800c3fe60031e00c3fe52c32000c39c00c383,0x1800639600639c0063fe6063fe6863fff903fff963940063980063920063fe4003900063a60063900063fe6003a40063900063fe7863900063fff903fe9063fe9863900063fe5863fe5863a0006382,0x800102a80102d00102980102000000000000800102a80102d0010298010306329f,0x7e2201221800a218009e1800a41800a01800a018009e1800a01800fe8040fe8840a818009e1800aa1800ac1800fea840fffa007e99e17ffa217ffa402e1800aa1800a01800a018009e1800a018009e1800aa1800b41800a01800a61800a01800a01800fffae17ffb017ffb017ffac1261800c2,0x7ffa807ffa00a010652610652810652e70653210657e7b41fea1c57e70219e702508,0x888002b08002d88002a08002000000000000888002b08002d88002a0800306329f,0x880182b00182d80182a00182000000000000880182b00182d80182a0018306329f,0x7ffaa07ffac02819c5aa19c59e01c5a601c5ac,0x1e10202010202010201c10202210201e10201e10201c10207e39e02010201c10202610201c10202810202a10207e82602010201c10207ff9c17ff9c02c10202810201c10202810202a10207e59e11c10202810203210201e10202410201e10201e10202010202410202210201e102024102062,0x7ffa007ffa207ffa007e78401c20202020207ea2217eaa411820202e20202e60207e6b00ac20201820207ffa601810207e60407ffac07ffae01888207ea10183,0x221003fe51a07e6843fe8043fe8843a810039610039e1003fe8963fff9a016100388,0x1810801c10807ff9c22010807e70807e78807e78807e50807e68801810801610801c10801610807ffa822010807ffa027e50802210807e8a421410801410802a10801410807e51c22810801410807e88801410807ffa007ea0807ea8801410807ff9a07ff9a02410801a108001,0xc08a21208a20c08a20e58a20c60a27e61a29008a21400221808a27e19a09a08a20e00a21000220e00a20e002269,0x1008401408407e30609808407ff9407ff9607ff9607ff9400e08407ff920fe60e09408407e71209808401808407ff9209808407ff9009c08407e30400c08402208400c08402408402008400c08407ff9a00c08407e60207ffa007ffa207ff900fe48207e48201c084012084021,0x121840981840921840947040927840fe7a011618409a00609e1840fe8a01a01840940040960060940040940060c9,0x1619001a19007e49419e19007ff9a07ff9c07ff9c07ff9a01419007ff981fe79419a19007e89819e19001e19007ff9819e19007ff961a219007e49001219002819001219002a19002619001219007ffa001219007e78607ffa607ffa807ff961fe60607e606022190018190001,0x1210219210219a1021fe6821fe7021fe7821fe5041981021fe4821fe5021fe7841fe61607e4821961021921021c9]⟩,0x401f08024040c6,0x401e08025040c7,0x407104065040550404904041,0x407004064040540404804040⟩,
   ⟨⟨2,2,0⟩,⟨1,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x3f0c1000030810003f1010003f141000000003a0000003600000032000004310000082d00000c2103ffc4000000041d000014150000180b00001c0f03f081000000002e0000002a00000026000000220000001e0000001a0000001600000012000004430000084100000c3f0000103d0000143b000018390000000e0000043700002035003081000030810003f1010003f1c1000000000a0000000600000002000004330000083100000c2b0000101100001407003081000000040100001c270000202d0000441700004819,[⟨-1,10,-7⟩,⟨20,-27,11⟩,⟨-10,31,17⟩,⟨-2,5,11⟩,⟨-5,2,-5⟩,⟨17,-14,-1⟩,⟨31,-10,17⟩,⟨2,-5,-5⟩,⟨-14,17,-1⟩,⟨-205,-266,-437⟩],[0x1800217e61c0a001412e80211a00211850211a00211e00212200212400217ffaa0fffac09a50217e41e098502169,0x1ab8401650400b,0x18b040944840960040fff9a008,0x2420400c28400c28400a,0x1a18e01e18e01818e01a18e02218e02218e07ff9839818e01a18e01818e01818e01818e07ffa002018e07e61c39818e02218e02818e02418e01a18e01a18e01a18e01c18e02a18e01a18e01818e02818e02a18e01a18e02618e02418e043,0x1332c9f,0x1800841c00841800842000841800841600847ffa001600841600842000841800841800847e49842200841800842600841800841c008447,0x7ffac01410019e1001aa,0x1438801838801438801638807ff9401438801238807ff9e01238801238801c38801438801438807e3143a4388014388022388024388014388020388066,0x7ff9401030201a30200a,0x7ffa600e00220e00220a,0xc18011018010c18010e18017ff8c00c18010a18017ff9600a18010a18011418010c18010c18017e30611c18017e30611a18011c18017e306118180146,0x1608019699a19e5001ac7801980801fe6141fe60819c0801fe8081fe8881fe88819668219820019a2001fe6840c9,0x144801fe59201a4801944801fe60c07e51201848019e4801964801a04801944801984801fffa40164801944801a04801fe51201848019a4801964801984801fe80c07e5120164801e5,0x2c2001942001fe588194200188]⟩,0x80231002c080c2,0x1002e08021080c0,0x100720c056080660404a04042,0x407004064040540404804040⟩,
   ⟨⟨2,2,0⟩,⟨1,2,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x3f0c1000030810003f1010000214100000000160000042503ffc4000000041d00000c150000100f0000140b03f0810000308100000000120000000e0000000a000004350000083300000c110030810003f103040040c10003f1c100000004290000080500000c01003081000000000600000002000004310000082500000c1100001c2300002c1700003019,[⟨3,-4,5⟩,⟨23,-14,25⟩,⟨-55,82,-49⟩],[0x1200617e40219200610e006167,0xc18407e40219208607e38a067,0x1438c01030601438a00e286067,0xe00418a,0x1c28400e28401228407ff8c11228401028401428400c28400c28401228401c28400e28400c28407ff8c07ff8e07ff9007ff90021,0x1210009289609a4000a86800941000fe5100fe5040981000fe7040fe7840fe7840944800941000961000fe584049]⟩,0x402b0c0140c0c0,0x800e08011080be,0x100730c057080670404b04043,0x40a9040ad040ac040a810091⟩,
   ⟨⟨2,2,0⟩,⟨1,2,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,⟨0x30810003f081000040810003f1010003f1c1000000002603f08100000000220000001e0000001a0000001600000012000004390000083700000c35000010330000141f0000181900001c2500002021000024110000280f00002c03003081000000000e0000000a0000043100000821003081000040810003f0c20403f0c20403f1030403f0810003f0810000000006000004290050c1000000042500000c1f00001015000014090000180100000002000004210000202d0000240d0000281300003405,[⟨-2,11,-35⟩,⟨0,1,1⟩,⟨1,0,7⟩,⟨-3,4,-5⟩,⟨16,-13,-5⟩],[0x7e31020a00620c00627e58c20c00627ff8c21200620a006214006212006212006210006212006201,0x7ff9a0201001fe98407eb9007ec1001e1001feb04483,0x1618801a18802018807e30627e30620a18801818801418801818801418801618800a18802018802218802218800a18800a18807e39207e310014188012188062,0x7e31027e60e17e58c27ff8c07ff8c20a48427e28627e39400a00421218427ff8e102,0x2000429a0042a00042fff9e067,0x7ff9e00b,0x1e01421801421e60027ff9a567,0x7ffac01c60017e58011820011660017e61607e61c17e99632a,0x7ffa20141800fe50607ffa807ffaa0141800a4180083,0x1800e0fe48c0984800fff943e7]⟩,0xc01b040300c0c7,0x1000610009100bb,0x407004064040540404804040,0x40a9040ad040ac040a810091⟩,
   ⟨⟨2,2,0⟩,⟨1,4,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,⟨0x30810003f0810003f14100005081000030810000000026000000220000001e000004390000083700000c2b03f081000000001a000000160000043503f08100000000120000000e000004330000000a0000043100000c2f000010290000181f00001c1500002c21000030110000340f000038030040c1000000000600408100000004150000081d00308100000000020070c10000000415005081000000040103f1020400308100005081000040c100000004190000081500000c090000102500001c0d0000202300002c05,[⟨-10,1,-7⟩,⟨0x6e,-101,0x6b⟩,⟨-2,5,61⟩,⟨-1,10,-7⟩,⟨20,-27,-11⟩],[0x1218e47e50639818e41218e47e6121fe48639618e41c18e41418e41e18e42018e41618e47ffa23fe69841218e41e18e47e50641618e47e50641418e41618e41a18e47e50641418e465,0xc0862fe4062fe39218c08629608629808628c0862900862fe51228c08629808628c0862fffa01fffa21900862fe79418e0862e8,0x1838201c68201828201a18201660201818201688201e80202218201618202018207e60609818207e60e0a838207e60e0a618202818207e60e0a4182066,0x1870611c68617ff9c2a000a17ffa42fffa62fffa62a200611c00a11e00a11a00a14d,0x7ff9a07e69e0a260403088401c20401e20407ff9c2a020407ffa42fffa62fffa62fffae09870a07e80229868a049,0x1608011808811608012e80811a08817e6960fe68211e08817e88217e90217e90211820011a088118200118088169,0x1808011808012008017e80017e88017e90017ffa207e81e07e60017e68017e90211808017e60011c080118080169,0x1600617e61c0a000212e80211a00211800211600211e00211888211858217ffaa0fffac09a00217ea1e098002169,0x1620607e61c09620602018202218202418201a48601e20601888201818207ffaa0fffac0a668207ea1e0a4602069,0x1640009a60009618a0984000964000964000948000a04000a000a09c00a09e00a0fe5860964000fe1963fffa041e68a0a400a0a600a0a600a0fff9a446]⟩,0x80030c000080b7,0x803a0c039080cb,0x100730c057080670404b04043,0x407004064040540404804040⟩],
  0x100ca100cb0c0c70c0c20c0c30c0c6040c1040c5040c4040c0040bf040be040bb040b9100b7100b2100b30c0a70c0a20c0a30c0a6080ae080ab080aa080af0409f0409e040970409b1009310077100730c0570c05f0c0530c05b0806b080630806f080670404b0404f04043040471003f10072100760c05a0c0520c05e0c056080660806e080620806a0404e0404a04042040460403e040b1040b0040a9040ad040ac040a8040a1040a5040a4040a00409d0409c0409904095100911008e1008f0c08b0c0860c0870c08a0408504089040880408404083040820407f0407d1007b1003b100370c01b0c0230c0170c01f0802f08027080330802b0400f04013040070400b10003100361003a0c01e0c0160c0220c01a0802a08032080260802e040120400e040060400a0400204071040750406104065040690406d0405104055040590405d040490404d04045040411003d04074040700406c0406804064040600405c0405804054040500404c0404804044040400403c040350403904025040290402d0403104015040190401d040210400d040110400904005100010403804034040300402c0402804024040200401c0401804014040100400c040080400404000⟩

end Ordinary456
namespace Ordinary456
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem ready5 : ready book5 = true := by decide +kernel
end Ordinary456

namespace Ordinary456

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private def book7 : Book :=
  ⟨7,1,5,[3,5,6],[⟨0,1,2⟩,⟨0,1,3⟩,⟨0,1,4⟩,⟨0,1,5⟩,⟨1,0,2⟩,⟨1,0,3⟩,⟨1,0,4⟩,⟨1,0,5⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,2,6⟩,⟨1,3,0⟩,⟨1,3,3⟩,⟨1,3,4⟩,⟨1,4,0⟩,⟨1,4,3⟩,⟨1,4,4⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,5,6⟩,⟨1,6,1⟩,⟨1,6,2⟩,⟨1,6,5⟩,⟨1,6,6⟩],0x66083514000000004210111b0000660d00000000000000001117350200000000240a531900000000240300000000241a530900000000530066160000000000000000110e420166183511000000004213110b0000000035062407530442050000000066090000000000000000111a66000000350824105314421b000000000000351600000000420e000024010000350d000000004217000053020000351824135311420b0000000066190000000000000000110a11036604000024055306000011070000000000002416530e0000000066010000350a00000000421900003503661000002408531b000011140000661300002418530b0000111100000000351a0000000042090000420000000000240d53170000000011026605350700000000420411060000000000002417530d0000000066020000350900000000421a0000350066110000240b531800001113000066140000241b53080000111000000000351900000000420a0000420300000000240e53160000000011016606350400000000420711050000660a0000000000000000111966030000350b241153134218000000000000351700000000420d000024020000350e000000004216000053010000351b24145310420800000000661a0000000000000000110911006607000024065305000011040000660b351300000000421111180000660e000000000000000011163501000000002409531a000000002400000000002419530a00000000530366170000000000000000110d4202661b3510000000004214110800000000350524045307420600000000000035122415530c420f00000000660c0000240f5312000011150000660f351500000000420c111200006612350c000000004215110f0000661500002412530f0000110c00000000350f240c53154212000000000000000000000000000000000000,
  [⟨⟨0,1,1⟩,⟨0,1,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x26000000220000001e00000439000008370000001a0000042d03f1020400308100000004210000080103f08100004081000051010000308100000004210000080103f081000030810003f0810003f0c10000000016000000120000000e0000000a00000006000004350000083300000c3100001001000014250000000200608100000004190000080d0000202f000024210000281300002c1d0000382900003c07,[⟨-23,34,-31⟩,⟨-20,11,19⟩,⟨0x121,22,-361⟩,⟨2,-1,7⟩,⟨2,7,-1⟩],[0x7ff921921063921063fe9843fe5043961063fe5043fe5843961063fe6043fe8043fe4843921063fe704381,0x2a0080a40080fff9a09a00809a00809e0080b00080fe5a82240080fe5aa21a0080a80080fe5ac27e5ac262,0x1a21007ff9c005,0x7ea1a13018409a1840fe9aa17ff981a000e0fff981980040fffa007ffa002c1840a2,0x1a00c09c00c09800c09600c0fff9e07ff9e07ff960fffaa07ffac07e58031800c0a600c09c00c09a00c081,0x1610257ff9609610252210251610251a10251c10251610251a10251a10257ffa251c10251610251c102501,0xa10807e68400a10807e40407e30407e30407e40407e48401210807e50407e304022,0x7e5a83960021fe6a23ec,0x7e40a07ffa807e40a01828607e392290286018286010286023,0xe20c07ff9807e38807ff9a01220c01420c00e20c07e48837e38a07e50807ff98282]⟩,0x140d70814408064,0x141571402714028,0x18103100f3040fc040f5040ee040e3040e5,0x181471412f101270c13b0411a0410b04116⟩,
   ⟨⟨0,1,1⟩,⟨0,1,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003ffc304003081000000001e0000001a000000160000001200000437000008330000000e0000000a0000000600000002000004350000083300000c310000101500001c0100002011000024290000282103f0810003f10100006081000000041900408100000004010030810000000411003081000040810000408100000004190000081500000c0d00001c2700002007,[⟨-5,4,29⟩,⟨11,-20,-19⟩,⟨-52,-55,-47⟩,⟨7,-8,-7⟩],[0x1ffe782000000000001f9e98f0bd01f,0x1801227ff9602601221601227e79a209,0x1211002211001211001411001611007ff9801211001611001611007ff9a01211001211007ff9e01811001e11001e11001211007e8b0414110021,0x1000621400621400627ff9019000621000627ff9801c00621000621800627e29e218006220006210006222006210006214006210006212006212006212006220006210006222006201,0x78e004000000000001f9e98f0bd01f,0x1408e12408e10a50011608e11808e11808e11408e118380120c0017ff9e0fff9e0a2,0x1231002231000848201431001a58207ff9801231001631001631007ff9a01231001231007ff9e01831001c48201eb82012c0207e8b0414310021,0xe08c19e08c18e08c19008c1fe5921fe68237ff8e19208c19208c18e08c1fff8e1fe80237e80230e08c19a08c18e08c19808c1fe7ac37e382321]⟩,0x1007b1011410014,0xc14f0c0070c018,0x180db140af0c0cb080c30409f0407b04083,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,1,1⟩,⟨0,1,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810000610100005081000000000a000000060000000200000433000008310040c1000000042500001021000014190000180d03ffc1000000040503f081000050c10003f0c1000030810000608100000004290000081d00000c0103ffc1000000041503f08100000004110000180f00001c09,[⟨-38,29,19⟩,⟨7,-2,-1⟩],[9,0x7e89c37e91e31630801630807ffa607e58c02030807e81c201,0x7ff9e07e60a3940043960043960043a2]⟩,0x80b71813c18058,0x415d0805304038,0x1806a1403e0c05a080520402e0400a04012,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨0,1,5⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3081000050c100007081000040c1000000000a0000042d0000081d00000c1903f0c100000004010000141303f081000030810003f081000050810003f0810003f143040040c1000000040d00308100000000060000000200000431003081000000040d00000c11000010010000182b00001c270000201b000024150000282300002c07,[⟨13,-46,19⟩],[0x18004198004182,0x1a10801810801610607ffa207ffa407ffa407e6a607e6a6021,0x1000e09a00e09600e0a200e081]⟩,0x100a30413104048,0x18161100571803c,0x4141041310412d041240411d041100410c,0x1816e141661015e04161041530414a0414d⟩,
   ⟨⟨0,1,1⟩,⟨1,0,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3f081000061010003f1c1000000000e0040c1000000042d0000082700000c190000100d03ffc1000000040903f081000050c10003f0c100004081000000000a0000000600000002000004310000082900000c210000101d0000140103ffc1000000041503f08100000004110000200f00002405,[⟨2,-1,7⟩],[38,0x161000fff9a07e6040fe9840fe7040fe6840fe684081,0x161080fe9040a41880fe7060a01880961880a0188081,0x1e08847e51642008841608847e49447e88847e808416088421]⟩,0x80db1414514068,0x181631803f10054,0x1806a1403e0c05a080520402e0400a04012,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,1,1⟩,⟨1,0,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3f0810003ffc3040050c100000000220000001e0000043b0000001a0000043900000c2500408100000004010000142d0000182103f081000030810003f0810003f143040000001600000012000004370000000e000004350000000a0000000600000002000004330000083100000c11000018010030810003f14100000004090000080d0000242b0000282700002c2300003007,[⟨-31,2,-41⟩,⟨13,-46,19⟩,⟨39,-16,-55⟩,⟨7,-8,-7⟩,⟨-4,-5,69⟩,⟨1,4,-1⟩],[0x2e0120aa,0x2c10607e99412e10602210602410601410607ff9e07ffa007ffa007e59e07e62007e62002210601e106021,0x1600841200841400841200841200841800841e008412008420008414008416008416008420008416008421,0x2c2860a62860ae2860942860a40060940060942860a00060a00060942860a02860a02860a228609e2860a1,0x300040aa,0x203040a23040fe60c0243040fff9a07e58c07ff9c17ff9c17e58c09c3000fe58c0243040fe78c07ff9c102,0x2a20e01208e01208e01208e01408e01008e063,0x7e79c068,0x2c084014084014084014084016084012084063]⟩,0x1008b1010c10004,0x415e0403b08050,0x18103100f3040fc040f5040ee040e3040e5,0x1816e141661015e04161041530414a0414d⟩,
   ⟨⟨0,1,1⟩,⟨1,0,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3081000050c10000708100000000160000041d0000081903f0c100000004010000101303f081000040c1000050c10000000419003081000000040103f0810003f0810003f08100000000120000000e0000000a00000006000004350000083300000c310070c1000000042d00001419003081000000041500001c0d03f08100000004090030810000000002000004010000082500002c1f0000301100003c2900004007,[⟨7,-2,-1⟩,⟨-41,4,-79⟩,⟨-52,47,55⟩],[0xc08018c08019008018c08019208019a0801fe48809808019a08018c0801fe70809408019608018c08018e080181,0x990081ffe90a000000890081fb241ef4f19f,0x7ffa402c00a7a400a7a200a7a600a782,0x7ffa402a006722006720006724006702,0x1e28c02028c01e28c01e28c01e28c07ffac07e78c02628c02828c02028c01e28c02228c02c28c02228c02228c001,0x1238201c40200e18c01488200e90201848207e52630e18c00e18c01c18c07e58c0fe58c0fe60c09218c07ff90001]⟩,0x180cf0812c08040,0xc14c0c01b0c004,0x4141041310412d041240411d041100410c,0x181471412f101270c13b0411a0410b04116⟩,
   ⟨⟨0,1,1⟩,⟨1,0,5⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f08100006081000050810000408100000004190000081500000c0d03ffc1000000040503f0810003f0c10003f0810003f0c2040050810003f14200000004290000081100000c01000010250000140f00001809,[],[]⟩,0x40bb1012110030,0x141561402b14024,0x180db140af0c0cb080c30409f0407b04083,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3f0810003ffc304003081000000000600000425004081000000041900408100000004010000102d0000142103f081000030810003f081000050810003f0810003f14304004081000000000200000411000008010030810003f1c100000004090000080d0000142b0000182700001c17000020190000242300002807,[],[0x1600649800649400649600649600649400649c0064a20064940064960064960064960064980064940064a00064e1,0x1429012229017e80047e800421]⟩,0x40970411d04028,0x141661404704058,0x180db140af0c0cb080c30409f0407b04083,0x1816e141661015e04161041530414a0414d⟩,
   ⟨⟨0,1,1⟩,⟨1,1,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810003f08100003081000000000e0000000a00000433000008210060c1000000041d0000101900508100000004150000180d03ffc1000000040503f0810003f0c10003f0810003f0c2040000000600000002000004310000081100000c01000010250000140f00001809,[⟨-4,-5,29⟩,⟨7,-2,-1⟩],[0x7e30e01420207e69000c20207e59a042,0x7e30817ff94025,0x1c3821fe9004983821fe9804fe5981fe78c1fff9a27ff9a222,0x1830e07e6a631e30e01830e01c30e01c30e01830e07ffa602430e01a30e02030e02030e001]⟩,0xc09b0c11c0c024,0x1814b180031801c,0x4141041310412d041240411d041100410c,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,1,5⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003ffc304000000220000001e0000001a0000001600000012000004350000083300000c3100001001000014290000182103f0810003ffc2040000000e0000040103f0810003f101000000000a000000060000042d00000002003081000000042d0000080d03f141000000041900001415004081000000041100001c0b000020230000282700002c07,[⟨-5,-4,-29⟩,⟨38,-19,-29⟩,⟨-29,4,5⟩],[0x2608459808459a0845fe9045980845fe9845fe8045ac08459a08459a0845fea1a59a0845a60845a1,0x7e89207e91207e91207e81207ea1a4a648402648401e48401a48401848402248401848401e484018484018484018484001,0x1e50667ea2661a50661a50667ea9c528506628506620506620506602,0xa10027e60420a10020a10027e58427e60427e60427e29807e28427e28421010021a10027e41a11210027e50420a100201,0x12284026,0x12008126,0x10202026,0xe18a17ff94025,0x7e49017e49011008a11608a10c08a10e08a10c08a11008a17e3822fff8c10c08a11408a17e41a2a1]⟩,0x809f0811808020,0x181481801f18000,0x18103100f3040fc040f5040ee040e3040e5,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,1,1⟩,⟨1,1,6⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x50c1000060c10000608100000004210000080103ffc1000000041503f081000000041103f081000040c10003f0c1000060810000308100000004210000081d00000c0103f08100000004150050c10000000006000000020000043103f081000000042d00000c1903f08100000004090000140d0000282900002c07,[⟨-11,26,43⟩],[0x16304016304005,0x146003fff9c07ff9c02200c3a1]⟩,0x10093101191002c,0x141650405b14044,0x1806a1403e0c05a080520402e0400a04012,0x181471412f101270c13b0411a0410b04116⟩,
   ⟨⟨0,1,1⟩,⟨1,2,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f0810003f1010003ffc404000000120000000e0000000a000004330000083100000c210000100f0000140103f0810003f0810000408100004081000000040d0050810000408100000000060000042d0000082903f243040030810000000002000004290000080d003081000000042d0000100700001c2703f08100000004190000281500002c030000300b,[⟨-8,-17,23⟩,⟨1,-14,17⟩],[0x7ea0227ea8227ea8227e98227ffa20966881fffa40fe68a07ff9a07ff9c07ff9c01a08819c0881980881fe78227e60a07e68a07e70a016980181,0xc68201440602250201488200c88201840601440601840601840601640601e40601440601c50207e69019a60207e79019858201a40601a406021,0x1218011818011018010e18011a18011018011e180105,0x7ff9001200409818408e18409000409a18409a1840fe40409800409000409e00409e004082,0x7ff9607ff8c08e0040fff9400c1060fff9807ff9800c10609610608c10608e1060961060981060981060fe68a01610608c10609c10609c106081]⟩,0x10073101111001c,0x10167100431405c,0x18103100f3040fc040f5040ee040e3040e5,0x4141041310412d041240411d041100410c⟩,
   ⟨⟨0,1,1⟩,⟨1,2,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003ffc3040000000a00408100000004110000082900000c2103f0810003f0c1000030810003f10100003081000000000603f0c100000004010000082100000c150000101100000002003081000000042d003081000000041d00000c0d000020270000241900002807,[],[0x7ff9232208831c088322,0x7e5864a61824a01824a2,0xc08a11e08a17e61617e70229008a11208a17e5182a1]⟩,0x80af1813918054,0xc15c1804f0c034,0x181471412f101270c13b0411a0410b04116,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,1,1⟩,⟨1,2,6⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f08100006081000050c100000004110000080d03ffc1000000040503f0810003f0c10003f081000000000a0000000600000002000004330000083103f18300000004290040c1000000041d000014010000182500001c0f00002009,[⟨-17,-8,23⟩,⟨7,-8,-7⟩],[6,0x7e59c0a44060fff96002,0x7e5102fe50e2a200e2fff9c07ff922fff9e01a00e29200e281]⟩,0x140df081410806c,0x814d0801708008,0x1816e141661015e04161041530414a0414d,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,3,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨0x50c10000308100000000120000000e0000000a000004330000083100000c210000100103ffc1000000041503f08100000004110040c10003f0c100005081000000000600000002000004310000082100000c1d03f102000000040d0000140103f081000060c100005081000080810000308100000004290000082500000c1903f08100000004090000140d0000181500003007,[⟨11,-20,-19⟩,⟨-1,-58,-143⟩],[0x1210247ff9e41210247ffa0414102402,0x1811001811007e48442211001411007ff9407ff9401211007e484416110021,0x7e594120100385,0x7ff940164003fff9e47e59417ffa0402,0x1838031838037e48e32238031438037ff9407ff9401238037ff92316380321]⟩,0x40ab0813508050,0x14149140131400c,0x1806a1403e0c05a080520402e0400a04012,0x180db140af0c0cb080c30409f0407b04083⟩,
   ⟨⟨0,1,1⟩,⟨1,3,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810003f101000000001e0000001a00000016000000120000043b0000083900000c370040810000000425006081000000041d0000181900001c0d03ffc1000000040503f0810003f0810003f1010003f0810003f182040000000e0000000a0000000600000002000004350000083300000c3103f1820000000429000014110000180100001c25000020150000240f00002809,[⟨-23,34,-31⟩,⟨-17,-8,23⟩,⟨-1,16,-25⟩,⟨7,-2,-1⟩,⟨46,-19,13⟩,⟨-4,-41,-79⟩],[0x70a084000001fa0a11fa6d10f3ce9f,0x1628017ff9611628017ff9e02428011c28012628011a28011628011c280126280118280121,0x7e51229400e2fff9429400e2fff9e01c00e2fe4942fe5a629800e2fe7243fe7a63fe7a63fe4962a000e29400e29e00e2fe93239400e281,0x7e49817ff921fff9221200817ffa001600817e41227e52421600811a00811200811c00817e41421200811200811c00817e81c118008101,0x79000e000001faa40e00000071000ec5b49f,0x200803aa0803ac08039e0803fff9a01c08039a0803a2,0x1e38a02838a02a38a07e6200fff9e01a38a01838a022,0x1c30802630802830801a30801630801c30801630801c30801830801630801630807e608021]⟩,0x40770411504018,0x1015b1003304048,0x181471412f101270c13b0411a0410b04116,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,3,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3f0810003ffc3040050c1000060810003f1c400000004290000081500408100000004010000101d0000141103f081000030810003f0810003f1410003f1830400408100000000020000042100000801003081000000040d000010270000141b0000181700001c1300002007,[],[0x7e68042600242800241600247ff92094002401]⟩,0x80cb0c12d0c044,0x18153180231802c,0x1816e141661015e04161041530414a0414d,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,1,1⟩,⟨1,4,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810003f101000070c1000030810000000425003081000000041d00000c170000100d03ffc1000000040503f0810003f0c10003f0810003f142040030810003f14200000004290000081100000c01000010250000140f00001809,[],[]⟩,0x8083081090800c,0x81641805f08040,0x1806e14046100360804a0402a0400604012,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,4,3⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f08100006081000050810000408100000004190000081500000c0d03ffc1000000040503f0810003f0810003ffc30403f1430000000411000008010030810000808100000000020000042d00000829004081000000041903f0c10000000401000014230000200f00002409,[],[0x7e31a01270207e31c07e70a40c90201a782012290021]⟩,0x40d31814018060,0x1415f140370c04c,0x180db140af0c0cb080c30409f0407b04083,0x4141041310412d041240411d041100410c⟩,
   ⟨⟨0,1,1⟩,⟨1,4,4⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨0x50c1000000001e0000001a00000016000004350000083300000c0103ffc1000000041503f08100000004110040810003f10100000000120000000e0000000a000004330000083100000c1d0000100103f081000040c10003f0c100000000060000041d0000080103f08100000004150000000200408100000004290000080d0000182300001c2d00003007,[⟨2,-1,7⟩,⟨-11,-26,-43⟩,⟨-29,4,5⟩],[0x7e5062fe4842fe5862fe3042fff922fe3042fff9a2fff9c28c1842fe4042fe404281,0x1200e09200e09c00e09a00e09c00e09c00e09200e09200e09600e09200e09400e081,9,0xe00437ff9200e00431600437ff9431800437ff9c37ff9e31200430e004310004301,0x7ff9407e30207ff9601408407ff9229608407ff9a2fff9c29018a00c08400e18a001,9,0x1a00431200437ffa037ffa232000431600431600431c00431c00437ff9e31e00437ffa031200431600431200431400431800432000432000431200431a00431a00431400431a00437e59437e594341,0x1000c2fff9401000c29800c29a00c2fff9831000c29000c29400c2fffa037ffa0301]⟩,0xc0c7041290403c,0x414e0400b04014,0x1806a1403e0c05a080520402e0400a04012,0x18103100f3040fc040f5040ee040e3040e5⟩,
   ⟨⟨0,1,1⟩,⟨1,5,0⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3f0810003ffc3040050c1000000000a000000060000042d0000081500408100000004010000101d0000141103f081000030810003f0810003f1410003f183040040c10003f1410000000002000004250000082100000c010040810003f08100000004090000080d0000182900001c1b000020170000241300002807,[],[0x26002103,0x1e08e01020e01208e01e20e01008e01608e07e6023fe58239408e01408e021,0x161100961100941100a2]⟩,0xc0bf1412414034,0x1014a1000f10010,0x1816e141661015e04161041530414a0414d,0x181471412f101270c13b0411a0410b04116⟩,
   ⟨⟨0,1,1⟩,⟨1,5,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f081000061010003f08100000000060000000200000431006101000000042d00000c290030810000000425000014190000180d03ffc1000000040903f081000050c10003f0c1000070c10000308100000004210000081d00000c0103ffc1000000041503f08100000004110000180f00001c05,[⟨7,-2,-1⟩],[38,0x7e89a39e28e01828e07ff982a428e07e6283aa28e021]⟩,0x140871410d14008,0x81520802f08020,0x1806a1403e0c05a080520402e0400a04012,0x4141041310412d041240411d041100410c⟩,
   ⟨⟨0,1,1⟩,⟨1,5,6⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨0x26003081000000041903f10204000000220000001e0000001a000004390000083100000016000000120000000e000004370000000a0000043500000c330000101500001c11000020010061410003ffc30000000419003081000000040103f081000040c100003081000000040d03f0810003f081000060c1000000000600000002000004310000081103f181000000040d000010090000142900001801000020170000241d00003007,[⟨-11,-26,-43⟩,⟨-23,-32,-57⟩,⟨-22,61,0x65⟩,⟨38,-19,-29⟩,⟨-1,-24,-65⟩],[0x7ff9449409207ff9409a09207e7864fe8064fe88649409201409201409201c09201e09201a09201809201809207ffa049c09201409201e092014092016092002,0x140064fff9c07ff9449800649400649400649a0064fff9807ff9a07ff9c07ff9c01400649400649c00649400649a00649800649800649a0064980064980064960064fff9e4fffa049800649a0064fe71807e718014006494006496006481,0xe10008e10009810009010009210009610009a10009210009e10009010009610009610009010009810009a10008e10009610009810008e10009010009010009010008e10009410009410008e10009210008e10009010009210009610009010009010008e1000a41000a410009210009810009c10009c1000e2,0x22008120008110008123,0x2020401020401218807ff94010204014204012184010204026204066,0xc08a18c00a19e00219e00219a08a1fe30219c08a19000a19200a19200a1fe70a1fe3942a1,0x1620011020011a200114200116200116200112200112200126200166,0x1400409600409a30409230409000409600409c3040943040a03040923040fff9431800409230409a30409c30409030409800409a0040903040924040940040960040903040fe4900163040903040943040903040900040943040fff9807ff9a0100040903040a63040fff9031430409000409e30409e3040e2,0xe00c0fff8e2fff9607ff9208e28c0fff940fff940fff9207ff9407ff900fff9600e28c08e28c09628c09828c09428c09228c09228c09428c09228c09228c09028c09028c09228c09228c09428c0fe59207e59200e28c0fffa02fffa0281,0xc18a09c18a09e18a09e18a09a18a08c18a09c18a0fe4060fe4860fe48608c18a0fe3942a1]⟩,0x40b30c13d0c05c,0x181591404b18030,0x180db140af0c0cb080c30409f0407b04083,0x18103100f3040fc040f5040ee040e3040e5⟩,
   ⟨⟨0,1,1⟩,⟨1,6,1⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f081000040c1000000001e03f0c200000004250000082100308100000004190050c100000004110000140d03ffc1000000040503f0810003f0c10003f081000000001a000000160000001200000437000008330000000e0000000a00000006000004350000083300000002000004310000101103f101000000042900002001000024250000280f00002c09,[⟨44,-29,-45⟩,⟨-2,-1,7⟩,⟨-55,68,-17⟩,⟨1,-16,25⟩],[0x7e7a22100021fff900a05001900021900881a06801900081fe61221208819408819408819200819a0881900881960881a1,0x610100610100790101f9a78a000000000000f36b9f,0x1600a11600a11800a11800a11400a11e00a11e00a11a00a11600a11600a11800a11800a11600a11800a11400a11a00a121,0x141000fffa007ffa207ffa20121000921000fffa20121000941000941000961000961000941000961000921000981000a1,0x610004610004510004610004000000000000f36b9f,0x610084610084510084610084000000000000f36b9f,0x7e8002fff923fffa207ff920fff9239238a0fffa201238a0fe69429438a09638a09638a09238a09c38a09238a09838a0a1,0x7e80e4fe88e4feb0e17eb0e17e90e17eb0e4fea8e4fe80e17e88e11e39217eb0e4fe8984a439217e69817e78809839211839217ea0e481]⟩,0x180a7141341404c,0xc16b0c06310060,0x18103100f3040fc040f5040ee040e3040e5,0x180df140b7100a7080bb0409b0407704083⟩,
   ⟨⟨0,1,1⟩,⟨1,6,2⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3ffc204003081000000040100308100000000020000042d003081000000041900000c2303f081000061400403ffc30000000419003081000000040103f081000040c100004081000051010000408100000004210000081100000c010030810003f10100000004090000080d0000181700001c1d0000282900002c07,[],[0x7e68628c18a021]⟩,0x408f0410804000,0x1416a1406f0806c,0x180db140af0c0cb080c30409f0407b04083,0x181471412f101270c13b0411a0410b04116⟩,
   ⟨⟨0,1,1⟩,⟨1,6,5⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3f08100006101000030810000608100000004210000081900000c0d03ffc1000000040903f081000050c10003f0c10000708100000000060000000200000431004081000000042d00000c270000101d0000140103ffc1000000041503f08100000004110000200f00002405,[⟨-31,2,-41⟩],[0x7e71a104,0x1c00811c008120008120008121]⟩,0x1807f1811018010,0x1016e1006b0c068,0x1806a1403e0c05a080520402e0400a04012,0x1816e141661015e04161041530414a0414d⟩,
   ⟨⟨0,1,1⟩,⟨1,6,6⟩,⟨1,1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3f0810003f081000030810003f101000000042d0060c1000000041d00000c1900508100000004150000140d03ffc1000000040503f0810003f0810003f182040040c100000004210000080103f14304006081000030810000000002000004290000081d00000c1903f0c10000000401000014130000200f00002409,[],[0x7e68839020e021]⟩,0x80c30412504038,0x1816f1806704064,0x4141041310412d041240411d041100410c,0x1806e14046100360804a0402a0400604012⟩,
   ⟨⟨0,2,1⟩,⟨0,1,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3f0c10000308100004081000000004a000000460000004200000445000008430000003e0000003a0000003600000032000004410000083b00000c3f0000102900001c230000201f0000241503ffc1000000040903f081000000002e0000002a0000002600000022000004350000083d00000c3b0000001e0000001a00000016000004390000083703f0810003f14204000000120000000e0000000a0000000600000002000004350000083300000c310000101100408100000004190000180100001c2f0000202100002c1d00003c0f00004005,[⟨-69,4,5⟩,⟨-10,-5,13⟩,⟨-2,-11,19⟩,⟨-34,-11,37⟩,⟨4,-1,-1⟩,⟨34,-11,37⟩,⟨-17,2,-1⟩,⟨-2,7,1⟩,⟨1,4,1⟩,⟨2,7,1⟩,⟨19,-20,-11⟩],[0xf3f01f,0x7ff9807e8921fff9c0204900ae49009c49009c490098490082,0x1600409600409a00409e0040ac00409a00409a004096004082,0x1400229400229800229c0022aa002298002298002294002282,0x7ff980943880fe70e09c3880aa388098388085,0xf3f01f,0xf3f01f,0x1c00a11000a17e58c00e00a10e00a11000a17ff9000c00a10c00a17ff9400e00a17e39207e41401400a10c00a10e00a17ff902fff922fff922fff8c10c00a12400a10c00a11c00a121,0xf3f01f,0x7ff8e00e2001fff920162001a42001922001922001fff90182,0xf3f01f,0xa10800e10800e10800a10807ff9600a10807ff9807ff9000c10800c10802010800a10807e80c00c10800e10800e10800c10807e50a10c108012108001,0xf3f01f,0x1630011a30017e79801630012030012230012230011630017e60017e60011830017ff9a07ff9a07ff9631a30011a30011830011c30011830017e78a101,0x1438c01838c01838c01438c07ffa001438c07ffa207ff9a01638c01638c02a38c01438c07ea9601638c01838c01838c01638c07ff9631638c01c38c001,0x122000922000fff9e01220009220009c7800922000920100fff9607ff960142000fff9227e91607ff922160100960100940100fe51a41401009a200081,0x1a00252800251c00251c00257ff9657e80052200252400251600252e002524,0x1610201610207e78451610207e80457e88457e88451610201a10201a10201810201610202810207ff9807ff9a07ff9a01810207e61e51810207ff96101,0x2429202629202629207ffa207ffa407ffa407ff9449429207ffa807e52001a09201429207ff944fffa800e81200e81201429201429207e60249429201429207e52c094292014292021]⟩,0x1012310033040b8,0x100c7180f9180ac,0x18143101230c13e081360411e0410b04117,0x18107140ff100f7040f9040ea040e3040e4⟩,
   ⟨⟨0,2,1⟩,⟨0,1,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f081000040c10003f0c100000000120000042d0000080103ffc500000004210000101f0000141503f081000000040d03f0810003f14100003081000000000e0000000a0000000600000002000004350000083300000c310040c1000000042d000014290020c1000000041500001c1103ffc1000000040903f08100000004050000280d00002c25,[⟨-16,-25,-1⟩,⟨4,1,1⟩,⟨-4,1,1⟩],[0x1fa2a0bf9e391fb2081fa4d91faeb1000000123f01f,0x7ff9e41e01017ffb407ffb402c01017ffa007ffa002601012c01012a01012001012201011e01011e01011e01017ea0e42001017e7a842801012801013201013201013001011e01011e010124010124010121,0x1c20c02220c01c20c01e20c02820c02a20c01c20c02420c07ffa407ffa601c20c07ffa801c20c01c20c07e6a0201,0x1a00432000431a00437e83232600432800431a00437eaa837ff9a29a00437ffa407ffa401a00431a00431e004301,0x2838622a38621838627e6ac09438621438622238627e7000fe6001fe78009838627e80009838622238627e500181]⟩,0x812f08043180cc,0x80bf040f4040a4,0x180d6140ae0c0ce080be04092040760408e,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨0,2,1⟩,⟨0,1,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3ffc20403f0c10003f0c100005081000000001e0000001a000000160000043900000837000000120000000e0000000a00000006000004350000083300000c310000102d00001c210000201f000024190000281503f08100003081000050c100004081000000041d03f0c20403f0c1000000000200000411003081000000040900000c0d000010290000182300001c1b00002003,[⟨11,20,-19⟩,⟨-5,-4,29⟩,⟨-80,13,37⟩,⟨-4,1,1⟩,⟨-65,24,1⟩],[0x1000831400831400831000837e60a21000837e48037e40a21800837ff902fe98a27e98a27e11a2fe11a2fe50a21e00837e50a21a00831200837e58a221,0x1f96206000000000001ffe6869143010c501f,0x160121fe5a21fff981fff981940121fff9601401219401219a01219a0121fff9a1fff9a1a20121a4012182,0x7ff9e07ff9e01200847ff9e016008412008424,0x1410801610801610801410807e59021210801010801410801410807ff9601010801010807ff9a010108010108016108016108010108020108010108022108020108022108024108020108001,0x1f8a80c000000000000584301ffe6850c501f,0x2210231810231410231810231410237ffa0044,0x7ff924160102960102920102fff922fffa407ffa401e01029a0102fe21c2960102fe21e2fff9241c0102940102a00102920102920102940102920102a1]⟩,0x1010f1000710088,0xc07b0c0e60c084,0x180671403f0c05f0804f04023040070401f,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨0,1,5⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3081000040c10003f0c2040061010000308100000004210000080100000c190000101503f0810003f1c1000000000600000002000004310000082d0050810000000429003081000000041503f081000000040503f081000000041d00001c0b00002013,[⟨-29,-4,5⟩],[0x1818a01a18a01818a01e18a07e69c023,0x2001209801209a0120a46120fff982fffa207e71a4fffa207ffa407ffa402401209a01209a0120a401209801209c01209c0120980120a40120980120a1]⟩,0x141461406b080d8,0x1409b140ee14094,0x1816a1015b041650415c041570414a0414c,0x41450413c041350412904119041100410d⟩,
   ⟨⟨0,2,1⟩,⟨1,0,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3f1010003ffc5040050810003f08100000004150000081d00000c1303f081000000040d03f0810003f0c10003f08100000000060040c1000000042d000008250030810003f1420403f08100000000020000042d03f103000000042500000c01000010190000140500002029000024110000280b,[],[0x7e29247e9a241c010198010181,0x143080a4308092308092308081]⟩,0x41330404b100a0,0x14097140ef14098,0x180671403f0c05f0804f04023040070401f,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨0,2,1⟩,⟨1,0,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3f1410003f102040000000a000004110000080f03f081000000040103f0810003f0c10003f1c1000000000600000002000004310000082d00408100000004290000101503f081000000040903f081000000042100001c0100002007,[⟨-34,-11,37⟩],[0x1640607e8900fe910083,0x160100a60100960100fffa20200100fe31a07e31a01a0100a00100a20100a20100fe6164200100a20100960100960100a601009c0100fff980a20100a1,0x7ff942fff982fff9828e1802fe3862921802fe4062fe4062fe3862961802fe5062fe70628c18029a1802fe59e07e3802c2]⟩,0x1813f1805b080b4,0xc0870c0e50c078,0x18143101230c13e081360411e0410b04117,0x41450413c041350412904119041100410d⟩,
   ⟨⟨0,2,1⟩,⟨1,0,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3ffc2040030810003f0c1000000002e0000002a0000002600000022000004410000083f00000c3d00001011004081000000040d0000180900001c1503f08100003081000000001e0000001a00000016000000120000043b0000083900000c370000000e0000000a0000000600000002000004350000083300000c310000102903f0810000000405003081000000041d0000280b00002c1b00003003,[⟨8,-3,5⟩,⟨0x6a,-31,47⟩,⟨-25,-142,-55⟩,⟨-4,1,1⟩,⟨-26,41,17⟩,⟨-4,-1,-1⟩,⟨-53,-12,43⟩,⟨-2,-5,-5⟩,⟨-55,-52,47⟩],[0x610180810181ffe686000001ffe686890181832e9f,0x7ff9807ff9a1fe92250b,0x1639201439201439201a39201839201639201639201a39201e39207e58207e58201639201639201839201a39207ff9801c39207ffa009839201a39201c39201c39202639201639202a392018392014392021,0x1431001431001231001631001631001431001431001831001c31001431001c31001431001431007ff9c01831007ff9241a31001231001631001831001a31001a310024310014310028310012310012310021,0x606002892002686002000000906003ffe787832e9f,0x7ffa20241840fff9e18b,0x160100960100fffa007ffa001a01009a01009801009e0100a001009801009a0100feb1809601009601009a01009601009e0100a201009a01009c01009e01009e01009801009a0100a80100a80100960100a1,0x7ff9c07ff9e01478027ffa001808021808021608021c08021e08021608021808021a08021408021408021a08021408021c08022008021808021a08021c08027e7a40fff9409808021e080226080214080221,0x7e61e19418e01418e01618e01e18e02018e01418e01e18e01818e023,0x2618211618217e79a09818217ff96009,0x1200c0a400c09200c09400c09400c09600c09600c0fff9a01400c084,0x1000a3a200a39200a39200a39200a39400a39200a385]⟩,0x101171001710078,0x40a7040f7080bc,0x1816a1015b041650415c041570414a0414c,0x18107140ff100f7040f9040ea040e3040e4⟩,
   ⟨⟨0,2,1⟩,⟨1,0,5⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x308100003081000000000a003081000000041d0000081500000c2103f0810003f08100003081000040c100003081000000042503f081000040810003f0810003f0c10000a0810000000006000004290000081100000002000004050000102f000014250000180b00001c0d000024230000281700002c1900003003,[],[0x2030009830009230009c3000a23000923000923000a6300094300092300094300096300092300098300081,0x2631202031201a31201831201c31207ffa207eb1807ffa401e31201a31202231202231201e31201e31201e31202031202031207ea8c4a431201831201a31201831201e312018312021,0x1c18a09618a09018a08e18a09018a09018a09418a09e18a09e18a0fe4062fe406282]⟩,0x814708067140d4,0x180af180fb100c4,0x180d6140ae0c0ce080be04092040760408e,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x60c100003081000000041503f081000000040903f081000000042103f0810003f0810003f0c1000070810000508100000004290000081103ffc1000000040503f0810003f081000000000a0000000600000002000004330000083100000c250000100f00001409000024170000281900002c03,[⟨-16,-1,-25⟩,⟨-25,-64,-9⟩],[0x7e6040e8,0x2000c09200c09400c09400c09200c09000c09200c09400c09200c09200c0a000c09000c09200c09000c0a200c09200c0a600c09000c09000c0fff9201000c0fff9401600c09c00c09000c0a000c0a000c09a00c09000c09200c0c1,0x7e60a1922881922881fe38a18e0881920881fff8e08e0081fff92001]⟩,0x1011a1002f10090,0x40cf140fc140b0,0x180d6140ae0c0ce080be04092040760408e,0x41450413c041350412904119041100410d⟩,
   ⟨⟨0,2,1⟩,⟨1,1,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3081000040c10003f0c2040040c100000000120000000e000004310000082100000c01000010190000141503f081000000000a00000006000000020000042900000823003081000000041503f081000000040503f081000000041d0000180b00001c13,[⟨-2,-5,-5⟩],[0x7e80207e90207ff9402069002009001e61001e51007ff9607ff9807ff9807e68207e70207e78201609001609001609007e682021,0x1c08841a08c47e92221608c47e59e47e6040a408c42408c41c08c402,0x1608601408602208601a08607ff9401608601408602008601608601408601e086020086016086016086016086016086014086021,0xe08401408401008401008401208407ff900fe41608e084004,0xe00811400811000811000811200817ff9607e41608e00817ff94002]⟩,0x811b080230809c,0x18083180e11807c,0x1816a1015b041650415c041570414a0414c,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,1,5⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f1020403ffc60400408100000004190000080100000c1303f081000000040d03f0810003f0c1000000000e0000000a0000000600000433000008310030810000000405003081000050c100000000020000040103ffc1000000042503f0c10000000421000010050000142d000024290000281500002c0b,[⟨19,-20,-11⟩,⟨61,64,-11⟩],[0x1831201c31201831207e29801431207e2a607e60c01631201c312014312016312026312001,0x120021fe9961fff92020002192002183,0x1208e02008e006,0x7e78a21030801630807e59a21e30807e40a27ff9207ff9201c30801e308010308022308001]⟩,0xc11f0c0270c098,0x1807f180e218080,0x18143101230c13e081360411e0410b04117,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨0,2,1⟩,⟨1,1,6⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3ffc20403f0c10003f0c10000000026000000220000001e00000439000008350000001a0000043703f0810000000016000000120000000e00000435000008330000000a000004310000102f000014210000241f0000281900002c1503f0810000508100000000060000041103f0810003f1420403f0c100000000020000041103ffc1000000040900308100000004050000100d0000142b000018250000201b00002403,[⟨4,-5,-29⟩,⟨34,-11,37⟩,⟨-52,-55,47⟩,⟨46,1,-23⟩,⟨17,-2,1⟩],[0x1800839800839a0083fe69e01600839400839c00839400839e0083fe6120280083a60083fe6122140083960083940083960083a4008381,0x7e3841fe3841900041fe41400c0041fe4001fe48018a0041fe5001fe38019e00419c0041fe38810a00418c00418c00418c00419a004181,0x100063900063960063900063900063900063fe4803c3,7,7,0x7ff9a07ff9211630407e482006,0x10008112008114008114008106,7,7,0x7ff960fff9407ff9217ff96006]⟩,0x411e0402b04094,0x140b3140ff040cc,0x180671403f0c05f0804f04023040070401f,0x18107140ff100f7040f9040ea040e3040e4⟩,
   ⟨⟨0,2,1⟩,⟨1,2,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f14100003081000000000a00000006000000020000043300000831008081000000042d00408100000004250000141f0000181503ffc1000000040503f0810003f0810003f101000030810003f142040060c100006081000040c100000004250000081d004081000000041900001001000014130000182d00001c210000200f00002409,[⟨5,8,-3⟩,⟨0x8e,-29,-53⟩],[42,0x7ff9801e08a002,0x7ff9c07ff9e07ffa207ffa207ffa007e69801851007e99407e99407e894421]⟩,0x1010a1000f10080,0x100b7100fe140c8,0x18143101230c13e081360411e0410b04117,0x1816a1015b041650415c041570414a0414c⟩,
   ⟨⟨0,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f0810003f1420403f081000000002a00000026000000220000001e0000043d0000083b00000c390000102d03f14400000004210000180100001c1f0000201103f081000000040d03f0810003f0c1000000001a000000160000043500000012000004370000000e0000000a0000000600000002000004350000083300000c3100001019005081000000042d0000202903ffc1000000040903f081000000040500002c0d00003025,[⟨16,-25,-1⟩,⟨69,-4,-5⟩,⟨17,14,-1⟩,⟨2,7,1⟩,⟨-2,-5,-5⟩,⟨-95,-34,65⟩,⟨-2,0x8b,67⟩],[0xb04286a84286000001f9c694000000000000000001faaa0b53f19f,0x7ff9c07ff9e1fff9c02408602608601e086002,0x7ff9c17ff9c17ff9c02208402408407e826282,0x7ffa007ffa207ffa407ffa401620602620601620602820602620602820602420601620601620607e70601620607e78607e78607e78607e62222220601620601c206022206016206026206026206021,0xa82012602012000001f9a61200000000000000000070201353f19f,0x2801409c01409e01409a01409a0140aa01409a0140ac0140aa0140ac0140a801409a0140fe6a609a0140fffb00fffb009e0140a40140a60140a60140fe7a812201409a11409a0140aa0140fe71a521,0x7ff9c01a11407ff9c02031402631407e8a8302,0x1fa618bfa410a794282794283fa418a000000c4a89f,0x1e01429e01429a01429c0142fff9a57ff9c002,0x1c00a09c00a09800a09a00a09800a0fff98002,0x7e60227e60227e80221a08021a08021808021a08021608027e78221e08027e62007ffa007ff980fff9809608021608027ff9e07ff9e07e62421a080201]⟩,0x1414314063080d0,0x808b080e408074,0x18107140ff100f7040f9040ea040e3040e4,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨0,2,1⟩,⟨1,2,6⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f1410003f08100005081000000000a005101000000042d0000082500000c150000100f03f081000000040103f0810003f1810003f101000000000600000002000004310000082100000c1d003081000000041903f081000000040903f081000000041100001c0100002007,[⟨-38,-19,29⟩],[0x2208407e798426090016084024,0x1801011a01011c01017ffa007ffa007ffa207ffa201601012401011601017e69012201017e79841a01011601011601011e01012601017e99011a010116010121,0x7ff9e37e58c47e50c47ffa037ffa23123100fe58c47e58c47e68c0fe60c47e70c081]⟩,0x812b0803f180c4,0x180c30c0f50c0a8,0x41450413c041350412904119041100410d,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,3,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨0x3ffc20403f0c10003f0c100005081000070c100003081000000042d0000082500000c1f000010190000141503f081000030810003f1010003f1410003f1010000000002000004210000081103ffc1000000040500708100004081000000041d004081000000040d00000c0900001c29000020270000241b00002803,[],[0x7e80247e51609608041608047e70c01608041808041408041608041e080401]⟩,0x412704037080bc,0x1408f140e014070,0x180671403f0c05f0804f04023040070401f,0x180d6140ae0c0ce080be04092040760408e⟩,
   ⟨⟨0,2,1⟩,⟨1,3,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3081000000003a0000003600000032000004410000083f0000002e0000002a00000026000000220000043f0000083d00000c210000102900001c1303ffc1000000040903f0810003f081000000001e0000001a00000016000000120000043b0000083900000c3703f0810003f142040000000e0000000a0000000600000002000004350000083300000c31000010010000141f000018110000282100002c0f00003005,[⟨19,20,11⟩,⟨-32,85,0xbb⟩,⟨-307,-58,0xb3⟩,⟨-4,1,1⟩,⟨-9,4,-1⟩,⟨-17,86,-127⟩,⟨0x6a,-31,47⟩,⟨11,20,-19⟩,⟨-1,2,-1⟩],[0xf4ae9f,0x7e494292006214006208,0x1800211800211a00211800211800217ff9009000217ff94014002112002165,0x1820200e20201a20201620200e20201420201620200e20200e20207ff9407ff9407ff9001a202022,0x1018801218807e48627e406216188016188010188012188007,0x7e58627ff9027ff9201018e20a48221218e227,0xe00c19000c18e00c1fff9400e00c1fff9837ff9830e00c19400c19400c18e40218e00c19000c183,0xe00a10e00a17ff8c11000a17ff9c00e00a10c00a17ff9a01800a11a00a10e00a11600a10c00a122,0x7e61e29400a19400a19200a19400a19200a1a7,0x7ff9211210607e79a1fff9a07ff9a07ff9a07ff9a01210607ff9401610601410601610601210607ff9c2fff9e2fffa029810601a10601410601210607e504282,0x7ff9009008801808801408801408801008801808801008802208801408801208801408801008807ff9a27ff9c27ff9e21608801808801208801008807e482202,0x1408a17e78211008a11008a17e60217e78217e78217e58217e40217e40217e58211208a17e60211008a17e48211208a17e502121,0x7e61e2fff92214100212100214100212100227,0x1808021408027ff9221259027e88201408021208027e80201808021281021e08021261021a51021c08027e600414080212080221,0x7ff9c0fff9e09008e01a08401010e01210e01610e01010e07ff9807ff9807ff920fff9807ff9807ff9409010e07ff9201210e01208e01410e01a08401210e01410e01008e01010e01010e01610e01610e01810e01048e01010e01c10e001]⟩,0x813e0805f0c0b0,0x1809f180ea18090,0x18107140ff100f7040f9040ea040e3040e4,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,3,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f181000061010003f18500000004210000081500308100000004010000101103f0810003f0c10003f1010000408100005081000000042d0000081d006081000000041903f081000000041103f08100000004050000182500001c0b0000200d,[],[]⟩,0x410e0400b04084,0x100a3100f3040b8,0x41450413c041350412904119041100410d,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨0,2,1⟩,⟨1,4,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x40c10003f081000031410000000006000004210000081d03ffc200000004150000100103f081000000041103f0810003f0c10003f141000030810000710100000000020000042900000823003081000000041d0000101903f08100000004050000181500001c0b0000200d,[],[0x7e70201e20602020607ff9609a20607e58819c20607e70207e70207e702021,0x1a002224]⟩,0x81120801f08070,0x180cb080fd080b4,0x18063140431003b0804b040270400b0401f,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,4,3⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3ffc2040030810000308100000000120000000e0000000a00000006000004350000083300000c310000102103f143000000041d004081000000040d00001c090000202503f0810003f0810003f101000030810003f0c100000000020000041103f0810000000405003081000000042d0000100b0000142b0000181700001c1900002003,[⟨-17,8,23⟩,⟨1,4,1⟩,⟨-71,-44,31⟩],[0x2228e01e28e01828e07e58a39428e01a28e01428e07e60e01488e01481601a60e01a50e01628e01628e01a28e01a28e022,0x1fae704a92101ffe784000000f44e9f,0x180162980162fff9c07e7ae4fe4265a201629a01629c016282,0x161000fff9e07ff960fffa007e7260241000a010009a60009610009a1000a6100081,0x1c0024fffa00140024fff944fffa40140024940024940024aa00249800249e0024fe5a00a00024a20024a20024960024980024940024fff960240024fff9a07ff9a0240024a60024a20024a40024a1]⟩,0xc13b0c057040ac,0x4077040e704088,0x180d6140ae0c0ce080be04092040760408e,0x1816a1015b041650415c041570414a0414c⟩,
   ⟨⟨0,2,1⟩,⟨1,4,4⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨0x3f141000000001a00000016000004190000081103ffc1000000040503f081000040c1000040810000000012000004010000081903f0c20403f1420403f081000000000e0000000a0000000600000002000004330000083100000c2d0000101f000014150000180100001c230000280f00002c09,[⟨-5,4,-29⟩,⟨36,-5,59⟩],[0x1e00237ff9232200231200232000231200232000231200231400231e00231200231200231a00232200231400231200231400231c00237e51c07e59e01e002321,0x1228c01228c07ff9431218c07ffa001220c07ffa0043,0x7e4822980802900802fffa007ffa007e6022fe6822fe682281,0x1808e29808e2fe4822fe5022a008e29008e29c08e29008e281,0x7ff9417ff9417e606282,0x1408401408407e38407e40401c08400c08401808400c084001,0x7e58809610808e10809210809e10808e10809a10808e108081]⟩,0x41420406f180dc,0x140ab140f60c0c0,0x180671403f0c05f0804f04023040070401f,0x18143101230c13e081360411e0410b04117⟩,
   ⟨⟨0,2,1⟩,⟨1,5,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3f1410003f081000071010000408100000004210000081500000c0f03f081000000040103f0810003f18100005081000000000a0000000600000002000004330000083100000c230000101d003081000000041903f081000000040903f08100000004110000200100002407,[⟨8,-3,5⟩,⟨-29,-4,5⟩],[0x7ff98048,0x2600617ff9817ff9e01e01217e61219801217ffa601801217e8121fe8121a6,0x2240801640801640801c40801e40807e5a041640801a40801a40807ffa047ffa241c40801640801840802040801a40807ff9c41640807ffa042640801640801640801a40801c40807e62c41640801c408041]⟩,0xc1360c053140a8,0x10073100e31008c,0x41450413c041350412904119041100410d,0x18107140ff100f7040f9040ea040e3040e4⟩,
   ⟨⟨0,2,1⟩,⟨1,5,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f141000000000203f0c20000000419003081000000042500000c1103ffc1000000040503f0810003f08100003081000040c10003f0c20403f1010003f1440400308100000004250000081f00000c0100001019000014150000182100001c0f00002009,[],[0x1220c09820c09220c09420c0fe48809a20c081]⟩,0x412e040470c0c8,0x140bb180f1180a0,0x180671403f0c05f0804f04023040070401f,0x1816a1015b041650415c041570414a0414c⟩,
   ⟨⟨0,2,1⟩,⟨1,5,6⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨0x40810000308100000004150050c10000510100003081000000041d00000815004081000060c100003081000000040d0000080900000c290000182303f0810003f081000000000a03f0c10003f1810000000006000004250000081103ffc1000000040503f081000060810000000002000004210000080f00000c0900001c29000020170000241900002803,[],[0x1820011620017e38c11220010e20011620010e20011a20011820011420010e20017e71801020017e70011a20017e58011e20017e600101,0x1c00e0a000e09400e0fe68e09600e0fe70e09400e09600e09400e0a000e09c00e09400e09a00e09c00e0948800fe58e09c00e0a1,0x1208401608400a08401008400c08400c08400a08400c08400a08401608401208400a08401008401208401808400e084012084021]⟩,0x141161401b14074,0x8093080eb0809c,0x180d6140ae0c0ce080be04092040760408e,0x18143101230c13e081360411e0410b04117⟩,
   ⟨⟨0,2,1⟩,⟨1,6,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0c100003081000000002a0000002600000022000004290000082300000c1f0000101503ffc1000000040903f0810003f081000000001e0000001a0000043703f1830400000016000000120000000e0000000a000004350000083300000c31004081000000041900001401003081000000000600000002000004010000082f00000c110000241d00002c210000300f00003405,[⟨-1,2,-7⟩,⟨-46,1,-23⟩,⟨-157,26,0x143⟩,⟨7,-2,1⟩],[0x1618407ff8e19410c01010c07e38601010c02218407e40617ff8e1fe48611a10c07e386021,0x1808e17e61419618e11218e17e31017e41e11408e11208e11008e17e21419c18e17e310121,0x1f9c202000000000000684081fa240f262e9f,0x2400829800829e00829a0082fe79829a00829c00829e0082980082a00082a00082fe9982a1,0x1e00231600231c00231800237e4a031800237ff9631600237ffae07ffae022002316002321,0x7e58c29e3002943002fffa807ffa801830029430029e3002963002fe78c282,0x7ff8c09400a09200a08e00a0fe48c08e00a0a000a08e00a0a400a0fff8c09800a0fe68c0a1,0x7ff9208e180090180084,0x1808a07e78201a08a01c08a07e90201218a07e90229008a07e80207ea0229c08a07e502021,0x1a08a41a08a41c08a41408a41208a41408a41298a41250a47e32a11250a41e08a41208a421,0x1808801808801a08801208801008801208802408801048802808802808801c088010088021]⟩,0x81370804f040a4,0x180db18106040d8,0x18143101230c13e081360411e0410b04117,0x180d2140b2100aa080ba040960407a0408e⟩,
   ⟨⟨0,2,1⟩,⟨1,6,2⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x40c10000308100000004090030810000000026000000220000001e0000001a0000043d0000083b00000c3903f143000000041d004081000000040d0000180900001c1503f0810003f0810003f0c1000000001600000012000004370000081103f0810003f1820403f141000000000e0000000a0000000600000002000004350000083300000c310000101103ffc10000000409003081000000040500001c0d0000202b00002425000030170000341900003803,[⟨4,1,1⟩,⟨-142,-53,-29⟩,⟨7,-2,1⟩,⟨-4,1,1⟩,⟨-31,-34,23⟩,⟨2,-1,-7⟩,⟨1,-14,-17⟩],[0x1e10608c,0x7ffac02610009e1000fff9c083,0x7ff9e07ff9e02201212e01211e01211a01211c01217ea9417e6a249c69212601217e79411e01211c012124,0x7e8a80201920a219209a19209c1920fff9c01848009a48009e192082,0x1210801210801610802010801210801810801010801e10800e10807e40e02210800e10807e892110108024,0x7ff9e0100080920080fffa20160080960080a00080a00080a400809200809400809000809800809000808e00808e0080fe78808e00809200809400809000808e0080fe4880fe4880fe81017e8921100080900080a1,13,0x1608017ff96016080104,0x242860fff9c07ff9e07e50a07ff98018286094286096286096286082,0x1201017ff9807ff98012010103]⟩,0x1810b180031808c,0x100d7101070c0d4,0x180d6140ae0c0ce080be04092040760408e,0x18107140ff100f7040f9040ea040e3040e4⟩,
   ⟨⟨0,2,1⟩,⟨1,6,5⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3ffc20403f0c10003f0c100000000060000000200000431003081000000042903f14400000004210000101f000014190000181503f081000030810003f0c1000080810000508100000004290000081103ffc100000004090030810000000405000014270000181b00001c03,[⟨-29,-4,5⟩],[0x1820407ffa407e58e07e78e023,7]⟩,0x4113040130407c,0x140d314103080d0,0x180671403f0c05f0804f04023040070401f,0x41450413c041350412904119041100410d⟩,
   ⟨⟨0,2,1⟩,⟨1,6,6⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3f0c100003081000040c10003f0c20403f0810000000016000000120000000e000004370000083500000c2d0040c10000000421000014010000181900001c150000201103f081000000040d03f081000000000a0000000600000002000004330000083100308100000004050030810003f08100003081000061410003f0c20000000419005081000000040100000c150000101d000014050000182d0000282900002c0b,[⟨-4,1,1⟩,⟨4,1,1⟩,⟨-2,-5,-5⟩,⟨-24,-65,-1⟩],[0x1000a0fe4800a5,0x7e70c2fe4122fff9a07e19007ff9c01430a01230a07e59a31e30a07e49a2fe51c29230a001,0x7ff9607ff9801638020e00421a00420e00421200421400421400421200421000421800421a00420e28421800427e39029a00427e40011e00427e48017e38017e400121,0x1c40801c40807ff9e27ff9a002,0x7e702204,0x1a00c27e2a437e88221a00c27e90221a00c27e70a09e00c27e68609800c27ff9e01800c201]⟩,0x181261803b140c0,0xc0df0c102100dc,0x1816a1015b041650415c041570414a0414c,0x18063140431003b0804b040270400b0401f⟩,
   ⟨⟨1,1,0⟩,⟨0,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x3f0810003f1010000308100000000320000002e0000043f0000002a0000043d00000026000000220000043b000008390000001e0000001a000000160000043700000833000000120000000e0000000a00000006000004350000083300000c310000102d00001c0d000030210000341f0000381903f0810000408100004081000050c100000004210000081100308100003081000000000203ffc2000000042d0000081f0050810000000429004081000000040d000014010000182503f08100000004190000280700002c17,[⟨-1,4,1⟩,⟨-29,-4,-5⟩,⟨13,14,-11⟩,⟨-64,-25,9⟩,⟨-23,-34,31⟩,⟨-53,-12,-43⟩,⟨-2,-1,-17⟩,⟨-1,-4,9⟩],[0x1e1140fe68451a1140a611409a1140a211409a11409c1140a61140a41140a41140fff9a1241140a61140a61140a611409c11409c1140a611409a114081,12,0x7ff96007,0x1848037ff9e005,0x181802901802961802fe4a02fe4821901802901802961802fe89007e61429a18029018029a18029c18029c1802fe512290180298180298180296180281,0x7e99a22610801810801410807e82211c10801c10801410801610801a10807ff9427ff96123,0x7ff943a610809800e09400e0fe82211c00e09c00e09400e09600e0fe6a207ff9427ff96123,0x1600231600231800237e52237ff9209a00231200231400231e00237ff9c07ff9c01200237ff9c07ff9e07ff9e07e59431e00231200231a00237ff92081,0x1628201628202228201428201428201228201428207ff92094282012282002,0x162840962840a22840942840942840922840942840fff92094284092284082,0x1428031228031428031428031228031228031a28031a28031a28031228031428032028031428031628031a28031a28031a28032628037e69031c28031428037e59031828031228031a28031628037e48a312280314280314280316280342,0x1430607ff9601430602030601c30607e51c11630607e68c1fff941a6,0x143063fe82201c3063fe58207e68c1fff941a9]⟩,0x140951409a140ef,0x180ac100c7180f9,0x18063100330c05f080530402b0400304017,0x180d7140b3100a70c0c70409f040730408b⟩,
   ⟨⟨1,1,0⟩,⟨0,1,3⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3081000030810000310100000000220000001e0000001a00000016000004390000083700000c35007101000000042d000014290000182103ffc200000004190000200303f08100000000120000000e0000043300408100000004210030810003f183040000000a0000000600000002000004310000082500000c11003081000000040d000014010000182d0000241f00002815,[⟨-46,1,23⟩,⟨-4,1,-1⟩,⟨-4,-29,5⟩,⟨-1,-2,17⟩,⟨10,-13,-5⟩],[0x7e59c0fe50439c08e01208e01208e01408e02208e024,0x1408e31208e31608e31608e31208e31c08e37e78237ff9401208e31608e31208e31a08e31208e31208e31600231208e31408e37e90237e71207ff9401208e363,0x1c08431408437e60231208431608431608431208437e68231208437e80237e48231a08437ff920fea0237ea0237e69c0fe69c0fe58232008437e582301,0x1018828e18829220029220028e2002982002fe40e01038028e18829020028e2002961882fe40e00e20029218829c38029018829420028e2002901882902002e3,0xe20a11220a11220a17ff9e07ffa007e38828e20a11420a17ff8e29c008103,0x1f9e88c000000000001f9c585fa420df9a58400000133739f,0x1c58401e58401a58401858401c58407ff9811c58401858401e58401e58402258401858401858401e58401e58402258402458401a58401858402058401a58402058402258407e69612c58407e71612458401858401c58401e58401e58402258401858402458402058401858401e58402058407e62612258402458407e69612658401a58407ff9811e58401e58401a58401c58402258401858401a584024584024584026584022584018584028584028584042,0x1818029618029818029618029e18029e18029e1802961802981802a418029818029818029618029a18029e18029e18029e1802aa18029a1802fe58629618029818029818029a1802fe7882a01802981802fe68829c18029618029e1802e2,0x1a00c27ff9432400c21e00c22000c21400c27e50032400c21a00c27e58032000c27ff9427ff9e01400c27ffa001800c21400c22000c27e52031400c201]⟩,0xc0850c07a0c0e7,0x40a4080bf040f4,0x40d5040c5040b1040a50409d0408904071,0x40600405c0405004030040280401404000⟩,
   ⟨⟨1,1,0⟩,⟨1,1,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3081000060c10003f1c3040040810000000421004081000000042500000c2d03ffc200000004190000140303f081000030810003f14304004081000000041103f0810003f0810003f143040000000e0000000a000000060000043500000833000000020000043100001021000014110000180700001c09000024270000281f00002c15,[⟨38,-71,89⟩,⟨1,-4,-1⟩,⟨-353,0x200,-47⟩],[0x1800229a0022980022980022940022960022900022a0002284,0xd4309f,0x1808e11e18211a08e11a08e11468017ff9601408e106,0x7e71201270e31880e31848e37ff9607ff9807ff9807e122024]⟩,0x40cd140b2140fe,0x140b0040cf140fc,0x40d5040c5040b1040a50409d0408904071,0x180d6140b2100a60c0c60409e040720408a⟩,
   ⟨⟨1,1,0⟩,⟨1,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810003f10100005081000000002a0000002600000439000000220000001e0000001a00000016000004370000083500000c33000010210000182500001c1f0000201903f0810000308100000000120000000e0000000a000004310000082100000c1f00000006000000020000041d003081000000040900000c2d03f08100000004190000200300002417,[⟨-1,-2,7⟩,⟨7,2,1⟩,⟨2,7,1⟩,⟨2,17,1⟩,⟨-2,-1,7⟩],[0x120041a00041920041900041fff9001c00419c0041fe4001fe6921fff9207ff9407ff9401a00419c004192004192004192004181,0x1408c21808c21408c21208c22008c21208c21e08c27e71427e71421e08c21408c21208c21c08c21e08c27e71431408c21408c201,0x1420009220009420009220009a20009a20009a2000922000942000a020009420009420009220009620009a20009a2000fe7120262000962000fe4880922000942000942000962000fe69e09c2000942000fe59a09820009220009a2000e2,0x7ff920fff9c01a20c09820c0fe80831e00c0fe78831c00c09c00c0fff920fe80831a20c0fe70837ff9209e00c09820c09600c0a1,0x7e48837e80409810c0fe78409420c09420c0fe80409220c0fe7840fe50837e508302,0x7e2961fe29619210631240634b,0x1c08037e50201208031a08031a08031608031208037e118023,0x7e88e29a3802980802960802fff9c07ff9c07ff9a07ff9a07ff9a0103802903802980802903802903802fff9c0180802fff94021,0x1630200e50c07e80409830207ff9a07ff9a07ff9807ff9807ff9800e30200e30201258200e30200e30207ff9a00e58207ff92001,0x1220029020029220029220029020029020029820029820029820029020029220029e2002922002942002982002982002fe6900242002fe60e29a2002922002fe50e2962002902002982002942002fe4082902002922002922002942002c2,0x1820a11620a17ff902fff9a07e78811c00a17e70811a00a11a00a17ff902fe78811820a17e68817ff9029c00a11620a11400a101]⟩,0x180811807e180e3,0x1807c18083180e1,0x18062100320c05e080520402a0400204016,0x40610405d0405104031040290401504001⟩,
   ⟨⟨1,1,0⟩,⟨1,2,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f0c100004081000000001e000004210000001a00000016000000120000042d0000082300000c1903f0c200000004290000181103f0810003f0810003f1010003f0c1000000000e0000000a000000060000041d0000081300000002003081000000041d000008190000142f0000182900001c250000200f00002401,[],[0x1218421018427e58221218421018421018421818421818421818421018421218421e18421218421418421818421818421818427e90617e60617e68611218427e50611618421818421818421418427e40217e40227e48617e48617e502242,0x1e3000fe6000fe6800fe7800fe7800fe7000963000943000a23000fe480081,0x1608c17e78237e80237ff9617e90231608c17e702314088114088118088121,0x140022fe31c2fe31e2920022fe3222fff9201a0022920022920022960022a1,0x7e60009a28009c2800fff920962800922800982800fe6000fe6000fe600081,0x1408617e7021fe7821fff9417e88219408617e68219208a11208a11608a101,0x1200217e29a17e29c11000217e2a017ff90018002110002110002114002101,0x18008104]⟩,0x140c9100b6100ff,0x140c8100b7100fe,0x18063100330c05f080530402b0400304017,0x18062100320c05e080520402a0400204016⟩,
   ⟨⟨1,1,0⟩,⟨1,2,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f0c10003f241000000002a000000260000043d000000220000001e0000001a000000160000043b0000083900000c370000100500001825004081000000042103ffc3000000041d000024150000280f03f0810000608100000000120000042503f081000000042103f0810003f1020403f10100003081000000000e0000000a0000000600000002000004350000083300000c3100001025000014210000181100001c030000200d00002c1700003019,[⟨7,2,-1⟩,⟨0x14f,-110,-73⟩,⟨5,-50,11⟩,⟨29,46,-107⟩,⟨-46,1,23⟩,⟨-2,-1,-7⟩,⟨29,4,5⟩],[0x1828841828847ff9829418846b,0x2008802408801408801608801408801608801e08801e08801408802008801608807ff9427ff9c07ff9e07ffa007e51007ff9801808801a08801c08807e506201,0x2220601420601220607ff9219220607ff9601220601808607e484182,0x7e41617e31c19008402018407e32019a18401c18401218401e18401018401018401018401618402008401218407e78211018401018407ff9607e40207ff9807ff9807ff9807e70207e702010184021,0x1400c11a00c10e00c11e00c11e00c11800c11a00c11000c11c00c10e00c10e00c11400c11400c11e00c17ff9032200c10e00c17e58017e60010e00c17e68011600c10e00c17e41a01a00c10e00c121,0x1a20008c,0x2a20032420032620031c20032020032020037ffae01a20037e98831a200324,0x7ff9c17ff9c11c18a39c18a39818a3fe8862fe7062fff9a07e6002fe68629818a3a000439818a3fe60029c0063980043fff9c17e7862fe6002fff9a01a18a3e3,0x1c10802210801610802610802610802010802210801628802410801610801610801c10801c10807ff962a810807ff9801610807e78427e80421610807e88421e28801e28807e622122108016108021,0x1a0023980023fff9e09c0023980023a200239800239a00239800239c0023980023a00023fe89809800239c00239800239a0023fff9c09800239a0023980023e3,0x7ffa809c58201858201a18207e71609c58201a58207ff9a07ff9c01869601858202658207e72007ff9c0fe82401a58207e61c018582018582018582028182001]⟩,0xc0a9180c20c0f4,0x80740808b080e4,0x180d7140b3100a70c0c70409f040730408b,0x40600405c0405004030040280401404000⟩,
   ⟨⟨1,1,0⟩,⟨1,3,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨0x3081000000004e0000004a000000460000044300000849000000420000003e0000003a00000036000004470000084500000c4303f08100000000320000002e0000002a00000026000004430000084100000c3f0000102f000014290000240d03ffc200000004190000340703f0810000308100000000220000001e0000043d0000001a00000016000000120000043b0000083900000c3703f0810003f102040000000e0000000a0000000600000435000000020000043300000c3103ffc1000000042900408100000004250000181100001c0b00002005000034230000381f00003c15,[⟨2,-17,-1⟩,⟨-3,8,5⟩,⟨1,0,-1⟩,⟨20,19,11⟩,⟨26,-11,-43⟩,⟨86,-17,-127⟩,⟨0x12e,0xa3,-109⟩,⟨3,-8,5⟩,⟨4,-69,5⟩,⟨2,-5,5⟩,⟨2,-5,-5⟩,⟨52,27,37⟩,⟨-4,-29,5⟩],[0x2c28202c28202228201828201a28201828202428207e79a02228201a28202828202828202228201e28201e28201828201c28201828201a28201828201a90201a28201a282022,0x1042f1f,0x1e08c02408c01c08c07e68c02608c01c08c02a08c02008c02008c07ff9c01c08c01c08c025,0x7ff9622a1004aa1004a61004962004966804aa10049e1004a010049c2004a21004a01004a21004fff980182004fe5a017ff961262004a62004a02044fe8a84a22004fe8a401c2004fe82201a2004962004a22004982004962004a02004a22004982004982004982004a1,0x1042f1f,0x1020601420601a20601020601220601c20607ff9019e20601a20601220602020602020601a206016206016206010206014206010206012206014206018206012206012206022,0xe18401218401818400e18401018401a18407ff8e11018401818401018401e18401e18401818401418401418400e18401218400e184010184012184016184010184010184022,0x1042f1f,0x1218c01218c01218c00e18c02018c01018c01018c07e81430e18c07ff9837ff9831018c01018c00e18c00e18c01618c00e18c01018c01018c01818c01018c01018c01018c01618c00e18c01418c00e18c00e18c01818c01018c01218c00e18c01218c00e18c07e61c00e18c00e18c07ff9c31218c01018c00e18c07ff9001018c01e18c043,0x1042f1f,0x7ffaa02010021828021628022210022628021c28021c280218280218280206,0x140801a80801a80801a40801940801940801a808019408019808019a0801960801fe5021940801a008019608019e0801960801fe90c02408019e0801a60801960801a208019a0801a00801960801940801a008019608019408019e0801a0080196080196080196080181,0x121800a61800fe4a61a21800921800921800a618009218009618009818009418009c18009218009e1800fe31407e49c2fff922a21800a218009c1800fe7a40941800a01800981800fe31229618009218009e1800941800921800fff9219e180094180094180094180081,0x1042f1f,0x1042f1f,0x7ffa607ffa807ffa807ffa401428c01428c07ffa801428c01828c01a28c01628c07ff9431428c02028c01628c01e28c01628c02428c02428c01e28c07ff9429628c02228c01a28c02028c07e58a07e58a02028c01628c01428c01e28c02028c01628c01628c01628c021,0x7ffa407ffa607ffa607ffa201208401208407ffa601208401608401808401408407ff9211208401e08401408401c08401408402208402208401c08407ff9209408402008401808401e08407e50207e50201e08401408401208401c08401e084014084014084014084001,0x1240017e81011240011a40011640011240012040012440011240011640017ff9a17ff9a11240017ff9a17ff9a123,0x7ffa607ffa601c4000924000944000fff9a09e4000fffa009c4000944000fffa40fffa40fe61c0984000984000924000964000924000944000924000fff94114400094400082,0x7ff903900080a40080920080903880943880943880903880fff9407ff9607ff9601a3880fe40e09c3880923880fe41a27ff902203880a038809a3880a23880923880fff9e0163880fff9c0143880903880fff9c07ff9e0143880fff9a07ff92092388092388092388081]⟩,0x140711408e140e1,0x140701408f140e0,0x40d4040c4040b0040a40409c0408804070,0x40d5040c5040b1040a50409d0408904071⟩,
   ⟨⟨1,1,0⟩,⟨1,3,3⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0c1000000002203f081000000001e0000001a0000001600000437000000120000043500000c330000101f000014150000000e0000000a0000042d0000082703f0c200000004210000241103f0810003f0c10003f0c10003f081000040810000000006000000020000043103ffc1000000041d0040810000000419000010150000142f0000182900001c210000200700002409,[⟨7,2,1⟩,⟨-2,-1,7⟩,⟨-2,-1,-17⟩,⟨0x169,-22,0x121⟩],[0x1e21017e70847e688403,0x7e59e07e61627e58842021007e70847e59e01621002021007e59827e58e07ff9801621007ff98001,0x7e40201008807e48201208807e70201008800e08807e58207e70207e70207e50207e38207e38207e50201008807e58200e088021,0x1210221010221410221410221010221a10227ff9e11210221010227e69221010221810227e698110102214102210102212102216102210102212102210102263,0x1e28201628201e282003,0x1a0081a9,0x2030407ff98020304003,0x1c20037ff9e07e50031c20037e608302,0x1a1842980042fff921920042a400429a1842fe5862fe60629400429c1802960042fe4941fe586281]⟩,0x40b9100a2100f3,0x180901809f180ea,0x180d7140b3100a70c0c70409f040730408b,0x40610405d0405104031040290401504001⟩,
   ⟨⟨1,1,0⟩,⟨1,6,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0810003f1010000000026000000220000001e00000437000008350000001a000000160000042d000008270000141f0000181903f0810003f0c10003f0c10003f08100000000120000000e0000000a000004330000083100000006000000020000041d000008130000142f0000182900001c2103f08100000004190000240700002817,[⟨-17,26,-41⟩,⟨-2,-17,-1⟩,⟨26,-17,41⟩,⟨-46,1,-23⟩],[0x1a0040fe80009e0040fe5800fe6040920040fe7040fe7040960040980040fe78009a0040a1,0x7ff9429c08a12008a17e21429a08a11608a17e19e17ff9429808a11608a17e21429608a121,0x181800961800981800fe61e1961800a01800961800961800a0180098180082,0x7ff9631e18c0a218c0fe58631c1800fff980201800fff9631a18c09c18c0fe58631e18c0a1,0x7e61c29400429e0042fe59c17e21419e1062940062940062fe784294106282,0x1808407e40201408407e68201608401808407e80200e28407e80210c08407e70207e902121,0x1a10227e30e27ff8e21610221810221010227e30e21010222210221010227e1a617ff8e221,0x7e498190086012086012086010086012086018086012086010086010086002,0x1c08a17e4062fff9029800a11a00a17e48017e4062fe50017ffa401048a17ffa807ff902a1,0x7e41617e30e19818807e49620e10801810807e58421018800e18800e108002]⟩,0x100dd0c0de0c103,0x40d8180db18106,0x18063100330c05f080530402b0400304017,0x40610405d0405104031040290401504001⟩,
   ⟨⟨1,1,0⟩,⟨1,6,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810003f183040000001e0000001a00000016000000120000043b0000083900000c3700001021003081000000042503ffc2000000041900001c0303f081000030810003f14304004081000000041103f0810003f0810003f143040000000e0000000a0000000600000002000004350000083300000c3103ffc1000000042d00408100000004290000182500001c11000020070000240900002c230000301f00003415,[⟨-38,-19,-29⟩,⟨-134,-37,-67⟩,⟨29,4,5⟩,⟨-19,-38,29⟩,⟨-37,-134,67⟩,⟨4,29,-5⟩],[0x780203f92784000000a5b09f,0x7e99007ffac005,0x2a00609c00609e00609e00609a0060fe82c0ac00609c00609c00609e00609c00609e00609e00609a00609c00609e00609c00609c0060fff9a09a0060fff9e01c00609a00609c0060a2,0x1801412801411801411a01411a01412201412401412201411801411c01411801412001412201417e68851a01411a01417ffa207ff9851801417ffa601e01411c01412001417ff9851a01412001417e688522014124014118014122014118014101,0x600382000000000001f9e60564369f,0x7ffa607e914285,0x1800c09600c09800c09800c09400c09600c09800c09600c09600c0a400c09600c09800c09800c09400c0fe6a60a600c09600c09600c09600c09e00c09600c0fff9409400c0fff98022,0x1a00a19c00a1fe51019400a19400a1fff9c07ff9219200a1fffa001800a19600a19200a1a200a19200a19400a19400a19c00a19e00a19c00a19200a19600a19200a19200a19600a19200a19a00a19200a19c00a19400a1fff9201600a1fe414181]⟩,0x80d1140d214102,0xc0d4100d710107,0x40d5040c5040b1040a50409d0408904071,0x180d7140b3100a70c0c70409f040730408b⟩,
   ⟨⟨1,2,0⟩,⟨0,1,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810000000012005081000000000e000004190000082900000c0503f0810003f1420403ffc30400408100000004290000081103f08100003081000030810003f0810003f081000000000a00000006000004310000082100000c1f0000101503f0c1000000000200000421004081000000040d00000c090000201100002427000028070000342d00003803,[⟨-23,34,-31⟩],[0x7e88631218c27e90637e900301,11,0x7e58041a00251c00251809051600257ff9e07ff9e07ffa807ffaa07ff9641801057ffa2526002506710521,0xa08401408401008400a084001,0xa18808e18809018808c18808a18809218809218808a18809c1880fff8a08c18808c18809a1880fff941a1]⟩,0x4049100a204131,0x8064140d708144,0x180d3100a30c0cf080c30409b0407304087,0x1806714043100370c0570402f040030401b⟩,
   ⟨⟨1,2,0⟩,⟨0,1,3⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f0810003f1810003ffc704000000120000000e0000000a0000043500000833008081000000042d00001029000014210000181500308100000004110000200503f0810000610100005081000000042d03f0810000000411003081000030810003f1c404003081000000000600000002000004310000080900000c2d00001027003081000000040d0000181b00001c070000282300002c03,[⟨-23,46,1⟩,⟨4,1,1⟩,⟨-55,16,39⟩],[0x7e60a07e604187,0x140043fff9801a0043980043fe51e394004398004398004381,0x7e61c1fea361e6,0x2401619801619801619c01619801619a01619c0161980161fffa207ffa407ffa401801619a0161980161fe41a0180161c1,0x1628017e59a11628017ffa007ffa007e81c29628017e886001]⟩,0x18059080b61813d,0x100141007b10114,0x40d8040c4040b4040a804090040840407c,0x406d040590404d0403104025040190400d⟩,
   ⟨⟨1,2,0⟩,⟨1,0,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f1410003ffc6040050c100004081000000042d0000082900000c2103f0c200000004110000140503f0810003f0c100004081000000040503f0c100003081000070c10003f0c1000000042d0000080500000c15003081000000040d0000141d00001c2300002003,[],[]⟩,0x10031040ba10121,0x14068080db14145,0x40d9040c5040b5040a904091040850407d,0x406d040590404d0403104025040190400d⟩,
   ⟨⟨1,2,0⟩,⟨1,0,3⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x30810003f143040000001a00000411003081000000001600000419000008290000100103f0810003ffc204003081000000042903f08100003081000030810003f0810003f1410000000012000004210000081f00000c150000000e0000000a0000000600000002000004350000083300000c31004081000000040d00001409000024110000282700002c030000342d00003807,[⟨-34,-31,23⟩,⟨2,41,-31⟩,⟨59,-142,13⟩],[0x1fa4293fa4292000000000000000001fa6292680292a32a9f,0x7e90a49620407e90a4a420407ff9807ff9801c20401c204028,0x1420041420041420047ff9c01c20047e88841420047e90841820047e58841c20041a200414200418200418200401,0x7ff9217ff9c07e5003fe50039a00421c00421200427e49411200e21400421a00421260e21260e21270e20658e201,0x7e8804940123fe9004fe8024fe680482,0xa08800a08801808807e48807e48807e50800e08807e58800e08801808800a08801e08802008800e08807e422201,0xc20400c20400c20a07e71a29420401620400c20400e20401020401a20401420407e48810c4a207e58817e4a4281]⟩,0x8041180ce0812d,0x100041008b1010c,0x180d3100a30c0cf080c30409b0407304087,0x1806614042100360c0560402e040020401a⟩,
   ⟨⟨1,2,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3081000000000e003081000000042903f0c2000000041100000c0103f081000030810003ffc3040040c10000000429000008150030810003f0c1000000000a0000000600000431004081000000040d00000c0900000002000004150000141b000018030000242d00002807,[⟨-23,-8,17⟩],[0x7e58027e58027e40020c00810a00817ff9420e00817e40020e008101,0x7e68647e70647e50647e786416190014190024,0x1800441800441c00441c00447e79441800447e58042600447e58047e50041600441400447e5a401400441800441800447ff9447ff9a021,0x7e68a1fe68a1fe50a1902821fe4901902821922821fe50a1fff96281]⟩,0x1002d1009210118,0x4028040970411d,0x40d8040c4040b4040a804090040840407c,0x1806614042100360c0560402e040020401a⟩,
   ⟨⟨1,2,0⟩,⟨1,1,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x30810003f0c1000050810003ffc5040000000e0000000a00000433004081000000042d003081000000041900001029000014270000182100001c0103f0810003f10304003081000000042d0030810003f1420403f0810000000006000000020000043103f101000000040100000c2d005081000000042500508100000004090000181100001c170000200d0000282300002c07,[⟨-4,29,5⟩,⟨4,1,-1⟩],[0x7e78e17e81417e81417e8862fe824423,0x1e00611a00612400612600612600612200617e8801a200612200617e80019c00611a00612000617ff9a1fffaa07e6a2001,0x7e59a17e9b4166,0x2438017e59c11838011638017e80e11838011838012238017ffaa07ffaa01c38017ea8a021]⟩,0x80210809e08119,0xc0240c09b0c11c,0x180d2100a20c0ce080c20409a0407204086,0x406c040580404c0403004024040180400c⟩,
   ⟨⟨1,2,0⟩,⟨1,2,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x3f0c1000030810003f08100000000320000002e0000002a000004350000083b00000026000000220000001e0000001a000004390000083700000c3500000016000004290000142303ffc400000004190000240b0000280500002c0103f08100000000120000000e0000043303f1430400308100000004010030810003f0c1000000000a0000000600000002000004310000081100000c0503ffc1000000042d00408100000004290000180100001c250000240900002c170000301d,[⟨-8,-17,23⟩,⟨-11,-26,43⟩,⟨-5,-2,-5⟩,⟨-5,-2,5⟩,⟨38,-19,29⟩,⟨-8,-17,-23⟩],[0x104509f,0x1800409c0040980040980040980040980040a000409800409c00409e00409a00409c00409e00409a0040fe59a0a200409a00409a0040a8004081,0x1809631c09631809631809632609631809637e6825a009632209631809637e7025a209632409632409637e99a31809631809631809632a096321,0x104509f,0xa00408e00408a00408a00408a00408a0040fff9207ff920fff940900040fff960fff940fff960fff9608c00409400408c0040fff8c01a004081,0x120801960801920801920801a00801920801fe50201a08019c0801920801fe58201c08019e08019e0801fe8141920801920801920801a4080181,0x104509f,0x104509f,0x7e6962fe71629800a31800a37ff9831800a37ffa807ff9832200a31800a32400a32200a32400a32400a37ff9e01800a31800a31800a32a00a321,0x1618011a18011618011618017ff9611618017ffa607ff9612018011618012218012018012218012218017ff9c016180116180116180128180101,0x104509f,0x1800211a00211600211600217ffa401600217ffa607e58612000211600212200212000212200212200217ff9c016002116002116002128002101,0x7ff9e01800e11400e17ff9c01400e17ff943fffa001400e11e00e11400e12000e11e00e12000e12000e17e88c01400e11400e11400e12600e101]⟩,0x1001d1007210110,0x1001c1007310111,0x180d3100a30c0cf080c30409b0407304087,0x180d2100a20c0ce080c20409a0407204086⟩,
   ⟨⟨1,2,0⟩,⟨1,2,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x30810003f0c1000050810003ffc5040000000603f103000000042d006081000000041900000c2900001027000014210000180503f0810003f0c10003ffc204004081000000041903f0810003f0c100003081000080c100000000020000042d0000082700000c11003081000000040d0000141700001807000020230000241d00002803,[],[0x7e50437e80431600c09400c0fe7000fe7800fe7800fe580081,0x143120a03120fe60a0a43120fe78c0fe80c0fe80c094706081]⟩,0x806d140de08140,0x18054080af18139,0x1806714043100370c0570402f040030401b,0x406d040590404d0403104025040190400d⟩,
   ⟨⟨1,2,0⟩,⟨1,3,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨0x30810003f081000000000a000004250040c1000000042103f0c2000000041100001005003081000000000603f0c2000000042100000815003081000040810003f1410003f1010000408100000004250000080d0030810000000409003081000000000200000425000008150000182b00001c1b0000200700002c03,[],[0x1800828c0082fe48228c0082fe4022fe40e2fe38228c0082c3,0x7ff9829018a0fff9a29018a08c18a08e18a08e18a0fe4042fe70428c18a0fe5062fff962fff9828e18a09218a08c18a09218a0a1,0x7ff9837ff9837ffa237ffa237ffa031030427ffa0310304243]⟩,0x8051040aa08134,0x8050040ab08135,0x40d9040c5040b5040a904091040850407d,0x40d8040c4040b4040a804090040840407c⟩,
   ⟨⟨1,2,0⟩,⟨1,3,3⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x308100003081000060c1000040810000000419006081000040810003f10100000004290000081900000c2d000014270000180503f0810003ffc204003081000000041903f081000030810003f18404003081000000000e0000000a0000000600000002000004350000083300000c310000100d0000142d000018270030810000000409004081000000042100002417000028070000301d00003403,[⟨-23,-8,-17⟩,⟨-4,29,5⟩,⟨-1,-4,-1⟩],[0x1fac19870660400000133ed9f,0x1c00a12400a11c00a11c00a17e7003fffa2001,0x1c0065a20065fff9a1fff9a59a0065fffb2001,0x1800652000651800657ff9851800657ffa0001]⟩,0xc045080ca0c12c,0x40180407704115,0x1806714043100370c0570402f040030401b,0x406c040580404c0403004024040180400c⟩,
   ⟨⟨1,2,0⟩,⟨1,4,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f1010003f08100007081000050c100000004210000080903f08100000004050000101d004081000000040d03ffc1000000041503f081000030810003f0810003f08100005081000040c1000000042d0000081103f18304007081000040c10000000002000004250000080d00000c0903f1410000000411000014030000202b000024230000281f00002c19,[],[0x2211201811201811201c11207e90449a11201811207e58c07e58c07e50c001]⟩,0x800d0808208108,0x800c0808308109,0x406d040590404d0403104025040190400d,0x406c040580404c0403004024040180400c⟩,
   ⟨⟨1,2,0⟩,⟨1,4,3⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x30810000000016000000120000000e000004290000082303f0c20000000411000010010030810003f101000000000a00000006000004310000081500000c0f03f0810003f1020403f0c1000000000200000415003081000000040900000c21000010270000142d00002407,[⟨2,-1,-7⟩],[0x7ff9c37ff9e31200c18e00c19000c19638c18e00a19800a1fff9a31000c19600c181,0x7ff900fff900fe10e2fff8c2980802fe4162a2,0x7ff9a2fff9c29018028c08628e1802fff9407e30207ff9607ff9828e086294086281,0xe08018e08019208018e08019e08019608018e080198080192080190080198080181,0x7ff9837ff9837ffa237ffa237ffa03121080fffa03103080c3,0xe28200e28201228207ff9e2fff9e2fe58a00e28207e60a01228207ff982fff98281]⟩,0x403d0c0c604129,0x18060040d318140,0x40d8040c4040b4040a804090040840407c,0x180d2100a20c0ce080c20409a0407204086⟩,
   ⟨⟨1,2,0⟩,⟨1,5,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810003ffc304005081000000001a00000016000000120000000e000004350000083300000c3100001029000014190000180503f0810003f0c10003ffc204003081000000042903f0810003f0c10003f0c10003f0c1000000000a00000421000000060000040d00000c1103f0c1000000000200000421003081000000040d00000c0900001c270000201d0000240700002c2d0000301700003403,[⟨4,-5,-29⟩,⟨-4,-79,41⟩,⟨-4,-79,-41⟩],[0x7ea86283,0x7e580383,0x7ea80403,0x103f21f,0x2200e0fe61c39000e0fff9401e00e0a2,0x2000837e59a20e00837ff9201c008302,0xe08a01e08a01808a07ff8e07ff9000c08a07ff9201a08a00e08a07e30e081]⟩,0x140350c0be14125,0x140340c0bf14124,0x1806614042100360c0560402e040020401a,0x1806714043100370c0570402f040030401b⟩,
   ⟨⟨1,2,0⟩,⟨1,5,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x30810003f10100006101000050810000000429003081000000041100000c050000100103f08100003081000030810000000016000000120000000e000004370000083500000c2b03f0c200000004110000140503f1010003f081000060c1000000000a0000000600000002000004330000083100000c2103f0810000000401000014110000180d0030810000000409000020170000381b00003c1d,[⟨-2,7,1⟩,⟨-1,-4,-1⟩,⟨-5,4,-29⟩,⟨4,1,-1⟩],[0x7ff9807e71a248,0x7e7a202201011801012001011a01012001012001011801011801011a01011c01011a01011801017e88041801011e01011e01017e60042401011a01011801017e81a01a01012201017e91e02401017e89a11801017ffa207e60047ffa4001,0x1800a1a000a19600a19e00a19c00a19600a1a000a19600a19600a19800a19a00a19800a19600a1fe68a19600a1fe70a1fe70a1a000a1a200a1fe60a19600a19e00a19600a1a000a1a000a19c00a19e00a19600a1fff961fff962fff9e001,0x7e9002fe794127,0x7e78e27e80e27e80e27e78e21438217e68227ffa807ffaa07ffaa01838217e794121,0x1630019630019230019c3001923001943001fff9637ff9407ff9607e4801923001fff9237e6200123001fff9a0123001923001fff9e0183001925801fe48c182]⟩,0xc05d040b20c13c,0x14008140871410d,0x40d9040c5040b5040a904091040850407d,0x180d2100a20c0ce080c20409a0407204086⟩,
   ⟨⟨1,2,0⟩,⟨1,6,1⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x3f0c1000030810003f0810003f183040030810000000421001142000000042d03ffc400000004190000100b000014050000180103f0810003f10304003081000000041103f081000040c10003f0c10000000002000004210000081103f1420403f183040051010000000421004081000000040d00000c110000100700001c2f000020290000281700002c1d,[],[0x7e8120fe4980920080a40080fe59c0fe7002140080920080fe60027e6802120080940080900080980080fe49021a00809a00809c0080a1]⟩,0x4039080c204124,0x1404c180a714134,0x180d3100a30c0cf080c30409b0407304087,0x406c040580404c0403004024040180400c⟩,
   ⟨⟨1,2,0⟩,⟨1,6,2⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810003f081000000000a0060c100000004290000081500308100000004110000100503f0810003ffc4040050c1000000042903f08100000004110030810003f0c10003f0c10003f0c1000000000600000421004081000000040d00000c090000000200000415000014270000181b00001c070000282d00002c03,[],[0x7ff962960062fe39a19000629000628c00628e00628e00629c0062a2,0x7e600416006402,0x7e60409830e0fe5120fe51209030e0fe58c081]⟩,0x180111807e18111,0x40000408f04108,0x40d8040c4040b4040a804090040840407c,0x1806714043100370c0570402f040030401b⟩,
   ⟨⟨2,2,0⟩,⟨0,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810003f081000020c1000000000a00000006000004310050c1000000042d00000c2903ffc1000000041d03f10300000004190000180f00001c0303f081000030810003f0c1000050810003f102040040810000000002000004210000081100000c0d00001009000014010000181d00001c05,[⟨-25,16,-1⟩],[0xe0040a4,0x2818401818401c184024184026184026184028184028184021,0x246063fff9a07e61c1a01843fe70617e7061181843fe80617e8061201843b01843fe59812e1843fe7003fe78039818439a184381]⟩,0x140271402814157,0x100561803d18161,0x180de100a20c0ca080be040960407e0408a,0x1806a140461003a0c056040220400e04016⟩,
   ⟨⟨2,2,0⟩,⟨0,1,3⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3081000040c10003f1010003f1030400408100000000120000000e000004330000000a00000006000004330000083100001021000014150000180d00001c090000200503f081000030810003f0810003f1c30400000002003081000000042900000811003081000000041d03f10300000004250000140b0000180700001c0f00002003,[⟨-4,1,-1⟩,⟨0xad,-80,-83⟩],[0x2030811668211630811630812230811630811830812030812030811830811830817e58c0fea0c0fea0c0a1,0x7e81e1fe59e1940060a7,0x7e80647e586414102027,0x7e80647e58647e482427,0x1409001209007e482427]⟩,0xc0070c0180c14f,0x8052040390415c,0x406804054040440403804020040140400c,0x40dd040c9040bd040a104095040890407d⟩,
   ⟨⟨2,2,0⟩,⟨1,1,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,⟨0x3f0810003ffc30400308100006081000000000a000004210000080100000c090000100503f081000030810003f0810003f143040040c100000000060000000200000431004081000000042d00000c29000010110030810003f14100000004190000081d00001c0f000020030000240700002817,[⟨2,-5,5⟩],[0x2000422000422600421c180221,0x7ffac002,0x7e680102]⟩,0x140470405814166,0x405a1404514164,0x406804054040440403804020040140400c,0x1806b140471003b0c057040230400f04017⟩,
   ⟨⟨2,2,0⟩,⟨1,1,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x30810003f081000000000e0000000a0000000600000002000004350000083300000c31005042000000042503ffc1000000041d03f103000000041900001c0b0000200703f08100003081000040c10003f1010003f103040040c10000308100000004210000081100000c0d00001009000014050000181d00001c01,[⟨-1,0,1⟩,⟨17,-14,-1⟩,⟨-14,17,-1⟩],[0x2c08401a08401a08404c,0x7e68067ff9c02a68447e780623,0x7e61007ff9a01840207e710003,0x7ffa201610037ffa407ff9e07e6aa01810031810031610031810032410037e5a411610037e604301]⟩,0x180031801c1814b,0x1801e1800118149,0x180df100a30c0cb080bf040970407f0408b,0x40dc040c8040bc040a004094040880407c⟩,
   ⟨⟨2,2,0⟩,⟨1,2,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,⟨0x30810003f0c1000050810003f10204003081000000001a00000016000000120000000e000004390000083700000c3500001021000014110000180d00001c050000200103f081000030810003f0810003f101000020c1000000000a0000000600000002000004330000083103ffc1000000042d0050c100000004290000142503ffc1000000041d03f1010000000419000020150000240f0000280300002c070000300b,[⟨-23,8,-17⟩,⟨-23,8,17⟩,⟨-26,-43,0x6d⟩,⟨-74,0x6b,-83⟩,⟨4,-79,-41⟩],[0xc06002000000c1000306329f,0x200060fe52007ffa00fffae0280060aa0060a00060a20060aa0060ac0060a20060a00060fe8a607ea2407ea240220060b20060a00060feb060a1,0x1e0084fe78027ffac07ffac01e3884a800849e00e4aa0084a80084aa0084a000e49e0084fe82407e9a207e9a202000e4fe90027e90027ea8e481,0x58810200000070810200000103ee1f,0x2229201429201c29207ff96016292014292018292018292016292014292002,0x2001019201019a0101fff9601e0101920101980101920101960101fe118002,0x1e00609000609800609400609c0060900060960060900060940060960060a2]⟩,0x100431405c10167,0x100421405d10166,0x180de100a20c0ca080be040960407e0408a,0x180df100a30c0cb080bf040970407f0408b⟩,
   ⟨⟨2,2,0⟩,⟨1,2,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,⟨0x3ffc20403f0c1000030810003ffc50403f14300000004210000080d00000c090000100503f081000030810003f08100003081000040c1000000000a0000000600000002000004330000083103ffc5000000042903f202000000041d000014190000181503f08100000004250000200f000024030000280b00002c13,[⟨-8,23,-17⟩,⟨2,-5,-5⟩],[0x1e68a0a268a0aa,0x1c4802ac4802aa48029e48029e4802a24802ac4802fe81207e81207ff9c29c4802fffac01c4802ac48029c48029e4802fea064a1,0x1c01822a01822801821e00421e00422060421aa8422060422060427ff9a22600422600422a01821a00421e00421a00427e980121]⟩,0x1804f0c0340c15c,0x8016080090814c,0x1806a140461003a0c056040220400e04016,0x40dd040c9040bd040a104095040890407d⟩,
   ⟨⟨2,2,0⟩,⟨1,3,0⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨0x3f0810003ffc304003081000030810000508100000004250000080500000c0d0000100103f081000030810003f0810003f14304005081000000041d00308100004081000060810000610100005081000000042d0000082903f1c1000000041d0000101900001421000018110000200b000024070000280300002c17,[],[]⟩,0x140131400c14149,0x140121400d14148,0x406904055040450403904021040150400d,0x406804054040440403804020040140400c⟩,
   ⟨⟨2,2,0⟩,⟨1,3,3⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x30810003f0c1000050810003ffc5040030810000608100000004210000081100000c0d000010090000140103f081000030810003f08100003081000000000203ffc4000000042903f1c1000000041d00000c1503f10300000004250000140f0000180300001c0b00002007,[],[0x1c30219830219630219630219e30219c3021a63021a83021a83021fea0c0983021fe58c081]⟩,0x10033040481015b,0x180221802d18152,0x1806a140461003a0c056040220400e04016,0x40dc040c8040bc040a004094040880407c⟩,
   ⟨⟨2,2,0⟩,⟨1,6,1⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,⟨0x30810003f0c1000050810003f102040040c10000308100000004210000081100000c0d000010090000140103f081000030810003f0810003f101000050810003f042000000042503ffc1000000041d03f1410000000419000010150000140f0000180300001c0b00002007,[],[]⟩,0xc063100600c16b,0x18066040651816e,0x180de100a20c0ca080be040960407e0408a,0x40dc040c8040bc040a004094040880407c⟩,
   ⟨⟨2,2,0⟩,⟨1,6,2⟩,⟨1,-1,1⟩,⟨1,-1,-1⟩,⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,⟨0x30810003f0810003f14304007081000081010000608100005081000000042d0000082900000c2500001011003081000000041d0000180f00001c0303f10100004081000050c1000000042d00000829003081000000041d03f0810003ffc204003081000030810000408100000004210000080100000c090030810000308100006101000000042d03f081000000041d00000c19000010170000202b0000242700003405,[],[]⟩,0x1406f0806c1416a,0x1006a0c0691016f,0x406804054040440403804020040140400c,0x1806a140461003a0c056040220400e04016⟩],
  0x1816a1816e1816f1816b1416714166141631015e1015f1015b0416504164041610415d0415c04159041530415704156041520414b0414f0414e0414a041490414d0414c04148181421814618147181431412f1412e1412b1012610127101230c13f0c13e0c13b0813608137081330411b0411f0411e0411a0410b0410f0410e0410a04113041170411604112180df180db180d7180d3140b3140b7140af100ab100a7100a30c0cb0c0cf0c0c7080c3080bf080bb04093040970409b0409f04073040770407b0407f04083040870408b0408f180d2180d6180da180de140b6140b2140ae100a6100aa100a20c0ce0c0ca0c0c6080be080c2080ba0409e0409a04096040920407e0407a04076040720408e0408a0408604082041410414504144041400413d0413c041390413504134041310412d0412c04129041250412404121041190411d0411c0411804111041150411404110041090410d0410c0410818102181061810718103140ff140fe140fb100f6100f7100f3040fd040fc040f9040f5040f4040f1040eb040ef040ee040ea040e3040e7040e6040e2040e1040e5040e4040e01806f1806b180671806314043140471403f1003b10037100330c05b0c05f0c057080530804f0804b04023040270402b0402f04003040070400b0400f04013040170401b0401f18062180661806a1806e14046140421403e100361003a100320c05e0c05a0c0560804e080520804a0402e0402a04026040220400e0400a04006040020401e0401a0401604012040d1040d5040d9040dd040c9040cd040c5040bd040c1040b9040b1040b5040ad040a5040a9040a10409104095040990409d0408104085040890408d0407104075040790407d040dc040d8040d4040d0040cc040c8040c4040c0040bc040b8040b4040b0040ac040a8040a4040a00409c0409804094040900408c0408804084040800407c0407804074040700406104065040690406d040590405d040550404d040510404904041040450403d0403504039040310402104025040290402d0401104015040190401d0400104005040090400d0406c0406804064040600405c0405804054040500404c0404804044040400403c0403804034040300402c0402804024040200401c0401804014040100400c040080400404000⟩

end Ordinary456
namespace Ordinary456
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem ready7 : ready book7 = true := by decide +kernel
end Ordinary456

/- Kernel checks. -/
namespace Ordinary456

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem paths5 : book5.states.all (valid book5) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem paths7 : book7.states.all (valid book7) = true := by decide +kernel

end Ordinary456

namespace Ordinary456

theorem splitStates {B : Book} {L : List State} {i : ℕ}
    (h : (L.take i).all (checkState B)) (k : (L.drop i).all (checkState B)) :
    L.all (checkState B) := by
  rw [←List.take_append_drop i L,List.all_append,h,k]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check5_0 : (book5.states.take 17).all (checkState book5) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check5_1 : ((book5.states.drop 17).take 17).all (checkState book5) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check5_2 : ((book5.states.drop 17).drop 17).all (checkState book5) = true := by
  decide +kernel

theorem check5 : checked book5 :=
  splitStates (i:=17) check5_0 (splitStates (i:=17) check5_1 (check5_2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check7_0 : (book7.states.take 23).all (checkState book7) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check7_1 : ((book7.states.drop 23).take 23).all (checkState book7) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check7_2 : (((book7.states.drop 23).drop 23).take 23).all (checkState book7) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem check7_3 : (((book7.states.drop 23).drop 23).drop 23).all (checkState book7) = true := by
  decide +kernel

theorem check7 : checked book7 :=
  splitStates (i:=23) check7_0 (splitStates (i:=23) check7_1 (splitStates (i:=23) check7_2 (check7_3)))

end Ordinary456

/- The main unconditional families. -/
namespace Ordinary456

theorem hit5 {n : ℕ} (h : (12*(n:ℤ)+2)%5∈([1,4] : List ℤ)) : Good n := by
  by_cases l : 26<n
  · exact fromBook ready5 paths5 check5 h l
  exact billion n (by omega)

theorem hit7 {n : ℕ} (h : (12*(n:ℤ)+2)%7∈([3,5,6] : List ℤ)) : Good n := by
  by_cases l : 26<n
  · exact fromBook ready7 paths7 check7 h l
  exact billion n (by omega)

theorem classes {n : ℕ} (h : n%35∈[1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33]) : Good n := by
  have cls : ∀ r : Fin 35, r.val∈[1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33] →
      (12*(r.val:ℤ)+2)%5∈([1,4] : List ℤ) ∨ (12*(r.val:ℤ)+2)%7∈([3,5,6] : List ℤ) := by
    decide +kernel
  have f : (12*(↑(n%35:ℕ):ℤ)+2)%5=(12*(n:ℤ)+2)%5 := by omega
  have g : (12*(↑(n%35:ℕ):ℤ)+2)%7=(12*(n:ℤ)+2)%7 := by omega
  have e := cls ⟨n%35,by omega⟩ h
  dsimp only at e
  rw [f,g] at e
  exact e.elim hit5 hit7

end Ordinary456

/- Endpoints for the remaining square classes. -/
namespace Ordinary456

/-- An Eisenstein norm with prescribed sector and residues. -/
private def Sector (n : ℕ) : Prop :=
  ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
    (|a-b|=1 ∨ |a-b|%4=3)

theorem of_sector {n : ℕ} (h : Sector n) : Good n := by
  obtain ⟨x,a,b,e,f,g,k⟩ := h
  have odd : (a+3*b)%2=1 := by
    rcases le_total b a with r|r
    · rw [abs_of_nonneg (sub_nonneg.mpr r)] at k
      omega
    rw [abs_of_nonpos (sub_nonpos.mpr r)] at k
    omega
  obtain ⟨v,hv,lv,eq⟩ : ∃ v : ℤ, v%4=3 ∧ -1≤v ∧ v^2=(a-b)^2 := by
    rcases k with k|k
    · exact ⟨-1,by decide,le_rfl,by rw [←sq_abs (a-b),k];norm_num⟩
    exact ⟨|a-b|,k,by have := abs_nonneg (a-b);omega,sq_abs _⟩
  apply squares (x:=x) (u:=a+3*b) (v:=v) _ (by omega) hv g lv
  rw [eq]
  linear_combination 4*e

theorem sector_of {n : ℕ} (h : Good n) : Sector n := by
  obtain ⟨x,y,z,h⟩ := h
  let u := 6*(y:ℤ)-1
  let v := 4*(z:ℤ)-1
  have p := poly 5 y
  have q := poly 6 z
  change 2*(OeisA160324.pentagonal y:ℤ)=3*(y:ℤ)*(y-1)+2*y at p
  change 2*(OeisA160324.hexagonal z:ℤ)=4*(z:ℤ)*(z-1)+2*z at q
  have eq : 24*(n:ℤ)+4=24*(x:ℤ)^2+u^2+3*v^2 := by
    rw [←h]
    push_cast
    dsimp [u,v]
    linear_combination 12*p+12*q
  obtain ⟨w,f,g,j⟩ : ∃ w : ℤ, w^2=v^2 ∧ u%4=w%4 ∧ (|w|=1 ∨ |w|%4=3) := by
    have k : |v|=1 ∨ |v|%4=3 := by
      rcases le_total 0 v with r|r
      · rw [abs_of_nonneg r]
        dsimp [v]
        omega
      rw [abs_of_nonpos r]
      dsimp [v] at r ⊢
      omega
    by_cases d : u%4=v%4
    · exact ⟨v,rfl,d,k⟩
    exact ⟨-v,neg_sq _,by dsimp [v,u] at d ⊢;omega,by simpa using k⟩
  let a := (u+3*w)/4
  let b := (u-w)/4
  have e : u=a+3*b := by dsimp [a,b];omega
  have c : w=a-b := by dsimp [a,b];omega
  refine ⟨x,a,b,?_,by dsimp [u] at e;omega,by dsimp [u] at e;omega,by rw [←c];exact j⟩
  rw [←f,e,c] at eq
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination eq

theorem residual (n : ℕ) :
    Good n ∨ (1000000000<n ∧ ((6*n+1)%35∈[0,14,15,21,25,30] ∨
      (6*n+1)%35∈[1,4,9,11,16,29])) := by
  by_cases l : n≤1000000000
  · exact Or.inl (billion n l)
  have aux : ∀ i : Fin 35, i.val∈[1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33] ∨
      ((6*i.val+1)%35∈[0,14,15,21,25,30] ∨ (6*i.val+1)%35∈[1,4,9,11,16,29]) := by
    decide +kernel
  rcases aux ⟨n%35,by omega⟩ with a | a
  · exact Or.inl (classes a)
  dsimp only at a
  rw [show (6*(n%35)+1)%35=(6*n+1)%35 by omega] at a
  exact Or.inr ⟨by omega,a⟩

end Ordinary456

/-- The six square residues modulo 35 divisible by 5 or 7. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000000<n → (6*n+1)%35∈[0,14,15,21,25,30] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

/-- The six invertible square residues modulo 35. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000<n → (6*n+1)%35∈[1,4,9,11,16,29] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R1.H1 := by
  intro h₁ h₂ n
  apply Ordinary456.counted
  rcases Ordinary456.residual n with h|⟨l,h|h⟩
  · exact h
  · exact Ordinary456.of_sector (h₁ n l h)
  exact Ordinary456.of_sector (h₂ n l h)

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2
