import OMAReductions.R_OeisA255916_conjecture_2_R1_H1_R1
import Mathlib

-- Reduction OeisA255916.conjecture_2.R1.H1.R1.H1.R1
-- Credit: @jmillertasirio

/-!
Mixed heptagonal and triangular representations

This treats the 25 pairs (3,k) in the formal list. See the source
credits below for the adapted proofs and the original reductions.

* For k=3, divide two coordinates from Legendre by a Gaussian
  integer of norm 5. For k=4 use Dickson's ternary form.
* For k=5 construct primitive odd solutions at 120n+47, then
  orient the middle coordinate by a certificate of rotations,
  positive linear dependencies and forced cycles modulo 48.
* For k=6, write 40n+19 = a²+5b²+5c² with coordinates 1 mod 4.
  If every such point has b,c > 1, rotations of denominator 5
  force positivity of several linear forms. A square root of
  −(40n+19) at a tested prime gives a perpendicular direction.
  The checked tables at that prime force every point into two
  classes modulo 5. Lifting yields two lines, ruled out by a
  quaternion rotation. This includes zero roots.
* For any k, the remaining binary norm problem is equivalent
  to a condition on prime factors of the squarefree part of
  20(n−P_k(y))+7. This uses reciprocity and descent of binary forms
  of determinant 5. In particular the indices 0 and 1 give a
  common test for every k.
* Finally, sweep intervals between triangular numbers with exact
  bit masks. Check all n through 10^9 for k=6 and n<49208160
  for every remaining k. All finite checks run in the kernel.
-/

namespace OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1

/-- Only the hexagonal row at large arguments with no root of
−(40n+19) at any tested prime. The two common binary cases are removed. -/
def H1 : Prop := ∀ n : ℕ, 1000000000 < n →
    (∀ p ∈ ([3,7,11,13,17,19,23,29,31,89,97,101,107,131,137,151,179,193] : List ℕ),
      ¬ IsSquare (-(40*(n:ZMod p)+19))) →
    (∀ t : ℕ, t=n ∨ t+1=n → ¬ ∃ d s : ℕ, d^2*s=20*t+7 ∧ Squarefree s ∧
      ∀ p : ℕ, p.Prime → p ∣ s → p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
    ∃ a b c : ℤ, 40*(n:ℤ)+19=a^2+5*b^2+5*c^2 ∧ c%4=1 ∧ c≤1

/-- For the remaining side counts, find a single index where the
squarefree part has only split prime factors. -/
def H2 : Prop := ∀ k : ℕ, (3,k) ∈ OeisA255916.sunPolygonalPairsSet1 → 7≤k →
    ∀ n : ℕ, 49208160 ≤ n →
    (∀ t : ℕ, t=n ∨ t+1=n → ¬ ∃ d s : ℕ, d^2*s=20*t+7 ∧ Squarefree s ∧
      ∀ p : ℕ, p.Prime → p ∣ s → p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
    ∃ y t d s : ℕ, 2≤y ∧ t+Nat.polygonalNumber k y=n ∧ d^2*s=20*t+7 ∧ Squarefree s ∧
      ∀ p : ℕ, p.Prime → p ∣ s → p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166). Only the three-square theorem is needed here.

open MeasureTheory

namespace SevenMix.Legendre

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

end SevenMix.Legendre

-- Dickson's representation. Adapted from @AlexZander-666, PR #184302,
-- https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/proofs/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.H2.lean
/-
The ternary basis reduction and residue counting arguments are adapted from
proofs/OeisA287616.conjecture.R1.H1.lean on open-math-agents main.
The Dirichlet progression and Jacobi root lemmas are adapted from
proofs/oeis-a260625.R1.H1.lean on open-math-agents main.
The reused material is licensed under Apache-2.0.
-/

namespace TernaryBasisReduction

open Matrix Finset

private abbrev Gram := Matrix (Fin 3) (Fin 3) ℤ
private abbrev IntegralBasis := Matrix.GeneralLinearGroup (Fin 3) ℤ

private def changeBasis (A : Gram) (T : IntegralBasis) : Gram := (T : Gram)ᵀ * A * (T : Gram)

theorem change_one (A : Gram) : changeBasis A 1 = A := by simp [changeBasis]

theorem change_mul (A : Gram) (S T : IntegralBasis) :
    changeBasis (changeBasis A S) T = changeBasis A (S*T) := by
  simp only [changeBasis, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem map_change {R : Type*} [CommRing R] (φ : ℤ →+* R) (A : Gram) (T : IntegralBasis) :
    let U := Matrix.GeneralLinearGroup.map φ T
    (changeBasis A T).map φ = (U : Matrix _ _ _)ᵀ * A.map φ * (U : Matrix _ _ _) := by
  change φ.mapMatrix ((T : Gram)ᵀ * A * (T : Gram)) = _
  rw [map_mul, map_mul]
  rfl

private def nonnegativeForm (A : Gram) : Prop := ∀ v : Fin 3 → ℤ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

theorem eval_change (A : Gram) (T : IntegralBasis) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (changeBasis A T *ᵥ v) = ((T : Gram) *ᵥ v) ⬝ᵥ (A *ᵥ ((T : Gram) *ᵥ v)) := by
  rw [changeBasis, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]

theorem exists_trace_minimizer (A : Gram) (hA : nonnegativeForm A) :
    ∃ S : IntegralBasis, ∀ T : IntegralBasis, (changeBasis A S).trace ≤ (changeBasis A T).trace := by
  classical
  have hnonneg (T : IntegralBasis) : 0 ≤ (changeBasis A T).trace := by
    apply sum_nonneg
    intro i _
    have h := hA ((T : Gram) *ᵥ (Pi.single i 1))
    rw [← eval_change A T] at h
    simpa [Pi.single, Function.update, Matrix.mulVec, dotProduct] using h
  have hex : ∃ n : ℕ, ∃ T : IntegralBasis, ((changeBasis A T).trace).toNat = n := ⟨_,1,rfl⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hex
  refine ⟨S, fun T => ?_⟩
  have hmin := Nat.find_min' hex (show ∃ S : IntegralBasis, ((changeBasis A S).trace).toNat =
    ((changeBasis A T).trace).toNat from ⟨T,rfl⟩)
  have hS0 := hnonneg S
  have hT0 := hnonneg T
  omega

private noncomputable def transvectionUnit {i j : Fin 3} (h : i ≠ j) (s : ℤ) : IntegralBasis :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.transvection i j s) (by rw [det_transvection_of_ne i j h]; exact isUnit_one)

private theorem trace_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    (changeBasis A (transvectionUnit h s)).trace = A.trace + s*A i j + s*A j i + s*s*A i i := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  let B := changeBasis A (transvectionUnit h s)
  have hB : B = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
    change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
    rw [ht, Matrix.mul_assoc]
  have hj : B j j = A j j + s*A i j + s*A j i + s*s*A i i := by
    rw [hB, Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same,
      Matrix.mul_transvection_apply_same]
    ring
  have ho (k : Fin 3) (hk : k ≠ j) : B k k = A k k := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ hk, Matrix.mul_transvection_apply_of_ne _ _ _ _ hk]
  change B.trace = _
  have hs : B.trace - A.trace = B j j - A j j := by
    simp only [Matrix.trace, Matrix.diag_apply, ← sum_sub_distrib]
    exact sum_eq_single j (fun k _ hk => by simp [ho k hk]) (by simp)
  omega

theorem trace_minimal_off_diagonal {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) {i j : Fin 3} (hij : i ≠ j) :
    2 * |A i j| ≤ A i i := by
  have hg := hmin (transvectionUnit hij 1)
  have hl := hmin (transvectionUnit hij (-1))
  rw [trace_transvection hij] at hg hl
  have e : A j i = A i j := congrFun (congrFun hs.eq i) j
  rw [e] at hg hl
  rw [show 2 * |A i j| = |2 * A i j| by rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))], abs_le]
  constructor <;> linarith

private theorem change_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    changeBasis A (transvectionUnit h s) = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
  rw [ht, Matrix.mul_assoc]

theorem trace_minimal_triple {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) :
    0 ≤ A 0 0 + A 1 1 + 2 * (A 0 1 + A 0 2 + A 1 2) := by
  let S := transvectionUnit (show (0 : Fin 3) ≠ 2 by decide) 1
  let T := transvectionUnit (show (1 : Fin 3) ≠ 2 by decide) 1
  let B := changeBasis A S
  have hB : B = Matrix.transvection 2 0 1 * (A * Matrix.transvection 0 2 1) :=
    change_transvection _ A 1
  have hS : B.trace = A.trace + A 0 2 + A 2 0 + A 0 0 := by
    simpa only [one_mul] using trace_transvection (show (0 : Fin 3) ≠ 2 by decide) A 1
  have hT : (changeBasis B T).trace = B.trace + B 1 2 + B 2 1 + B 1 1 := by
    simpa only [one_mul] using trace_transvection (show (1 : Fin 3) ≠ 2 by decide) B 1
  have h11 : B 1 1 = A 1 1 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2)]
  have h12 : B 1 2 = A 1 2 + A 1 0 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_same, one_mul]
  have h21 : B 2 1 = A 2 1 + A 0 1 := by
    rw [hB, Matrix.transvection_mul_apply_same]
    simp only [Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), one_mul]
  have H := hmin (S*T)
  rw [← change_mul, show changeBasis A S = B from rfl, hT, hS, h11, h12, h21] at H
  have h10 : A 1 0 = A 0 1 := congrFun (congrFun hs.eq 0) 1
  have h20 : A 2 0 = A 0 2 := congrFun (congrFun hs.eq 0) 2
  have h21' : A 2 1 = A 1 2 := congrFun (congrFun hs.eq 1) 2
  rw [h10,h20,h21'] at H
  linarith

private def relabel (σ : Equiv.Perm (Fin 3)) : IntegralBasis where
  val := (σ⁻¹).permMatrix ℤ
  inv := σ.permMatrix ℤ
  val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

theorem relabel_entries (A : Gram) (σ : Equiv.Perm (Fin 3)) :
    changeBasis A (relabel σ) = A.submatrix σ σ := by
  change ((σ⁻¹).permMatrix ℤ)ᵀ * A * (σ⁻¹).permMatrix ℤ = _
  rw [Matrix.transpose_permMatrix, inv_inv]
  change σ.toPEquiv.toMatrix * A * (σ⁻¹).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private theorem sort_three (u : Fin 3 → ℤ) :
    ∃ σ : Equiv.Perm (Fin 3), u (σ 0) ≤ u (σ 1) ∧ u (σ 1) ≤ u (σ 2) := by
  by_cases h01 : u 0 ≤ u 1
  · by_cases h12 : u 1 ≤ u 2
    · exact ⟨Equiv.refl _,h01,h12⟩
    · by_cases h02 : u 0 ≤ u 2
      · refine ⟨Equiv.swap 1 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h02 (le_of_not_ge h12)
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h02) h01
  · by_cases h02 : u 0 ≤ u 2
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h01) h02
    · by_cases h12 : u 1 ≤ u 2
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h12 (le_of_not_ge h02)
      · refine ⟨Equiv.swap 0 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h12) (le_of_not_ge h01)

private def signs (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) : IntegralBasis where
  val := Matrix.diagonal s
  inv := Matrix.diagonal s
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]

private theorem signs_entries (A : Gram) (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) (i j : Fin 3) :
    changeBasis A (signs s hs) i j = s i * A i j * s j := by
  change ((Matrix.diagonal s)ᵀ * A * Matrix.diagonal s) i j = _
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem change_symm {A : Gram} (hA : A.IsSymm) (T : IntegralBasis) : (changeBasis A T).IsSymm := by
  change (changeBasis A T)ᵀ = changeBasis A T
  rw [changeBasis, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem reduction_basis (A : Gram) (hA : nonnegativeForm A) :
    ∃ T : IntegralBasis, let B := changeBasis A T
      (∀ U : IntegralBasis, B.trace ≤ (changeBasis B U).trace) ∧
      B 0 0 ≤ B 1 1 ∧ B 1 1 ≤ B 2 2 ∧ B 0 1 ≤ 0 ∧ B 0 2 ≤ 0 := by
  obtain ⟨T,hT⟩ := exists_trace_minimizer A hA
  let B := changeBasis A T
  obtain ⟨σ,hσ1,hσ2⟩ := sort_three fun i => B i i
  let C := changeBasis B (relabel σ)
  have hCl : C = B.submatrix σ σ := relabel_entries B σ
  have htrace : C.trace = B.trace := by
    rw [hCl]
    exact Equiv.sum_comp σ (fun i => B i i)
  let s (i : Fin 3) : ℤ := if i = 0 then 1 else if 0 < C 0 i then -1 else 1
  have hs (i : Fin 3) : s i * s i = 1 := by
    by_cases hi : i = 0 <;> by_cases h : 0 < C 0 i <;> simp [s, hi, h]
  let U := signs s hs
  let D := changeBasis C U
  have hD : ∀ i j, D i j = s i * C i j * s j := signs_entries C s hs
  have hd (i : Fin 3) : D i i = C i i := by rw [hD]; linear_combination C i i * hs i
  have hDtrace : D.trace = C.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hd]
  have hsign (i : Fin 3) (hi : i ≠ 0) : D 0 i ≤ 0 := by
    rw [hD]
    simp only [s, if_pos rfl, one_mul, if_neg hi]
    split <;> (simp; omega)
  have hDform : D = changeBasis A (T * relabel σ * U) := by
    rw [← change_mul, ← change_mul]
  refine ⟨T * relabel σ * U, ?_⟩
  rw [← hDform]
  refine ⟨?_,?_,?_,hsign 1 (by decide),hsign 2 (by decide)⟩
  · intro V
    rw [hDtrace,htrace,hDform,change_mul]
    exact hT _
  · rw [hd,hd,hCl]
    exact hσ1
  · rw [hd,hd,hCl]
    exact hσ2

end TernaryBasisReduction

namespace TernaryReducedBound

theorem determinant_lower {a b c d e f : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 2 * |d| ≤ b) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : 2 * e ≤ a) (hf : 2 * f ≤ a)
    (htriple : 2 * (d + e + f) ≤ a + b) :
    a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have he' : e ≤ a / 2 := by linarith
  have hf' : f ≤ a / 2 := by linarith
  have hd' : |d| ≤ b / 2 := by linarith
  obtain ⟨hdlo,hdhi⟩ := abs_le.mp hd'
  have halfa : 0 ≤ a / 2 := by positivity
  have heSq := mul_le_mul he' he' he0 halfa
  have hfSq := mul_le_mul hf' hf' hf0 halfa
  have hAfirst : (3 / 4 : ℝ) * a*b ≤ a*b - f*f := by
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    nlinarith only [hfSq, hAA]
  have hAsecond : (3 / 4 : ℝ) * c ≤ c - e*e/a := by
    have hAA := mul_le_mul_of_nonneg_left (hab.trans hbc) ha.le
    have hE : e*e/a ≤ c / 4 := (div_le_iff₀ ha).mpr (by nlinarith only [heSq, hAA])
    linarith only [hE]
  let u := d + e*f/a
  have hulo : -(9 * b / 16) ≤ u := by
    dsimp [u]
    linarith only [hdlo, div_nonneg (mul_nonneg he0 hf0) ha.le, hb.le]
  have huhi : u ≤ 9 * b / 16 := by
    by_cases hdpos : 0 ≤ d
    · let t := b/2 - d
      let s := e + f
      have ht : 0 ≤ t := sub_nonneg.mpr hdhi
      have hs0 : 0 ≤ s := add_nonneg he0 hf0
      have hsA : s ≤ a := by dsimp [s]; linarith only [he',hf']
      have hst : s - a/2 ≤ t := by dsimp [s,t]; linarith only [htriple]
      have hs₁ := mul_le_mul_of_nonneg_right hst (add_nonneg hs0 halfa)
      have hs₂ := mul_le_mul_of_nonneg_left (show s + a/2 ≤ 3*a/2 by linarith only [hsA]) ht
      have heqs : e*f ≤ a*a/16 + a*t := by
        have hsq : 4*e*f ≤ s*s := by dsimp [s]; nlinarith only [sq_nonneg (e-f)]
        have hst' : 0 ≤ a*t := mul_nonneg ha.le ht
        nlinarith only [hs₁, hs₂, hsq, hst']
      have hediv : e*f/a ≤ a/16 + t := (div_le_iff₀ ha).mpr (by linarith only [heqs])
      dsimp [u,t] at *
      linarith only [hediv,hab]
    · have hef := mul_le_mul he' hf' hf0 halfa
      have hediv : e*f/a ≤ a/4 := (div_le_iff₀ ha).mpr (by nlinarith only [hef])
      dsimp [u]
      linarith only [le_of_not_ge hdpos, hediv, hab, hb.le]
  have hu : |u| ≤ 9*b/16 := abs_le.mpr ⟨hulo,huhi⟩
  have huSq : u*u ≤ (9*b/16)*(9*b/16) := by
    have h := mul_le_mul hu hu (abs_nonneg u) (by positivity : 0 ≤ 9*b/16)
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg u)] at h
  have hlin : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f =
      (a*b - f*f) * (c - e*e/a) - a*u*u := by
    dsimp [u]
    field_simp
    ring
  have habc : 0 ≤ a*b*c := by positivity
  have hfst := mul_le_mul hAfirst hAsecond (by positivity : 0 ≤ (3 / 4 : ℝ) * c)
    ((by positivity : 0 ≤ (3 / 4 : ℝ) * a*b).trans hAfirst)
  have hsec := mul_le_mul_of_nonneg_left huSq ha.le
  have hBB := mul_le_mul_of_nonneg_left hbc (show 0 ≤ a*b from mul_nonneg ha.le hb.le)
  rw [hlin]
  nlinarith only [hfst,hsec,hBB,habc]

end TernaryReducedBound

namespace A255916H2GenusCertificate

open Finset

private def value (a b c d e f x y z : ℤ) : ℤ :=
  a*x*x + b*y*y + c*z*z - 2*d*y*z - 2*e*x*z - 2*f*x*y

private def residueCount (m : ℕ) (r a b c d e f : ℤ) : ℕ :=
  ((univ : Finset (Fin m × Fin m × Fin m)).filter fun xyz =>
    value a b c d e f xyz.1.val xyz.2.1.val xyz.2.2.val % (m : ℤ) = r).card

private def isRepresentative (a b c d e f : ℤ) : Prop :=
  a = 1 ∧ b = 2 ∧ c = 5 ∧ d = 0 ∧ e = 0 ∧ f = 0

local instance (a b c d e f : ℤ) : Decidable (isRepresentative a b c d e f) := by
  unfold isRepresentative
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem finite_certificate :
    ∀ (aa : Fin 4) (bb : Fin ((50 / aa.val).sqrt + 1)) (dd : Fin (bb.val + 1))
      (ee ff : Fin (aa.val / 2 + 1)),
      let a : ℤ := aa.val
      let b : ℤ := bb.val
      let d : ℤ := (dd.val : ℤ) - (bb.val : ℤ) / 2
      let e : ℤ := ee.val
      let f : ℤ := ff.val
      let c := (10 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f)
      0 < a → a ≤ b → b ≤ c → a*b*c ≤ 50 →
      2*|d| ≤ b → 2*e ≤ a → 2*f ≤ a →
      a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10 →
      residueCount 2 1 a b c d e f = 4 →
      residueCount 5 0 a b c d e f = 5 → isRepresentative a b c d e f := by
  intro a
  fin_cases a <;> decide +kernel

theorem classify_reduced {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 50) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a)
    (hdet : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10)
    (h21 : residueCount 2 1 a b c d e f = 4)
    (h50 : residueCount 5 0 a b c d e f = 5) : isRepresentative a b c d e f := by
  have ha4 : a < 4 := by
    by_contra! h
    have hab16 : 16 ≤ a*b := by
      have hh := mul_le_mul h (h.trans hab) (by norm_num) ha.le
      norm_num at hh
      exact hh
    have hh := mul_le_mul hab16 (h.trans (hab.trans hbc)) (by norm_num) (by positivity : 0 ≤ a*b)
    norm_num at hh
    omega
  have hb0 := ha.le.trans hab
  have hbMax : b.toNat ≤ (50 / a.toNat).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < a.toNat)]
    have h := (mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb0)).trans hprod
    have h' : b*b*a ≤ 50 := by linarith only [h]
    exact_mod_cast (show ((b.toNat : ℤ) * (b.toNat : ℤ) * (a.toNat : ℤ)) ≤ (50 : ℤ) by
      simpa only [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg ha.le] using h')
  have hdL : -(b / 2) ≤ d := by
    have hh := neg_abs_le d
    omega
  have hdU : d ≤ b / 2 := by
    have hh := le_abs_self d
    omega
  have hden : a*b - f*f ≠ 0 := by
    have hff := mul_self_lt_mul_self hf0 (by omega : f < a)
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    omega
  have hc : (10 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f) = c := by
    have h := show 10 + a*d*d + b*e*e + 2*d*e*f = c * (a*b - f*f) by
      linear_combination -hdet
    rw [h, Int.mul_ediv_cancel _ hden]
  let aa : Fin 4 := ⟨a.toNat, by omega⟩
  let bb : Fin ((50 / aa.val).sqrt + 1) := ⟨b.toNat, Nat.lt_succ_of_le hbMax⟩
  let dd : Fin (bb.val + 1) := ⟨(d+b/2).toNat, by change (d+b/2).toNat < b.toNat + 1; omega⟩
  let ee : Fin (aa.val / 2 + 1) := ⟨e.toNat, by change e.toNat < a.toNat / 2 + 1; omega⟩
  let ff : Fin (aa.val / 2 + 1) := ⟨f.toNat, by change f.toNat < a.toNat / 2 + 1; omega⟩
  have ha' : (aa.val : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb' : (bb.val : ℤ) = b := Int.toNat_of_nonneg (ha.le.trans hab)
  have hd' : (dd.val : ℤ) - (bb.val : ℤ) / 2 = d := by
    have h : (dd.val : ℤ) = d + b / 2 := Int.toNat_of_nonneg (by omega)
    rw [h,hb']; ring
  have he' : (ee.val : ℤ) = e := Int.toNat_of_nonneg he0
  have hf' : (ff.val : ℤ) = f := Int.toNat_of_nonneg hf0
  have h := finite_certificate aa bb dd ee ff
  dsimp only at h
  rw [hd',ha',hb',he',hf',hc] at h
  exact h ha hab hbc hprod hd he hf hdet h21 h50

open Matrix

private def gram (a b c d e f : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, -f, -e; -f, b, -d; -e, -d, c]

private def tripleEquiv (R : Type*) : R × R × R ≃ (Fin 3 → R) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by cases x; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private theorem gram_value {m : ℕ} (a b c d e f : ℤ) (x y z : ℕ) :
    let v : Fin 3 → ZMod m := ![(x : ZMod m), (y : ZMod m), (z : ZMod m)]
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) =
      (value a b c d e f (x : ℤ) y z : ZMod m) := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change (x : ZMod m) * ((a : ZMod m) * x + (-f : ℤ) * y + (-e : ℤ) * z) +
    (y : ZMod m) * (((-f : ℤ) : ZMod m) * x + (b : ZMod m) * y + (-d : ℤ) * z) +
    (z : ZMod m) * (((-e : ℤ) : ZMod m) * x + ((-d : ℤ) : ZMod m) * y + (c : ZMod m) * z) = _
  push_cast [value]
  ring

theorem residue_count_as_gram {m : ℕ} [NeZero m] {r : ℤ} (hr : 0 ≤ r) (hrm : r < m)
    (a b c d e f : ℤ) : residueCount m r a b c d e f =
      Fintype.card {v : Fin 3 → ZMod m //
        v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) = (r : ZMod m)} := by
  let E : Fin m × Fin m × Fin m ≃ (Fin 3 → ZMod m) :=
    ((residues m).prodCongr ((residues m).prodCongr (residues m))).trans (tripleEquiv _)
  unfold residueCount
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (E.subtypeEquiv ?_)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)] ⬝ᵥ
      ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ
        ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)]) = (r : ZMod m)
  rw [gram_value, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hr hrm]

private def matrixEquiv {R : Type*} [CommRing R] (T : Matrix.GeneralLinearGroup (Fin 3) R) :
    (Fin 3 → R) ≃ (Fin 3 → R) where
  toFun v := (T : Matrix _ _ _) *ᵥ v
  invFun v := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _) *ᵥ v
  left_inv v := by
    dsimp only
    have hT : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        (T : Matrix (Fin 3) (Fin 3) R) = 1 := T.inv_val
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]
  right_inv v := by
    dsimp only
    have hT : (T : Matrix (Fin 3) (Fin 3) R) *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]

theorem card_of_gram_congruence {m : ℕ} [NeZero m] (r : ZMod m)
    (A B : Matrix (Fin 3) (Fin 3) (ZMod m)) (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod m))
    (h : A = (T : Matrix _ _ _)ᵀ * B * (T : Matrix _ _ _)) :
    Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (A *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (B *ᵥ v) = r} := by
  apply Fintype.card_congr ((matrixEquiv T).subtypeEquiv ?_)
  intro v
  change v ⬝ᵥ (A *ᵥ v) = r ↔ ((T : Matrix _ _ _) *ᵥ v) ⬝ᵥ (B *ᵥ ((T : Matrix _ _ _) *ᵥ v)) = r
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

end A255916H2GenusCertificate

namespace A255916H2Classify

open Matrix Finset TernaryBasisReduction A255916H2GenusCertificate

private theorem eval_gram (a b c d e f : ℤ) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (gram a b c d e f *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simp [A255916H2GenusCertificate.gram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem positive_change {M : Gram}
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (S : IntegralBasis) (v : Fin 3 → ℤ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (changeBasis M S *ᵥ v) := by
  rw [eval_change]
  apply hpos
  intro h
  have he := congrArg (fun w => ((S⁻¹ : IntegralBasis) : Gram) *ᵥ w) h
  have hh : ((S⁻¹ : IntegralBasis) : Gram) * (S : Gram) = 1 := S.inv_val
  rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact hv he

theorem classify (M : Gram) (hSymm : M.IsSymm) (hDet : M.det = 10)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (h2 : Fintype.card {v : Fin 3 → ZMod 2 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 2)) *ᵥ v) = 1} = 4)
    (h5 : Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 5)) *ᵥ v) = 0} = 5) :
    ∀ v : Fin 3 → ℤ, ∃ x y z : ℤ, v ⬝ᵥ (M *ᵥ v) = x^2 + 2*y^2 + 5*z^2 := by
  obtain ⟨S,hmin,hab,hbc,hf0,he0⟩ := reduction_basis M (by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le)
  let N := changeBasis M S
  have hnSymm := change_symm hSymm S
  have ha : 0 < N 0 0 := by
    have hv : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ≠ 0 := by
      intro he
      have := congrFun he 0
      simp at this
    have hp := positive_change hpos S _ hv
    simpa [dotProduct, Matrix.mulVec, Pi.single, Function.update] using hp
  let a := N 0 0
  let b := N 1 1
  let c := N 2 2
  let d := -N 1 2
  let e := -N 0 2
  let f := -N 0 1
  have hN : N = gram a b c d e f := by
    have h10 : N 1 0 = N 0 1 := congrFun (congrFun hnSymm.eq 0) 1
    have h20 : N 2 0 = N 0 2 := congrFun (congrFun hnSymm.eq 0) 2
    have h21 : N 2 1 = N 1 2 := congrFun (congrFun hnSymm.eq 1) 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | (change _ = -(-_); rw [neg_neg]; first | rfl | assumption)
  have hDetS : (S : Gram).det * (S : Gram).det = 1 := by
    rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units S) with h | h <;> simp [h]
  have hDetN : N.det = 10 := by
    simp only [N, changeBasis, Matrix.det_mul, Matrix.det_transpose, hDet]
    rw [mul_comm ((S : Gram).det) 10, mul_assoc, hDetS, mul_one]
  have hpoly : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 10 := by
    rw [hN, Matrix.det_fin_three] at hDetN
    change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 10 at hDetN
    linear_combination hDetN
  have hd : 2*|d| ≤ b := by
    simpa [d,b] using trace_minimal_off_diagonal hnSymm hmin (show (1 : Fin 3) ≠ 2 by decide)
  have he : 2*e ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 2 by decide)
    dsimp [e,a]
    linarith [neg_abs_le (N 0 2)]
  have hf : 2*f ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 1 by decide)
    dsimp [f,a]
    linarith [neg_abs_le (N 0 1)]
  have ht : 2*(d+e+f) ≤ a+b := by
    have hh := trace_minimal_triple hnSymm hmin
    dsimp [a,b,d,e,f]
    linarith
  have hbound : a*b*c ≤ 50 := by
    have hh : a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
      exact_mod_cast TernaryReducedBound.determinant_lower
        (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ)) (e := (e : ℝ)) (f := (f : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
        (by exact_mod_cast neg_nonneg.mpr he0) (by exact_mod_cast neg_nonneg.mpr hf0) (by exact_mod_cast he)
        (by exact_mod_cast hf) (by exact_mod_cast ht)
    rw [hpoly] at hh
    exact hh
  have hc (m : ℕ) [NeZero m] (r : ZMod m) :
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (N.map (Int.castRingHom (ZMod m)) *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (M.map (Int.castRingHom (ZMod m)) *ᵥ v) = r} := by
    exact card_of_gram_congruence r _ _ (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) S)
      (map_change (Int.castRingHom (ZMod m)) M S)
  have h21 : residueCount 2 1 a b c d e f = 4 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num), ← hN]
    exact (hc 2 1).trans h2
  have h50 : residueCount 5 0 a b c d e f = 5 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num), ← hN]
    exact (hc 5 0).trans h5
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := classify_reduced ha hab hbc hbound hd
    (neg_nonneg.mpr he0) he (neg_nonneg.mpr hf0) hf hpoly h21 h50
  change a = 1 at h1
  change b = 2 at h2
  change c = 5 at h3
  change e = 0 at h5
  change f = 0 at h6
  rw [h1,h2,h3,h4,h5,h6] at hN
  have hInv : changeBasis (gram 1 2 5 0 0 0) S⁻¹ = M := by
    rw [← hN]
    change changeBasis (changeBasis M S) S⁻¹ = M
    rw [change_mul, mul_inv_cancel, change_one]
  intro v
  let w := ((S⁻¹ : IntegralBasis) : Gram) *ᵥ v
  refine ⟨w 0,w 1,w 2,?_⟩
  rw [← hInv, eval_change]
  simpa only [one_mul, mul_zero, zero_mul, sub_zero] using eval_gram 1 2 5 0 0 0 w

end A255916H2Classify

namespace A255916H2Arith

open scoped NumberTheorySymbols

lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)

lemma jacobi_aux (p D N : ℕ) (hp4 : p % 4 = 1) (hDodd : D % 2 = 1)
    (hD5 : D % 5 = 1 ∨ D % 5 = 4) (hN8 : N % 8 = 6)
    (hrel : D * N = 5 * p + 1) : J(-((2 * D : ℕ) : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd D := Nat.odd_iff.mpr hDodd
  have h5 : J(5 | D) = 1 := by
    have hrec5 : J(5 | D) = J((D : ℤ) | 5) := by
      simpa only [Nat.cast_ofNat] using
        (jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num : (5 : ℕ) % 4 = 1) hdodd)
    rw [hrec5, jacobiSym.mod_left, ← Int.natCast_emod]
    rcases hD5 with h | h <;> rw [h] <;> norm_num
  have hpd : J((p : ℤ) | D) = J(-1 | D) := by
    have he : J(5 * (p : ℤ) | D) = J(-1 | D) := by
      apply jacobiSym.mod_left'
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
      have hc : (D : ℤ) * N = 5 * p + 1 := by exact_mod_cast hrel
      refine ⟨(N : ℤ), ?_⟩
      linear_combination -hc
    simpa [jacobiSym.mul_left, h5] using he
  have hrec : J((D : ℤ) | p) = J((p : ℤ) | D) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd).symm
  have hsign : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have hmul : J(2 | p) * J(-1 | D) = 1 := by
    rw [jacobiSym.at_two hpodd, jacobiSym.at_neg_one hdodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have he := congrArg (fun t : ℕ => t % 8) hrel
    conv_lhs at he => rw [Nat.mul_mod,hN8]
    conv_rhs at he => rw [Nat.add_mod,Nat.mul_mod]
    norm_num at he
    have hp2 : p % 2 = 1 := by omega
    have hD4 : D % 4 = 1 ∨ D % 4 = 3 := by omega
    rcases hD4 with hd | hd
    · have hp8 : p % 8 = 1 := by omega
      simp [hp2,hp8,hDodd,hd]
    · have hp8 : p % 8 = 5 := by omega
      simp [hp2,hp8,hDodd,hd]
  have he : -((2 * D : ℕ) : ℤ) = -1 * (2 * (D : ℤ)) := by push_cast; ring
  rw [he, jacobiSym.mul_left, jacobiSym.mul_left, hsign, one_mul, hrec, hpd]
  exact hmul

lemma lift_even (p D : ℕ) (hp2 : p % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + 2 * D) :
    ∃ b : ℤ, b % 2 = 0 ∧ (2 * p : ℤ) ∣ b ^ 2 + 2 * D := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 0 ∧ (p : ℤ) ∣ b ^ 2 + 2 * D := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · exact ⟨b0, h0, h⟩
    · refine ⟨b0 + p, by omega, ?_⟩
      have he : (b0 + p) ^ 2 + 2 * (D : ℤ) = (b0 ^ 2 + 2 * D) + p * (2 * b0 + p) := by ring
      rw [he]
      exact dvd_add h (dvd_mul_right _ _)
  refine ⟨b,hb2,?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k,hk⟩ : ∃ k : ℤ, b = 2*k := ⟨b/2, by omega⟩
  exact ⟨2*k^2+D, by rw [hk]; ring⟩

lemma auxiliary (N : ℕ) (hN8 : N % 8 = 6) (hN5 : N % 5 = 1 ∨ N % 5 = 4) :
    ∃ p D : ℕ, ∃ a b : ℤ,
      0 < p ∧ p % 4 = 1 ∧ D % 2 = 1 ∧ (D % 5 = 1 ∨ D % 5 = 4) ∧
      D*N = 5*p+1 ∧ 2*(p : ℤ)*a = b^2+2*D ∧ b % 2 = 0 := by
  obtain ⟨c,r,hr,hc2,hc5,hr4,hlt⟩ : ∃ c r : ℕ,
      5*r+1=c*N ∧ c % 2 = 1 ∧ (c % 5 = 1 ∨ c % 5 = 4) ∧
      r % 4 = 1 ∧ r < 4*N := by
    rcases hN5 with h | h
    · refine ⟨1,(N-1)/5,?_,by norm_num,by norm_num,?_,?_⟩ <;> omega
    · refine ⟨9,(9*N-1)/5,?_,by norm_num,by norm_num,?_,?_⟩ <;> omega
  have hcop := coprime_four_mul N r 5 c (by omega) hr
  obtain ⟨p,j,hp,hpj⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  let D := 20*j+c
  have hp4 : p % 4 = 1 := by
    rw [hpj, mul_assoc, Nat.mul_add_mod]
    exact hr4
  have hd2 : D % 2 = 1 := by dsimp [D]; omega
  have hd5 : D % 5 = 1 ∨ D % 5 = 4 := by dsimp [D]; omega
  have hrel : D*N = 5*p+1 := by dsimp [D]; rw [hpj]; linear_combination -hr
  have hj := jacobi_aux p D N hp4 hd2 hd5 hN8 hrel
  obtain ⟨b0,hb0⟩ := exists_sq_of_jacobi p (2*D) hp hj
  have hb0' : (p : ℤ) ∣ b0^2+2*D := by exact_mod_cast hb0
  obtain ⟨b,hb2,a,ha⟩ := lift_even p D (by omega) b0 hb0'
  exact ⟨p,D,a,b,hp.pos,hp4,hd2,hd5,hrel,ha.symm,hb2⟩

end A255916H2Arith

namespace A255916H2Construct

open Matrix

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem count_five : ∀ A B C : ZMod 5,
    (A*C-B^2=2 ∨ A*C-B^2=3) →
    Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (!![A,B,0;B,C,0;0,0,0] *ᵥ v)=0}=5 := by
  decide +kernel

private theorem zero_five : ∀ x y : ZMod 5, x^2+2*y^2=0 → x=0 ∧ y=0 := by
  decide +kernel

private theorem positivity (N p D : ℕ) (a b : ℤ) (hN : 0<N) (hp : 0<p)
    (hrel : D*N=5*p+1) (ha : 2*(p : ℤ)*a=b^2+2*D)
    (x y z : ℤ) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z := by
  have hnz : 0<(N : ℤ) := by exact_mod_cast hN
  have hpz : 0<(p : ℤ) := by exact_mod_cast hp
  have hrz : (D : ℤ)*N=5*p+1 := by exact_mod_cast hrel
  have he : 2*(p : ℤ)*N*(a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z) =
      N*(b*x+2*p*y)^2+2*x^2+10*p*(x+N*z)^2 := by
    linear_combination (N : ℤ)*x^2*ha+2*x^2*hrz
  by_contra hneg
  have hn : 2*(p : ℤ)*N*(a*x^2+2*p*y^2+5*N*z^2+2*b*x*y+10*x*z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
  rw [he] at hn
  have h1 : 0 ≤ (N : ℤ)*(b*x+2*p*y)^2 := by positivity
  have h2 : 0 ≤ 10*(p : ℤ)*(x+N*z)^2 := by positivity
  have hx : x=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have he1 : (N : ℤ)*(b*x+2*p*y)^2=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have he2 : 10*(p : ℤ)*(x+N*z)^2=0 := by nlinarith only [hn,h1,h2,sq_nonneg x]
  have hy' : b*x+2*p*y=0 := by
    have hh := (mul_eq_zero.mp he1).resolve_left (ne_of_gt hnz)
    exact sq_eq_zero_iff.mp hh
  have hz' : x+N*z=0 := by
    have hh := (mul_eq_zero.mp he2).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hh
  have hy : y=0 := by rw [hx] at hy'; nlinarith only [hy',hpz]
  have hz : z=0 := by rw [hx] at hz'; nlinarith only [hz',hnz]
  rcases hxyz with h | h | h <;> contradiction

theorem representation (N : ℕ) (hN8 : N%8=6) (hN5 : N%5=1 ∨ N%5=4) :
    ∃ w u v : ℤ, (N : ℤ)=w^2+5*u^2+10*v^2 := by
  obtain ⟨p,D,a,b,hp,hp4,hd2,hd5,hrel,ha,hb⟩ := A255916H2Arith.auxiliary N hN8 hN5
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![a,b,5;b,2*p,0;5,0,5*N]
  have hSymm : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hDet : M.det=10 := by
    simp [M,Matrix.det_fin_three]
    have hrz : (D : ℤ)*N=5*p+1 := by exact_mod_cast hrel
    linear_combination 5*(N : ℤ)*ha+10*hrz
  have hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
    intro v hv
    have hh := positivity N p D a b (by omega) hp hrel ha (v 0) (v 1) (v 2) (by
      by_contra! he
      apply hv
      ext i
      fin_cases i <;> simp_all)
    convert hh using 1
    simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  have hp4z : (p : ℤ)%4=1 := by omega
  have hb4 : b^2%4=0 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, b=2*k := ⟨b/2,by omega⟩
    rw [hk]
    have he : (2*k)^2=4*k^2 := by ring
    rw [he]
    omega
  have had : a%2=1 := by
    have hz : (2*(p : ℤ)*a)%4=2 := by rw [ha]; omega
    have hp2z : (2*(p : ℤ))%4=2 := by omega
    rw [Int.mul_emod,hp2z] at hz
    omega
  have hac : (a : ZMod 2)=1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
    simpa using had
  have hbc : (b : ZMod 2)=0 := by
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff']
    simpa using hb
  have hnc : (N : ZMod 2)=0 := by
    rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']
    omega
  have htwo : Fintype.card {v : Fin 3 → ZMod 2 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 2)) *ᵥ v)=1}=4 := by
    have he : M.map (Int.castRingHom (ZMod 2))=!![1,0,1;0,0,0;1,0,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M,Matrix.map_apply,hac,hbc,hnc,
        show (5 : ZMod 2)=1 by decide, show (2 : ZMod 2)=0 by decide]
    rw [he]
    decide +kernel
  have hfive : Fintype.card {v : Fin 3 → ZMod 5 //
      v ⬝ᵥ (M.map (Int.castRingHom (ZMod 5)) *ᵥ v)=0}=5 := by
    have he : M.map (Int.castRingHom (ZMod 5))=!![(a : ZMod 5),(b : ZMod 5),0;b,2*p,0;0,0,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M,Matrix.map_apply,show (5 : ZMod 5)=0 by decide]
    rw [he]
    apply count_five
    have ha5 := congrArg (Int.castRingHom (ZMod 5)) ha
    simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,map_ofNat,Int.cast_natCast] at ha5
    have hd5c : (D : ZMod 5)=1 ∨ (D : ZMod 5)=4 := by
      rcases hd5 with h | h
      · left
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff']
        simpa using h
      · right
        rw [← show ((4 : ℕ) : ZMod 5)=4 by rfl,ZMod.natCast_eq_natCast_iff']
        simpa using h
    rcases hd5c with hd | hd
    · left
      rw [hd] at ha5
      linear_combination ha5
    · right
      rw [hd, show (2 : ZMod 5)*4=3 by decide] at ha5
      linear_combination ha5
  obtain ⟨x,y,z,he⟩ := A255916H2Classify.classify M hSymm hDet hpos htwo hfive ![0,0,1]
  have hre : 5*(N : ℤ)=x^2+2*y^2+5*z^2 := by
    simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using he
  have he5 := congrArg (Int.castRingHom (ZMod 5)) hre
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at he5
  obtain ⟨hx5,hy5⟩ := zero_five (x : ZMod 5) (y : ZMod 5) (by simpa only [show (5 : ZMod 5)=0 by decide,zero_mul,add_zero] using he5.symm)
  have hx0 : x%5=0 := by
    rw [← Int.cast_zero,ZMod.intCast_eq_intCast_iff'] at hx5
    simpa using hx5
  have hy0 : y%5=0 := by
    rw [← Int.cast_zero,ZMod.intCast_eq_intCast_iff'] at hy5
    simpa using hy5
  refine ⟨z,x/5,y/5,?_⟩
  have hx : x=5*(x/5) := by omega
  have hy : y=5*(y/5) := by omega
  rw [hx,hy] at hre
  nlinarith only [hre]

end A255916H2Construct

namespace A255916H2Parity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private theorem finite_residues : ∀ w u v : Fin 16,
    ((w.val : ℤ)^2+5*(u.val : ℤ)^2+10*(v.val : ℤ)^2)%8=6 → v.val%2=1 →
    ((w.val : ℤ)+5*u.val+10*v.val)%16=8 ∨
    ((w.val : ℤ)+5*u.val-10*v.val)%16=8 ∨
    ((w.val : ℤ)-5*u.val+10*v.val)%16=8 ∨
    ((w.val : ℤ)-5*u.val-10*v.val)%16=8 ∨
    ((w.val : ℤ)+3*u.val+2*v.val)%16=8 ∨
    ((w.val : ℤ)+3*u.val-2*v.val)%16=8 ∨
    ((w.val : ℤ)-3*u.val+2*v.val)%16=8 ∨
    ((w.val : ℤ)-3*u.val-2*v.val)%16=8 := by
  decide +kernel

private theorem residue_options (w u v : ℤ)
    (h : (w^2+5*u^2+10*v^2)%8=6) (hv : v%2=1) :
    (w+5*u+10*v)%16=8 ∨ (w+5*u-10*v)%16=8 ∨
    (w-5*u+10*v)%16=8 ∨ (w-5*u-10*v)%16=8 ∨
    (w+3*u+2*v)%16=8 ∨ (w+3*u-2*v)%16=8 ∨
    (w-3*u+2*v)%16=8 ∨ (w-3*u-2*v)%16=8 := by
  let W : Fin 16 := ⟨(w%16).toNat, by omega⟩
  let U : Fin 16 := ⟨(u%16).toNat, by omega⟩
  let V : Fin 16 := ⟨(v%16).toNat, by omega⟩
  have hw : (W.val : ℤ) = w%16 := Int.toNat_of_nonneg (by omega)
  have hu : (U.val : ℤ) = u%16 := Int.toNat_of_nonneg (by omega)
  have hv' : (V.val : ℤ) = v%16 := Int.toNat_of_nonneg (by omega)
  have h2 : V.val%2=1 := by omega
  have h8 : ((W.val : ℤ)^2+5*(U.val : ℤ)^2+10*(V.val : ℤ)^2)%8=6 := by
    rw [hw,hu,hv']
    simpa [pow_two,Int.add_emod,Int.mul_emod,
      Int.emod_emod_of_dvd _ (show (8 : ℤ) ∣ 16 by norm_num)] using h
  have ho := finite_residues W U V h8 h2
  rw [hw,hu,hv'] at ho
  simpa [Int.add_emod,Int.sub_emod,Int.mul_emod] using ho

private theorem reflect_one (w u v s t k : ℤ) (hs : s^2=1) (ht : t^2=1)
    (hk : 8*k=w+5*s*u+10*t*v) :
    (w-k)^2+5*(u-s*k)^2+10*(v-t*k)^2=w^2+5*u^2+10*v^2 := by
  have he : (w-k)^2+5*(u-s*k)^2+10*(v-t*k)^2 =
      w^2+5*u^2+10*v^2+k^2*(1+5*s^2+10*t^2)-2*k*(w+5*s*u+10*t*v) := by ring
  rw [hs,ht,← hk] at he
  linear_combination he

private theorem reflect_two (w u v s t k : ℤ) (hs : s^2=1) (ht : t^2=1)
    (hk : 8*k=w+3*s*u+2*t*v) :
    (w-5*k)^2+5*(u-3*s*k)^2+10*(v-t*k)^2=w^2+5*u^2+10*v^2 := by
  have he : (w-5*k)^2+5*(u-3*s*k)^2+10*(v-t*k)^2 =
      w^2+5*u^2+10*v^2+k^2*(25+45*s^2+10*t^2)-10*k*(w+3*s*u+2*t*v) := by ring
  rw [hs,ht,← hk] at he
  linear_combination he

private theorem even_finish (w u v : ℤ) (hv : v%2=0) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  refine ⟨w,u,v/2,?_⟩
  have he : v=2*(v/2) := by omega
  conv_lhs => rw [he]
  ring

private theorem one_finish (w u v s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hv : v%2=1) (hr : (w+5*s*u+10*t*v)%16=8) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  let k := (w+5*s*u+10*t*v)/8
  have hk : 8*k=w+5*s*u+10*t*v := by dsimp [k]; omega
  have hk2 : k%2=1 := by dsimp [k]; omega
  have he : (v-t*k)%2=0 := by rcases ht with rfl | rfl <;> omega
  have hs' : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : t^2=1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨a,b,c,hc⟩ := even_finish (w-k) (u-s*k) (v-t*k) he
  refine ⟨a,b,c,?_⟩
  rw [reflect_one w u v s t k hs' ht' hk] at hc
  exact hc

private theorem two_finish (w u v s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hv : v%2=1) (hr : (w+3*s*u+2*t*v)%16=8) :
    ∃ a b c : ℤ, w^2+5*u^2+10*v^2=a^2+5*b^2+40*c^2 := by
  let k := (w+3*s*u+2*t*v)/8
  have hk : 8*k=w+3*s*u+2*t*v := by dsimp [k]; omega
  have hk2 : k%2=1 := by dsimp [k]; omega
  have he : (v-t*k)%2=0 := by rcases ht with rfl | rfl <;> omega
  have hs' : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : t^2=1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨a,b,c,hc⟩ := even_finish (w-5*k) (u-3*s*k) (v-t*k) he
  refine ⟨a,b,c,?_⟩
  rw [reflect_two w u v s t k hs' ht' hk] at hc
  exact hc

theorem finish (N w u v : ℤ) (hN : N%8=6) (h : N=w^2+5*u^2+10*v^2) :
    ∃ a b c : ℤ, N=a^2+5*b^2+40*c^2 := by
  rw [h]
  rcases Int.emod_two_eq_zero_or_one v with hv | hv
  · exact even_finish w u v hv
  have ho := residue_options w u v (by rwa [← h]) hv
  rcases ho with ho | ho | ho | ho | ho | ho | ho | ho
  · exact one_finish w u v 1 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v 1 (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v (-1) 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact one_finish w u v (-1) (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v 1 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v 1 (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v (-1) 1 (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)
  · exact two_finish w u v (-1) (-1) (by norm_num) (by norm_num) hv (by simpa [sub_eq_add_neg] using ho)

end A255916H2Parity

theorem SevenMix.dickson : ∀ N : ℕ, N%8=6 → (N%5=1 ∨ N%5=4) →
    ∃ w u v : ℤ, (N:ℤ)=w^2+5*u^2+40*v^2 := by
  intro N hN8 hN5
  obtain ⟨w,u,v,h⟩ := A255916H2Construct.representation N hN8 hN5
  exact A255916H2Parity.finish (N : ℤ) w u v (by omega) h

/-
Triangular rows for the heptagonal conjecture

A Gaussian division after Legendre gives the two-triangular row.
The same completed square with a different right-hand side also
uses Dickson's form for the triangular-plus-square row.
-/

open OeisA255916
namespace SevenMix

-- The next three elementary polygonal identities are adapted from
-- @zipzagster, reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem polygonal_four_eq (x : ℕ) : Nat.polygonalNumber 4 x=x^2 := by
  cases x with
  | zero => decide
  | succ j =>
    unfold Nat.polygonalNumber
    simp only [show 4-2=2 by decide,Nat.add_one_sub_one, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]
    ring

theorem two_mul_polygonal (k y : ℕ) :
    2*(Nat.polygonalNumber k y) = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_two_mul_polygonal (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (two_mul_polygonal k y)
  cases y with
  | zero => simp
  | succ b => push_cast at h ⊢; simpa using h

theorem hepta {a : ℤ} (ha : a%10=3 ∨ a%10=7) :
    ∃ z : ℤ, 40*(Nat.generalizedPolygonalNumber 7 z:ℤ)+9=a^2 := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (10*z-3)^2=a^2 := by
    rcases ha with h|h
    · refine ⟨(-a+3)/10,?_⟩
      rw [show 10*((-a+3)/10)-3= -a by omega,neg_sq]
    · exact ⟨(a+3)/10,by rw [show 10*((a+3)/10)-3=a by omega]⟩
  have positive : 0≤5*z^2-3*z := by
    by_cases hn : z≤0
    · nlinarith only [sq_nonneg z,hn]
    · nlinarith only [mul_nonneg (by omega : 0≤z) (by omega : 0≤z-1)]
  have h : 2 ∣ 5*z^2-3*z := by
    have t := Int.emod_two_eq_zero_or_one z
    rw [Int.dvd_iff_emod_eq_zero, sq, Int.sub_emod, Int.mul_emod, Int.mul_emod 3,
        Int.mul_emod z]
    rcases t with t|t <;> rw [t] <;> decide
  refine ⟨z,?_⟩
  change 40*((((5*z^2-3*z)/2).toNat:ℕ):ℤ)+9=a^2
  rw [Int.toNat_of_nonneg (by omega)]
  have e := Int.mul_ediv_cancel' h
  linear_combination 20*e+hz

theorem triangle {b : ℤ} (h : b%2=1) :
    ∃ x : ℕ, 8*(Nat.polygonalNumber 3 x:ℤ)+1=b^2 := by
  let x := b.natAbs/2
  have e : 2*(x:ℤ)+1=b ∨ 2*(x:ℤ)+1= -b := by dsimp [x];omega
  have f : (2*(x:ℤ)+1)^2=b^2 := by rcases e with e|e <;> simp [e]
  refine ⟨x,?_⟩
  have g := cast_two_mul_polygonal 3 x
  norm_num at g
  linear_combination 4*g+f

theorem hexagon {c : ℤ} (h : c%4=1) (hc : c≤1) :
    ∃ y : ℕ, 8*(Nat.polygonalNumber 6 y:ℤ)+1=c^2 := by
  let y := ((1-c)/4).toNat
  have e : 1-4*(y:ℤ)=c := by dsimp [y];omega
  have f : (1-4*(y:ℤ))^2=c^2 := by rw [e]
  refine ⟨y,?_⟩
  have g := cast_two_mul_polygonal 6 y
  norm_num at g
  linear_combination 4*g+f

theorem four (n : ℕ) : IsSumOfGmPjPk 7 n 3 4 := by
  obtain ⟨a,b,c,f⟩ := dickson (40*n+14) (by omega) (by omega)
  push_cast at f
  have h := congrArg (Int.castRingHom (ZMod 40)) f
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast,
    show (40:ZMod 40)=0 by decide,zero_mul,zero_add,add_zero] at h
  have test : ∀ u v : ZMod 40, u^2+5*v^2=14 →
      (u.val%10=3 ∨ u.val%10=7) ∧ v.val%2=1 := by decide +kernel
  obtain ⟨ha,hb⟩ := test _ _ h.symm
  have sa : (((a:ZMod 40).val:ℕ):ℤ)=a%40 := ZMod.val_intCast a
  have sb : (((b:ZMod 40).val:ℕ):ℤ)=b%40 := ZMod.val_intCast b
  obtain ⟨z,hz⟩ := hepta (a:=a) (by omega)
  obtain ⟨x,hx⟩ := triangle (b:=b) (by omega)
  refine ⟨z,x,c.natAbs,?_⟩
  rw [polygonal_four_eq]
  zify
  simp only [sq_abs]
  omega

/-- Represent 5 times the sum of two squares by inverting
multiplication by 1+2i, up to complex conjugation. -/
theorem divide {y z : ℤ} (h : (y:ZMod 5)^2+(z:ZMod 5)^2=0) :
    ∃ b c : ℤ, y^2+z^2=5*b^2+5*c^2 := by
  have test : ∀ v w : ZMod 5, v^2+w^2=0 →
      v+2*w=0 ∨ v-2*w=0 := by decide +kernel
  obtain ⟨t,ht,he⟩ : ∃ t : ℤ, t^2=z^2 ∧ 5 ∣ y+2*t := by
    rcases test _ _ h with h|h
    · refine ⟨z,rfl,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h
    · refine ⟨-z,neg_sq _,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [mul_neg,← sub_eq_add_neg]
      exact h
  obtain ⟨b,hb⟩ := he
  refine ⟨b,t-2*b,?_⟩
  rw [←ht,show y=5*b-2*t by omega]
  ring

theorem ternary (n : ℕ) :
    ∃ a b c : ℤ, 40*(n:ℤ)+19=a^2+5*b^2+5*c^2 := by
  obtain ⟨x,y,z,h⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree (40*n+19) (by omega)
  have f : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=40*(n:ℤ)+19 := by exact_mod_cast h
  have e := congrArg (Int.castRingHom (ZMod 5)) f
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,zero_mul,zero_add] at e
  have test : ∀ u v w : ZMod 5, u^2+v^2+w^2=19 →
      v^2+w^2=0 ∨ u^2+w^2=0 ∨ u^2+v^2=0 := by decide +kernel
  rcases test _ _ _ e with a|a|a
  · obtain ⟨b,c,hbc⟩ := divide (y:=y) (z:=z) a
    exact ⟨x,b,c,by omega⟩
  · obtain ⟨b,c,hbc⟩ := divide (y:=x) (z:=z) a
    exact ⟨y,b,c,by omega⟩
  · obtain ⟨b,c,hbc⟩ := divide (y:=x) (z:=y) a
    exact ⟨z,b,c,by omega⟩

theorem parity {a b c : ℤ} {n : ℕ} (h : 40*(n:ℤ)+19=a^2+5*b^2+5*c^2) :
    (a%10=3 ∨ a%10=7) ∧ b%2=1 ∧ c%2=1 := by
  have e := congrArg (Int.castRingHom (ZMod 8)) h
  have f := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 8)=0 by decide,zero_mul,zero_add] at e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at f
  have test : ∀ u v w : ZMod 8, u^2+5*v^2+5*w^2=19 →
      u.val%2=1 ∧ v.val%2=1 ∧ w.val%2=1 := by decide +kernel
  have test' : ∀ u : ZMod 5, u^2=19 → u.val=2 ∨ u.val=3 := by decide +kernel
  have ha := test' _ f.symm
  have hh := test _ _ _ e.symm
  have sa : (((a:ZMod 8).val:ℕ):ℤ)=a%8 := ZMod.val_intCast a
  have sb : (((b:ZMod 8).val:ℕ):ℤ)=b%8 := ZMod.val_intCast b
  have sc : (((c:ZMod 8).val:ℕ):ℤ)=c%8 := ZMod.val_intCast c
  have sd : (((a:ZMod 5).val:ℕ):ℤ)=a%5 := ZMod.val_intCast a
  omega

theorem three (n : ℕ) : IsSumOfGmPjPk 7 n 3 3 := by
  obtain ⟨a,b,c,h⟩ := ternary n
  obtain ⟨ha,hb,hc⟩ := parity h
  obtain ⟨z,hz⟩ := hepta ha
  obtain ⟨x,hx⟩ := triangle hb
  obtain ⟨y,hy⟩ := triangle hc
  exact ⟨z,x,y,by omega⟩

theorem six_of_small {n : ℕ} {a b c : ℤ} (h : 40*(n:ℤ)+19=a^2+5*b^2+5*c^2)
    (hc : c%4=1) (le : c≤1) : IsSumOfGmPjPk 7 n 3 6 := by
  obtain ⟨ha,hb,_⟩ := parity h
  obtain ⟨z,hz⟩ := hepta ha
  obtain ⟨x,hx⟩ := triangle hb
  obtain ⟨y,hy⟩ := hexagon hc le
  exact ⟨z,x,y,by omega⟩

end SevenMix

/- A primitive odd seed for 120n+47. Adapted under Apache-2.0 from
proofs/OeisA287616.conjecture.R1.H1.lean
proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean
at 4d614dff6d0d852ea1a7c84b9658fae20d8c6363. We use the second
progression in the rational argument, change the local lifting data
at every prime and recheck the integral and parity transformations. -/

-- Adapted from the merged A287616 proofs. Credits include @Hashflower
-- (#99912), @sturdy4days (#5806), @jared-jasinski (#12570),
-- @OrangeHeadz (#6264) and @rgoldman73-dev (#12676).

namespace SevenMix.FortySeven

private def Seed : Prop :=
  ∀ n : ℕ, ∃ u v w : ℕ,
    15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 47 ∧ u.gcd (v.gcd w) = 1

/-
Primitive seeds for A287616 via the mate form. The two explicit integral
transfers are from Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035, Section 3.3.
The hypotheses are primitive representation by one of the two genus classes
and escape from the exceptional residue class of the mate.
-/

namespace Transfer

private def Patching : Prop :=
  ∀ n : ℕ,
    (∃ u v w : ℤ,
      15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 ∧
        Int.gcd u (Int.gcd v w) = 1) ∨
    (∃ x y z : ℤ,
      2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47 ∧
        Int.gcd x (Int.gcd y z) = 1)

private def EscapeThree : Prop :=
  ∀ (n : ℕ) (x y z : ℤ),
    2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47 →
    Int.gcd x (Int.gcd y z) = 1 →
    (3 : ℤ) ∣ y → (3 : ℤ) ∣ z →
    ∃ x' y' z' : ℤ,
      2 * x' ^ 2 - 2 * x' * y' + 8 * y' ^ 2 + 15 * z' ^ 2 = 120 * (n : ℤ) + 47 ∧
        Int.gcd x' (Int.gcd y' z') = 1 ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z')

theorem mate_not_dvd_add {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47) :
    ¬ (3 : ℤ) ∣ x + y := by
  rintro ⟨k, hk⟩
  have hnorm : 2 * (120 * (n : ℤ) + 47) =
      (x + y) ^ 2 + 3 * ((x - y) ^ 2 + 4 * y ^ 2 + 10 * z ^ 2) := by
    rw [← h]
    ring
  rw [hk] at hnorm
  have hdiv : (3 : ℤ) ∣ 2 * (120 * (n : ℤ) + 47) :=
    ⟨3 * k ^ 2 + (x - y) ^ 2 + 4 * y ^ 2 + 10 * z ^ 2, by rw [hnorm]; ring⟩
  omega

theorem primitive_of_inverse {x y z u v w : ℤ}
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hnot : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w))
    (hinverse : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ w → d ∣ 3 * x ∧ d ∣ 3 * y ∧ d ∣ 3 * z) :
    Int.gcd u (Int.gcd v w) = 1 := by
  let d := Int.gcd u (Int.gcd v w)
  have hu : (d : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have hvw : (d : ℤ) ∣ (Int.gcd v w : ℤ) := Int.gcd_dvd_right _ _
  have hv : (d : ℤ) ∣ v := dvd_trans hvw (Int.gcd_dvd_left _ _)
  have hw : (d : ℤ) ∣ w := dvd_trans hvw (Int.gcd_dvd_right _ _)
  obtain ⟨hx, hy, hz⟩ := hinverse d hu hv hw
  have hd := Int.dvd_gcd hx (Int.dvd_coe_gcd hy hz)
  rw [Int.gcd_mul_left] at hd
  change d ∣ Int.gcd (3 * x) ((3 * Int.gcd y z : ℕ) : ℤ) at hd
  rw [Int.natCast_mul] at hd
  change d ∣ Int.gcd (3 * x) (3 * (Int.gcd y z : ℤ)) at hd
  rw [Int.gcd_mul_left, hprim] at hd
  have hd3 : d ∣ 3 := by simpa using hd
  change d = 1
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with hone | hthree
  · exact hone
  · rw [hthree] at hu hv hw
    exact (hnot ⟨hu, hv, hw⟩).elim

private theorem norm_not_dvd_middle {n : ℕ} {u v w : ℤ}
    (h : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47) :
    ¬ (3 : ℤ) ∣ v := by
  rintro ⟨k, rfl⟩
  have hdiv : (3 : ℤ) ∣ 120 * (n : ℤ) + 47 :=
    ⟨5 * u ^ 2 + 15 * k ^ 2 + w ^ 2, by rw [← h]; ring⟩
  omega

private theorem transfer_first {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x + z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s - z := by omega
  let u := -s
  let v := -y + z
  let w := s - 2 * z - y
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 := by
    rw [← h, hx]
    dsimp [u, v, w]
    ring
  refine ⟨u, v, w, hnorm, primitive_of_inverse hprim
    (fun hthree => norm_not_dvd_middle hnorm hthree.2.1) ?_⟩
  have hix : 3 * x = -8 * u - v + w := by dsimp [u, v, w]; omega
  have hiy : 3 * y = -u - 2 * v - w := by dsimp [u, v, w]; omega
  have hiz : 3 * z = -u + v - w := by dsimp [u, v, w]; omega
  rintro d ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨⟨-8 * a - b + c, ?_⟩, ⟨-a - 2 * b - c, ?_⟩, ⟨-a + b - c, ?_⟩⟩
  · rw [hix, ha, hb, hc]; ring
  · rw [hiy, ha, hb, hc]; ring
  · rw [hiz, ha, hb, hc]; ring

private theorem transfer_second {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x - y - z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s + y + z := by omega
  let u := s
  let v := y - z
  let w := s + y + 2 * z
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 := by
    rw [← h, hx]
    dsimp [u, v, w]
    ring
  refine ⟨u, v, w, hnorm, primitive_of_inverse hprim
    (fun hthree => norm_not_dvd_middle hnorm hthree.2.1) ?_⟩
  have hix : 3 * x = 7 * u + v + 2 * w := by dsimp [u, v, w]; omega
  have hiy : 3 * y = w - u + 2 * v := by dsimp [u, v, w]; omega
  have hiz : 3 * z = w - u - v := by dsimp [u, v, w]; omega
  rintro d ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨⟨7 * a + b + 2 * c, ?_⟩, ⟨c - a + 2 * b, ?_⟩, ⟨c - a - b, ?_⟩⟩
  · rw [hix, ha, hb, hc]; ring
  · rw [hiy, ha, hb, hc]; ring
  · rw [hiz, ha, hb, hc]; ring

private theorem transfer_mate {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 47)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hgood : ¬ ((3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z)) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  have hxy := mate_not_dvd_add h
  have hchoice : ((3 : ℤ) ∣ x + z) ∨ ((3 : ℤ) ∣ x + -z) ∨
      ((3 : ℤ) ∣ x - y - z) ∨ ((3 : ℤ) ∣ x - y - -z) := by
    have rx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have ry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have rz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases rx with hx | hx | hx <;> rcases ry with hy | hy | hy <;>
      rcases rz with hz | hz | hz <;> omega
  have hneg : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * (-z) ^ 2 =
      120 * (n : ℤ) + 47 := by simpa only [neg_sq] using h
  have hpneg : Int.gcd x (Int.gcd y (-z)) = 1 := by simpa only [Int.gcd_neg] using hprim
  rcases hchoice with hfirst | hfirstneg | hsecond | hsecondneg
  · exact transfer_first h hprim hfirst
  · exact transfer_first hneg hpneg hfirstneg
  · exact transfer_second h hprim hsecond
  · exact transfer_second hneg hpneg hsecondneg

theorem assemble : Patching → EscapeThree → Seed := by
  intro hgenus hescape n
  have hint : ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 47 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
    rcases hgenus n with hdiag | hmate
    · exact hdiag
    · obtain ⟨x, y, z, hnorm, hprim⟩ := hmate
      by_cases hbad : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z
      · obtain ⟨x', y', z', hnorm', hprim', hgood⟩ := hescape n x y z hnorm hprim hbad.1 hbad.2
        exact transfer_mate hnorm' hprim' hgood
      · exact transfer_mate hnorm hprim hbad
  obtain ⟨u, v, w, hnorm, hprim⟩ := hint
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_, ?_⟩
  · have habs (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by simp
    have hnat : 15 * (u.natAbs : ℤ) ^ 2 + 5 * (v.natAbs : ℤ) ^ 2 +
        3 * (w.natAbs : ℤ) ^ 2 = 120 * (n : ℤ) + 47 := by
      simpa only [habs] using hnorm
    exact_mod_cast hnat
  · simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using hprim

end Transfer

-- `H1`, adapted from `proofs/OeisA287616.conjecture.R1.H1.R1.H1.lean`.
namespace LegendreLatticeArithmetic

open Matrix

private theorem square_ratio_lift (n : ℕ) (u v : ZMod n)
    (hu : IsUnit u) (h : IsSquare (u * v)) : ∃ r : ℤ, u * (r : ZMod n) ^ 2 = v := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨w, hw⟩ := h.exists_sq
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (w * (↑U⁻¹ : ZMod n))
  refine ⟨r, ?_⟩
  rw [hr]
  calc
    (↑U : ZMod n) * (w * (↑U⁻¹ : ZMod n)) ^ 2 =
      (↑U * (↑U⁻¹ : ZMod n)) * (↑U⁻¹ * w ^ 2) := by ring
    _ = v := by rw [Units.mul_inv, one_mul, ← hw, ← mul_assoc, Units.inv_mul, one_mul]

theorem congruence_matrix (a b c : ℕ)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (ha : IsSquare ((b : ZMod a) * (c : ZMod a)))
    (hb : IsSquare ((a : ZMod b) * (c : ZMod b)))
    (hc : IsSquare (-(a : ZMod c) * (b : ZMod c))) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℤ, T.det = (a : ℤ) * b * c ∧
      ∀ v : Fin 3 → ℤ, let w := T *ᵥ v
        (a : ℤ) * b * c ∣ (a : ℤ) * (w 0) ^ 2 + b * (w 1) ^ 2 - c * (w 2) ^ 2 := by
  obtain ⟨r, hr⟩ := square_ratio_lift a (b : ZMod a) (c : ZMod a)
    ((ZMod.isUnit_iff_coprime _ _).mpr hab.symm) ha
  obtain ⟨s, hs⟩ := square_ratio_lift b (a : ZMod b) (c : ZMod b)
    ((ZMod.isUnit_iff_coprime _ _).mpr hab) hb
  obtain ⟨t, ht⟩ := square_ratio_lift c (a : ZMod c) (-(b : ZMod c))
    ((ZMod.isUnit_iff_coprime _ _).mpr hac) (by simpa only [neg_mul, mul_neg] using hc)
  let U := ZMod.unitOfCoprime b hbc
  have hU : (U : ZMod c) = (b : ZMod c) := ZMod.coe_unitOfCoprime _ _
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective ((↑U⁻¹ : ZMod c) * ((t : ZMod c) * (a : ZMod c)))
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((↑U⁻¹ : ZMod c) * ((t : ZMod c) * (r : ZMod c) - (s : ZMod c)))
  have hj' : (b : ZMod c) * (j : ZMod c) = (t : ZMod c) * (a : ZMod c) := by
    rw [hj, ← hU, ← mul_assoc, Units.mul_inv, one_mul]
  have hk' : (b : ZMod c) * (k : ZMod c) = (t : ZMod c) * (r : ZMod c) - (s : ZMod c) := by
    rw [hk, ← hU, ← mul_assoc, Units.mul_inv, one_mul]
  let T : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(b : ℤ) * c, (b : ℤ) * j, s + (b : ℤ) * k;
       0, (a : ℤ), r;
       0, 0, 1]
  refine ⟨T, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [T]
    ring
  intro v
  let x := (b : ℤ) * c * v 0 + (b : ℤ) * j * v 1 + (s + (b : ℤ) * k) * v 2
  let y := (a : ℤ) * v 1 + r * v 2
  let z := v 2
  have hX : (T *ᵥ v) 0 = x := by simp [T, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hY : (T *ᵥ v) 1 = y := by simp [T, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hZ : (T *ᵥ v) 2 = z := by simp [T, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let Q := (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2
  have hA : (a : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hy : (y : ZMod a) = (r : ZMod a) * (z : ZMod a) := by
      simp [y, z]
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, zero_add, hy, mul_pow, ← mul_assoc, hr, sub_self]
  have hB : (b : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hx : (x : ZMod b) = (s : ZMod b) * (z : ZMod b) := by
      simp [x, z]
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, add_zero, hx, mul_pow, ← mul_assoc, hs, sub_self]
  have hC : (c : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hx : (x : ZMod c) = (t : ZMod c) * (y : ZMod c) := by
      simp only [x, y, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        zero_mul, zero_add, hj', hk']
      ring
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, sub_zero, hx, mul_pow, ← mul_assoc, ht]
    ring
  have hAB : IsCoprime (a : ℤ) b := by exact_mod_cast hab
  have hAC : IsCoprime (a : ℤ) c := by exact_mod_cast hac
  have hBC : IsCoprime (b : ℤ) c := by exact_mod_cast hbc
  dsimp
  rw [hX, hY, hZ]
  exact (hAC.mul_left hBC).mul_dvd (hAB.mul_dvd hA hB) hC

theorem norm_descent {a b c x y z : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = a * b * c) :
    ∃ u v : ℚ, a * u ^ 2 + b * v ^ 2 = c := by
  let D := z ^ 2 + a * b
  have hD : 0 < D := by dsimp [D]; positivity
  let u := (x * z + b * y) / D
  let v := (y * z - a * x) / D
  have hn : a * (x * z + b * y) ^ 2 + b * (y * z - a * x) ^ 2 =
      (a * x ^ 2 + b * y ^ 2) * D := by dsimp [D]; ring
  have hc : a * x ^ 2 + b * y ^ 2 = c * D := by
    dsimp [D]
    linear_combination h
  refine ⟨u, v, ?_⟩
  dsimp [u, v]
  rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hn, hc, mul_assoc, ← pow_two,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hD.ne')]

theorem box_descent {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsq : Squarefree (a * b)) (hgt : 1 < a * b)
    (x y z : ℤ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hx : x ^ 2 ≤ (b : ℤ) * c) (hy : y ^ 2 ≤ (a : ℤ) * c) (hz : z ^ 2 ≤ (a : ℤ) * b)
    (hdvd : (a : ℤ) * b * c ∣ (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2) :
    ∃ u v : ℚ, (a : ℚ) * u ^ 2 + b * v ^ 2 = c := by
  let D : ℤ := (a : ℤ) * b * c
  let Q : ℤ := (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hax : 0 ≤ (a : ℤ) * x ^ 2 := by positivity
  have hby : 0 ≤ (b : ℤ) * y ^ 2 := by positivity
  have hcz : 0 ≤ (c : ℤ) * z ^ 2 := by positivity
  have hAx : (a : ℤ) * x ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hBy : (b : ℤ) * y ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_comm (a : ℤ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hCz : (c : ℤ) * z ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_comm _ (c : ℤ)]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  obtain ⟨k, hk⟩ : D ∣ Q := hdvd
  have hlow : -D ≤ Q := by dsimp [Q]; linarith
  have hupp : Q ≤ 2 * D := by dsimp [Q]; linarith
  have hklo : -1 ≤ k := by
    by_contra h
    have hh : D * k < D * (-1) := mul_lt_mul_of_pos_left (lt_of_not_ge h) hD
    rw [← hk] at hh
    linarith
  have hkhi : k ≤ 2 := by
    by_contra h
    have hh : D * 2 < D * k := mul_lt_mul_of_pos_left (lt_of_not_ge h) hD
    rw [← hk] at hh
    linarith
  interval_cases k
  · have hcz' : (c : ℤ) * z ^ 2 = D := by dsimp [Q] at hk; linarith
    have hz' : z ^ 2 = (a : ℤ) * b := by
      apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
      simpa only [D, mul_comm (c : ℤ)] using hcz'
    have hab : z.natAbs ^ 2 = a * b := by
      have he := congrArg Int.natAbs hz'
      simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using he
    have hu : IsUnit z.natAbs := hsq z.natAbs (by rw [← hab, pow_two])
    have hunit := Nat.isUnit_iff.mp hu
    rw [hunit, one_pow] at hab
    omega
  · have hzero : (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2 = 0 := by
      simpa only [mul_zero] using hk
    have hzn : z ≠ 0 := by
      intro h
      rw [h] at hzero hcz
      have hAx' : (a : ℤ) * x ^ 2 = 0 := by nlinarith
      have hBy' : (b : ℤ) * y ^ 2 = 0 := by nlinarith
      have hx' : x = 0 := by
        have hh := (mul_eq_zero.mp hAx').resolve_left (by positivity : (a : ℤ) ≠ 0)
        simpa using hh
      have hy' : y = 0 := by
        have hh := (mul_eq_zero.mp hBy').resolve_left (by positivity : (b : ℤ) ≠ 0)
        simpa using hh
      exact hn.elim (fun h => h hx') (fun h' => h'.elim (fun h => h hy') (fun hh => hh h))
    have hq : (a : ℚ) * (x : ℚ) ^ 2 + b * (y : ℚ) ^ 2 - c * (z : ℚ) ^ 2 = 0 := by
      exact_mod_cast hzero
    refine ⟨(x : ℚ) / z, (y : ℚ) / z, ?_⟩
    field_simp
    · linarith
  · have hq : (a : ℚ) * (x : ℚ) ^ 2 + b * (y : ℚ) ^ 2 - c * (z : ℚ) ^ 2 = (a : ℚ) * b * c := by
      have he : (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2 = (a : ℤ) * b * c := by simpa [D, Q] using hk
      exact_mod_cast he
    exact norm_descent (by positivity) (by positivity) hq
  · have hax' : (a : ℤ) * x ^ 2 = D := by dsimp [Q] at hk; linarith
    have hbc : x ^ 2 = (b : ℤ) * c := by
      apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by positivity)
      simpa only [D, mul_assoc] using hax'
    have hq : (x : ℚ) ^ 2 = (b : ℚ) * c := by exact_mod_cast hbc
    refine ⟨0, (x : ℚ) / b, ?_⟩
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, div_pow, hq, pow_two]
    field_simp

end LegendreLatticeArithmetic

namespace LegendreMinkowskiBox

open Matrix MeasureTheory Set
open scoped ENNReal

theorem exists_integer_point_in_box (T : Matrix (Fin 3) (Fin 3) ℤ) (hT : T.det ≠ 0)
    (R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (hsize : |(T.det : ℝ)| ≤ ∏ i, R i) :
    ∃ v : Fin 3 → ℤ, T *ᵥ v ≠ 0 ∧ ∀ i, |((T *ᵥ v) i : ℝ)| ≤ R i := by
  classical
  let M := T.map (Int.castRingHom ℝ)
  have hdet : M.det = (T.det : ℝ) := (Int.castRingHom ℝ).map_det T |>.symm
  have hM : M.det ≠ 0 := by rw [hdet]; exact_mod_cast hT
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    M.toLinearEquiv' (Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM))
  let b := (Pi.basisFun ℝ (Fin 3)).map e
  have he (u : Fin 3 → ℝ) : e u = M *ᵥ u := rfl
  have hb : Matrix.of (b : Fin 3 → Fin 3 → ℝ) = Mᵀ := by
    ext i j
    change e ((Pi.basisFun ℝ (Fin 3)) i) j = M j i
    rw [he, Pi.basisFun_apply]
    change (M *ᵥ Pi.single i 1) j = M j i
    rw [Matrix.mulVec_single_one]
    rfl
  let L := Submodule.span ℤ (Set.range b)
  let B : Set (Fin 3 → ℝ) := Set.Icc (-R) R
  have hsym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hconv : Convex ℝ B := convex_Icc _ _
  have hcompact : IsCompact B := isCompact_Icc
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ)
      ≤ volume B := by
    rw [ZSpan.volume_fundamentalDomain, hb, Matrix.det_transpose, hdet]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change ENNReal.ofReal |(T.det : ℝ)| * (2 : ℝ≥0∞) ^ 3 ≤ volume (Set.Icc (-R) R)
    rw [Real.volume_Icc_pi]
    simp only [Fin.prod_univ_three, Pi.neg_apply, sub_neg_eq_add, ← two_mul]
    have r0 : 0 ≤ 2 * R 0 := mul_nonneg (by norm_num) (hR 0)
    have r1 : 0 ≤ 2 * R 1 := mul_nonneg (by norm_num) (hR 1)
    rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul (mul_nonneg r0 r1)]
    have hprod : |(T.det : ℝ)| ≤ R 0 * R 1 * R 2 := by
      simpa only [Fin.prod_univ_three, mul_assoc] using hsize
    rw [show (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal (2 ^ 3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    apply Function.Injective.countable (f :=
      fun (x : (Submodule.span ℤ (Set.range b)).toAddSubgroup) (i : Fin 3) =>
        ⌊b.repr (x : Fin 3 → ℝ) i⌋)
    intro x y hxy
    apply Subtype.ext
    have hx' := ZSpan.floor_eq_self_of_mem b (x : Fin 3 → ℝ) x.property
    have hy' := ZSpan.floor_eq_self_of_mem b (y : Fin 3 → ℝ) y.property
    rw [← hx', ← hy']
    apply b.ext_elem
    intro i
    rw [ZSpan.repr_floor_apply, ZSpan.repr_floor_apply]
    exact congrArg (fun n : ℤ => (n : ℝ)) (congrFun hxy i)
  obtain ⟨x, hx, hxB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsym hconv hcompact hvol
  have hxL : (x : Fin 3 → ℝ) ∈ L := x.property
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice ((b.mem_span_iff_repr_mem ℤ _).mp hxL)
  have hr : e (fun i => (v i : ℝ)) = (x : Fin 3 → ℝ) := by
    apply b.ext_elem
    intro i
    change b.repr (e (fun i => (v i : ℝ))) i = _
    rw [Module.Basis.map_repr]
    simpa [b] using hv i
  have hcast : (fun i => ((T *ᵥ v) i : ℝ)) = (x : Fin 3 → ℝ) := by
    funext i
    rw [he] at hr
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) T v i).trans (congrFun hr i)
  refine ⟨v, ?_, fun i => ?_⟩
  · intro hz
    apply hx
    apply Subtype.coe_injective
    rw [hz] at hcast
    exact hcast.symm.trans (by funext i; simp)
  · rw [congrFun hcast i]
    exact abs_le.mpr ⟨hxB.1 i, hxB.2 i⟩

end LegendreMinkowskiBox

namespace LegendreMinkowskiAssembly

open Matrix LegendreLatticeArithmetic LegendreMinkowskiBox

theorem binary_representation_of_residues {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hsq : Squarefree (a * b)) (hgt : 1 < a * b)
    (h1 : IsSquare ((b : ZMod a) * (c : ZMod a)))
    (h2 : IsSquare ((a : ZMod b) * (c : ZMod b)))
    (h3 : IsSquare (-(a : ZMod c) * (b : ZMod c))) :
    ∃ u v : ℚ, (a : ℚ) * u ^ 2 + b * v ^ 2 = c := by
  obtain ⟨T, hT, hl⟩ := congruence_matrix a b c hab hac hbc h1 h2 h3
  let R : Fin 3 → ℝ := ![Real.sqrt ((b : ℝ) * c), Real.sqrt ((a : ℝ) * c), Real.sqrt ((a : ℝ) * b)]
  have hR (i : Fin 3) : 0 ≤ R i := by
    fin_cases i <;> apply Real.sqrt_nonneg
  have hp0 : R 0 ^ 2 = (b : ℝ) * c := Real.sq_sqrt (by positivity)
  have hp1 : R 1 ^ 2 = (a : ℝ) * c := Real.sq_sqrt (by positivity)
  have hp2 : R 2 ^ 2 = (a : ℝ) * b := Real.sq_sqrt (by positivity)
  have hT' : (T.det : ℝ) = (a : ℝ) * b * c := by exact_mod_cast hT
  have hsize : |(T.det : ℝ)| ≤ ∏ i, R i := by
    rw [hT', abs_of_nonneg (by positivity), Fin.prod_univ_three]
    apply ((sq_eq_sq₀ (mul_nonneg (mul_nonneg (hR 0) (hR 1)) (hR 2))
      (by positivity : 0 ≤ (a : ℝ) * b * c))).mp ?_ |>.ge
    rw [mul_pow, mul_pow, hp0, hp1, hp2]
    ring
  obtain ⟨v, hv, hw⟩ := exists_integer_point_in_box T (by rw [hT]; positivity) R hR hsize
  let w := T *ᵥ v
  have hn : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hs (i : Fin 3) : (w i : ℝ) ^ 2 ≤ R i ^ 2 := by
    rw [← sq_abs ((w i : ℝ))]
    exact (sq_le_sq₀ (abs_nonneg _) (hR i)).mpr (hw i)
  have h0 : (w 0) ^ 2 ≤ (b : ℤ) * c := by have h := hs 0; rw [hp0] at h; exact_mod_cast h
  have h1' : (w 1) ^ 2 ≤ (a : ℤ) * c := by have h := hs 1; rw [hp1] at h; exact_mod_cast h
  have h2' : (w 2) ^ 2 ≤ (a : ℤ) * b := by have h := hs 2; rw [hp2] at h; exact_mod_cast h
  exact box_descent ha hb hc hsq hgt (w 0) (w 1) (w 2) hn h0 h1' h2' (hl v)

end LegendreMinkowskiAssembly

namespace A287616RationalPrimes

open scoped NumberTheorySymbols

theorem square_cast_of_coprime {a b n : ℕ} (hab : a.Coprime b)
    (ha : IsSquare (n : ZMod a)) (hb : IsSquare (n : ZMod b)) :
    IsSquare (n : ZMod (a * b)) := by
  obtain ⟨x, hx⟩ := ha.exists_sq
  obtain ⟨y, hy⟩ := hb.exists_sq
  let f := ZMod.chineseRemainder hab
  refine (isSquare_iff_exists_sq _).mpr ⟨f.symm (x, y), f.injective ?_⟩
  rw [map_pow, RingEquiv.apply_symm_apply, map_natCast]
  exact Prod.ext hx hy

theorem prime_with_required_residue {m : ℕ} (hm : 0 < m)
    (hm12 : (12 : ℕ).Coprime m) (hm15 : (15 : ℕ).Coprime m) :
    ∃ p : ℕ, max 5 m < p ∧ p.Prime ∧ p % 12 = 1 ∧ (p : ZMod m) = -15 := by
  let : NeZero m := ⟨hm.ne'⟩
  let r := (-15 : ZMod m).val
  have hr : (r : ZMod m) = -15 := ZMod.natCast_zmod_val _
  let s := Nat.chineseRemainder hm12 1 r
  have hs12 : ((s : ℕ) : ZMod 12) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.1
  have hsm : ((s : ℕ) : ZMod m) = -15 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.2).trans hr
  have hs12' : (s : ℕ).Coprime 12 := (ZMod.isUnit_iff_coprime _ _).mp (hs12 ▸ isUnit_one)
  have h15 : IsUnit (-(15 : ZMod m)) := ((ZMod.isUnit_iff_coprime 15 m).mpr hm15).neg
  have hsm' : (s : ℕ).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hsm ▸ h15)
  obtain ⟨p, hp, hprime, hps⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 5 m) (q := 12 * m) (a := s)
      (by positivity) (hs12'.mul_right hsm')
  have hps' := (Nat.modEq_and_modEq_iff_modEq_mul hm12).mpr hps
  refine ⟨p, hp, hprime, ?_, ?_⟩
  · have hh := hps'.1.trans s.property.1
    exact hh
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hps'.2).trans hsm

theorem jacobi_neg_fifteen_of_progression (m : ℕ) (hm : m % 60 = 23 ∨ m % 60 = 47) :
    J((-15 : ℤ) | m) = 1 := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-15) hodd]
  change J((-15 : ℤ) | m % 60) = 1
  rcases hm with hm | hm <;> rw [hm] <;> norm_num

theorem residue_three_mul_at_auxiliary_prime {p m : ℕ} [Fact p.Prime]
    (hm : m % 60 = 23 ∨ m % 60 = 47) (hp : p % 12 = 1) (hpm : (p : ZMod m) = -15) :
    IsSquare ((3 : ZMod p) * (m : ZMod p)) := by
  have hoddm : Odd m := Nat.odd_iff.mpr (by omega)
  have hoddp : Odd p := Nat.odd_iff.mpr (by omega)
  have hp4 : p % 4 = 1 := by omega
  have h3 : J((3 : ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right 3 hoddp]
    change J((3 : ℤ) | p % 12) = 1
    rw [hp]
    norm_num
  have hmod : ((p : ℤ) : ZMod m) = ((-15 : ℤ) : ZMod m) := by simpa using hpm
  have hx : (p : ℤ) % (m : ℤ) = -15 % (m : ℤ) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp hmod
  have hmp : J((m : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hoddm hp4, jacobiSym.mod_left' hx]
    exact jacobi_neg_fifteen_of_progression m hm
  have h3m : J(3 * (m : ℤ) | p) = 1 := by rw [jacobiSym.mul_left, h3, hmp, mul_one]
  simpa using ZMod.isSquare_of_jacobiSym_eq_one h3m

theorem residue_neg_three_at_auxiliary_prime {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 1) : IsSquare (-(3 : ZMod p)) := by
  have hoddp : Odd p := Nat.odd_iff.mpr (by omega)
  have hf : J((-3 : ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right (-3) hoddp]
    change J((-3 : ℤ) | p % 12) = 1
    rw [hp]
    norm_num
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hf

end A287616RationalPrimes

namespace A287616RationalProgression

open LegendreMinkowskiAssembly A287616RationalPrimes

private theorem residue_coprime (m n : ℕ) (h : (m % n).Coprime n) : n.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_rec]
  exact h

theorem rational_rep_arithmetic_progression (m : ℕ) (hm : 0 < m)
    (hm60 : m % 60 = 23 ∨ m % 60 = 47) :
    ∃ a b c : ℚ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℚ) := by
  have hm12 : (12 : ℕ).Coprime m := residue_coprime m 12 (by
    rw [show m % 12 = 11 by omega]; decide)
  have hm15 : (15 : ℕ).Coprime m := residue_coprime m 15 (by
    have he : m % 15 = 8 ∨ m % 15 = 2 := by omega
    rcases he with h | h <;> rw [h] <;> decide)
  obtain ⟨p, hp, hprime, hp12, hpm⟩ := prime_with_required_residue hm hm12 hm15
  let : Fact p.Prime := ⟨hprime⟩
  have hp3 : (3 : ℕ).Coprime p := residue_coprime p 3 (by rw [show p % 3 = 1 by omega]; decide)
  have hp5 : (5 : ℕ).Coprime p := by
    apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left 5 m) hp)) (Nat.le_of_dvd (by decide) hh)
  have hmp : p.Coprime m := by
    apply hprime.coprime_iff_not_dvd.mpr
    intro hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right 5 m) hp)) (Nat.le_of_dvd hm hh)
  have hm3 : (3 : ℕ).Coprime m := residue_coprime m 3 (by rw [show m % 3 = 2 by omega]; decide)
  have hm5 : (5 : ℕ).Coprime m := residue_coprime m 5 (by
    have he : m % 5 = 3 ∨ m % 5 = 2 := by omega
    rcases he with h | h <;> rw [h] <;> decide)
  have cp3 : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    change p % 3 = 1
    omega)
  have cm3 : (m : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    change m % 3 = 2
    omega)
  obtain ⟨x, y, hxy⟩ := binary_representation_of_residues
    (a := 1) (b := 3) (c := p) (by decide) (by decide) hprime.pos
    (by decide) (Nat.coprime_one_left p) hp3 (by simpa using Nat.prime_three.squarefree) (by decide)
    (by exact ⟨0, Subsingleton.elim _ _⟩)
    (by rw [cp3, Nat.cast_one, one_mul]; exact IsSquare.one)
    (by simpa using residue_neg_three_at_auxiliary_prime hp12)
  have hsa : IsSquare (((5 * p : ℕ) : ZMod 3) * (m : ZMod 3)) := by
    rw [Nat.cast_mul, cp3, cm3, mul_one]
    exact ⟨1, by decide⟩
  have hsb5 : IsSquare (((3 * m : ℕ) : ZMod 5)) := by
    rw [Nat.cast_mul]
    have h : (m : ZMod 5) = 2 ∨ (m : ZMod 5) = 3 := by
      have hr : m % 5 = 2 ∨ m % 5 = 3 := by omega
      exact hr.elim (fun h => Or.inl ((ZMod.natCast_eq_natCast_iff m 2 5).mpr h))
        (fun h => Or.inr ((ZMod.natCast_eq_natCast_iff m 3 5).mpr h))
    rcases h with hh | hh
    · rw [hh]
      exact ⟨1, by decide⟩
    · rw [hh]
      exact ⟨2, by decide⟩
  have hsbp : IsSquare (((3 * m : ℕ) : ZMod p)) := by
    rw [Nat.cast_mul]
    exact residue_three_mul_at_auxiliary_prime hm60 hp12 hpm
  have hsb : IsSquare ((3 : ZMod (5 * p)) * (m : ZMod (5 * p))) := by
    change IsSquare (((3 : ℕ) : ZMod (5 * p)) * (m : ZMod (5 * p)))
    rw [← Nat.cast_mul]
    exact square_cast_of_coprime hp5 hsb5 hsbp
  have hsc : IsSquare (-(3 : ZMod m) * ((5 * p : ℕ) : ZMod m)) := by
    rw [Nat.cast_mul, hpm]
    exact ⟨-15, by ring⟩
  have hs5p : Squarefree (5 * p) :=
    (Nat.squarefree_mul hp5).mpr ⟨Nat.prime_five.squarefree, hprime.squarefree⟩
  have hcop : (3 : ℕ).Coprime (5 * p) := (by decide : Nat.Coprime 3 5).mul_right hp3
  have hsq3 : Squarefree (3 * (5 * p)) :=
    (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_three.squarefree, hs5p⟩
  have hlt : 1 < 3 * (5 * p) := by nlinarith [hprime.pos]
  obtain ⟨c, t, hct⟩ := binary_representation_of_residues
    (a := 3) (b := 5 * p) (c := m) (by decide) (Nat.mul_pos (by decide) hprime.pos) hm
    hcop hm3 (hm5.mul_left hmp) hsq3 hlt hsa hsb hsc
  push_cast at hct hxy
  refine ⟨y * t, x * t, c, ?_⟩
  linear_combination 5 * t ^ 2 * hxy + hct

theorem rational_rep_120n_add_47 (n : ℕ) :
    ∃ a b c : ℚ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 47 := by
  obtain ⟨a, b, c, h⟩ := rational_rep_arithmetic_progression (120 * n + 47)
    (by omega) (Or.inr (by omega))
  exact ⟨a, b, c, by exact_mod_cast h⟩

end A287616RationalProgression

namespace FiniteLatticePatching

open Finset

theorem exists_vector_with_residues {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : Pairwise fun i j => (q i).Coprime (q j)) (v : (i : ι) → ι' → ZMod (q i)) :
    ∃ w : ι' → ℤ, ∀ i j, (w j : ZMod (q i)) = v i j := by
  classical
  let M (i : ι) := ∏ k ∈ univ.erase i, q k
  have hC (i : ι) : (M i).Coprime (q i) := by
    exact Nat.Coprime.prod_left fun k hk => hq (ne_of_mem_erase hk)
  let u (i : ι) : (ZMod (q i))ˣ := ZMod.unitOfCoprime (M i) (hC i)
  let w (i : ι) (j : ι') : ℤ := (M i : ℤ) * ZMod.cast ((↑((u i)⁻¹) : ZMod (q i)) * v i j)
  have hd (i j) : (w i j : ZMod (q i)) = v i j := by
    simp only [w, Int.cast_mul, Int.cast_natCast, ZMod.intCast_zmod_cast]
    rw [← ZMod.coe_unitOfCoprime (M i) (hC i), ← mul_assoc, ← Units.val_mul]
    change (↑(u i * (u i)⁻¹) : ZMod (q i)) * v i j = _
    simp
  have hoff (i k : ι) (j : ι') (hki : k ≠ i) : (w k j : ZMod (q i)) = 0 := by
    have hdiv : q i ∣ M k := dvd_prod_of_mem q (mem_erase.mpr ⟨hki.symm, mem_univ i⟩)
    simp only [w, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_mul]
  refine ⟨fun j => ∑ i, w i j, ?_⟩
  intro i j
  change (Int.castRingHom (ZMod (q i))) (∑ k, w k j) = v i j
  rw [map_sum, sum_eq_single i]
  · exact hd i j
  · intro k _ hn
    exact hoff i k j hn
  · simp

theorem local_subgroup_projection {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : Pairwise fun i j => (q i).Coprime (q j))
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) (v : ι' → ZMod (q i))
    (hv : v ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, (w j : ZMod (q i)) = v j := by
  classical
  let a (k : ι) : L k := if h : i = k then h ▸ ⟨v,hv⟩ else 0
  obtain ⟨w,hw⟩ := exists_vector_with_residues q hq fun k => (a k).val
  refine ⟨w, fun k => ?_, fun j => ?_⟩
  · have h : (fun j => (w j : ZMod (q k))) = (a k).val := funext (hw k)
    rw [h]
    exact (a k).property
  · simpa [a] using hw i j

theorem local_subgroup_high_precision {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) {r : ℕ}
    (hdiv : q i ∣ r) (hcop : ∀ k, k ≠ i → (q k).Coprime r) (v : ι' → ZMod r)
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (v j)) ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, (w j : ZMod r) = v j := by
  classical
  let m := ∏ k ∈ univ.erase i, q k
  have hc : m.Coprime r := Nat.Coprime.prod_left fun k hk => hcop k (ne_of_mem_erase hk)
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime m hc
  let w (j : ι') : ℤ := (m : ℤ) * ZMod.cast ((↑u⁻¹ : ZMod r) * v j)
  have hh (j : ι') : (w j : ZMod r) = v j := by
    simp only [w, Int.cast_mul, Int.cast_natCast, ZMod.intCast_zmod_cast]
    rw [← ZMod.coe_unitOfCoprime m hc, ← mul_assoc, ← Units.val_mul]
    change (↑(u * u⁻¹) : ZMod r) * v j = _
    simp
  refine ⟨w, ?_, hh⟩
  intro k
  by_cases he : k = i
  · subst k
    have heq (j : ι') : (w j : ZMod (q i)) = ZMod.castHom hdiv (ZMod (q i)) (v j) := by
      rw [← hh j, map_intCast]
    rwa [funext heq]
  · have hk : q k ∣ m := dvd_prod_of_mem q (mem_erase.mpr ⟨he, mem_univ k⟩)
    have hz : (fun j => (w j : ZMod (q k))) = 0 := by
      funext j
      simp only [w, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hk,
        zero_mul, Pi.zero_apply]
    rw [hz]
    exact (L k).zero_mem

theorem local_subgroup_padic_approximation {ι ι' : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) (k : ℕ)
    (hdiv : q i ∣ p ^ k) (hcop : ∀ j, j ≠ i → (q j).Coprime (p ^ k)) (v : ι' → ℤ_[p])
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow k (v j))) ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, ‖(w j : ℤ_[p]) - v j‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
  obtain ⟨w, hw, hres⟩ := local_subgroup_high_precision q L i hdiv hcop
    (fun j => PadicInt.toZModPow k (v j)) hv
  refine ⟨w, hw, fun j => ?_⟩
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_intCast, hres j, sub_self]

theorem local_subgroup_padic_closure {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p)
    (v : ι' → ℤ_[p])
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i) :
    v ∈ closure {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
      (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  let k := max d n
  have hdk : d ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  have hpk : q i ∣ p ^ k := hdiv.trans (pow_dvd_pow p hdk)
  have hcast (j : ι') :
      ZMod.castHom hpk (ZMod (q i)) (PadicInt.toZModPow k (v j)) =
      ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j)) := by
    have hcomp : (ZMod.castHom hdiv (ZMod (q i))).comp
        (ZMod.castHom (pow_dvd_pow p hdk) (ZMod (p ^ d))) =
        ZMod.castHom hpk (ZMod (q i)) := Subsingleton.elim _ _
    rw [← hcomp, RingHom.comp_apply]
    congr 1
    exact PadicInt.cast_toZModPow d k hdk (v j)
  obtain ⟨w,hw,hnorm⟩ := local_subgroup_padic_approximation q L i k hpk
    (fun j hj => (hcop j hj).pow_right k) v (by simpa only [hcast] using hv)
  let b (j : ι') : ℤ_[p] := w j
  refine ⟨b, ⟨w, fun _ => rfl, hw⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hbound : ‖b - v‖ ≤ (p : ℝ) ^ (-k : ℤ) :=
    (pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)).mpr hnorm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hpower : (p : ℝ) ^ (-k : ℤ) ≤ (p : ℝ) ^ (-n : ℤ) :=
    zpow_le_zpow_right₀ hp' (by exact_mod_cast (neg_le_neg (Int.ofNat_le.mpr hnk)))
  exact hbound.trans_lt (hpower.trans_lt hn)

theorem local_subgroup_padic_closure_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p)
    (v : ι' → ℤ_[p]) :
    v ∈ closure {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
      (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} ↔
    (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i := by
  constructor
  · intro hc
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).pos
    obtain ⟨b, ⟨w, hbw, hw⟩, hb⟩ := Metric.mem_closure_iff.mp hc _ (zpow_pos hp _)
    rw [dist_eq_norm] at hb
    have hval (j : ι') : (w j : ZMod (q i)) =
        ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j)) := by
      have hcoord : ‖v j - b j‖ ≤ (p : ℝ) ^ (-d : ℤ) :=
        (pi_norm_le_iff_of_nonneg (zpow_nonneg hp.le _)).mp hb.le j
      have hzero := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hcoord
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, hbw j,
        map_intCast] at hzero
      rw [hzero, map_intCast]
    rw [← funext hval]
    exact hw i
  · exact local_subgroup_padic_closure q L i d hdiv hcop v

private def patchSubmodule {ι ι' : Type*} (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) : Submodule ℤ (ι' → ℤ) where
  carrier := {w | ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k}
  zero_mem' := by
    intro k
    have he : (fun j : ι' => ((0 : ι' → ℤ) j : ZMod (q k))) = 0 := by
      ext j
      exact Int.cast_zero
    rw [he]
    exact (L k).zero_mem
  add_mem' := by
    intro a b ha hb k
    have he : (fun j => ((a + b) j : ZMod (q k))) =
        (fun j => (a j : ZMod (q k))) + (fun j => (b j : ZMod (q k))) := by
      ext j
      exact Int.cast_add _ _
    rw [he]
    exact (L k).add_mem (ha k) (hb k)
  smul_mem' := by
    intro a b hb k
    have he : (fun j => ((a • b) j : ZMod (q k))) =
        a • (fun j => (b j : ZMod (q k))) := by
      ext j
      simp [zsmul_eq_mul]
    rw [he]
    exact (L k).zsmul_mem (hb k) a

theorem product_smul_mem_patch {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (w : ι' → ℤ) :
    ((∏ i, q i : ℕ) : ℤ) • w ∈ patchSubmodule q L := by
  classical
  intro k
  have hq : q k ∣ ∏ i, q i := Finset.dvd_prod_of_mem q (Finset.mem_univ k)
  have hz : ((∏ i, q i : ℕ) : ZMod (q k)) = 0 := by
    obtain ⟨b, hb⟩ := hq
    rw [hb, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he : (fun j => (((((∏ i, q i : ℕ) : ℤ) • w) j : ℤ) : ZMod (q k))) = 0 := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, hz, zero_mul, Pi.zero_apply]
  rw [he]
  exact (L k).zero_mem

theorem dense_patch_at_coprime_prime {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (hq : Pairwise fun i j => (q i).Coprime (q j))
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (hpq : ∀ i, (q i).Coprime p) :
    DenseRange (fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) := by
  classical
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let r : Option ι → ℕ
    | none => p ^ k
    | some i => q i
  have hr : Pairwise fun i j => (r i).Coprime (r j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact ((hpq j).pow_right k).symm
    | some i =>
      cases j with
      | none => exact (hpq i).pow_right k
      | some j => exact hq (fun h => hij (congrArg some h))
  let a : (i : Option ι) → ι' → ZMod (r i)
    | none => fun j => PadicInt.toZModPow k (v j)
    | some _ => 0
  obtain ⟨w, hw⟩ := exists_vector_with_residues r hr a
  have hw₀ : w ∈ patchSubmodule q L := by
    intro i
    have hh : (fun j => (w j : ZMod (q i))) = 0 := funext (hw (some i))
    rw [hh]
    exact (L i).zero_mem
  let b (j : ι') : ℤ_[p] := w j
  refine ⟨b, ⟨⟨w, hw₀⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hnorm (j : ι') : ‖b j - v j‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    have hj : (w j : ZMod (p ^ k)) = PadicInt.toZModPow k (v j) := hw none j
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub]
    change PadicInt.toZModPow k (w j) - PadicInt.toZModPow k (v j) = 0
    rw [map_intCast, hj, sub_self]
  exact ((pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)).mpr hnorm).trans_lt hk

theorem closure_patch_at_index {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p) :
    closure (Set.range fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) =
      {v | (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i} := by
  have he : (Set.range fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) =
      {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
        (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, fun _ => rfl, w.property⟩
    · rintro ⟨w, hw, hL⟩
      exact ⟨⟨w, hL⟩, (funext hw).symm⟩
  rw [he]
  ext v
  exact local_subgroup_padic_closure_iff q L i d hdiv hcop v

end FiniteLatticePatching

namespace PadicLatticeResidues

private noncomputable def coordinateReduction {n : Type*} {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (n → ℤ_[p]) →+ (n → ZMod (p ^ k)) where
  toFun v i := PadicInt.toZModPow k (v i)
  map_zero' := by ext i; exact map_zero (PadicInt.toZModPow k)
  map_add' x y := by ext i; exact map_add (PadicInt.toZModPow k) _ _

theorem mem_iff_residue_mem_image {n : Type*} {p : ℕ} [Fact p.Prime] (k : ℕ)
    (S : AddSubgroup (n → ℤ_[p]))
    (hS : ∀ w : n → ℤ_[p], (p : ℤ_[p]) ^ k • w ∈ S) (v : n → ℤ_[p]) :
    v ∈ S ↔ coordinateReduction k v ∈ S.map (coordinateReduction k) := by
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, huv⟩
    have hdvd (i : n) : (p : ℤ_[p]) ^ k ∣ (v - u) i := by
      have h := congrFun huv i
      change PadicInt.toZModPow k (u i) = PadicInt.toZModPow k (v i) at h
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      change PadicInt.toZModPow k (v i - u i) = 0
      rw [map_sub, h, sub_self]
    choose z hz using hdvd
    have heq : v - u = (p : ℤ_[p]) ^ k • z := funext hz
    have hsub : v - u ∈ S := heq.symm ▸ hS z
    simpa using S.add_mem hsub hu

end PadicLatticeResidues

namespace IntegralLatticeBasis

open Matrix

theorem exists_matrix_basis {d : ℕ} (S : Submodule ℤ (Fin d → ℤ))
    (q : ℤ) (hq : q ≠ 0) (hS : ∀ v : Fin d → ℤ, q • v ∈ S) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v, v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v) ∧
      ∃ C : Matrix (Fin d) (Fin d) ℤ, B * C = q • 1 := by
  classical
  let ιq : (Fin d → ℤ) →ₗ[ℤ] S :=
    (q • LinearMap.id).codRestrict S hS
  have hi : Function.Injective ιq := by
    intro x y h
    funext i
    apply mul_left_cancel₀ hq
    exact congrArg (fun v : S => (v : Fin d → ℤ) i) h
  have hle : Module.finrank ℤ (Fin d → ℤ) ≤ Module.finrank ℤ S :=
    LinearMap.finrank_le_finrank_of_injective hi
  have hrank : Module.finrank ℤ S = Module.finrank ℤ (Fin d → ℤ) :=
    le_antisymm (Submodule.finrank_le S) hle
  let b : Module.Basis (Fin d) ℤ S :=
    S.smithNormalFormBotBasis (Pi.basisFun ℤ (Fin d)) hrank
  let B : Matrix (Fin d) (Fin d) ℤ := fun i j => (b j : Fin d → ℤ) i
  have hmul (z : Fin d → ℤ) : B *ᵥ z = ((∑ j, z j • b j : S) : Fin d → ℤ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hrange (v : Fin d → ℤ) : v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v := by
    constructor
    · intro hv
      refine ⟨fun j => b.repr ⟨v, hv⟩ j, ?_⟩
      rw [hmul, b.sum_repr]
    · rintro ⟨z, rfl⟩
      rw [hmul]
      exact (∑ j, z j • b j : S).property
  have hex (j : Fin d) : ∃ z : Fin d → ℤ, B *ᵥ z = q • Pi.single j 1 :=
    (hrange _).mp (hS _)
  choose z hz using hex
  let C : Matrix (Fin d) (Fin d) ℤ := fun i j => z j i
  have hBC : B * C = q • 1 := by
    ext i j
    have h := congrFun (hz j) i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, B, C, Pi.single_apply,
      Matrix.one_apply] using h
  have hdet := congrArg Matrix.det hBC
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  refine ⟨B, ?_, hrange, C, hBC⟩
  intro h
  rw [h, zero_mul] at hdet
  exact pow_ne_zero _ hq hdet.symm

theorem lift_general_linear {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A : Matrix.GeneralLinearGroup n K)
    (hA : ∀ i j, (A : Matrix n n K) i j ∈ S)
    (hAi : ∀ i j, ((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j ∈ S) :
    ∃ U : Matrix.GeneralLinearGroup n S, (U : Matrix n n S).map S.subtype = A := by
  let B : Matrix n n S := fun i j => ⟨(A : Matrix n n K) i j, hA i j⟩
  let C : Matrix n n S := fun i j =>
    ⟨((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j, hAi i j⟩
  have hB : B.map S.subtype = (A : Matrix n n K) := rfl
  have hC : C.map S.subtype = ((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) := rfl
  have hBC : B * C = 1 := by
    apply Matrix.map_injective (f := S.subtype) Subtype.coe_injective
    change (B * C).map S.subtype = (1 : Matrix n n S).map S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hB, hC]
    exact A.val_inv
  have hCB : C * B = 1 := by
    apply Matrix.map_injective (f := S.subtype) Subtype.coe_injective
    change (C * B).map S.subtype = (1 : Matrix n n S).map S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hB, hC]
    exact A.inv_val
  exact ⟨⟨B, C, hBC, hCB⟩, hB⟩

private def latticeRange {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A : Matrix.GeneralLinearGroup n K) : Set (n → K) :=
  Set.range fun w : n → S => (A : Matrix n n K) *ᵥ (S.subtype ∘ w)

theorem quotient_of_equal_lattices {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A B : Matrix.GeneralLinearGroup n K)
    (hab : latticeRange S A = latticeRange S B) :
    ∃ U : Matrix.GeneralLinearGroup n S, (U : Matrix n n S).map S.subtype =
      ((B⁻¹ * A : Matrix.GeneralLinearGroup n K) : Matrix n n K) := by
  have hcols (P Q : Matrix.GeneralLinearGroup n K)
      (hPQ : latticeRange S P ⊆ latticeRange S Q) :
      ∀ i j, ((Q⁻¹ * P : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j ∈ S := by
    intro i j
    have he : S.subtype ∘ (Pi.single j 1 : n → S) = (Pi.single j 1 : n → K) := by
      ext k
      by_cases hj : k = j <;> simp [hj]
    have hp : (P : Matrix n n K) *ᵥ (Pi.single j 1 : n → K) ∈ latticeRange S P := by
      refine ⟨Pi.single j 1, ?_⟩
      change (P : Matrix n n K) *ᵥ (S.subtype ∘ (Pi.single j 1 : n → S)) = _
      rw [he]
    obtain ⟨w, hw⟩ := hPQ hp
    change (Q : Matrix n n K) *ᵥ (S.subtype ∘ w) =
      (P : Matrix n n K) *ᵥ (Pi.single j 1 : n → K) at hw
    have hh := congrArg (fun z => ((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *ᵥ z) hw
    simp only [Matrix.mulVec_mulVec] at hh
    have hIQ : ((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
        (Q : Matrix n n K) = 1 := Q.inv_val
    rw [hIQ, Matrix.one_mulVec] at hh
    have hi := congrFun hh i
    rw [Matrix.mulVec_single_one] at hi
    change S.subtype (w i) =
      (((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * (P : Matrix n n K)) i j at hi
    change ((((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
      (P : Matrix n n K)) i j) ∈ S
    rw [← hi]
    exact (w i).property
  apply lift_general_linear S (B⁻¹ * A) (hcols A B hab.le)
  rw [_root_.mul_inv_rev, inv_inv]
  exact hcols B A hab.ge

theorem closed_latticeRange {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (S : Subring K) (hS : IsClosed (S : Set K)) (A : Matrix.GeneralLinearGroup n K) :
    IsClosed (latticeRange S A) := by
  let Ai : Matrix n n K := (↑(A⁻¹ : Matrix.GeneralLinearGroup n K))
  have hAiA : Ai * (A : Matrix n n K) = 1 := A.inv_val
  have hAAi : (A : Matrix n n K) * Ai = 1 := A.val_inv
  have he : latticeRange S A = {x | ∀ i, (Ai *ᵥ x) i ∈ S} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      change ∀ i, (Ai *ᵥ ((A : Matrix n n K) *ᵥ (S.subtype ∘ w))) i ∈ S
      rw [Matrix.mulVec_mulVec, hAiA, Matrix.one_mulVec]
      exact fun i => (w i).property
    · intro hx
      refine ⟨fun i => ⟨(Ai *ᵥ x) i, hx i⟩, ?_⟩
      change (A : Matrix n n K) *ᵥ (Ai *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hAAi, Matrix.one_mulVec]
  rw [he, show {x | ∀ i, (Ai *ᵥ x) i ∈ S} =
    ⋂ i, {x | (Ai *ᵥ x) i ∈ S} by ext x; simp]
  apply isClosed_iInter
  intro i
  apply hS.preimage
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem padic_latticeRange_eq_closure {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    closure (Set.range fun w : n → ℤ =>
      (A : Matrix n n ℚ_[p]) *ᵥ (fun i => (w i : ℚ_[p]))) =
      latticeRange (PadicInt.subring p) A := by
  let f (w : n → ℤ_[p]) := (A : Matrix n n ℚ_[p]) *ᵥ (PadicInt.Coe.ringHom ∘ w)
  let g (w : n → ℤ) : n → ℤ_[p] := fun i => w i
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f, Matrix.mulVec, dotProduct, Function.comp_apply]
    have hc : Continuous (PadicInt.Coe.ringHom : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
    fun_prop
  have hg : DenseRange g := DenseRange.piMap (fun _ => PadicInt.denseRange_intCast)
  have hr : Set.range f = latticeRange (PadicInt.subring p) A := rfl
  have hc : IsClosed (Set.range f) := by
    rw [hr]
    apply closed_latticeRange
    exact isClosed_le continuous_norm continuous_const
  change closure (Set.range (f ∘ g)) = latticeRange (PadicInt.subring p) A
  rw [← hr, Set.range_comp]
  exact le_antisymm (closure_minimal (Set.image_subset_range f _) hc)
    (hf.range_subset_closure_image_dense hg)

theorem global_basis_with_local_changes {d : ℕ} (S : Submodule ℤ (Fin d → ℤ))
    (q : ℤ) (hq : q ≠ 0) (hS : ∀ v : Fin d → ℤ, q • v ∈ S)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hA : ∀ (p : ℕ) [_hp : Fact p.Prime],
      closure (Set.range fun w : S => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) =
        latticeRange (PadicInt.subring p) (A p)) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v, v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v) ∧
      (∀ (p : ℕ) [_hp : Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
            (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom) := by
  obtain ⟨B, hdet, hB, _⟩ := exists_matrix_basis S q hq hS
  refine ⟨B, hdet, hB, ?_⟩
  intro p hp
  let D := B.map (Int.castRingHom ℚ_[p])
  have hD : D.det ≠ 0 := by
    change (B.map fun x : ℤ => (x : ℚ_[p])).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hdet
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero D hD
  have hr : (Set.range fun w : Fin d → ℤ =>
      (G : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ (fun i => (w i : ℚ_[p]))) =
      (Set.range fun w : S => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) := by
    have hm (w : Fin d → ℤ) (i : Fin d) :
        ((G : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ (fun j => (w j : ℚ_[p]))) i =
          ((B *ᵥ w) i : ℚ_[p]) := (RingHom.map_mulVec (Int.castRingHom ℚ_[p]) B w i).symm
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨B *ᵥ z, (hB _).mpr ⟨z, rfl⟩⟩, funext fun i => (hm z i).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := (hB _).mp w.property
      exact ⟨z, funext fun i => (hm z i).trans (congrArg (fun v : Fin d → ℤ => (v i : ℚ_[p])) hz)⟩
  have heq : latticeRange (PadicInt.subring p) G = latticeRange (PadicInt.subring p) (A p) := by
    rw [← padic_latticeRange_eq_closure G, hr, hA p]
  obtain ⟨U, hU⟩ := quotient_of_equal_lattices _ G (A p) heq
  refine ⟨U, ?_⟩
  change (G : Matrix (Fin d) (Fin d) ℚ_[p]) = (A p : Matrix _ _ _) *
    (U : Matrix (Fin d) (Fin d) (PadicInt.subring p)).map (PadicInt.subring p).subtype
  rw [hU]
  have hh : A p * ((A p)⁻¹ * G) = G := by group
  exact (congrArg (fun V : Matrix.GeneralLinearGroup (Fin d) ℚ_[p] =>
    (V : Matrix (Fin d) (Fin d) ℚ_[p])) hh).symm

end IntegralLatticeBasis

namespace PrimitiveGenusDescent

open Matrix

theorem rational_integral (x : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1) :
    (x.num : ℚ) = x := by
  apply Rat.coe_int_num_of_den_eq_one
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  let : Fact p.Prime := ⟨hp⟩
  have hn := (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp (h p)
  exact (Rat.padicValuation_le_one_iff.mp hn) hdvd

theorem ternary_primitive (x : Fin 3 → ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ i, IsUnit (x i : ℤ_[p])) :
    Int.gcd (x 0) (Int.gcd (x 1) (x 2)) = 1 := by
  by_contra hgcd
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hgcd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hu⟩ := h p
  have hg : (p : ℤ) ∣ (Int.gcd (x 0) (Int.gcd (x 1) (x 2)) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have hx : (p : ℤ) ∣ x i := by
    fin_cases i
    · exact hg.trans (Int.gcd_dvd_left _ _)
    · exact hg.trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _))
    · exact hg.trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _))
  exact (not_lt_of_ge (PadicInt.isUnit_iff.mp hu).ge)
    ((PadicInt.norm_int_lt_one_iff_dvd _).mpr hx)

theorem certify_integral_genus
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (A : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3 → ℚ) (m : ℤ) (hs : A.IsSymm)
    (T : Matrix.GeneralLinearGroup (Fin 3) ℚ)
    (hT : A = (T : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ) * (T : Matrix _ _ _))
    (hx : x ⬝ᵥ (A *ᵥ x) = (m : ℚ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      ∃ U : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p], ∃ y : Fin 3 → ℤ_[p],
        A.map (Rat.castHom ℚ_[p]) =
          (((U : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)).map
            PadicInt.Coe.ringHom) ∧
        (∀ i, (x i : ℚ_[p]) = (y i : ℚ_[p])) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : Matrix.GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (A i j).num
  let v : Fin 3 → ℤ := fun i => (x i).num
  have hM : M.map (Int.castRingHom ℚ) = A := by
    ext i j
    apply rational_integral
    intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    have hentry := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ_[p] => B i j) hU
    change (A i j : ℚ_[p]) = _ at hentry
    rw [hentry]
    exact PadicInt.norm_le_one _
  have hv (i : Fin 3) : (v i : ℚ) = x i := by
    apply rational_integral
    intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    rw [hy i]
    exact PadicInt.norm_le_one _
  have hcast {F : Type} [DivisionRing F] [CharZero F] :
      M.map (Int.castRingHom F) = A.map (Rat.castHom F) := by
    ext i j
    have hij : (M i j : ℚ) = A i j :=
      congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ => B i j) hM
    simpa using congrArg (Rat.castHom F) hij
  refine ⟨M, v, ?_, ?_, ?_, ?_, ?_⟩
  · change Mᵀ = M
    apply Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    change Mᵀ.map (Int.castRingHom ℚ) = M.map (Int.castRingHom ℚ)
    rw [Matrix.transpose_map, hM]
    exact hs
  · refine ⟨Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) T, ?_⟩
    rw [hcast (F := ℝ)]
    have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ =>
      B.map (Rat.castHom ℝ)) hT
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    rw [h]
    congr 2
  · intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    refine ⟨U, Matrix.map_injective (f := PadicInt.Coe.ringHom) Subtype.coe_injective ?_⟩
    change ((M.map (Int.castRingHom ℤ_[p])).map PadicInt.Coe.ringHom) =
      (((U : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℤ_[p]) *
        (U : Matrix _ _ _)).map PadicInt.Coe.ringHom)
    rw [← hU, ← hcast (F := ℚ_[p])]
    rfl
  · apply Int.cast_injective (α := ℚ)
    rw [show ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℚ) = (Int.castRingHom ℚ) (v ⬝ᵥ (M *ᵥ v)) by rfl,
      RingHom.map_dotProduct]
    have hv' : Int.castRingHom ℚ ∘ v = x := funext hv
    have hmul : Int.castRingHom ℚ ∘ (M *ᵥ v) = A *ᵥ x := by
      funext i
      simp only [Function.comp_apply, RingHom.map_mulVec, hM, hv']
    rw [hv', hmul]
    exact hx
  · apply ternary_primitive
    intro p hp
    obtain ⟨U, y, hU, hy, i, hi⟩ := hloc p
    refine ⟨i, ?_⟩
    have hi' : (v i : ℤ_[p]) = y i := by
      apply Subtype.coe_injective (p := fun z : ℚ_[p] => ‖z‖ ≤ 1)
      simpa only [PadicInt.coe_intCast, Rat.cast_intCast] using
        (congrArg (fun z : ℚ => (z : ℚ_[p])) (hv i)).trans (hy i)
    exact hi' ▸ hi

end PrimitiveGenusDescent

namespace PrimitiveGenusReflection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def reflectMap (B : LinearMap.BilinForm K V) (v : V) : V →ₗ[K] V :=
  LinearMap.id - (((2 / B v v) : K) • B v).smulRight v

private theorem reflect_apply (B : LinearMap.BilinForm K V) (v x : V) :
    reflectMap B v x = x - (2 * B v x / B v v) • v := by
  simp [reflectMap, div_mul_eq_mul_div, smul_eq_mul]

private theorem reflect_involutive (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    Function.Involutive (reflectMap B v) := by
  intro x
  have he : B v (reflectMap B v x) = -B v x := by
    rw [reflect_apply, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [reflect_apply, he, reflect_apply, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem reflect_preserves (B : LinearMap.BilinForm K V) (hSymm : ∀ x y, B x y = B y x)
    {v : V} (hv : B v v ≠ 0) (x y : V) :
    B (reflectMap B v x) (reflectMap B v y) = B x y := by
  simp only [reflect_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hSymm x v]
  field_simp
  ring

theorem exists_isometry_of_equal_nonzero_norm [CharZero K] (B : LinearMap.BilinForm K V)
    (hSymm : ∀ x y, B x y = B y x) (x y : V)
    (h : B x x = B y y) (hn : B x x ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e x = y ∧ ∀ a b, B (e a) (e b) = B a b := by
  by_cases hdiff : B (x-y) (x-y) = 0
  · have hsum : B (x+y) (x+y) ≠ 0 := by
      have hh : B (x+y) (x+y) + B (x-y) (x-y) = 4 * B x x := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
        rw [← h]
        ring
      rw [hdiff, add_zero] at hh
      rw [hh]
      exact mul_ne_zero (by norm_num) hn
    let E := LinearEquiv.ofInvolutive (reflectMap B (x+y)) (reflect_involutive B hsum)
    have he : reflectMap B (x+y) x = -y := by
      have heq : 2 * B (x+y) x = B (x+y) (x+y) := by
        simp only [map_add, LinearMap.add_apply]
        rw [hSymm x y, ← h]
        ring
      rw [reflect_apply, heq, div_self hsum, one_smul]
      abel
    refine ⟨E.trans (LinearEquiv.neg K), ?_, ?_⟩
    · change -reflectMap B (x+y) x = y
      rw [he, neg_neg]
    · intro a b
      change B (-reflectMap B (x+y) a) (-reflectMap B (x+y) b) = B a b
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact reflect_preserves B hSymm hsum a b
  · let E := LinearEquiv.ofInvolutive (reflectMap B (x-y)) (reflect_involutive B hdiff)
    refine ⟨E, ?_, reflect_preserves B hSymm hdiff⟩
    change reflectMap B (x-y) x = y
    have heq : 2 * B (x-y) x = B (x-y) (x-y) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [hSymm x y, ← h]
      ring
    rw [reflect_apply, heq, div_self hdiff, one_smul]
    abel

end PrimitiveGenusReflection

namespace GlobalIntegralPatching

open FiniteLatticePatching PadicLatticeResidues

theorem exists_integral_patch {n : Type*} [Fintype n] (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (k : ℕ → ℕ)
    (S : (p : ℕ) → [Fact p.Prime] → AddSubgroup (n → ℤ_[p]))
    (hS : ∀ (p : ℕ) [Fact p.Prime], ∀ v : n → ℤ_[p], (p : ℤ_[p]) ^ k p • v ∈ S p)
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → S p = ⊤) :
    ∃ T : Submodule ℤ (n → ℤ), ∃ q : ℤ, q ≠ 0 ∧
      (∀ v : n → ℤ, q • v ∈ T) ∧
      (∀ v : n → ℤ, v ∈ T ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun j => (v j : ℤ_[p])) ∈ S p) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = (S p : Set _)) := by
  classical
  let I := {p : ℕ // p ∈ F}
  let q (i : I) := i.val ^ k i.val
  let L (i : I) : AddSubgroup (n → ZMod (q i)) :=
    let : Fact (Nat.Prime i.val) := ⟨hF i.val i.property⟩
    (S i.val).map (coordinateReduction (k i.val))
  have hq : Pairwise fun i j : I => (q i).Coprime (q j) := by
    intro i j hij
    have hd : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    exact (((Nat.coprime_primes (hF i.val i.property) (hF j.val j.property)).mpr hd).pow_left _).pow_right _
  let T := patchSubmodule q L
  refine ⟨T, (∏ i, q i : ℕ), ?_, product_smul_mem_patch q L, ?_, ?_⟩
  · have hn : (∏ i, q i : ℕ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hF i.val i.property).ne_zero
    exact_mod_cast hn
  · intro v
    have hlocal (i : I) [Fact (Nat.Prime i.val)] :
        (fun j => (v j : ZMod (q i))) ∈ L i ↔ (fun j => (v j : ℤ_[i.val])) ∈ S i.val := by
      have hc : (fun j => (v j : ZMod (q i))) =
          coordinateReduction (k i.val) (fun j => (v j : ℤ_[i.val])) := by
        ext j
        exact (map_intCast (PadicInt.toZModPow (k i.val)) (v j)).symm
      rw [hc]
      exact (mem_iff_residue_mem_image (k i.val) (S i.val) (hS i.val) _).symm
    constructor
    · intro hv p hp
      by_cases hi : p ∈ F
      · let i : I := ⟨p, hi⟩
        exact (hlocal i).mp (hv i)
      · rw [hout p hi]
        simp
    · intro hv i
      let : Fact (Nat.Prime i.val) := ⟨hF i.val i.property⟩
      exact (hlocal i).mpr (hv i.val)
  intro p hp
  by_cases h : p ∈ F
  · let i : I := ⟨p, h⟩
    have hc : ∀ j : I, j ≠ i → (q j).Coprime p := by
      intro j hj
      exact ((Nat.coprime_primes (hF j.val j.property) hp.out).mpr
        (fun hji => hj (Subtype.ext hji))).pow_left _
    have he := closure_patch_at_index q L i (k p) (dvd_refl (p ^ k p)) hc
    change closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = _ at he
    rw [he]
    ext v
    have hi : ZMod.castHom (dvd_refl (p ^ k p)) (ZMod (p ^ k p)) = RingHom.id _ :=
      Subsingleton.elim _ _
    change (fun j => ZMod.castHom (dvd_refl (p ^ k p)) (ZMod (p ^ k p))
      (PadicInt.toZModPow (k p) (v j))) ∈ (S p).map (coordinateReduction (k p)) ↔ v ∈ S p
    rw [hi]
    exact (mem_iff_residue_mem_image (k p) (S p) (hS p) v).symm
  · have hc : ∀ j : I, (q j).Coprime p := by
      intro j
      exact ((Nat.coprime_primes (hF j.val j.property) hp.out).mpr
        (fun hj => h (hj ▸ j.property))).pow_left _
    rw [(dense_patch_at_coprime_prime q hq L hc).closure_range, hout p h]
    rfl

theorem closure_padic_field_of_integral_closure {n : Type*} {p : ℕ} [Fact p.Prime]
    (T : Submodule ℤ (n → ℤ)) (W : Set (n → ℤ_[p]))
    (hT : closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = W) :
    closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℚ_[p])) =
      (fun v : n → ℤ_[p] => fun i => (v i : ℚ_[p])) '' W := by
  let f (v : n → ℤ_[p]) (i : n) : ℚ_[p] := v i
  let g (w : T) (i : n) : ℤ_[p] := (w : n → ℤ) i
  have hc : IsClosed {x : ℚ_[p] | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have he : Topology.IsClosedEmbedding f := Topology.IsClosedEmbedding.piMap fun _ => hc.isClosedEmbedding_subtypeVal
  change closure (Set.range (f ∘ g)) = f '' W
  rw [Set.range_comp, he.closure_image_eq, hT]

open IntegralLatticeBasis Matrix

private noncomputable def padicVectorEmbedding {n : Type*} {p : ℕ} [Fact p.Prime] :
    (n → ℤ_[p]) →+ (n → ℚ_[p]) where
  toFun v i := v i
  map_zero' := by ext i; exact map_zero PadicInt.Coe.ringHom
  map_add' x y := by ext i; exact map_add PadicInt.Coe.ringHom (x i) (y i)

private noncomputable def integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    AddSubgroup (n → ℤ_[p]) :=
  (AddMonoidHom.range (((A : Matrix n n ℚ_[p]).mulVecLin.toAddMonoidHom).comp
    padicVectorEmbedding)).comap padicVectorEmbedding

theorem mem_integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) (v : n → ℤ_[p]) :
    v ∈ integralPart A ↔ padicVectorEmbedding v ∈ latticeRange (PadicInt.subring p) A := by
  rfl

theorem image_integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p])
    (hA : latticeRange (PadicInt.subring p) A ⊆ Set.range padicVectorEmbedding) :
    padicVectorEmbedding '' (integralPart A : Set (n → ℤ_[p])) =
      latticeRange (PadicInt.subring p) A := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_integralPart A v).mp hv
  · intro hx
    obtain ⟨v, rfl⟩ := hA hx
    exact ⟨v, (mem_integralPart A v).mpr hx, rfl⟩

theorem patch_integral_matrix_lattices {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (k : ℕ → ℕ)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hin : ∀ (p : ℕ) [Fact p.Prime],
      latticeRange (PadicInt.subring p) (A p) ⊆ Set.range padicVectorEmbedding)
    (hpowers : ∀ (p : ℕ) [Fact p.Prime], ∀ v : Fin d → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k p • v) ∈ latticeRange (PadicInt.subring p) (A p))
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F →
      Set.range padicVectorEmbedding ⊆ latticeRange (PadicInt.subring p) (A p)) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v : Fin d → ℤ, (∃ z : Fin d → ℤ, B *ᵥ z = v) ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun i => (v i : ℚ_[p])) ∈ latticeRange (PadicInt.subring p) (A p)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
            (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom) := by
  let S (p : ℕ) [Fact p.Prime] := integralPart (A p)
  have hS (p : ℕ) [Fact p.Prime] (v : Fin d → ℤ_[p]) :
      (p : ℤ_[p]) ^ k p • v ∈ S p := (mem_integralPart (A p) _).mpr (hpowers p v)
  have he (p : ℕ) [Fact p.Prime] (hp : p ∉ F) : S p = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    exact (mem_integralPart (A p) v).mpr (hout p hp ⟨v, rfl⟩)
  obtain ⟨T, q, hq, hg, hmem, hcl⟩ := exists_integral_patch F hF k S hS he
  have hc (p : ℕ) [Fact p.Prime] :
      closure (Set.range fun w : T => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) =
        latticeRange (PadicInt.subring p) (A p) := by
    rw [closure_padic_field_of_integral_closure T (S p : Set (Fin d → ℤ_[p])) (hcl p)]
    change padicVectorEmbedding '' (integralPart (A p) : Set (Fin d → ℤ_[p])) = _
    exact image_integralPart (A p) (hin p)
  obtain ⟨B, hB, hspan, hloc⟩ := global_basis_with_local_changes T q hq hg A hc
  refine ⟨B, hB, fun v => (hspan v).symm.trans ((hmem v).trans ?_), hloc⟩
  constructor
  · intro hv p hp
    exact (mem_integralPart (A p) _).mp (hv p)
  · intro hv p hp
    exact (mem_integralPart (A p) _).mpr (hv p)

theorem clear_padic_matrix_denominators {n : Type*} [Fintype n]
    {p : ℕ} [Fact p.Prime] (M : Matrix n n ℚ_[p]) :
    ∃ k : ℕ, ∀ i j, ‖(p : ℚ_[p]) ^ k * M i j‖ ≤ 1 := by
  classical
  have hex (i j : n) : ∃ k : ℕ, (p : ℝ) ^ (-k : ℤ) < (‖M i j‖ + 1)⁻¹ :=
    PadicInt.exists_pow_neg_lt p (by positivity)
  choose k hk using hex
  let K := (Finset.univ : Finset (n × n)).sup fun x => k x.1 x.2
  refine ⟨K, fun i j => ?_⟩
  have hkK : k i j ≤ K := Finset.le_sup (f := fun x : n × n => k x.1 x.2) (Finset.mem_univ (i, j))
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hmono : (p : ℝ) ^ (-K : ℤ) ≤ (p : ℝ) ^ (-k i j : ℤ) :=
    zpow_le_zpow_right₀ hp (by exact_mod_cast neg_le_neg (Int.ofNat_le.mpr hkK))
  rw [norm_mul, Padic.norm_p_pow]
  have hlt := hmono.trans_lt (hk i j)
  rw [← one_div] at hlt
  have hbound : (p : ℝ) ^ (-K : ℤ) * (‖M i j‖ + 1) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < ‖M i j‖ + 1)).mp hlt
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hbound.le

theorem integral_matrix_mulVec {n : Type*} [Fintype n]
    {p : ℕ} [Fact p.Prime] (M : Matrix n n ℚ_[p])
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (v : n → ℤ_[p]) :
    M *ᵥ padicVectorEmbedding v ∈ Set.range padicVectorEmbedding := by
  let N : Matrix n n ℤ_[p] := fun i j => ⟨M i j, hM i j⟩
  refine ⟨N *ᵥ v, ?_⟩
  ext i
  exact RingHom.map_mulVec (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) N v i

theorem matrix_lattice_contains_prime_power {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    ∃ k : ℕ, ∀ v : n → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k • v) ∈ latticeRange (PadicInt.subring p) A := by
  let C : Matrix n n ℚ_[p] := ↑(A⁻¹ : Matrix.GeneralLinearGroup n ℚ_[p])
  obtain ⟨k, hk⟩ := clear_padic_matrix_denominators C
  refine ⟨k, fun v => ?_⟩
  have hM : ∀ i j, ‖(((p : ℚ_[p]) ^ k) • C) i j‖ ≤ 1 := hk
  obtain ⟨w, hw⟩ := integral_matrix_mulVec ((p : ℚ_[p]) ^ k • C) hM v
  refine ⟨w, ?_⟩
  change (A : Matrix n n ℚ_[p]) *ᵥ padicVectorEmbedding w =
    padicVectorEmbedding ((p : ℤ_[p]) ^ k • v)
  rw [hw, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hh : (A : Matrix n n ℚ_[p]) * C = 1 := A.val_inv
  rw [hh, Matrix.one_mulVec]
  ext i
  change _ = PadicInt.Coe.ringHom (((p : ℤ_[p]) ^ k) * v i)
  rw [map_mul, map_pow, map_natCast]
  rfl

theorem exists_common_padic_denominator {n : Type*} [Fintype n] (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (M : (p : ℕ) → [Fact p.Prime] → Matrix n n ℚ_[p]) :
    ∃ D : ℕ, D ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ F → ∀ i j, ‖(D : ℚ_[p]) * M p i j‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ F → IsUnit (D : ℤ_[p])) := by
  classical
  let I := {p : ℕ // p ∈ F}
  have hex (i : I) : ∃ k : ℕ,
      let : Fact i.val.Prime := ⟨hF _ i.property⟩
      ∀ a b, ‖(i.val : ℚ_[i.val]) ^ k * M i.val a b‖ ≤ 1 := by
    let : Fact i.val.Prime := ⟨hF _ i.property⟩
    exact clear_padic_matrix_denominators (M i.val)
  choose k hk using hex
  let f (i : I) := i.val ^ k i
  let D := ∏ i, f i
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hF _ i.property).ne_zero), ?_, ?_⟩
  · intro p hp hpF a b
    let i : I := ⟨p, hpF⟩
    have hd : p ^ k i ∣ D := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    obtain ⟨b', hb'⟩ := hd
    have hscale : ‖(p : ℚ_[p]) ^ k i * M p a b‖ ≤ 1 := hk i a b
    have hnorm : ‖(b' : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (b' : ℤ_[p])
    rw [hb', Nat.cast_mul, Nat.cast_pow, mul_right_comm, norm_mul]
    simpa using mul_le_mul hscale hnorm (norm_nonneg _) zero_le_one
  · intro p hp hpF
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    have hcop (i : I) : (f i).Coprime p :=
      ((Nat.coprime_primes (hF _ i.property) hp.out).mpr
        (fun hi => hpF (hi ▸ i.property))).pow_left _
    have hcopD : D.Coprime p := Nat.Coprime.prod_left (fun i _ => hcop i)
    exact hcopD.symm

theorem patch_matrix_lattices {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1) :
    ∃ (D : ℕ) (B : Matrix (Fin d) (Fin d) ℤ) (hD : D ≠ 0), B.det ≠ 0 ∧
      (∀ v : Fin d → ℤ, (∃ z : Fin d → ℤ, B *ᵥ z = v) ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun i => (v i : ℚ_[p])) ∈
          latticeRange (PadicInt.subring p)
            (Matrix.GeneralLinearGroup.scalar (Fin d) (Units.mk0 (D : ℚ_[p]) (by exact_mod_cast hD)) * A p)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (D : ℚ_[p]) •
            ((A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
              (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom)) := by
  classical
  obtain ⟨D, hD, hin, hunit⟩ := exists_common_padic_denominator (n := Fin d) F hF (fun p _ => (A p : Matrix _ _ _))
  let G (p : ℕ) [Fact p.Prime] :=
    Matrix.GeneralLinearGroup.scalar (Fin d) (Units.mk0 (D : ℚ_[p]) (by exact_mod_cast hD)) * A p
  have hG (p : ℕ) [Fact p.Prime] :
      (G p : Matrix (Fin d) (Fin d) ℚ_[p]) = (D : ℚ_[p]) • (A p : Matrix _ _ _) := by
    change Matrix.scalar (Fin d) (D : ℚ_[p]) * (A p : Matrix _ _ _) = _
    rw [Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have hg (p : ℕ) [Fact p.Prime] :
      latticeRange (PadicInt.subring p) (G p) ⊆ Set.range padicVectorEmbedding := by
    rintro _ ⟨v, rfl⟩
    apply integral_matrix_mulVec
    intro i j
    rw [hG]
    by_cases hp : p ∈ F
    · exact hin p hp i j
    · rw [hout p hp]
      change ‖(D : ℚ_[p]) * (1 : Matrix (Fin d) (Fin d) ℚ_[p]) i j‖ ≤ 1
      rw [Matrix.one_apply]
      split
      · rw [mul_one]
        exact PadicInt.norm_le_one (D : ℤ_[p])
      · simp
  have hq (p : ℕ) [Fact p.Prime] (hp : p ∉ F) :
      Set.range padicVectorEmbedding ⊆ latticeRange (PadicInt.subring p) (G p) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hunit p hp
    refine ⟨(↑u⁻¹ : ℤ_[p]) • v, ?_⟩
    change (G p : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ padicVectorEmbedding ((↑u⁻¹ : ℤ_[p]) • v) =
      padicVectorEmbedding v
    rw [hG, hout p hp]
    change ((D : ℚ_[p]) • 1) *ᵥ _ = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    change (D : ℚ_[p]) * PadicInt.Coe.ringHom ((↑u⁻¹ : ℤ_[p]) * v i) = PadicInt.Coe.ringHom (v i)
    rw [← PadicInt.coe_natCast, ← hu]
    change PadicInt.Coe.ringHom (↑u : ℤ_[p]) * PadicInt.Coe.ringHom ((↑u⁻¹ : ℤ_[p]) * v i) = _
    rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hex (p : ℕ) : ∃ k : ℕ, ∀ [Fact p.Prime], ∀ v : Fin d → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k • v) ∈ latticeRange (PadicInt.subring p) (G p) := by
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, hk⟩ := matrix_lattice_contains_prime_power (G p)
      refine ⟨k, ?_⟩
      intro hp' v
      exact hk v
    · refine ⟨0, ?_⟩
      intro hp' v
      exact (hp hp'.out).elim
  choose k hk using hex
  obtain ⟨B, hB, hm, hloc⟩ := patch_integral_matrix_lattices F hF k G hg hk hq
  refine ⟨D, B, hD, hB, hm, ?_⟩
  intro p hp
  obtain ⟨U, hU⟩ := hloc p
  refine ⟨U, ?_⟩
  rw [hU, hG, Matrix.smul_mul]

end GlobalIntegralPatching

namespace PrimitiveGenusAssembly

open Matrix GlobalIntegralPatching PrimitiveGenusDescent

theorem rational_basis_with_padic_changes {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → GeneralLinearGroup (Fin d) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1) :
    ∃ T : GeneralLinearGroup (Fin d) ℚ, ∀ (p : ℕ) [Fact p.Prime],
      ∃ U : GeneralLinearGroup (Fin d) ℤ_[p],
        (T : Matrix (Fin d) (Fin d) ℚ).map (Rat.castHom ℚ_[p]) =
          (A p : Matrix _ _ _) * (U : Matrix _ _ _).map PadicInt.Coe.ringHom := by
  obtain ⟨D, B, hD, hB, _, hloc⟩ := patch_matrix_lattices F hF A hout
  let Tval : Matrix (Fin d) (Fin d) ℚ := (D : ℚ)⁻¹ • B.map (Int.castRingHom ℚ)
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hBq : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change (B.map fun z : ℤ => (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hB
  have hTval : Tval.det ≠ 0 := by
    change ((D : ℚ)⁻¹ • B.map (Int.castRingHom ℚ)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDq)) hBq
  refine ⟨GeneralLinearGroup.mkOfDetNeZero Tval hTval, ?_⟩
  intro p hp
  obtain ⟨U, hU⟩ := hloc p
  refine ⟨U, ?_⟩
  have hmap : Tval.map (Rat.castHom ℚ_[p]) =
      (D : ℚ_[p])⁻¹ • B.map (Int.castRingHom ℚ_[p]) := by
    ext i j
    change Rat.castHom ℚ_[p] ((D : ℚ)⁻¹ * (B i j : ℚ)) = (D : ℚ_[p])⁻¹ * (B i j : ℚ_[p])
    rw [map_mul, map_inv₀, map_natCast, map_intCast]
  change Tval.map (Rat.castHom ℚ_[p]) = _
  rw [hmap, hU, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast hD

theorem some_unit_of_mulVec {n R : Type*} [Fintype n] [CommRing R] [IsLocalRing R]
    (M : Matrix n n R) (v : n → R) (h : ∃ i, IsUnit ((M *ᵥ v) i)) :
    ∃ i, IsUnit (v i) := by
  by_contra hn
  push Not at hn
  have hv (i : n) : v i ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hn i
  obtain ⟨i, hi⟩ := h
  apply (IsLocalRing.notMem_maximalIdeal.mpr hi)
  simp only [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)

theorem integral_genus_from_local_isometries
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (hQ : Q.IsSymm) (r : Fin 3 → ℚ) (m : ℤ)
    (hr : r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ))
    (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → GeneralLinearGroup (Fin 3) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1)
    (hiso : ∀ (p : ℕ) [Fact p.Prime],
      (A p : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) * (A p : Matrix _ _ _) =
        Q.map (Int.castRingHom ℚ_[p]))
    (hprim : ∀ (p : ℕ) [Fact p.Prime], ∃ y : Fin 3 → ℤ_[p],
      (A p : Matrix _ _ _) *ᵥ (fun i => (y i : ℚ_[p])) = (fun i => (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  obtain ⟨T, hT⟩ := rational_basis_with_padic_changes F hF A hout
  let X := (T : Matrix (Fin 3) (Fin 3) ℚ)
  let Xinv := ((T⁻¹ : GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
  let E := Xᵀ * Q.map (Int.castRingHom ℚ) * X
  let x := Xinv *ᵥ r
  have hx : X *ᵥ x = r := by
    change X *ᵥ (Xinv *ᵥ r) = r
    have he : X * Xinv = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
  have he : E.IsSymm := by
    change (Xᵀ * Q.map (Int.castRingHom ℚ) * X)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.transpose_map, show Qᵀ = Q from hQ]
    exact (Matrix.mul_assoc _ _ _).symm
  have hnorm : x ⬝ᵥ (E *ᵥ x) = (m : ℚ) := by
    change x ⬝ᵥ ((Xᵀ * Q.map (Int.castRingHom ℚ) * X) *ᵥ x) = _
    simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, hx]
    rwa [dotProduct_comm]
  apply certify_integral_genus Q E x m he T rfl hnorm
  intro p hp
  obtain ⟨U, hU⟩ := hT p
  obtain ⟨y, hy, hyp⟩ := hprim p
  let C := (U : Matrix (Fin 3) (Fin 3) ℤ_[p]).map PadicInt.Coe.ringHom
  let V := ((U⁻¹ : GeneralLinearGroup (Fin 3) ℤ_[p]) : Matrix (Fin 3) (Fin 3) ℤ_[p])
  let z := V *ᵥ y
  have hUz : (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) *ᵥ z = y := by
    change (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) *ᵥ (V *ᵥ y) = y
    have hpU : (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) * V = 1 := U.val_inv
    rw [Matrix.mulVec_mulVec, hpU, Matrix.one_mulVec]
  have hzp : ∃ i, IsUnit (z i) := by
    apply some_unit_of_mulVec (U : Matrix (Fin 3) (Fin 3) ℤ_[p])
    simpa only [hUz] using hyp
  refine ⟨U, z, ?_, ?_, hzp⟩
  · have hcastQ : (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℚ_[p]) =
        Q.map (Int.castRingHom ℚ_[p]) := by
      ext i j
      exact map_intCast (Rat.castHom ℚ_[p]) (Q i j)
    have hcastQ' : (Q.map (Int.castRingHom ℤ_[p])).map PadicInt.Coe.ringHom =
        Q.map (Int.castRingHom ℚ_[p]) := rfl
    change (Xᵀ * Q.map (Int.castRingHom ℚ) * X).map (Rat.castHom ℚ_[p]) = _
    simp only [Matrix.map_mul, Matrix.transpose_map, hcastQ, hcastQ']
    change X.map (Rat.castHom ℚ_[p]) = (A p : Matrix _ _ _) * C at hU
    rw [hU, Matrix.transpose_mul]
    change (Cᵀ * (A p : Matrix _ _ _)ᵀ) * Q.map (Int.castRingHom ℚ_[p]) *
      ((A p : Matrix _ _ _) * C) = Cᵀ * Q.map (Int.castRingHom ℚ_[p]) * C
    calc
      _ = Cᵀ * ((A p : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) *
        (A p : Matrix _ _ _)) * C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hiso p]
  · let f := Rat.castHom ℚ_[p]
    let g : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    have h1 : X.map f *ᵥ (f ∘ x) = f ∘ r := by
      funext i
      exact (RingHom.map_mulVec f X x i).symm.trans (congrArg (fun v => f (v i)) hx)
    have h2 : C *ᵥ (g ∘ z) = g ∘ y := by
      funext i
      exact (RingHom.map_mulVec g _ z i).symm.trans (congrArg (fun v => g (v i)) hUz)
    have h3 : X.map f *ᵥ (g ∘ z) = f ∘ r := by
      change X.map f = (A p : Matrix _ _ _) * C at hU
      rw [hU, ← Matrix.mulVec_mulVec, h2]
      exact hy
    have hi : Xinv.map f * X.map f = 1 := by
      rw [← Matrix.map_mul, show Xinv * X = 1 from T.inv_val]
      exact Matrix.map_one _ f.map_zero f.map_one
    have hz := congrArg (fun w => Xinv.map f *ᵥ w) (h1.trans h3.symm)
    change Xinv.map f *ᵥ (X.map f *ᵥ (f ∘ x)) = Xinv.map f *ᵥ (X.map f *ᵥ (g ∘ z)) at hz
    simp only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] at hz
    exact fun i => congrFun hz i

theorem rational_vector_primitive_away_finitely_many {n : Type*} [Fintype n]
    (r : n → ℚ) (hn : ∃ i, r i ≠ 0) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∉ F → ∃ y : n → ℤ_[p],
        (∀ i, (y i : ℚ_[p]) = (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i) := by
  classical
  obtain ⟨i, hi⟩ := hn
  let F := (r i).num.natAbs.primeFactors ∪ Finset.univ.biUnion (fun j => (r j).den.primeFactors)
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hh | hh
    · exact Nat.prime_of_mem_primeFactors hh
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hh
      exact Nat.prime_of_mem_primeFactors hj
  intro p hp hpF
  have hd (j : n) : ¬p ∣ (r j).den := by
    intro h
    exact hpF (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp.out.mem_primeFactors h (r j).den_nz⟩))
  let y (j : n) : ℤ_[p] := ⟨(r j : ℚ_[p]), Padic.norm_rat_le_one (hd j)⟩
  refine ⟨y, fun _ => rfl, i, PadicInt.isUnit_iff.mpr ?_⟩
  have hh : ¬p ∣ (r i).num.natAbs := by
    intro h
    have hz : (r i).num.natAbs ≠ 0 := by simpa using hi
    exact hpF (Finset.mem_union_left _ (hp.out.mem_primeFactors h hz))
  have hnum : ‖((r i).num : ℚ_[p])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply le_of_not_gt
    intro h
    exact hh (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp h)))
  have hden : ‖((r i).den : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((hp.out.coprime_iff_not_dvd).mpr (hd i))
  change ‖(r i : ℚ_[p])‖ = 1
  rw [Rat.cast_def, norm_div, hnum, hden, div_one]

theorem exists_matrix_isometry_of_equal_value {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] (Q : Matrix n n K) (hQ : Q.IsSymm) (x y : n → K)
    (hxy : x ⬝ᵥ (Q *ᵥ x) = y ⬝ᵥ (Q *ᵥ y)) (hn : x ⬝ᵥ (Q *ᵥ x) ≠ 0) :
    ∃ A : GeneralLinearGroup n K, (A : Matrix n n K) *ᵥ x = y ∧
      (A : Matrix n n K)ᵀ * Q * (A : Matrix n n K) = Q := by
  let B := Matrix.toBilin' Q
  have hsymm (u v : n → K) : B u v = B v u := by
    change Matrix.toBilin' Q u v = Matrix.toBilin' Q v u
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    conv_lhs => rw [← show Qᵀ = Q from hQ]
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  obtain ⟨e, he, hiso⟩ := PrimitiveGenusReflection.exists_isometry_of_equal_nonzero_norm B
    hsymm x y (by simpa only [B, Matrix.toBilin'_apply'] using hxy)
    (by simpa only [B, Matrix.toBilin'_apply'] using hn)
  let C := LinearMap.toMatrix' e.toLinearMap
  let D := LinearMap.toMatrix' e.symm.toLinearMap
  have hCD : C * D = 1 := by
    change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.apply_symm_apply v, LinearMap.toMatrix'_id]
  have hDC : D * C = 1 := by
    change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.symm_apply_apply v, LinearMap.toMatrix'_id]
  let A : GeneralLinearGroup n K := ⟨C, D, hCD, hDC⟩
  have hC (v : n → K) : C *ᵥ v = e v := LinearMap.toMatrix'_mulVec e.toLinearMap v
  refine ⟨A, (hC x).trans he, ?_⟩
  change Cᵀ * Q * C = Q
  apply Matrix.toBilin'.injective
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp only [Matrix.toBilin'_apply', ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    hC, dotProduct_comm (Q *ᵥ e v)]
  simpa only [B, Matrix.toBilin'_apply'] using hiso u v

theorem map_quadratic_value {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (Q : Matrix n n R) (v : n → R) :
    f (v ⬝ᵥ (Q *ᵥ v)) = (f ∘ v) ⬝ᵥ (Q.map f *ᵥ (f ∘ v)) := by
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec f Q v i

theorem integral_genus_from_rational_and_primitive_local
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (hQ : Q.IsSymm) (m : ℤ) (hm : m ≠ 0)
    (hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  classical
  obtain ⟨r, hr⟩ := hrat
  have hnonzero : ∃ i, r i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : r = 0 := funext h
    rw [hz, Matrix.mulVec_zero, dotProduct_zero] at hr
    exact hm (by exact_mod_cast hr.symm)
  obtain ⟨F, hF, hFr⟩ := rational_vector_primitive_away_finitely_many r hnonzero
  have hchoice (p : ℕ) [Fact p.Prime] :
      ∃ A : GeneralLinearGroup (Fin 3) ℚ_[p],
        (p ∉ F → A = 1) ∧
        ((A : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) * (A : Matrix _ _ _) =
            Q.map (Int.castRingHom ℚ_[p])) ∧
        ∃ y : Fin 3 → ℤ_[p], (A : Matrix _ _ _) *ᵥ (fun i => (y i : ℚ_[p])) =
          (fun i => (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i) := by
    by_cases hp : p ∈ F
    · obtain ⟨y, hy, hu⟩ := hlocal p
      let Qp := Q.map (Int.castRingHom ℚ_[p])
      let yp (i : Fin 3) : ℚ_[p] := y i
      let rp (i : Fin 3) : ℚ_[p] := r i
      have hy' : yp ⬝ᵥ (Qp *ᵥ yp) = (m : ℚ_[p]) := by
        let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
        exact (map_quadratic_value f (Q.map (Int.castRingHom ℤ_[p])) y).symm.trans (congrArg f hy)
      have hr' : rp ⬝ᵥ (Qp *ᵥ rp) = (m : ℚ_[p]) := by
        let f := Rat.castHom ℚ_[p]
        have hcast : (Q.map (Int.castRingHom ℚ)).map f = Qp := by
          ext i j
          exact map_intCast f _
        have hv := (map_quadratic_value f (Q.map (Int.castRingHom ℚ)) r).symm.trans (congrArg f hr)
        rw [hcast, map_intCast] at hv
        exact hv
      have hsym : Qp.IsSymm := by
        change (Q.map (Int.castRingHom ℚ_[p]))ᵀ = Q.map (Int.castRingHom ℚ_[p])
        rw [← Matrix.transpose_map, show Qᵀ = Q from hQ]
      obtain ⟨A, hA, hAQ⟩ := exists_matrix_isometry_of_equal_value Qp hsym yp rp (hy'.trans hr'.symm)
        (by rw [hy']; exact_mod_cast hm)
      exact ⟨A, fun h => (h hp).elim, hAQ, y, hA, hu⟩
    · obtain ⟨y, hy, hu⟩ := hFr p hp
      refine ⟨1, fun _ => rfl, ?_, y, ?_, hu⟩
      · change (1 : Matrix (Fin 3) (Fin 3) ℚ_[p])ᵀ * _ * 1 = _
        rw [Matrix.transpose_one, one_mul, mul_one]
      · change (1 : Matrix (Fin 3) (Fin 3) ℚ_[p]) *ᵥ (fun i => (y i : ℚ_[p])) = _
        rw [Matrix.one_mulVec]
        exact funext hy
  choose a ha using fun p : {p : ℕ // p.Prime} => @hchoice p.val ⟨p.property⟩
  let A (p : ℕ) [hp : Fact p.Prime] : GeneralLinearGroup (Fin 3) ℚ_[p] := a ⟨p, hp.out⟩
  apply integral_genus_from_local_isometries Q hQ r m hr F hF A
  · intro p hp
    exact (ha ⟨p, hp.out⟩).1
  · intro p hp
    exact (ha ⟨p, hp.out⟩).2.1
  · intro p hp
    exact (ha ⟨p, hp.out⟩).2.2

end PrimitiveGenusAssembly

namespace A287616SmallPrimes

open Polynomial

private theorem liftSquare {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (h : ‖a - b‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ ‖2 * a * z‖ = ‖2 * a‖ := by
  let f : Polynomial ℤ_[p] := C a * X ^ 2 - C b
  have hf (t : ℤ_[p]) : f.aeval t = a * t ^ 2 - b := by simp [f]
  have hg (t : ℤ_[p]) : f.derivative.aeval t = 2 * a * t := by
    simp [f]
    ring
  have hstart : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa only [hf, hg, one_pow, mul_one] using h
  obtain ⟨z, hz, -, hnorm, -⟩ := hensels_lemma hstart
  exact ⟨z, sub_eq_zero.mp (by simpa only [hf] using hz),
    by simpa only [hg, mul_one] using hnorm⟩

private theorem liftSquareUnit {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (ha : ‖2 * a‖ = 1) (hab : ‖a - b‖ < 1) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ IsUnit z := by
  obtain ⟨z, hz, hnorm⟩ := liftSquare a b (by simpa [ha] using hab)
  exact ⟨z, hz, PadicInt.isUnit_iff.mpr (by simpa [norm_mul, ha] using hnorm)⟩

private theorem caseTwo (n : ℕ) :
    ∃ a b c : ℤ_[2], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[2]) + 47 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hdiv : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ -(120 * (n : ℤ)) - 24 :=
    ⟨-15 * (n : ℤ) - 3, by push_cast; ring⟩
  have hres : ‖((-(120 * (n : ℤ)) - 24) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv
  have hthree : ‖(3 : ℤ_[2])‖ = 1 := by
    change ‖((3 : ℕ) : ℤ_[2])‖ = 1
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hsix : ‖2 * (3 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, hthree, mul_one]
    exact PadicInt.norm_p (p := 2)
  have hh : ‖(3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 27)‖ < ‖2 * (3 : ℤ_[2])‖ ^ 2 := by
    rw [show (3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 27) = ((-(120 * (n : ℤ)) - 24) : ℤ_[2]) by
      push_cast; ring, hsix]
    exact hres.trans_lt (by norm_num)
  obtain ⟨z, hz, -⟩ := liftSquare 3 (120 * (n : ℤ_[2]) + 27) hh
  exact ⟨1, 1, z, by linear_combination hz, Or.inl isUnit_one⟩

private theorem caseThree (n : ℕ) :
    ∃ a b c : ℤ_[3], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[3]) + 47 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (5 : ℤ_[3])‖ = 1 := by
    rw [show 2 * (5 : ℤ_[3]) = ((10 : ℕ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 47)‖ < 1 := by
    rw [show (5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 47) =
      ((-120 * (n : ℤ) - 42 : ℤ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-40 * (n : ℤ) - 14, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 5 (120 * (n : ℤ_[3]) + 47) hder hres
  exact ⟨0, z, 0, by linear_combination hz, Or.inr (Or.inl hunit)⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem caseFive (n : ℕ) :
    ∃ a b c : ℤ_[5], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[5]) + 47 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (12 : ℤ_[5])‖ = 1 := by
    rw [show 2 * (12 : ℤ_[5]) = ((24 : ℕ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(12 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 47)‖ < 1 := by
    rw [show (12 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 47) =
      ((-120 * (n : ℤ) - 35 : ℤ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-24 * (n : ℤ) - 7, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 12 (120 * (n : ℤ_[5]) + 47) hder hres
  exact ⟨0, 0, 2*z, by linear_combination hz, Or.inr (Or.inr (IsUnit.mul (by
    apply PadicInt.isUnit_iff.mpr
    change ‖((2 : ℕ) : ℤ_[5])‖ = 1
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)) hunit))⟩

theorem smallPrimes (n p : ℕ) [Fact p.Prime] (hp : p ∣ 30) :
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 47 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have prime : p.Prime := Fact.out
  change p ∣ (2 * 3) * 5 at hp
  rcases prime.dvd_mul.mp hp with h | h
  · rcases prime.dvd_mul.mp h with h | h
    · have hp2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
      rcases hp2 with hp1 | rfl
      · exact (prime.ne_one hp1).elim
      · exact caseTwo n
    · have hp3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h
      rcases hp3 with hp1 | rfl
      · exact (prime.ne_one hp1).elim
      · exact caseThree n
  · have hp5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    rcases hp5 with hp1 | rfl
    · exact (prime.ne_one hp1).elim
    · exact caseFive n

theorem otherPrimes (n p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ 30) :
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 47 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hprime : p.Prime := Fact.out
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    rcases hprime.eq_two_or_odd with htwo | ho
    · exact (hp (htwo ▸ (by decide : 2 ∣ 30))).elim
    · exact ho
  have hnonzero (d : ℕ) (hd : d ∣ 30) : (d : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp (h.trans hd)
  have c3 : (3 : ZMod p) ≠ 0 := hnonzero 3 (by decide)
  have c5 : (5 : ZMod p) ≠ 0 := hnonzero 5 (by decide)
  let t : ZMod p := 120 * (n : ZMod p) + 32
  let f : (ZMod p)[X] := C 5 * X ^ 2 - C t
  let g : (ZMod p)[X] := C 3 * X ^ 2
  have hf : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_C_mul c5, degree_X_pow]; rfl
    · rw [degree_C_mul c5, degree_X_pow]
      exact degree_C_le.trans_lt (by decide)
  have hg : g.degree = 2 := by
    dsimp [g]
    rw [degree_C_mul c3, degree_X_pow]; rfl
  obtain ⟨y,z,h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hsum : 5 * y ^ 2 + 3 * z ^ 2 = t := by
    simp [f,g] at h
    linear_combination h
  let b : ℤ_[p] := y.val
  let c : ℤ_[p] := z.val
  let u := 120 * (n : ℤ_[p]) + 47 - 5 * b ^ 2 - 3 * c ^ 2
  have hmap : PadicInt.toZMod (15 - u) = 0 := by
    simp [u,b,c, map_ofNat]
    dsimp [t] at hsum
    linear_combination hsum
  have hsmall : ‖15 - u‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmap
  have hder : ‖2 * (15 : ℤ_[p])‖ = 1 := by
    rw [show 2 * (15 : ℤ_[p]) = ((30 : ℕ) : ℤ_[p]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hp)
  obtain ⟨a, ha, haUnit⟩ := liftSquareUnit 15 u hder hsmall
  dsimp [u] at ha
  exact ⟨a, b, c, by linear_combination ha, Or.inl haUnit⟩

end A287616SmallPrimes

namespace A287616GenusTransport

open Matrix

theorem primitive_mulVec (T : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ)
    (hv : Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1) :
    let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
    Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1 := by
  let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
  change Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1
  let d := Int.gcd (w 0) (Int.gcd (w 1) (w 2))
  have hdiv (i : Fin 3) : (d : ℤ) ∣ w i := by
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  let U := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
  have hInv : U *ᵥ w = v := by
    change U *ᵥ ((T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have hProd : U * (T : Matrix (Fin 3) (Fin 3) ℤ) = 1 := T.inv_val
    simp [hProd]
  have hback (i : Fin 3) : (d : ℤ) ∣ v i := by
    rw [← hInv]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv j) _
  have hfinal := Int.dvd_gcd (hback 0) (Int.dvd_coe_gcd (hback 1) (hback 2))
  rw [hv] at hfinal
  exact Nat.dvd_one.mp hfinal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem finite_nonisotropic : ∀ x y : ZMod 5,
    3 * x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

theorem no_primitive_zero_at_five (a b c : ℤ_[5])
    (h : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 0) :
    ¬ (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  let red := PadicInt.toZMod (p := 5)
  have hzero (z : ℤ_[5]) : red z = 0 ↔ (5 : ℤ_[5]) ∣ z := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    norm_num
  have hc : red c = 0 := by
    have hz := congrArg red h
    have hc3 : 3 * red c ^ 2 = 0 := by
      simpa [map_ofNat, show (15 : ZMod 5) = 0 by decide, show (5 : ZMod 5) = 0 by decide] using hz
    rcases mul_eq_zero.mp hc3 with hbad | hsq
    · exact ((by decide : (3 : ZMod 5) ≠ 0) hbad).elim
    · rw [pow_two] at hsq
      exact (mul_eq_zero.mp hsq).elim id id
  obtain ⟨d, hd⟩ := (hzero c).mp hc
  have h5 : (5 : ℤ_[5]) ≠ 0 := by exact_mod_cast (by decide : (5 : ℕ) ≠ 0)
  have hdiv : 3 * a ^ 2 + b ^ 2 + 15 * d ^ 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h5
    rw [hd] at h
    linear_combination h
  have hab : 3 * red a ^ 2 + red b ^ 2 = 0 := by
    simpa [map_ofNat, show (15 : ZMod 5) = 0 by decide] using congrArg red hdiv
  obtain ⟨ha,hb⟩ := finite_nonisotropic _ _ hab
  have nonunit (z : ℤ_[5]) (hz : red z = 0) (hu : IsUnit z) : False := by
    have hred := hu.map red
    rw [hz] at hred
    exact not_isUnit_zero hred
  exact fun hu => hu.elim (nonunit a ha) (fun hw => hw.elim (nonunit b hb) (nonunit c hc))

theorem positive_of_primitive_local {m : ℤ}
    (hreal : ∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ))
    (hfive : ∃ a b c : ℤ_[5], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[5]) ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c)) : 0 < m := by
  obtain ⟨a,b,c,he⟩ := hreal
  have hreal' : (0 : ℝ) ≤ m := by rw [← he]; positivity
  have hnonneg : 0 ≤ m := by exact_mod_cast hreal'
  obtain ⟨i,j,k,hijk,hu⟩ := hfive
  refine lt_of_le_of_ne hnonneg ?_
  intro hm
  rw [← hm, Int.cast_zero] at hijk
  exact no_primitive_zero_at_five i j k hijk hu

private def baseGram : Matrix (Fin 3) (Fin 3) ℤ := !![15, 0, 0; 0, 5, 0; 0, 0, 3]

private def InGenus (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M.IsSymm ∧
  (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
    M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℝ) * (T : Matrix _ _ _)) ∧
  (∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
    M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _))

theorem genus_det {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : InGenus M) : M.det = 225 := by
  have hbase : baseGram.det = 225 := by
    rw [Matrix.det_fin_three]
    change (15 : ℤ) * 5 * 3 - 15 * 0 * 0 - 0 * 0 * 3 + 0 * 0 * 0 + 0 * 0 * 0 - 0 * 5 * 0 = 225
    norm_num
  obtain ⟨-, ⟨T, hT⟩, hlocal⟩ := hM
  have hr := congrArg Matrix.det hT
  simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hr
  have hTne : ((T : Matrix (Fin 3) (Fin 3) ℝ).det) ≠ 0 := (Matrix.isUnits_det_units T).ne_zero
  have hpos : 0 < M.det := by
    have hp : 0 < (M.det : ℝ) := by
      rw [hr]
      calc
        0 < ((225 : ℤ) : ℝ) * (T : Matrix (Fin 3) (Fin 3) ℝ).det ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hTne)
        _ = _ := by ring
    exact_mod_cast hp
  let n := M.det.toNat
  have hn : (n : ℤ) = M.det := Int.toNat_of_nonneg hpos.le
  have hn₀ : n ≠ 0 := by omega
  have hpow (p k : ℕ) (hp : p.Prime) : p ^ k ∣ n ↔ p ^ k ∣ 225 := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := hlocal p
    have hu := congrArg Matrix.det hU
    simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hu
    have hu₁ : ‖(U : Matrix (Fin 3) (Fin 3) ℤ_[p]).det‖ = 1 :=
      PadicInt.isUnit_iff.mp (Matrix.isUnits_det_units U)
    have hnorm : ‖(M.det : ℤ_[p])‖ = ‖((225 : ℤ) : ℤ_[p])‖ := by
      rw [hu, norm_mul, norm_mul, hu₁, one_mul, mul_one]
    have hInt : (((p ^ k : ℕ) : ℤ) ∣ M.det) ↔ (((p ^ k : ℕ) : ℤ) ∣ (225 : ℤ)) := by
      simp only [Nat.cast_pow]
      rw [← PadicInt.norm_int_le_pow_iff_dvd, hnorm, PadicInt.norm_int_le_pow_iff_dvd]
    rw [← hn] at hInt
    exact_mod_cast hInt
  have hNat : n = 225 := by
    apply Nat.eq_of_factorization_eq hn₀ (by decide)
    intro p
    by_cases hp : p.Prime
    · apply le_antisymm
      · exact (hp.pow_dvd_iff_le_factorization (by decide)).mp
          ((hpow p (n.factorization p) hp).mp ((hp.pow_dvd_iff_le_factorization hn₀).mpr le_rfl))
      · exact (hp.pow_dvd_iff_le_factorization hn₀).mp
          ((hpow p ((225 : ℕ).factorization p) hp).mpr ((hp.pow_dvd_iff_le_factorization (by decide)).mpr le_rfl))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

private def PrimitiveGenusRepresentation : Prop :=
  ∀ m : ℤ, 0 < m →
    (∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ)) →
    (∀ (p : ℕ) [Fact p.Prime], ∃ a b c : ℤ_[p],
      15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[p]) ∧
        (IsUnit a ∨ IsUnit b ∨ IsUnit c)) →
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ), InGenus M ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1

private def GenusClassification : Prop :=
  ∀ M, InGenus M →
    (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ, ∀ v : Fin 3 → ℤ,
      let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 15 * (w 0) ^ 2 + 5 * (w 1) ^ 2 + 3 * (w 2) ^ 2) ∨
    (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ, ∀ v : Fin 3 → ℤ,
      let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 2 * (w 0) ^ 2 - 2 * w 0 * w 1 + 8 * (w 1) ^ 2 + 15 * (w 2) ^ 2)

theorem primitive_genus_reduction : PrimitiveGenusRepresentation → GenusClassification →
    ∀ m : ℤ,
      (∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ)) →
      (∀ (p : ℕ) [Fact p.Prime], ∃ a b c : ℤ_[p],
        15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[p]) ∧
          (IsUnit a ∨ IsUnit b ∨ IsUnit c)) →
      (∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = m ∧
        Int.gcd u (Int.gcd v w) = 1) ∨
      (∃ x y z : ℤ, 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = m ∧
        Int.gcd x (Int.gcd y z) = 1) := by
  intro localGlobal classify m hreal hlocal
  obtain ⟨M,v,hM,hm,hv⟩ := localGlobal m (positive_of_primitive_local hreal (hlocal 5)) hreal hlocal
  rcases classify M hM with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_,_,_,(hT v).symm.trans hm,primitive_mulVec T v hv⟩
  · exact Or.inr ⟨_,_,_,(hT v).symm.trans hm,primitive_mulVec T v hv⟩

end A287616GenusTransport

/- The two basis-reduction lemmas were given above in the proof for k=4. -/

namespace A287616GenusCertificate

open Finset

private def value (a b c d e f x y z : ℤ) : ℤ :=
  a*x*x + b*y*y + c*z*z - 2*d*y*z - 2*e*x*z - 2*f*x*y

private def residueCount (m : ℕ) (r a b c d e f : ℤ) : ℕ :=
  ((univ : Finset (Fin m × Fin m × Fin m)).filter fun xyz =>
    value a b c d e f xyz.1.val xyz.2.1.val xyz.2.2.val % (m : ℤ) = r).card

private def isRepresentative (a b c d e f : ℤ) : Prop :=
  (a = 3 ∧ b = 5 ∧ c = 15 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∨
    (a = 2 ∧ b = 8 ∧ c = 15 ∧ d = 0 ∧ e = 0 ∧ f = 1)

local instance (a b c d e f : ℤ) : Decidable (isRepresentative a b c d e f) := by
  unfold isRepresentative
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem finite_certificate :
    ∀ (aa : Fin 11) (bb : Fin ((1125 / aa.val).sqrt + 1)) (dd : Fin (bb.val + 1))
      (ee ff : Fin (aa.val / 2 + 1)),
      let a : ℤ := aa.val
      let b : ℤ := bb.val
      let d : ℤ := (dd.val : ℤ) - (bb.val : ℤ) / 2
      let e : ℤ := ee.val
      let f : ℤ := ff.val
      let c := (225 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f)
      0 < a → a ≤ b → b ≤ c → a*b*c ≤ 1125 →
      2*|d| ≤ b → 2*e ≤ a → 2*f ≤ a →
      a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225 →
      residueCount 3 0 a b c d e f = 9 → residueCount 3 1 a b c d e f = 0 →
      residueCount 4 0 a b c d e f = 24 → isRepresentative a b c d e f := by
  intro a
  fin_cases a <;> decide +kernel

theorem classify_reduced {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 1125) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a)
    (hdet : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225)
    (h30 : residueCount 3 0 a b c d e f = 9)
    (h31 : residueCount 3 1 a b c d e f = 0)
    (h40 : residueCount 4 0 a b c d e f = 24) : isRepresentative a b c d e f := by
  have ha11 : a < 11 := by
    by_contra! h
    have hab121 : 121 ≤ a*b := by
      have hh := mul_le_mul h (h.trans hab) (by norm_num) ha.le
      norm_num at hh
      exact hh
    have hh := mul_le_mul hab121 (h.trans (hab.trans hbc)) (by norm_num) (by positivity : 0 ≤ a*b)
    norm_num at hh
    omega
  have hb0 := ha.le.trans hab
  have hbMax : b.toNat ≤ (1125 / a.toNat).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < a.toNat)]
    have h := (mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb0)).trans hprod
    have h' : b*b*a ≤ 1125 := by linarith only [h]
    exact_mod_cast (show ((b.toNat : ℤ) * (b.toNat : ℤ) * (a.toNat : ℤ)) ≤ (1125 : ℤ) by
      simpa only [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg ha.le] using h')
  have hdL : -(b / 2) ≤ d := by
    have hh := neg_abs_le d
    omega
  have hdU : d ≤ b / 2 := by
    have hh := le_abs_self d
    omega
  have hden : a*b - f*f ≠ 0 := by
    have hff := mul_self_lt_mul_self hf0 (by omega : f < a)
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    omega
  have hc : (225 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f) = c := by
    have h := show 225 + a*d*d + b*e*e + 2*d*e*f = c * (a*b - f*f) by
      linear_combination -hdet
    rw [h, Int.mul_ediv_cancel _ hden]
  let aa : Fin 11 := ⟨a.toNat, by omega⟩
  let bb : Fin ((1125 / aa.val).sqrt + 1) := ⟨b.toNat, Nat.lt_succ_of_le hbMax⟩
  let dd : Fin (bb.val + 1) := ⟨(d+b/2).toNat, by change (d+b/2).toNat < b.toNat + 1; omega⟩
  let ee : Fin (aa.val / 2 + 1) := ⟨e.toNat, by change e.toNat < a.toNat / 2 + 1; omega⟩
  let ff : Fin (aa.val / 2 + 1) := ⟨f.toNat, by change f.toNat < a.toNat / 2 + 1; omega⟩
  have ha' : (aa.val : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb' : (bb.val : ℤ) = b := Int.toNat_of_nonneg (ha.le.trans hab)
  have hd' : (dd.val : ℤ) - (bb.val : ℤ) / 2 = d := by
    have h : (dd.val : ℤ) = d + b / 2 := Int.toNat_of_nonneg (by omega)
    rw [h,hb']; ring
  have he' : (ee.val : ℤ) = e := Int.toNat_of_nonneg he0
  have hf' : (ff.val : ℤ) = f := Int.toNat_of_nonneg hf0
  have h := finite_certificate aa bb dd ee ff
  dsimp only at h
  rw [hd',ha',hb',he',hf',hc] at h
  exact h ha hab hbc hprod hd he hf hdet h30 h31 h40

open Matrix

private def gram (a b c d e f : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, -f, -e; -f, b, -d; -e, -d, c]

private def tripleEquiv (R : Type*) : R × R × R ≃ (Fin 3 → R) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by cases x; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private theorem gram_value {m : ℕ} (a b c d e f : ℤ) (x y z : ℕ) :
    let v : Fin 3 → ZMod m := ![(x : ZMod m), (y : ZMod m), (z : ZMod m)]
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) =
      (value a b c d e f (x : ℤ) y z : ZMod m) := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change (x : ZMod m) * ((a : ZMod m) * x + (-f : ℤ) * y + (-e : ℤ) * z) +
    (y : ZMod m) * (((-f : ℤ) : ZMod m) * x + (b : ZMod m) * y + (-d : ℤ) * z) +
    (z : ZMod m) * (((-e : ℤ) : ZMod m) * x + ((-d : ℤ) : ZMod m) * y + (c : ZMod m) * z) = _
  push_cast [value]
  ring

theorem residue_count_as_gram {m : ℕ} [NeZero m] {r : ℤ} (hr : 0 ≤ r) (hrm : r < m)
    (a b c d e f : ℤ) : residueCount m r a b c d e f =
      Fintype.card {v : Fin 3 → ZMod m //
        v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) = (r : ZMod m)} := by
  let E : Fin m × Fin m × Fin m ≃ (Fin 3 → ZMod m) :=
    ((residues m).prodCongr ((residues m).prodCongr (residues m))).trans (tripleEquiv _)
  unfold residueCount
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (E.subtypeEquiv ?_)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)] ⬝ᵥ
      ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ
        ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)]) = (r : ZMod m)
  rw [gram_value, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hr hrm]

private def matrixEquiv {R : Type*} [CommRing R] (T : Matrix.GeneralLinearGroup (Fin 3) R) :
    (Fin 3 → R) ≃ (Fin 3 → R) where
  toFun v := (T : Matrix _ _ _) *ᵥ v
  invFun v := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _) *ᵥ v
  left_inv v := by
    dsimp only
    have hT : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        (T : Matrix (Fin 3) (Fin 3) R) = 1 := T.inv_val
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]
  right_inv v := by
    dsimp only
    have hT : (T : Matrix (Fin 3) (Fin 3) R) *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]

theorem card_of_gram_congruence {m : ℕ} [NeZero m] (r : ZMod m)
    (A B : Matrix (Fin 3) (Fin 3) (ZMod m)) (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod m))
    (h : A = (T : Matrix _ _ _)ᵀ * B * (T : Matrix _ _ _)) :
    Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (A *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (B *ᵥ v) = r} := by
  apply Fintype.card_congr ((matrixEquiv T).subtypeEquiv ?_)
  intro v
  change v ⬝ᵥ (A *ᵥ v) = r ↔ ((T : Matrix _ _ _) *ᵥ v) ⬝ᵥ (B *ᵥ ((T : Matrix _ _ _) *ᵥ v)) = r
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem descend_congruence {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {A B : Matrix (Fin 3) (Fin 3) ℤ} (T : Matrix.GeneralLinearGroup (Fin 3) R)
    (h : A.map (Int.castRingHom R) = (T : Matrix _ _ _)ᵀ * B.map (Int.castRingHom R) * (T : Matrix _ _ _)) :
    let U := Matrix.GeneralLinearGroup.map φ T
    A.map (Int.castRingHom S) = (U : Matrix _ _ _)ᵀ * B.map (Int.castRingHom S) * (U : Matrix _ _ _) := by
  dsimp only
  have h' := congrArg φ.mapMatrix h
  rw [map_mul, map_mul] at h'
  have hA : φ.mapMatrix (A.map (Int.castRingHom R)) = A.map (Int.castRingHom S) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hB : φ.mapMatrix (B.map (Int.castRingHom R)) = B.map (Int.castRingHom S) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hA, hB] at h'
  exact h'

theorem classify_reduced_padic {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 1125) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a) (hdet : (gram a b c d e f).det = 225)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      (gram a b c d e f).map (Int.castRingHom ℤ_[p]) =
        (T : Matrix _ _ _)ᵀ * (gram 15 5 3 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    isRepresentative a b c d e f := by
  obtain ⟨T,hT⟩ := hloc 3
  obtain ⟨U,hU⟩ := hloc 2
  let T' := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 3)) T
  let U' := Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) 2) U
  have h3 := descend_congruence (PadicInt.toZMod (p := 3)) T hT
  have h4 := descend_congruence (PadicInt.toZModPow (p := 2) 2) U hU
  have hc3 (r : ℤ) (hr : 0 ≤ r) (hlt : r < 3) :
      residueCount 3 r a b c d e f = residueCount 3 r 15 5 3 0 0 0 := by
    rw [residue_count_as_gram hr hlt, residue_count_as_gram hr hlt]
    exact card_of_gram_congruence (r : ZMod 3) _ _ T' h3
  have hc4 : residueCount 4 0 a b c d e f = residueCount 4 0 15 5 3 0 0 0 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num),
      residue_count_as_gram (by norm_num) (by norm_num)]
    exact card_of_gram_congruence ((0 : ℤ) : ZMod 4) _ _ U' h4
  refine classify_reduced ha hab hbc hprod hd he0 he hf0 hf ?_
    ((hc3 0 (by norm_num) (by norm_num)).trans (by decide))
    ((hc3 1 (by norm_num) (by norm_num)).trans (by decide)) (hc4.trans (by decide))
  rw [Matrix.det_fin_three] at hdet
  change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 225 at hdet
  linear_combination hdet

end A287616GenusCertificate

namespace A287616ClassifyGenus

open Matrix Finset
open TernaryBasisReduction
open A287616GenusCertificate (gram)

private theorem gram_eval {R : Type*} [CommRing R] (a b c d e f : ℤ) (v : Fin 3 → R) :
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom R) *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change v 0 * ((a : R) * v 0 + (-f : ℤ) * v 1 + (-e : ℤ) * v 2) +
    v 1 * (((-f : ℤ) : R) * v 0 + (b : R) * v 1 + (-d : ℤ) * v 2) +
    v 2 * (((-e : ℤ) : R) * v 0 + ((-d : ℤ) : R) * v 1 + (c : R) * v 2) = _
  push_cast
  ring

private theorem cast_eval (M : Gram) (v : Fin 3 → ℤ) :
    ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℝ) =
      (fun i => (v i : ℝ)) ⬝ᵥ (M.map (Int.castRingHom ℝ) *ᵥ fun i => (v i : ℝ)) := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply, Int.coe_castRingHom]

private theorem positive_eval {M : Gram} (T : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hM : M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
    (v : Fin 3 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (M *ᵥ v) := by
  have h' : 0 < ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℝ) := by
    rw [cast_eval, hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm, gram_eval]
    let w := (T : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fun i => (v i : ℝ)
    have hw : w ≠ 0 := by
      intro h
      have he := congrArg (fun x => ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) h
      dsimp only [w] at he
      have hmul : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (T : Matrix (Fin 3) (Fin 3) ℝ) = 1 := T.inv_val
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at he
      apply hv
      funext i
      have hi := congrFun he i
      change (v i : ℝ) = 0 at hi
      change v i = 0
      exact_mod_cast hi
    norm_num only [Int.cast_ofNat, Int.cast_zero, mul_zero, zero_mul, sub_zero]
    change 0 < (15 : ℝ) * (w 0)^2 + 5*(w 1)^2 + 3*(w 2)^2
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra! h
      apply hw
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rcases hw' with h | h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 0),
      sq_nonneg (w 1), sq_nonneg (w 2)]
  exact_mod_cast h'

private theorem basis_congruence {R : Type*} [CommRing R] {M : Gram} (T : IntegralBasis)
    (S : Matrix.GeneralLinearGroup (Fin 3) R)
    (h : M.map (Int.castRingHom R) = (S : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom R) * (S : Matrix _ _ _)) :
    let U := S * Matrix.GeneralLinearGroup.map (Int.castRingHom R) T
    (changeBasis M T).map (Int.castRingHom R) = (U : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom R) * (U : Matrix _ _ _) := by
  rw [map_change, h]
  simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]

private theorem eval_gram_int (a b c d e f : ℤ) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (gram a b c d e f *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simpa [Matrix.map_id] using (gram_eval (R := ℤ) a b c d e f v)

theorem classify (M : Gram) (hSymm : M.IsSymm) (hDet : M.det = 225)
    (hReal : ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _)ᵀ *
        (gram 15 5 3 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
    (hLocal : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _)ᵀ *
        (gram 15 5 3 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 15*(w 0)^2 + 5*(w 1)^2 + 3*(w 2)^2) ∨
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 2*(w 0)^2 - 2*w 0*w 1 + 8*(w 1)^2 + 15*(w 2)^2) := by
  obtain ⟨R,hR⟩ := hReal
  obtain ⟨S,hmin,hab,hbc,hf0,he0⟩ := reduction_basis M (by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (positive_eval R hR v hv).le)
  let N := changeBasis M S
  have hnSymm := change_symm hSymm S
  have ha : 0 < N 0 0 := by
    have hv : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ≠ 0 := by
      intro he
      have := congrFun he 0
      simp at this
    have hp := positive_eval (R * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) S)
      (basis_congruence S R hR) _ hv
    simpa [dotProduct, Matrix.mulVec, Pi.single, Function.update] using hp
  let a := N 0 0
  let b := N 1 1
  let c := N 2 2
  let d := -N 1 2
  let e := -N 0 2
  let f := -N 0 1
  have hN : N = gram a b c d e f := by
    have h10 : N 1 0 = N 0 1 := congrFun (congrFun hnSymm.eq 0) 1
    have h20 : N 2 0 = N 0 2 := congrFun (congrFun hnSymm.eq 0) 2
    have h21 : N 2 1 = N 1 2 := congrFun (congrFun hnSymm.eq 1) 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | (change _ = -(-_); rw [neg_neg]; first | rfl | assumption)
  have hDetS : (S : Gram).det * (S : Gram).det = 1 := by
    rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units S) with h | h <;> simp [h]
  have hDetN : N.det = 225 := by
    simp only [N, changeBasis, Matrix.det_mul, Matrix.det_transpose, hDet]
    rw [mul_comm ((S : Gram).det) 225, mul_assoc, hDetS, mul_one]
  have hpoly : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225 := by
    rw [hN, Matrix.det_fin_three] at hDetN
    change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 225 at hDetN
    linear_combination hDetN
  have hd : 2*|d| ≤ b := by
    simpa [d,b] using trace_minimal_off_diagonal hnSymm hmin (show (1 : Fin 3) ≠ 2 by decide)
  have he : 2*e ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 2 by decide)
    dsimp [e,a]
    linarith [neg_abs_le (N 0 2)]
  have hf : 2*f ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 1 by decide)
    dsimp [f,a]
    linarith [neg_abs_le (N 0 1)]
  have ht : 2*(d+e+f) ≤ a+b := by
    have hh := trace_minimal_triple hnSymm hmin
    dsimp [a,b,d,e,f]
    linarith
  have hbound : a*b*c ≤ 1125 := by
    have hh : a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
      exact_mod_cast TernaryReducedBound.determinant_lower
        (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ)) (e := (e : ℝ)) (f := (f : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
        (by exact_mod_cast neg_nonneg.mpr he0) (by exact_mod_cast neg_nonneg.mpr hf0) (by exact_mod_cast he)
        (by exact_mod_cast hf) (by exact_mod_cast ht)
    rw [hpoly] at hh
    exact hh
  have hrep := A287616GenusCertificate.classify_reduced_padic ha hab hbc hbound hd
    (neg_nonneg.mpr he0) he (neg_nonneg.mpr hf0) hf (by rw [← hN]; exact hDetN) (by
      intro p hp
      obtain ⟨T,hT⟩ := hLocal p
      refine ⟨T * Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[p]) S, ?_⟩
      rw [← hN]
      exact basis_congruence S T hT)
  rcases hrep with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
  · change a = 3 at h1
    change b = 5 at h2
    change c = 15 at h3
    change e = 0 at h5
    change f = 0 at h6
    let P := relabel (Equiv.swap (0 : Fin 3) 2)
    let T := S * P
    have hT : changeBasis M T = gram 15 5 3 0 0 0 := by
      change changeBasis M (S * P) = _
      rw [← change_mul, show changeBasis M S = N from rfl, hN, h1,h2,h3,h4,h5,h6,
        relabel_entries]
      decide
    apply Or.inl
    refine ⟨T⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 15 5 3 0 0 0) T⁻¹ = M := by
      rw [← hT, change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    simpa only [Int.cast_ofNat, Int.cast_zero, mul_zero, zero_mul, sub_zero] using
      eval_gram_int 15 5 3 0 0 0 ((T⁻¹ : IntegralBasis) *ᵥ v)
  · change a = 2 at h1
    change b = 8 at h2
    change c = 15 at h3
    change e = 0 at h5
    change f = 1 at h6
    rw [h1,h2,h3,h4,h5,h6] at hN
    apply Or.inr
    refine ⟨S⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 2 8 15 0 0 1) S⁻¹ = M := by
      rw [← hN]
      change changeBasis (changeBasis M S) S⁻¹ = M
      rw [change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    have hh := eval_gram_int 2 8 15 0 0 1 ((S⁻¹ : IntegralBasis) *ᵥ v)
    linear_combination hh

end A287616ClassifyGenus

open Matrix

private theorem diagonal_progression_value {K : Type*} [CommRing K] (a b c : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ
      (A287616GenusTransport.baseGram.map (Int.castRingHom K) *ᵥ ![a, b, c]) =
      15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 := by
  simp [A287616GenusTransport.baseGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring
theorem subH1 : Transfer.Patching := by
  intro n
  let Q := A287616GenusTransport.baseGram
  let m := 120 * (n : ℤ) + 47
  have hQ : Q.IsSymm := by
    change Qᵀ = Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : m ≠ 0 := by dsimp [m]; positivity
  obtain ⟨a, b, c, hr⟩ := A287616RationalProgression.rational_rep_120n_add_47 n
  have hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ) := by
    refine ⟨![a, b, c], (diagonal_progression_value a b c).trans ?_⟩
    simpa [m] using hr
  have hp (p : ℕ) [Fact p.Prime] : ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i) := by
    have h := if hd : p ∣ 30 then A287616SmallPrimes.smallPrimes n p hd
      else A287616SmallPrimes.otherPrimes n p hd
    obtain ⟨d, e, f, hd, hu⟩ := h
    refine ⟨![d, e, f], (diagonal_progression_value d e f).trans ?_, ?_⟩
    · simpa [m] using hd
    · rcases hu with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  obtain ⟨M, v, hs, hre, hloc, hv, hprim⟩ :=
    PrimitiveGenusAssembly.integral_genus_from_rational_and_primitive_local Q hQ m hm hrat hp
  have hgen : A287616GenusTransport.InGenus M := ⟨hs, hre, hloc⟩
  have hdet := A287616GenusTransport.genus_det hgen
  rcases A287616ClassifyGenus.classify M hs hdet hre hloc with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_, _, _, (hT v).symm.trans hv, A287616GenusTransport.primitive_mulVec T v hprim⟩
  · exact Or.inr ⟨_, _, _, (hT v).symm.trans hv, A287616GenusTransport.primitive_mulVec T v hprim⟩

-- `H2`, adapted from `proofs/OeisA287616.conjecture.R1.H1.R1.H2.lean`.

namespace Escape

theorem gcd_one_of (x y z : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False) :
    Int.gcd x (Int.gcd y z) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpd2 : (p : ℤ) ∣ (Int.gcd x (Int.gcd y z) : ℤ) := Int.natCast_dvd_natCast.2 hpd
  have h1 : (p : ℤ) ∣ x := hpd2.trans (Int.gcd_dvd_left _ _)
  have h2 : (p : ℤ) ∣ (Int.gcd y z : ℤ) := hpd2.trans (Int.gcd_dvd_right _ _)
  exact h p hp h1 (h2.trans (Int.gcd_dvd_left _ _)) (h2.trans (Int.gcd_dvd_right _ _))

theorem step (N x y z x1 y1 z1 a1 b1 a2 b2 b3 c3 : ℤ) (hN3 : ¬ (3 : ℤ) ∣ N)
    (hg1 : 2 * x1 ^ 2 - 2 * x1 * y1 + 8 * y1 ^ 2 + 15 * z1 ^ 2 = N)
    (h1 : 3 * y = a1 * y1 + b1 * z1) (h2 : 3 * z = a2 * y1 + b2 * z1)
    (h3 : 3 * x = 3 * x1 + b3 * y1 + c3 * z1)
    (hgcd : Int.gcd x (Int.gcd y z) = 1) : Int.gcd x1 (Int.gcd y1 z1) = 1 := by
  apply Escape.gcd_one_of
  intro p hp hx1 hy1 hz1
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply hN3
    have hx3 : (3 : ℤ) ∣ x1 := by exact_mod_cast hx1
    have hy3 : (3 : ℤ) ∣ y1 := by exact_mod_cast hy1
    have hz3 : (3 : ℤ) ∣ z1 := by exact_mod_cast hz1
    have e : 2 * x1 ^ 2 - 2 * x1 * y1 + 8 * y1 ^ 2 + 15 * z1 ^ 2 =
        x1 * (2 * x1 - 2 * y1) + y1 * (8 * y1) + z1 * (15 * z1) := by ring
    rw [← hg1, e]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right hx3 _) (Dvd.dvd.mul_right hy3 _))
      (Dvd.dvd.mul_right hz3 _)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    have hd2 : p ∣ 3 := by exact_mod_cast hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd2)
  have hy : (p : ℤ) ∣ y := by
    have hd : (p : ℤ) ∣ 3 * y := by
      rw [h1]
      exact dvd_add (Dvd.dvd.mul_left hy1 _) (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hz : (p : ℤ) ∣ z := by
    have hd : (p : ℤ) ∣ 3 * z := by
      rw [h2]
      exact dvd_add (Dvd.dvd.mul_left hy1 _) (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hx : (p : ℤ) ∣ x := by
    have hd : (p : ℤ) ∣ 3 * x := by
      rw [h3]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hx1 _) (Dvd.dvd.mul_left hy1 _))
        (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hd : (p : ℤ) ∣ (Int.gcd x (Int.gcd y z) : ℤ) := Int.dvd_coe_gcd hx (Int.dvd_coe_gcd hy hz)
  rw [hgcd] at hd
  have hd2 : p ∣ 1 := by exact_mod_cast hd
  exact hp.one_lt.ne' (Nat.dvd_one.1 hd2)

theorem assemble (N : ℤ) (hN3 : ¬ (3 : ℤ) ∣ N) : ∀ (k : ℕ) (x y0 z0 : ℤ),
    2 * x ^ 2 - 2 * x * (3 ^ k * y0) + 8 * (3 ^ k * y0) ^ 2 + 15 * (3 ^ k * z0) ^ 2 = N →
    Int.gcd x (Int.gcd (3 ^ k * y0) (3 ^ k * z0)) = 1 → ¬ ((3 : ℤ) ∣ y0 ∧ (3 : ℤ) ∣ z0) →
    ∃ x' y' z' : ℤ, 2 * x' ^ 2 - 2 * x' * y' + 8 * y' ^ 2 + 15 * z' ^ 2 = N ∧
      Int.gcd x' (Int.gcd y' z') = 1 ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z') := by
  intro k
  induction k with
  | zero =>
    intro x y0 z0 hg hgcd hnd
    refine ⟨x, y0, z0, ?_, ?_, hnd⟩
    · simpa using hg
    · simpa using hgcd
  | succ k ih =>
    intro x y0 z0 hg hgcd hnd
    by_cases hc : (3 : ℤ) ∣ y0 - z0
    · have hg1 : 2 * (x - 3 ^ k * (y0 - 2 * z0)) ^ 2 -
          2 * (x - 3 ^ k * (y0 - 2 * z0)) * (3 ^ k * (y0 + 4 * z0)) +
          8 * (3 ^ k * (y0 + 4 * z0)) ^ 2 + 15 * (3 ^ k * (-2 * y0 + z0)) ^ 2 = N := by
        rw [← hg]
        ring
      refine ih (x - 3 ^ k * (y0 - 2 * z0)) (y0 + 4 * z0) (-2 * y0 + z0) hg1 ?_ ?_
      · exact Escape.step N x (3 ^ (k + 1) * y0) (3 ^ (k + 1) * z0) _ _ _ 1 (-4) 2 1 (-1) (-2)
          hN3 hg1 (by ring) (by ring) (by ring) hgcd
      · rintro ⟨h1, h2⟩
        apply hnd
        constructor <;> omega
    · have hg1 : 2 * (x - 3 ^ k * (y0 + 2 * z0)) ^ 2 -
          2 * (x - 3 ^ k * (y0 + 2 * z0)) * (3 ^ k * (y0 - 4 * z0)) +
          8 * (3 ^ k * (y0 - 4 * z0)) ^ 2 + 15 * (3 ^ k * (2 * y0 + z0)) ^ 2 = N := by
        rw [← hg]
        ring
      refine ih (x - 3 ^ k * (y0 + 2 * z0)) (y0 - 4 * z0) (2 * y0 + z0) hg1 ?_ ?_
      · exact Escape.step N x (3 ^ (k + 1) * y0) (3 ^ (k + 1) * z0) _ _ _ 1 4 (-2) 1 (-1) 2
          hN3 hg1 (by ring) (by ring) (by ring) hgcd
      · rintro ⟨h1, h2⟩
        apply hc
        omega

theorem decomp : ∀ (m : ℕ) (y z : ℤ), y.natAbs + z.natAbs = m → (y ≠ 0 ∨ z ≠ 0) →
    ∃ (k : ℕ) (y0 z0 : ℤ), y = 3 ^ k * y0 ∧ z = 3 ^ k * z0 ∧ ¬ ((3 : ℤ) ∣ y0 ∧ (3 : ℤ) ∣ z0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y z hm hne
    by_cases hd : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z
    · obtain ⟨⟨Y, rfl⟩, ⟨Z, rfl⟩⟩ := hd
      have hne2 : Y ≠ 0 ∨ Z ≠ 0 := by omega
      have hlt : Y.natAbs + Z.natAbs < m := by omega
      obtain ⟨k, y0, z0, hy, hz, hnd⟩ := ih _ hlt Y Z rfl hne2
      refine ⟨k + 1, y0, z0, ?_, ?_, hnd⟩
      · rw [hy]
        ring
      · rw [hz]
        ring
    · exact ⟨0, y, z, by simp, by simp, hd⟩

end Escape
theorem subH2 : Transfer.EscapeThree := by
  unfold Transfer.EscapeThree
  intro n x y z hg hgcd _ _
  have hN3 : ¬ (3 : ℤ) ∣ 120 * (n : ℤ) + 47 := by omega
  have hne : y ≠ 0 ∨ z ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hy0, hz0⟩ := hcon
    rw [hy0, hz0] at hg
    have h2 : 2 * x ^ 2 = 120 * (n : ℤ) + 47 := by
      rw [← hg]
      ring
    generalize x ^ 2 = t at h2
    omega
  obtain ⟨k, y0, z0, hy, hz, hnd⟩ := Escape.decomp _ y z rfl hne
  rw [hy, hz] at hg hgcd
  exact Escape.assemble (120 * (n : ℤ) + 47) hN3 k x y0 z0 hg hgcd hnd

theorem seed : Seed := Transfer.assemble subH1 subH2

/-
The remaining mixed-parity case becomes all odd in at most three moves.
First match divisibility of the first and third coordinates by 3 using
Pvw if necessary. Then Puw changes the first coordinate to even, and
Puv produces three odd coordinates. All moves preserve the quadratic
form and primitive gcd; the all-odd state has strictly smaller rank.

The basic gcd, Puv, and residue helpers are adapted from PR 8167.
The moves originate in Cao et al., arXiv:2606.26035, Lemma 8.
The new three-move parity argument is verified below.
-/

namespace Parity

private theorem primitive_from_scaled_inverse {n x y z d : ℕ} {u v w a b c : ℤ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hn : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 47)
    (hprim : Int.gcd u (Int.gcd v w) = 1)
    (hx : x = a.natAbs) (hy : y = b.natAbs) (hz : z = c.natAbs)
    (hback : ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ c →
      p ∣ (d : ℤ) * u ∧ p ∣ (d : ℤ) * v ∧ p ∣ (d : ℤ) * w) :
    x.gcd (y.gcd z) = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
  intro p hp hpg
  have px := Nat.dvd_trans hpg (Nat.gcd_dvd_left x (y.gcd z))
  have pyz := Nat.dvd_trans hpg (Nat.gcd_dvd_right x (y.gcd z))
  have py := Nat.dvd_trans pyz (Nat.gcd_dvd_left y z)
  have pz := Nat.dvd_trans pyz (Nat.gcd_dvd_right y z)
  have pq : p ∣ 120 * n + 47 := by
    rw [← hn]
    have dx : p ∣ 15 * x ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left px x) 15
    have dy : p ∣ 5 * y ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left py y) 5
    have dz : p ∣ 3 * z ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pz z) 3
    exact Nat.dvd_add (Nat.dvd_add dx dy) dz
  have hp2 : p ≠ 2 := fun he => (by omega : ¬ 2 ∣ 120 * n + 47) (he ▸ pq)
  have hp3 : p ≠ 3 := fun he => (by omega : ¬ 3 ∣ 120 * n + 47) (he ▸ pq)
  have hpd : ¬ (p : ℤ) ∣ (d : ℤ) := by
    intro h
    have hn : p ∣ d := by exact_mod_cast h
    rcases hd with rfl | rfl | rfl
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hn)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hn)
    · have htwo : p ∣ 2 := (hp.dvd_mul.1 (show p ∣ 2 * 2 from hn)).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
  have pin : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha : (p : ℤ) ∣ a := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hx] using px)
  have hb : (p : ℤ) ∣ b := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hy] using py)
  have hc : (p : ℤ) ∣ c := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hz] using pz)
  obtain ⟨hu, hv, hw⟩ := hback p ha hb hc
  have h := Int.dvd_gcd ((pin.dvd_mul.1 hu).resolve_left hpd)
    (Int.dvd_coe_gcd ((pin.dvd_mul.1 hv).resolve_left hpd) ((pin.dvd_mul.1 hw).resolve_left hpd))
  rw [hprim] at h
  exact hp.not_dvd_one h

private theorem pair_uv (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 2 = ((v : ℤ) * s) % 2)
    (n : ℕ) (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 47)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := ((u : ℤ) + (v : ℤ) * s) / 2
    let b := (3 * (u : ℤ) - (v : ℤ) * s) / 2
    15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 47 ∧
      a.natAbs.gcd (b.natAbs.gcd w) = 1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (U + V * s) / 2
  let b := (3 * U - V * s) / 2
  have ha : 2 * a = U + V * s := by dsimp [a, U, V]; omega
  have hb : 2 * b = 3 * U - V * s := by dsimp [b, U, V]; omega
  have hn' : 15 * U ^ 2 + 5 * V ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 47 := by
    dsimp [U, V, W]; exact_mod_cast hn
  have hsq : s ^ 2 = 1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hn'' : 15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 47 := by
    have hscaled : 4 * (15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 - (120 * (n : ℤ) + 47)) = 0 := by
      linear_combination 15 * (2 * a + (U + V * s)) * ha +
        5 * (2 * b + (3 * U - V * s)) * hb + 4 * hn' + 20 * V ^ 2 * hsq
    omega
  have hnat : 15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 47 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by simp
    exact_mod_cast (show 15 * (a.natAbs : ℤ) ^ 2 + 5 * (b.natAbs : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 =
      120 * (n : ℤ) + 47 by simpa only [hcast] using hn'')
  have hprim' : Int.gcd U (Int.gcd V W) = 1 := by simpa [U, V, W] using hprim
  refine ⟨hnat, primitive_from_scaled_inverse (d := 2) (a := a) (b := b) (c := W)
    (Or.inl rfl) hnat hprim' rfl rfl rfl ?_⟩
  intro p hpa hpb hpc
  have h1 : 2 * U = a + b := by omega
  have h2 : 2 * (V * s) = 3 * a - b := by omega
  refine ⟨h1 ▸ dvd_add hpa hpb, ?_, dvd_mul_of_dvd_right hpc 2⟩
  have hps : p ∣ 2 * (V * s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpa 3) hpb
  rcases hs with h | h
  · simpa [h] using hps
  · simpa [h] using hps

private theorem natAbs_odd {z : ℤ} (hz : z % 2 = 1) : z.natAbs % 2 = 1 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem sq_mod_eight (x : ℕ) :
    x ^ 2 % 8 = if x % 2 = 1 then 1 else if x % 4 = 2 then 4 else 0 := by
  rw [Nat.pow_mod, show x % 2 = (x % 8) % 2 by omega,
    show x % 4 = (x % 8) % 4 by omega]
  have he : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases he with he | he | he | he | he | he | he | he <;> rw [he] <;> decide

set_option maxHeartbeats 4000000 in
private theorem odd_third_of_even_first {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 47)
    (hu : u % 2 = 0) : v % 2 = 0 ∧ w % 2 = 1 ∧ (u + v) % 4 = 2 := by
  have h8 : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2) % 8 = 7 := by rw [hn]; omega
  have U := sq_mod_eight u
  have V := sq_mod_eight v
  have W := sq_mod_eight w
  simp only [hu, Nat.zero_ne_one, if_false] at U
  by_cases hu4 : u % 4 = 2 <;> simp only [hu4, if_true, if_false] at U <;>
    by_cases hv : v % 2 = 1 <;> simp only [hv, if_true, if_false] at V <;>
    by_cases hv4 : v % 4 = 2 <;> (try simp only [hv4, if_true, if_false] at V) <;>
    by_cases hw : w % 2 = 1 <;> simp only [hw, if_true, if_false] at W <;>
    by_cases hw4 : w % 4 = 2 <;> (try simp only [hw4, if_true, if_false] at W) <;> omega

private theorem oddify_third {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 47)
    (hprim : u.gcd (v.gcd w) = 1) (hu : u % 2 = 0) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 47 ∧
      x.gcd (y.gcd z) = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  obtain ⟨hv, hw, hs⟩ := odd_third_of_even_first hn hu
  have he : (u : ℤ) % 2 = ((v : ℤ) * 1) % 2 := by omega
  obtain ⟨hq, hp⟩ := pair_uv u v w 1 (Or.inl rfl) he n hn hprim
  refine ⟨_, _, w, hq, hp, natAbs_odd ?_, natAbs_odd ?_, hw⟩ <;>
    simp only [mul_one] <;> omega

set_option maxHeartbeats 2000000 in
private theorem pair_uw (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 3 = ((w : ℤ) * s) % 3)
    (n : ℕ) (hn : 15*u^2 + 5*v^2 + 3*w^2 = 120*n+47)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := (2*(u : ℤ)+(w : ℤ)*s)/3
    let c := (5*(u : ℤ)-2*((w : ℤ)*s))/3
    15*a.natAbs^2+5*v^2+3*c.natAbs^2=120*n+47 ∧
      a.natAbs.gcd (v.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (2*U+W*s)/3
  let c := (5*U-2*(W*s))/3
  have ha : 3*a=2*U+W*s := by dsimp [a,U,W]; omega
  have hc : 3*c=5*U-2*(W*s) := by dsimp [c,U,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=120*(n : ℤ)+47 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*a^2+5*V^2+3*c^2=120*(n : ℤ)+47 := by
    have hh : 9*(15*a^2+5*V^2+3*c^2-(120*(n : ℤ)+47))=0 := by
      linear_combination 15*(3*a+(2*U+W*s))*ha +
        3*(3*c+(5*U-2*(W*s)))*hc + 9*hn' + 27*W^2*hsq
    omega
  have hnat : 15*a.natAbs^2+5*v^2+3*c.natAbs^2=120*n+47 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(a.natAbs : ℤ)^2+5*(v : ℤ)^2+3*(c.natAbs : ℤ)^2=
      120*(n : ℤ)+47 by simpa only [hcast] using hq)
  have hp : Int.gcd U (Int.gcd V W)=1 := by simpa [U,V,W] using hprim
  refine ⟨hnat, primitive_from_scaled_inverse (d:=3) (a:=a) (b:=V) (c:=c)
    (Or.inr (Or.inl rfl)) hnat hp rfl rfl rfl ?_⟩
  intro p hpa hpv hpc
  have h1 : 3*U=2*a+c := by omega
  have h2 : 3*(W*s)=5*a-2*c := by omega
  refine ⟨h1 ▸ dvd_add (dvd_mul_of_dvd_right hpa 2) hpc,
    dvd_mul_of_dvd_right hpv 3, ?_⟩
  have hps : p ∣ 3*(W*s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpa 5)
    (dvd_mul_of_dvd_right hpc 2)
  rcases hs with h | h <;> simpa [h] using hps

set_option maxHeartbeats 2000000 in
private theorem pair_vw (u v w : ℕ) (s : ℤ) (hs : s=1 ∨ s = -1)
    (he : (v : ℤ)%4=((w : ℤ)*s)%4)
    (n : ℕ) (hn : 15*u^2+5*v^2+3*w^2=120*n+47)
    (hprim : u.gcd (v.gcd w)=1) :
    let b := ((v : ℤ)+3*((w : ℤ)*s))/4
    let c := (5*(v : ℤ)-(w : ℤ)*s)/4
    15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+47 ∧
      u.gcd (b.natAbs.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let b := (V+3*(W*s))/4
  let c := (5*V-W*s)/4
  have hb : 4*b=V+3*(W*s) := by dsimp [b,V,W]; omega
  have hc : 4*c=5*V-W*s := by dsimp [c,V,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=120*(n : ℤ)+47 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*U^2+5*b^2+3*c^2=120*(n : ℤ)+47 := by
    have hh : 16*(15*U^2+5*b^2+3*c^2-(120*(n : ℤ)+47))=0 := by
      linear_combination 5*(4*b+(V+3*(W*s)))*hb +
        3*(4*c+(5*V-W*s))*hc + 16*hn' + 48*W^2*hsq
    omega
  have hnat : 15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+47 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(u : ℤ)^2+5*(b.natAbs : ℤ)^2+3*(c.natAbs : ℤ)^2=
      120*(n : ℤ)+47 by simpa only [hcast] using hq)
  have hp : Int.gcd U (Int.gcd V W)=1 := by simpa [U,V,W] using hprim
  refine ⟨hnat, primitive_from_scaled_inverse (d:=4) (a:=U) (b:=b) (c:=c)
    (Or.inr (Or.inr rfl)) hnat hp rfl rfl rfl ?_⟩
  intro p hpu hpb hpc
  have h1 : 4*V=b+3*c := by omega
  have h2 : 4*(W*s)=5*b-c := by omega
  refine ⟨dvd_mul_of_dvd_right hpu 4,
    h1 ▸ dvd_add hpb (dvd_mul_of_dvd_right hpc 3), ?_⟩
  have hps : p ∣ 4*(W*s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpb 5) hpc
  rcases hs with h | h <;> simpa [h] using hps

private theorem natAbs_even {z : ℤ} (hz : z % 2 = 0) : z.natAbs % 2 = 0 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem natAbs_zero_mod_three (z : ℤ) : z.natAbs % 3 = 0 ↔ z % 3 = 0 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem exists_sign_mod_three (a b : ℕ) (hzero : a%3=0 ↔ b%3=0) :
    ∃ s : ℤ, (s=1 ∨ s = -1) ∧ (a : ℤ)%3=((b : ℤ)*s)%3 := by
  by_cases he : (a : ℤ)%3=(b : ℤ)%3
  · exact ⟨1, Or.inl rfl, by simpa using he⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [mul_neg, mul_one]
    omega

private theorem middle_not_zero_mod_three {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+47) : v%3≠0 := by
  intro hv
  have h := congrArg (fun x : ℕ => x%3) hn
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hv] at h

set_option maxHeartbeats 4000000 in
private theorem even_pair_of_odd_first {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+47)
    (hu : u%2=1) (hnot : ¬ (u%2=1 ∧ v%2=1 ∧ w%2=1)) :
    v%2=0 ∧ w%2=0 ∧ v%4=w%4 := by
  have h8 : (15*u^2+5*v^2+3*w^2)%8=7 := by rw [hn]; omega
  have U := sq_mod_eight u
  have V := sq_mod_eight v
  have W := sq_mod_eight w
  simp only [hu, if_true] at U
  by_cases hv : v%2=1 <;> simp only [hv, if_true, if_false] at V <;>
    by_cases hv4 : v%4=2 <;> (try simp only [hv4, if_true, if_false] at V) <;>
    by_cases hw : w%2=1 <;> simp only [hw, if_true, if_false] at W <;>
    by_cases hw4 : w%4=2 <;> (try simp only [hw4, if_true, if_false] at W) <;> omega

private theorem oddify_via_uw {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+47)
    (hprim : u.gcd (v.gcd w)=1) (hw : w%2=0)
    (hz : u%3=0 ↔ w%3=0) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+47 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨s, hs, he⟩ := exists_sign_mod_three u w hz
  obtain ⟨hq, hp⟩ := pair_uw u v w s hs he n hn hprim
  apply oddify_third hq hp
  apply natAbs_even
  rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg] at * <;> omega

set_option maxHeartbeats 4000000 in
theorem oddify_first {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+47)
    (hprim : u.gcd (v.gcd w)=1) (hu : u%2=1) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+47 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  by_cases hall : u%2=1 ∧ v%2=1 ∧ w%2=1
  · exact ⟨u,v,w,hn,hprim,hall⟩
  obtain ⟨hv, hw, h4⟩ := even_pair_of_odd_first hn hu hall
  by_cases hzero : u%3=0 ↔ w%3=0
  · exact oddify_via_uw hn hprim hw hzero
  have hv3 := middle_not_zero_mod_three hn
  obtain ⟨s, hs, hfix⟩ : ∃ s : ℤ, (s=1 ∨ s = -1) ∧
      ((5*(v : ℤ)-(w : ℤ)*s)%3=0 ↔ u%3=0) := by
    by_cases hu3 : u%3=0
    · have hw3 : w%3≠0 := by tauto
      have h53 : (5*v)%3≠0 := by omega
      obtain ⟨s, hs, he⟩ := exists_sign_mod_three (5*v) w (by tauto)
      refine ⟨s,hs,?_⟩
      norm_num only [Nat.cast_mul, Nat.cast_ofNat] at he
      omega
    · have hw3 : w%3=0 := by tauto
      refine ⟨1,Or.inl rfl,?_⟩
      simp only [mul_one]
      omega
  have he4 : (v : ℤ)%4=((w : ℤ)*s)%4 := by
    rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg] <;> omega
  obtain ⟨hq,hp⟩ := pair_vw u v w s hs he4 n hn hprim
  let b : ℤ := ((v : ℤ)+3*((w : ℤ)*s))/4
  let c : ℤ := (5*(v : ℤ)-(w : ℤ)*s)/4
  have hc : 4*c=5*(v : ℤ)-(w : ℤ)*s := by dsimp [c]; omega
  have hc3 : c.natAbs%3=0 ↔ u%3=0 := by
    rw [natAbs_zero_mod_three]
    omega
  change 15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+47 at hq
  change u.gcd (b.natAbs.gcd c.natAbs)=1 at hp
  by_cases hnew : u%2=1 ∧ b.natAbs%2=1 ∧ c.natAbs%2=1
  · exact ⟨u,b.natAbs,c.natAbs,hq,hp,hnew⟩
  · obtain ⟨_,hw',_⟩ := even_pair_of_odd_first hq hu hnew
    exact oddify_via_uw hq hp hw' hc3.symm

theorem odd_seed (n : ℕ) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+47 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨u,v,w,h,p⟩ := seed n
  rcases Nat.mod_two_eq_zero_or_one u with a|a
  · exact oddify_third h p a
  · exact oddify_first h p a

end Parity
end SevenMix.FortySeven

/- An integral rotation certificate for a single sign at 120n+47.
Adapted from my proof in PR #284393. We need only the 288 classes
of (u/v,w/v) modulo 48 up to negating u, with v ≡ 1 mod 6. Under
failure every middle coordinate exceeds one. A nonempty positive linear
combination of middle rows cannot vanish. -/

namespace SevenMix.Orbit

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

private def pair (u v : V) : ℤ := 15*u.x*v.x + 5*u.y*v.y + 3*u.z*v.z

private def Q (u : V) : ℤ := pair u u

private def V.matches (r s : V) (m : ℤ) : Bool :=
  decide ((r.x-s.x)%m = 0) && decide ((r.y-s.y)%m = 0) && decide ((r.z-s.z)%m = 0)

private def legal (A B : M) : Bool :=
  decide (Q A.c₁ = Q B.c₁) && decide (Q A.c₂ = Q B.c₂) &&
  decide (Q A.c₃ = Q B.c₃) && decide (pair A.c₁ A.c₂ = pair B.c₁ B.c₂) &&
  decide (pair A.c₁ A.c₃ = pair B.c₁ B.c₃) &&
  decide (pair A.c₂ A.c₃ = pair B.c₂ B.c₃) &&
  decide ((6^24 : ℤ) % B.det = 0) &&
  B.u.matches A.u 2 && B.v.matches A.v 6 && B.w.matches A.w 2

private def frame (q i j : ℕ) : M :=
  ⟨⟨i,q,0⟩, ⟨1,0,0⟩, ⟨j,0,q⟩⟩

private def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

private def index (q i j : ℕ) : ℕ :=
  i/4*(q/2)+j/2

private def writer (bits q i j : ℕ) : ℕ := bits ||| (1 <<< index q i j)

private def blocked (bits q i j : ℕ) : Bool :=
  bits.testBit (index q i j)

private def normal (q i : ℕ) : ℕ := if i%4 = 1 then i else q-i

private def permitted (bits q r s : ℕ) (a b : ℤ) : Bool :=
  let i := (a % (q : ℤ)).toNat
  let j := (b % (q : ℤ)).toNat
  blocked bits q (normal q i) j || (decide (i = r) && decide (j = s))

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

private def project (bits q r s : ℕ) (B : M) (a b k : ℤ) (m n : ℕ) : Bool :=
  let H := B.u.sub (B.v.scale a)
  let K := B.w.sub (B.v.scale b)
  let c := H.z - k*H.y
  let d := K.z - k*K.y
  decide (0 < m) && decide (0 < n) &&
  decide (H.x % (q : ℤ) = 0) && decide (K.x % (q : ℤ) = 0) &&
  decide ((H.y*m) % (q : ℤ) = 0) && decide ((K.y*m) % (q : ℤ) = 0) &&
  decide ((c*n) % (q : ℤ) = 0) && decide ((d*n) % (q : ℤ) = 0) &&
  every (fun i => every (fun j =>
    permitted bits q r s (a+H.y*i+c*j) (b+K.y*i+d*j)) n) m

private def jump (bits q r s : ℕ) (B : M) (data : ℕ) : Bool :=
  project bits q r s B (data%512 : ℕ) ((data >>> 9)%512 : ℕ)
    ((data >>> 18)%512 : ℕ) ((data >>> 27)%512) ((data >>> 36)%512)

private def Primitive (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1

private structure Point (n : ℕ) (x : V) : Prop where
  norm : Q x = 120*(n : ℤ)+47
  prim : Primitive x
  odd : x.x%2 = 1
  mid : x.y%6 = 1
  last : x.z%2 = 1

private def Failure (n : ℕ) : Prop := ∀ x, Point n x → 1 < x.y

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_sub (A B : M) (t : V) : (A.sub B).ev t = (A.ev t).sub (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.sub, V.sub, V.dot] <;> ring

theorem ev_id (t : V) : ident.ev t = t := by
  apply V.ext <;> simp [ident, M.ev, V.dot]

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t = r.dot t - s.dot t := by
  simp only [V.sub, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

theorem matches_dot {r s : V} {m : ℤ} (t : V) (h : V.matches r s m = true) :
    r.dot t % m = s.dot t % m := by
  simp only [V.matches, Bool.and_eq_true, decide_eq_true_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have e : m ∣ r.dot t - s.dot t := by
    rw [← dot_sub]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _) (dvd_mul_of_dvd_left h.1.2 _))
      (dvd_mul_of_dvd_left h.2 _)
  exact (Int.modEq_iff_dvd.mpr e).symm

theorem expand (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2 * (pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q, pair, M.ev, V.dot, M.c₁, M.c₂, M.c₃]
  ring

private def M.adj (A : M) : M :=
  ⟨A.c₂.cross A.c₃, A.c₃.cross A.c₁, A.c₁.cross A.c₂⟩

theorem adjugate (A : M) (t : V) : A.adj.ev (A.ev t) = t.scale A.det := by
  apply V.ext <;> simp only [V.scale, M.det, M.adj, M.ev, V.dot, V.cross, M.c₁, M.c₂, M.c₃] <;> ring

theorem remove_sixes {m t : ℤ} {n : ℕ} (h : m ∣ 120*(n : ℤ)+47) (k : ℕ) :
    m ∣ t*6^k → m ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    apply ih
    rw [show t * 6^k = t * 6^(k+1) * (20*(n : ℤ)+8) - (120*(n : ℤ)+47) * (t*6^k) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left h _)

theorem preserve {A B : M} {t : V} {n : ℕ} (e : legal A B = true)
    (h : Point n (A.ev t)) : Point n (B.ev t) := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,d⟩,a⟩,b⟩,c⟩
  have hn := h.norm
  rw [expand, e1,e2,e3,e4,e5,e6, ← expand] at hn
  refine ⟨hn, ?_, (matches_dot t a).trans h.odd, (matches_dot t b).trans h.mid,
    (matches_dot t c).trans h.last⟩
  intro m x y z
  have hm : m ∣ 120*(n : ℤ)+47 := by
    rw [← hn]
    exact dot_of_dvd ⟨15*(B.ev t).x,5*(B.ev t).y,3*(B.ev t).z⟩ x y z
  have hd := Int.dvd_iff_emod_eq_zero.mpr d
  have ex : m ∣ (t.scale B.det).x := by
    rw [← adjugate]; exact dot_of_dvd B.adj.u x y z
  have ey : m ∣ (t.scale B.det).y := by
    rw [← adjugate]; exact dot_of_dvd B.adj.v x y z
  have ez : m ∣ (t.scale B.det).z := by
    rw [← adjugate]; exact dot_of_dvd B.adj.w x y z
  have hx := remove_sixes (t := t.x) hm 24 (dvd_trans ex (mul_dvd_mul_left t.x hd))
  have hy := remove_sixes (t := t.y) hm 24 (dvd_trans ey (mul_dvd_mul_left t.y hd))
  have hz := remove_sixes (t := t.z) hm 24 (dvd_trans ez (mul_dvd_mul_left t.z hd))
  exact h.prim m (dot_of_dvd A.u hx hy hz) (dot_of_dvd A.v hx hy hz)
    (dot_of_dvd A.w hx hy hz)

private def Level (q : ℕ) : Prop := q = 48

private def Cell (q i j : ℕ) : Prop := Level q ∧ i < q ∧ j < q ∧ i%4 = 1 ∧ j%2 = 1

private def Above (q i j : ℕ) (x : V) : Prop :=
  x.x ≡ i*x.y [ZMOD (q : ℤ)] ∧ x.z ≡ j*x.y [ZMOD (q : ℤ)]

private def Excluded (n q i j : ℕ) : Prop := ∀ x, Point n x → Above q i j x → False

private def Valid (n bits : ℕ) : Prop :=
  ∀ q i j, Cell q i j → bits.testBit (index q i j) = true → Excluded n q i j

theorem empty (n : ℕ) : Valid n 0 := by
  intro q i j _ e
  simp at e

theorem index_inj {q i j r a b : ℕ} (c : Cell q i j) (d : Cell r a b)
    (e : index q i j = index r a b) : q = r ∧ i = a ∧ j = b := by
  rcases c with ⟨h,l,t,u,v⟩
  rcases d with ⟨g,f,m,w,z⟩
  change q = 48 at h
  change r = 48 at g
  subst q r
  simp [index] at e ⊢
  omega

theorem record {n bits q i j : ℕ} (h : Valid n bits) (c : Cell q i j)
    (k : Excluded n q i j) : Valid n (writer bits q i j) := by
  intro r a b d t
  simp only [writer, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with t|t
  · exact h r a b d t
  · obtain ⟨rfl,rfl,rfl⟩ := index_inj c d t
    exact k

theorem asFrame {q i j : ℕ} {x : V} (e : Above q i j x) :
    ∃ t, x = (frame q i j).ev t ∧ t.x = x.y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp e.2.symm
  refine ⟨⟨x.y,a,b⟩, ?_, rfl⟩
  apply V.ext <;> simp [frame,M.ev,V.dot] <;> omega

theorem valid_blocked {n bits q i j : ℕ} (h : Valid n bits) (c : Cell q i j)
    (e : blocked bits q i j = true) : Excluded n q i j := by
  exact h q i j c e

theorem odd_ratios {n q i j : ℕ} {x : V} (g : Level q) (p : Point n x) (a : Above q i j x) :
    i%2 = 1 ∧ j%2 = 1 := by
  have k : (2 : ℤ) ∣ q := by rw [show q=48 from g]; decide
  have m : x.y ≡ 1 [ZMOD 2] := by
    have h := p.mid
    change x.y % 2 = 1 % 2
    omega
  have r := (a.1.of_dvd k).trans (m.mul_left _)
  have s := (a.2.of_dvd k).trans (m.mul_left _)
  rw [mul_one] at r s
  have f := p.odd
  have u := p.last
  unfold Int.ModEq at r s
  omega

theorem flip {n : ℕ} {x : V} (h : Point n x) : Point n ⟨-x.x,x.y,x.z⟩ := by
  refine ⟨?_,?_,?_,h.mid,h.last⟩
  · simpa [Q,pair] using h.norm
  · intro m ex ey ez
    exact h.prim m (by simpa using ex) ey ez
  · have := h.odd; dsimp; omega

theorem notBlocked {n bits q i j : ℕ} {x : V}
    (h : Valid n bits) (g : Level q) (i0 : i < q) (j0 : j < q)
    (p : Point n x) (a : Above q i j x) :
    Cell q (normal q i) j ∧ blocked bits q (normal q i) j ≠ true := by
  obtain ⟨hi,hj⟩ := odd_ratios g p a
  have c : Cell q (normal q i) j := by
    refine ⟨g,?_,j0,?_,hj⟩ <;> unfold normal <;> split <;> unfold Level at g <;> omega
  refine ⟨c, fun z => ?_⟩
  have no := valid_blocked h c z
  unfold normal at no
  split at no
  · exact no x p a
  · apply no _ (flip p)
    refine ⟨?_, a.2⟩
    rw [Int.ofNat_sub i0.le]
    apply a.1.neg.trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨x.y, by ring⟩

theorem unit_six {q : ℕ} {v : ℤ} (d : (q : ℤ) ∣ 1296) (h : v%6 = 1) :
    ∃ r : ℤ, v*r ≡ 1 [ZMOD (q : ℤ)] := by
  let a := v/6
  have e : v = 1 + 6*a := by dsimp [a]; omega
  refine ⟨1 - 6*a + (6*a)^2 - (6*a)^3, Int.modEq_iff_dvd.mpr ?_⟩
  apply dvd_trans d
  exact ⟨a^4, by rw [e]; ring⟩

theorem Level.pos {q : ℕ} (g : Level q) : 0 < (q : ℤ) := by
  rw [show q=48 from g]; decide

theorem Level.div {q : ℕ} (g : Level q) : (q : ℤ) ∣ 1296 := by
  rw [show q=48 from g]; decide

theorem reduced (z : ℤ) {q : ℕ} (h : 0 < (q : ℤ)) :
    (z % (q : ℤ)).toNat < q ∧ z ≡ ↑(z % (q : ℤ)).toNat [ZMOD (q : ℤ)] := by
  have r := Int.emod_nonneg z h.ne'
  refine ⟨by have := Int.emod_lt_of_pos z h; omega, ?_⟩
  rw [Int.toNat_of_nonneg r]
  exact (Int.mod_modEq _ _).symm

theorem residue {q : ℕ} (h : 0 < (q : ℤ)) (d : (q : ℤ) ∣ 1296)
    {v : ℤ} (m : v%6 = 1) (x : ℤ) :
    ∃ i : ℕ, i < q ∧ x ≡ i*v [ZMOD (q : ℤ)] := by
  obtain ⟨r,t⟩ := unit_six d m
  obtain ⟨l,e⟩ := reduced (r*x) h
  refine ⟨_,l,?_⟩
  apply Int.ModEq.trans _ (e.mul_right v)
  convert (t.symm.mul_right x) using 1 <;> ring

theorem every_get {f : ℕ → Bool} {n : ℕ} (e : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at e
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact e.1
    · exact ih e.2 i h

theorem coeff {q m i : ℕ} {x y v r : ℤ}
    (e : (x*m) % (q : ℤ) = 0)
    (unit : v*r ≡ 1 [ZMOD (q : ℤ)]) (rem : r*y ≡ (i : ℤ) [ZMOD (m : ℤ)]) :
    x*y ≡ x*i*v [ZMOD (q : ℤ)] := by
  have k := Int.dvd_iff_emod_eq_zero.mpr e
  have f : x*(r*y) ≡ x*i [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd k (Int.ModEq.mul_left' rem)
  apply Int.ModEq.trans _ (f.mul_right v)
  convert unit.symm.mul_right (x*y) using 1 <;> ring

theorem project_row {q m l i j : ℕ} {k a r : ℤ} {R S t : V}
    (u : S.dot t*r ≡ 1 [ZMOD (q : ℤ)])
    (p : r*(t.y+k*t.z) ≡ i [ZMOD (m : ℤ)])
    (w : r*t.z ≡ j [ZMOD (l : ℤ)])
    (H : V) (eq : H = R.sub (S.scale a))
    (h : H.x % (q : ℤ) = 0)
    (b : (H.y*m) % (q : ℤ) = 0)
    (c : ((H.z-k*H.y)*l) % (q : ℤ) = 0) :
    R.dot t ≡ (a + H.y*i + (H.z-k*H.y)*j)*S.dot t [ZMOD (q : ℤ)] := by
  have u₁ := coeff b u p
  have u₂ := coeff c u w
  have u₀ : H.x*t.x ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr h) _)
  have z := ((u₀.add u₁).add u₂).add_left (a*S.dot t)
  convert z using 1
  · rw [eq]; simp only [V.dot,V.sub,V.scale]; ring
  · ring

theorem permitted_sound {n bits q i j : ℕ} {x : V} {a b : ℤ}
    (h : Valid n bits) (g : Level q) (p : Point n x)
    (z : permitted bits q i j a b = true)
    (e₁ : x.x ≡ a*x.y [ZMOD (q : ℤ)]) (e₂ : x.z ≡ b*x.y [ZMOD (q : ℤ)]) :
    i < q ∧ Above q i j x := by
  obtain ⟨h₁,r₁⟩ := reduced a g.pos
  obtain ⟨h₂,r₂⟩ := reduced b g.pos
  have hx : Above q (a % (q : ℤ)).toNat (b % (q : ℤ)).toNat x :=
    ⟨e₁.trans (r₁.mul_right _), e₂.trans (r₂.mul_right _)⟩
  simp only [permitted, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with z|⟨rfl,rfl⟩
  · exact ((notBlocked h g h₁ h₂ p hx).2 z).elim
  · exact ⟨h₁,hx⟩

theorem project_sound {n bits q i j m l : ℕ} {B : M} {t : V} {a b k : ℤ}
    (h : Valid n bits) (g : Level q) (p : Point n (B.ev t))
    (z : project bits q i j B a b k m l = true) :
    i < q ∧ Above q i j (B.ev t) := by
  simp only [project, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with ⟨⟨⟨⟨⟨⟨⟨⟨m₀,l₀⟩,x⟩,y⟩,u⟩,v⟩,w⟩,r⟩,f⟩
  obtain ⟨s,hs⟩ := unit_six g.div p.mid
  change B.v.dot t*s ≡ 1 [ZMOD (q : ℤ)] at hs
  obtain ⟨hm,em⟩ := reduced (s*(t.y+k*t.z)) (q := m) (by omega)
  obtain ⟨hl,el⟩ := reduced (s*t.z) (q := l) (by omega)
  have pass := every_get (every_get f _ hm) _ hl
  exact permitted_sound h g p pass
    (project_row (R := B.u) (a := a) hs em el _ rfl x u w)
    (project_row (R := B.w) (a := b) hs em el _ rfl y v r)

theorem jump_sound {n bits q i j data : ℕ} {B : M} {t : V}
    (h : Valid n bits) (g : Level q) (p : Point n (B.ev t))
    (z : jump bits q i j B data = true) :
    i < q ∧ Above q i j (B.ev t) := by
  unfold jump at z
  exact project_sound h g p z

/-- A sign contradiction is a list of legal images with positive
weights and a vanishing sum of the weighted middle rows. -/
private def total : List (ℕ × M) → V
  | [] => V.zero
  | (a,B)::L => (B.v.scale a).add (total L)

private def validRows (A : M) : List (ℕ × M) → Bool
  | [] => true
  | (a,B)::L => decide (0<a) && legal A B && validRows A L

theorem row_sum {n : ℕ} {t : V} {A : M}
    (bad : Failure n) (p : Point n (A.ev t)) (L : List (ℕ × M))
    (e : validRows A L = true) : (L.length:ℤ) ≤ (total L).dot t := by
  induction L with
  | nil => simp [total,V.zero,V.dot]
  | cons a L ih =>
    rcases a with ⟨a,B⟩
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at e
    have hp : 1 ≤ (a:ℤ)*B.v.dot t := by
      have g : 1 < B.v.dot t := bad _ (preserve e.1.2 p)
      have := mul_pos (show 0 < (a:ℤ) by have := e.1.1; omega) (show 0 < B.v.dot t by omega)
      omega
    rw [total,dot_add,dot_scale,List.length_cons]
    have := ih e.2
    omega

private inductive Reason
  | cone (L : List (ℕ × M))
  | project (B : M) (data : ℕ)

private def inspectRow (bits : ℕ) (A : M) : Reason → Bool
  | .cone L => decide (L.length>0) && validRows A L && decide (total L = V.zero)
  | .project B data => legal A B && jump bits 48 48 48 B data

theorem exclude_row {n bits i j : ℕ} (bad : Failure n) (h : Valid n bits)
    {r : Reason} (e : inspectRow bits (frame 48 i j) r = true) : Excluded n 48 i j := by
  intro x p a
  obtain ⟨t,rfl,_⟩ := asFrame a
  cases r with
  | cone L =>
    simp only [inspectRow,Bool.and_eq_true,decide_eq_true_eq] at e
    have v := row_sum bad p L e.1.2
    rw [e.2] at v
    simp [V.zero,V.dot] at v
    subst L
    exact (Nat.lt_irrefl 0) e.1.1
  | project B data =>
    simp only [inspectRow,Bool.and_eq_true] at e
    exact (lt_irrefl 48) (jump_sound h rfl (preserve e.1 p) e.2).1

private def batch : List (ℕ × ℕ × Reason) → ℕ → Option ℕ
  | [], bits => some bits
  | (i,j,r)::L, bits =>
    if (i < 48 ∧ j < 48 ∧ i%4=1 ∧ j%2=1) ∧
        inspectRow bits (frame 48 i j) r = true then
      batch L (writer bits 48 i j)
    else none

theorem batch_sound {n bits out : ℕ} (bad : Failure n)
    {L : List (ℕ × ℕ × Reason)} (h : Valid n bits) (c : batch L bits = some out) :
    Valid n out := by
  induction L generalizing bits with
  | nil => simp only [batch, Option.some.injEq] at c; exact c ▸ h
  | cons a L ih =>
    rcases a with ⟨i,j,r⟩
    rw [batch] at c
    split at c
    · rename_i e
      apply ih _ c
      apply record h ⟨rfl,e.1⟩
      exact exclude_row bad h e.2
    · contradiction

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_difference (A : M) (x y : V) : A.ev (x.sub y) = (A.ev x).sub (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.sub,V.dot] <;> ring

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem divide_step (D C : ℤ) (even : D%2=0) (odd : C%2=1)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → (2 : ℤ)^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : (2 : ℤ)^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : (2 : ℤ)^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr even) f
    have r : (2 : ℤ)^(k+1) ∣ (C-1)*(a (i+2)-a (i+1)) := by
      rw [pow_succ']
      exact mul_dvd_mul (by omega : (2 : ℤ) ∣ C-1) e₂
    have m := dvd_sub l r
    rw [show C*(a (i+2)-a (i+1)) - (C-1)*(a (i+2)-a (i+1)) =
      a (i+2)-a (i+1) by ring] at m
    exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 120*n+47 ∧ x.y.natAbs ≤ 120*n+47 ∧ x.z.natAbs ≤ 120*n+47 := by
  have bound {t : ℤ} (e : t^2 ≤ 120*(n : ℤ)+47) : t.natAbs ≤ 120*n+47 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn := h.norm
  unfold Q pair at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by linarith),bound (by linarith),bound (by linarith)⟩

private def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

local instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (even : D%2=0) (odd : C%2=1)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 120*n+47
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C even odd (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
      (show m < 2^m from Nat.lt_two_pow_self)
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

private def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

private def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

private def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl

theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (p : Point n t) (e : t = x.scale k) :
    Q x = 120*(n : ℤ)+47 := by
  subst t
  have d := p.prim k (dvd_mul_left _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
  have k1 := Nat.eq_one_of_dvd_one (show k.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr d)
  have hn := p.norm
  rcases Int.natAbs_eq_iff.mp k1 with rfl|rfl <;> simpa [V.scale,Q,pair] using hn

private def represents (x y b : V) : Bool :=
  decide (Q x % 120 ≠ 47) ||
    (decide (Q y = Q x) && decide (b.dot y = 1) &&
     decide (y.x % 2 = 1) && decide (y.y % 6 = 1) && decide (y.z % 2 = 1) &&
     decide (y.y ≤ 1) && decide (0 < y.z))

theorem represents_false {n : ℕ} {x y b : V} (bad : Failure n) (e : represents x y b = true)
    (q : Q x = 120*(n : ℤ)+47) : False := by
  simp only [represents,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with no|⟨⟨⟨⟨⟨⟨r,z⟩,u⟩,v⟩,w⟩,j⟩,k⟩
  · exact no (by omega)
  · have prim : Primitive y := by
      intro m g h i
      rw [← z]; exact dot_of_dvd b g h i
    have f := bad y ⟨r.trans q,prim,u,v,w⟩
    omega

private structure Axis where
  D : ℤ
  C : ℤ
  x : V
  r : V
  y : V
  b : V

private def axisTest (P : M) (h : ℤ) (a : Axis) : Bool :=
  let J := adjust P h a.x a.r
  decide (h ≠ 0) && decide (a.D%2=0) && decide (a.C%2=1) &&
  decide (oscillates P h a.D a.C) && decide (J.det ≠ 0) &&
  decide (J.ev a.x = a.x) && represents a.x a.y a.b

theorem no_cycle {n : ℕ} {P : M} {h : ℤ} {a : Axis} {S : V → Prop}
    (bad : Failure n) (check : axisTest P h a = true)
    (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) : False := by
  simp only [axisTest,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with ⟨⟨⟨⟨⟨⟨nz,even⟩,odd⟩,osc⟩,det⟩,fix⟩,good⟩
  obtain ⟨t,pt,e⟩ := fixed_point nz osc even odd points next x start
  have eq : t = a.x.scale (a.r.dot t) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed P h a.x a.r e
  exact represents_false bad good (same_norm pt eq)

private structure Hop where
  i : ℕ
  j : ℕ
  R : M
  d : ℤ
  B : M
  code : ℕ

private def edgeTest (bits i j : ℕ) (e : Hop) : Bool :=
  let A := frame 48 i j
  legal A e.B && jump bits 48 e.i e.j e.B e.code && decide (e.R.mul A = e.B.scale e.d)

private def itinerary (bits a b : ℕ) (x : Axis) : List Hop → ℕ → ℕ → M → ℤ → Bool
  | [], i, j, P, k => decide (i = a) && decide (j = b) && axisTest P k x
  | e::L, i, j, P, k =>
    edgeTest bits i j e && itinerary bits a b x L e.i e.j (e.R.mul P) (k*e.d)

private def Travel (n a b i j : ℕ) (P : M) (k : ℤ) : Prop :=
  ∀ t : V, Point n t ∧ Above 48 a b t →
    ∃ u, (Point n u ∧ Above 48 i j u) ∧ P.ev t = u.scale k

theorem follow {n bits a b i j : ℕ} {P : M} {k : ℤ} {e : Hop}
    (v : Valid n bits) (h : Travel n a b i j P k) (p : edgeTest bits i j e = true) :
    Travel n a b e.i e.j (e.R.mul P) (k*e.d) := by
  intro t ht
  obtain ⟨u,⟨pt,atU⟩,act⟩ := h t ht
  obtain ⟨r,rfl,_⟩ := asFrame atU
  simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq] at p
  have step := preserve p.1.1 pt
  have raw := (jump_sound v (rfl) step p.1.2).2
  refine ⟨_,⟨step,raw⟩,?_⟩
  rw [ev_mul,act,right_scale,← ev_mul,p.2,ev_scale]
  apply V.ext <;> simp only [V.scale] <;> ring

theorem journey {n bits a b i j : ℕ} {P : M} {k : ℤ} {L : List Hop} {x : Axis}
    (bad : Failure n) (v : Valid n bits) (h : Travel n a b i j P k)
    (p : itinerary bits a b x L i j P k = true) : Excluded n 48 a b := by
  induction L generalizing i j P k with
  | nil =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    rcases p with ⟨⟨rfl,rfl⟩,c⟩
    intro t pt r
    exact no_cycle bad c (fun u hu => hu.1) h t ⟨pt,r⟩
  | cons e L ih =>
    simp only [itinerary,Bool.and_eq_true] at p
    exact ih (follow v h p.1) p.2

private structure Route where
  i : ℕ
  j : ℕ
  x : Axis
  L : List Hop

private def routes : List Route → ℕ → Option ℕ
  | [], bits => some bits
  | r::L, bits =>
    if (r.i < 48 ∧ r.j < 48 ∧ r.i%4=1 ∧ r.j%2=1) ∧
        itinerary bits r.i r.j r.x r.L r.i r.j ident 1 = true then
      routes L (writer bits 48 r.i r.j)
    else none

theorem routes_sound {n bits out : ℕ} (bad : Failure n)
    {R : List Route} (v : Valid n bits) (c : routes R bits = some out) : Valid n out := by
  induction R generalizing bits with
  | nil => simp only [routes,Option.some.injEq] at c; exact c ▸ v
  | cons r R ih =>
    rw [routes] at c
    split at c
    · rename_i p
      apply ih _ c
      apply record v ⟨rfl,p.1⟩
      apply journey bad v _ p.2
      intro t ht
      exact ⟨t,ht,by rw [ev_id]; apply V.ext <;> simp [V.scale]⟩
    · contradiction

private def full (bits : ℕ) : Bool :=
  every (fun i => every (fun j => blocked bits 48 (4*i+1) (2*j+1)) 24) 12

private def Impossible : Prop := ∀ n, Failure n → ∀ x, Point n x → False

theorem finish {bits : ℕ} (complete : full bits = true) {n : ℕ} (h : Valid n bits) :
    ∀ x, Point n x → False := by
  intro x p
  have g : Level 48 := rfl
  obtain ⟨i,hi,hx⟩ := residue g.pos g.div p.mid x.x
  obtain ⟨j,hj,hz⟩ := residue g.pos g.div p.mid x.z
  obtain ⟨⟨_,l,r,u,v⟩,ok⟩ := notBlocked h g hi hj p ⟨hx,hz⟩
  unfold full at complete
  have c := every_get (every_get complete (normal 48 i/4) (by omega)) (j/2) (by omega)
  rw [show 4*(normal 48 i/4)+1 = normal 48 i by omega, show 2*(j/2)+1=j by omega] at c
  exact ok c

theorem primitive_abs {x : V} : Primitive x ↔ x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs) = 1 := by
  constructor
  · intro h
    let m := x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs)
    have e : m ∣ x.y.natAbs.gcd x.z.natAbs := Nat.gcd_dvd_right _ _
    have d := h m (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_right _ _)))
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp d)
  · intro h m a b c
    have t := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr b) (Int.natAbs_dvd_natAbs.mpr c))
    rw [h] at t
    exact Int.natAbs_dvd_natAbs.mp t

end SevenMix.Orbit

namespace SevenMix.Orbit

private def data1 : List (ℕ × ℕ × Reason) := [
  (1,7,.cone [(1,⟨⟨3,32,16⟩,⟨1,0,0⟩,⟨-3,80,-32⟩⟩), (2,⟨⟨3,16,16⟩,⟨1,72,0⟩,⟨-3,40,-32⟩⟩), (1,⟨⟨1,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨3,16,16⟩,⟨1,-72,18⟩,⟨-3,-40,-22⟩⟩)]),
  (1,9,.cone [(1,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨1,24,0⟩,⟨1,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨1,32,4⟩,⟨7,0,36⟩,⟨-1,-80,8⟩⟩), (2,⟨⟨3,-24,18⟩,⟨-5,-72,-18⟩,⟨-1,0,-12⟩⟩)]),
  (1,11,.cone [(3,⟨⟨3,-32,16⟩,⟨1,0,0⟩,⟨-9,-80,-32⟩⟩), (3,⟨⟨3,-16,16⟩,⟨1,72,0⟩,⟨-9,-40,-32⟩⟩), (2,⟨⟨1,-16,8⟩,⟨-5,48,-24⟩,⟨-9,-80,-32⟩⟩), (4,⟨⟨5,14,20⟩,⟨1,-78,12⟩,⟨1,20,8⟩⟩)]),
  (1,13,.cone [(3,⟨⟨5,32,16⟩,⟨1,0,0⟩,⟨-7,80,-32⟩⟩), (3,⟨⟨5,16,16⟩,⟨1,72,0⟩,⟨-7,40,-32⟩⟩), (2,⟨⟨3,16,8⟩,⟨7,48,24⟩,⟨-7,80,-32⟩⟩), (4,⟨⟨5,-14,20⟩,⟨-5,-78,-12⟩,⟨3,-20,8⟩⟩)]),
  (1,15,.cone [(5,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (10,⟨⟨1,-32,4⟩,⟨-11,0,-36⟩,⟨5,80,8⟩⟩), (3,⟨⟨5,16,16⟩,⟨7,-48,24⟩,⟨5,80,8⟩⟩), (12,⟨⟨5,-16,16⟩,⟨7,12,24⟩,⟨5,100,8⟩⟩)]),
  (1,19,.cone [(7,⟨⟨7,32,16⟩,⟨1,0,0⟩,⟨-11,80,-32⟩⟩), (2,⟨⟨7,16,16⟩,⟨1,72,0⟩,⟨-11,40,-32⟩⟩), (15,⟨⟨3,16,8⟩,⟨-11,-48,-24⟩,⟨-11,80,-32⟩⟩), (12,⟨⟨1,-16,2⟩,⟨13,48,30⟩,⟨9,-80,28⟩⟩)]),
  (1,21,.cone [(3,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨1,24,0⟩,⟨1,72,0⟩,⟨21,0,48⟩⟩), (4,⟨⟨7,32,14⟩,⟨7,0,18⟩,⟨11,-80,28⟩⟩), (3,⟨⟨7,-16,16⟩,⟨-11,-48,-24⟩,⟨1,-80,8⟩⟩)]),
  (1,23,.cone [(1,⟨⟨7,-32,16⟩,⟨1,0,0⟩,⟨-17,-80,-32⟩⟩), (2,⟨⟨7,-16,16⟩,⟨1,72,0⟩,⟨-17,-40,-32⟩⟩), (1,⟨⟨3,32,4⟩,⟨-17,0,-36⟩,⟨3,-80,8⟩⟩), (2,⟨⟨9,24,18⟩,⟨7,-72,18⟩,⟨-7,0,-12⟩⟩)]),
  (1,25,.cone [(1,⟨⟨9,32,16⟩,⟨1,0,0⟩,⟨-15,80,-32⟩⟩), (2,⟨⟨9,16,16⟩,⟨1,72,0⟩,⟨-15,40,-32⟩⟩), (1,⟨⟨1,-32,4⟩,⟨19,0,36⟩,⟨5,80,8⟩⟩), (2,⟨⟨9,-24,18⟩,⟨-11,-72,-18⟩,⟨-5,0,-12⟩⟩)]),
  (1,27,.cone [(3,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (2,⟨⟨1,24,0⟩,⟨1,72,0⟩,⟨27,0,48⟩⟩), (4,⟨⟨7,-32,14⟩,⟨-11,0,-18⟩,⟨17,80,28⟩⟩), (3,⟨⟨9,16,16⟩,⟨13,-48,24⟩,⟨7,80,8⟩⟩)]),
  (1,29,.cone [(7,⟨⟨9,-32,16⟩,⟨1,0,0⟩,⟨-21,-80,-32⟩⟩), (2,⟨⟨9,-16,16⟩,⟨1,72,0⟩,⟨-21,-40,-32⟩⟩), (15,⟨⟨5,-16,8⟩,⟨13,-48,24⟩,⟨-21,-80,-32⟩⟩), (12,⟨⟨1,16,2⟩,⟨-17,48,-30⟩,⟨19,80,28⟩⟩)]),
  (1,33,.cone [(5,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (10,⟨⟨3,32,4⟩,⟨25,0,36⟩,⟨3,-80,8⟩⟩), (3,⟨⟨11,-16,16⟩,⟨-17,-48,-24⟩,⟨3,-80,8⟩⟩), (12,⟨⟨11,16,16⟩,⟨-17,12,-24⟩,⟨3,-100,8⟩⟩)]),
  (1,35,.cone [(3,⟨⟨11,-32,16⟩,⟨1,0,0⟩,⟨-25,-80,-32⟩⟩), (3,⟨⟨11,-16,16⟩,⟨1,72,0⟩,⟨-25,-40,-32⟩⟩), (2,⟨⟨5,-16,8⟩,⟨-17,48,-24⟩,⟨-25,-80,-32⟩⟩), (4,⟨⟨15,14,20⟩,⟨7,-78,12⟩,⟨5,20,8⟩⟩)]),
  (1,37,.cone [(3,⟨⟨13,32,16⟩,⟨1,0,0⟩,⟨-23,80,-32⟩⟩), (3,⟨⟨13,16,16⟩,⟨1,72,0⟩,⟨-23,40,-32⟩⟩), (2,⟨⟨7,16,8⟩,⟨19,48,24⟩,⟨-23,80,-32⟩⟩), (4,⟨⟨15,-14,20⟩,⟨-11,-78,-12⟩,⟨7,-20,8⟩⟩)]),
  (1,39,.cone [(1,⟨⟨1,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨1,24,0⟩,⟨1,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨3,-32,4⟩,⟨-29,0,-36⟩,⟨9,80,8⟩⟩), (2,⟨⟨15,24,18⟩,⟨13,-72,18⟩,⟨-11,0,-12⟩⟩)]),
  (1,41,.cone [(1,⟨⟨13,-32,16⟩,⟨1,0,0⟩,⟨-29,-80,-32⟩⟩), (2,⟨⟨13,-16,16⟩,⟨1,72,0⟩,⟨-29,-40,-32⟩⟩), (1,⟨⟨1,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨13,-16,16⟩,⟨-17,-72,-18⟩,⟨-19,40,-22⟩⟩)]),
  (5,1,.cone [(5,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-9,-80,-32⟩⟩), (3,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨1,0,48⟩⟩), (4,⟨⟨5,46,4⟩,⟨1,18,-36⟩,⟨1,20,8⟩⟩), (6,⟨⟨1,16,-8⟩,⟨-5,-48,24⟩,⟨-9,-80,-32⟩⟩)]),
  (5,3,.cone [(2,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (4,⟨⟨1,16,-16⟩,⟨7,72,0⟩,⟨-7,-40,-32⟩⟩), (3,⟨⟨3,16,20⟩,⟨-5,-48,12⟩,⟨-7,-80,8⟩⟩), (3,⟨⟨3,16,16⟩,⟨-5,-48,-12⟩,⟨-7,-80,28⟩⟩)]),
  (5,7,.cone [(1,⟨⟨1,32,-16⟩,⟨1,0,0⟩,⟨-13,-80,-32⟩⟩), (2,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨7,0,48⟩⟩), (1,⟨⟨5,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨5,24,18⟩,⟨-5,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (5,9,.cone [(1,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨1,-16,16⟩,⟨7,72,0⟩,⟨-11,-40,-32⟩⟩), (1,⟨⟨3,32,-4⟩,⟨7,0,36⟩,⟨9,80,8⟩⟩), (2,⟨⟨1,-16,16⟩,⟨-11,-72,-18⟩,⟨-1,40,-22⟩⟩)]),
  (5,11,.cone [(2,⟨⟨7,32,16⟩,⟨1,0,0⟩,⟨1,80,-32⟩⟩), (4,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨11,0,48⟩⟩), (3,⟨⟨3,16,8⟩,⟨-11,-48,-24⟩,⟨1,80,-32⟩⟩), (3,⟨⟨5,16,16⟩,⟨1,-48,24⟩,⟨11,80,8⟩⟩)]),
  (5,13,.cone [(2,⟨⟨1,-32,16⟩,⟨1,0,0⟩,⟨-17,-80,-32⟩⟩), (4,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨13,0,48⟩⟩), (3,⟨⟨1,-16,8⟩,⟨1,-48,24⟩,⟨-17,-80,-32⟩⟩), (3,⟨⟨3,-16,16⟩,⟨-11,-48,-24⟩,⟨-7,-80,8⟩⟩)]),
  (5,15,.cone [(3,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (5,⟨⟨3,-16,16⟩,⟨7,72,0⟩,⟨-15,-40,-32⟩⟩), (4,⟨⟨5,32,4⟩,⟨-11,0,-36⟩,⟨-5,-80,8⟩⟩), (6,⟨⟨5,28,8⟩,⟨1,-60,24⟩,⟨-15,-40,-32⟩⟩)]),
  (5,19,.cone [(2,⟨⟨3,-32,16⟩,⟨1,0,0⟩,⟨-21,-80,-32⟩⟩), (4,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨19,0,48⟩⟩), (3,⟨⟨1,-16,8⟩,⟨-17,-48,-30⟩,⟨-1,80,-22⟩⟩), (3,⟨⟨3,16,2⟩,⟨7,-48,30⟩,⟨19,80,28⟩⟩)]),
  (5,21,.cone [(11,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (5,⟨⟨5,-16,16⟩,⟨7,72,0⟩,⟨-19,-40,-32⟩⟩), (8,⟨⟨3,-32,14⟩,⟨7,0,18⟩,⟨21,80,28⟩⟩), (6,⟨⟨1,-28,8⟩,⟨-17,-60,-24⟩,⟨-9,40,-32⟩⟩)]),
  (5,23,.cone [(1,⟨⟨11,32,16⟩,⟨1,0,0⟩,⟨-7,80,-32⟩⟩), (2,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨23,0,48⟩⟩), (1,⟨⟨1,32,-4⟩,⟨-17,0,-36⟩,⟨13,80,8⟩⟩), (2,⟨⟨5,16,8⟩,⟨1,-72,18⟩,⟨23,40,38⟩⟩)]),
  (5,25,.cone [(1,⟨⟨5,-32,16⟩,⟨1,0,0⟩,⟨-25,-80,-32⟩⟩), (2,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨25,0,48⟩⟩), (1,⟨⟨5,32,4⟩,⟨19,0,36⟩,⟨-5,-80,8⟩⟩), (2,⟨⟨3,-16,8⟩,⟨-17,-72,-18⟩,⟨15,-40,38⟩⟩)]),
  (5,27,.cone [(3,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (1,⟨⟨7,-16,16⟩,⟨7,72,0⟩,⟨-23,-40,-32⟩⟩), (8,⟨⟨11,32,14⟩,⟨-11,0,-18⟩,⟨7,-80,28⟩⟩), (6,⟨⟨9,44,8⟩,⟨13,-12,24⟩,⟨-13,40,-32⟩⟩)]),
  (5,29,.cone [(2,⟨⟨13,32,16⟩,⟨1,0,0⟩,⟨-11,80,-32⟩⟩), (4,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨29,0,48⟩⟩), (3,⟨⟨7,16,8⟩,⟨13,-48,30⟩,⟨-21,-80,-22⟩⟩), (3,⟨⟨1,16,-2⟩,⟨-23,-48,-30⟩,⟨9,-80,28⟩⟩)]),
  (5,33,.cone [(3,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (5,⟨⟨9,-16,16⟩,⟨7,72,0⟩,⟨-27,-40,-32⟩⟩), (4,⟨⟨1,32,-4⟩,⟨25,0,36⟩,⟨13,80,8⟩⟩), (6,⟨⟨3,-28,8⟩,⟨-23,-60,-24⟩,⟨-17,40,-32⟩⟩)]),
  (5,35,.cone [(2,⟨⟨15,32,16⟩,⟨1,0,0⟩,⟨-15,80,-32⟩⟩), (4,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨35,0,48⟩⟩), (3,⟨⟨7,16,8⟩,⟨-23,-48,-24⟩,⟨-15,80,-32⟩⟩), (3,⟨⟨13,16,16⟩,⟨13,-48,24⟩,⟨15,80,8⟩⟩)]),
  (5,37,.cone [(3,⟨⟨9,-32,16⟩,⟨1,0,0⟩,⟨-33,-80,-32⟩⟩), (2,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨37,0,48⟩⟩), (4,⟨⟨5,48,0⟩,⟨13,0,18⟩,⟨-33,0,-42⟩⟩), (3,⟨⟨11,-16,16⟩,⟨-23,-48,-24⟩,⟨-3,-80,8⟩⟩)])]

private def mask1 : ℕ := 0x77efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step1 {n : ℕ} (h : Failure n) : Valid n mask1 :=
  batch_sound (L := data1) h (empty n) (by
    decide +kernel)

private def data2 : List (ℕ × ℕ × Reason) := [
  (5,39,.cone [(1,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨11,-16,16⟩,⟨7,72,0⟩,⟨-31,-40,-32⟩⟩), (1,⟨⟨7,32,4⟩,⟨-29,0,-36⟩,⟨-1,-80,8⟩⟩), (2,⟨⟨15,16,16⟩,⟨7,-72,18⟩,⟨-21,-40,-22⟩⟩)]),
  (5,41,.cone [(1,⟨⟨17,32,16⟩,⟨1,0,0⟩,⟨-19,80,-32⟩⟩), (2,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨41,0,48⟩⟩), (1,⟨⟨5,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨13,-24,18⟩,⟨-23,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (5,45,.cone [(2,⟨⟨5,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (4,⟨⟨13,-16,16⟩,⟨7,72,0⟩,⟨-35,-40,-32⟩⟩), (3,⟨⟨17,-16,20⟩,⟨-17,-48,-12⟩,⟨15,80,8⟩⟩), (3,⟨⟨13,-16,16⟩,⟨7,-48,12⟩,⟨35,80,28⟩⟩)]),
  (5,47,.cone [(5,⟨⟨19,32,16⟩,⟨1,0,0⟩,⟨-23,80,-32⟩⟩), (3,⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨47,0,48⟩⟩), (4,⟨⟨3,-14,4⟩,⟨37,18,36⟩,⟨-3,-100,8⟩⟩), (6,⟨⟨9,16,8⟩,⟨-29,-48,-24⟩,⟨-23,80,-32⟩⟩)]),
  (9,1,.cone [(4,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨1,0,48⟩⟩), (2,⟨⟨3,16,-16⟩,⟨13,72,0⟩,⟨-9,-40,-32⟩⟩), (3,⟨⟨5,28,8⟩,⟨-11,-60,24⟩,⟨-9,-40,-32⟩⟩), (3,⟨⟨3,16,16⟩,⟨1,12,-24⟩,⟨-19,-100,8⟩⟩)]),
  (9,5,.cone [(13,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨5,0,48⟩⟩), (7,⟨⟨5,16,16⟩,⟨13,72,0⟩,⟨5,40,-32⟩⟩), (4,⟨⟨5,24,0⟩,⟨7,18,36⟩,⟨15,90,-12⟩⟩), (12,⟨⟨1,16,-20⟩,⟨-11,-48,-12⟩,⟨15,80,8⟩⟩)]),
  (9,7,.cone [(1,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨7,0,48⟩⟩), (2,⟨⟨1,16,-16⟩,⟨13,72,0⟩,⟨-13,-40,-32⟩⟩), (1,⟨⟨7,32,4⟩,⟨-5,0,-36⟩,⟨-13,-80,8⟩⟩), (2,⟨⟨7,24,18⟩,⟨-11,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (9,9,.cone [(1,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-21,-80,-32⟩⟩), (2,⟨⟨5,24,0⟩,⟨13,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨9,48,0⟩,⟨7,0,36⟩,⟨-1,0,-12⟩⟩), (2,⟨⟨1,16,-8⟩,⟨-17,-72,-18⟩,⟨-1,-40,38⟩⟩)]),
  (9,11,.cone [(4,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨11,0,48⟩⟩), (2,⟨⟨7,16,16⟩,⟨13,72,0⟩,⟨1,40,-32⟩⟩), (3,⟨⟨3,28,-8⟩,⟨-17,-60,-24⟩,⟨1,40,-32⟩⟩), (3,⟨⟨1,-16,16⟩,⟨7,12,24⟩,⟨21,100,8⟩⟩)]),
  (9,13,.cone [(5,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨13,0,48⟩⟩), (11,⟨⟨1,-16,16⟩,⟨13,72,0⟩,⟨-17,-40,-32⟩⟩), (20,⟨⟨1,14,-4⟩,⟨13,18,36⟩,⟨-17,-100,8⟩⟩), (24,⟨⟨3,16,-2⟩,⟨-17,-48,-30⟩,⟨-7,-80,28⟩⟩)]),
  (9,15,.cone [(7,⟨⟨1,32,-16⟩,⟨1,0,0⟩,⟨-25,-80,-32⟩⟩), (13,⟨⟨5,24,0⟩,⟨13,72,0⟩,⟨15,0,48⟩⟩), (4,⟨⟨9,48,0⟩,⟨-11,0,-36⟩,⟨-5,0,-12⟩⟩), (12,⟨⟨9,14,20⟩,⟨-11,-78,12⟩,⟨5,20,8⟩⟩)]),
  (9,19,.cone [(13,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨19,0,48⟩⟩), (7,⟨⟨3,-16,16⟩,⟨13,72,0⟩,⟨-21,-40,-32⟩⟩), (4,⟨⟨5,24,0⟩,⟨-11,18,-36⟩,⟨-21,-90,-12⟩⟩), (12,⟨⟨11,16,20⟩,⟨-5,-48,12⟩,⟨-11,-80,8⟩⟩)]),
  (9,23,.cone [(1,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨23,0,48⟩⟩), (2,⟨⟨11,16,16⟩,⟨13,72,0⟩,⟨-7,40,-32⟩⟩), (1,⟨⟨9,48,0⟩,⟨-17,0,-36⟩,⟨-7,0,-12⟩⟩), (2,⟨⟨11,16,16⟩,⟨-5,-72,18⟩,⟨-17,-40,-22⟩⟩)]),
  (9,25,.cone [(1,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨25,0,48⟩⟩), (2,⟨⟨5,-16,16⟩,⟨13,72,0⟩,⟨-25,-40,-32⟩⟩), (1,⟨⟨9,48,0⟩,⟨19,0,36⟩,⟨-5,0,-12⟩⟩), (2,⟨⟨5,-16,16⟩,⟨-23,-72,-18⟩,⟨-5,40,-22⟩⟩)]),
  (9,29,.cone [(13,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨29,0,48⟩⟩), (7,⟨⟨13,16,16⟩,⟨13,72,0⟩,⟨-11,40,-32⟩⟩), (4,⟨⟨5,24,0⟩,⟨25,18,36⟩,⟨9,90,-12⟩⟩), (12,⟨⟨9,-16,20⟩,⟨-17,-48,-12⟩,⟨19,80,8⟩⟩)]),
  (9,33,.cone [(7,⟨⟨5,-32,16⟩,⟨1,0,0⟩,⟨-37,-80,-32⟩⟩), (13,⟨⟨5,24,0⟩,⟨13,72,0⟩,⟨33,0,48⟩⟩), (4,⟨⟨9,48,0⟩,⟨25,0,36⟩,⟨-7,0,-12⟩⟩), (12,⟨⟨11,-14,20⟩,⟨-23,-78,-12⟩,⟨3,-20,8⟩⟩)]),
  (9,35,.cone [(5,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨35,0,48⟩⟩), (11,⟨⟨15,16,16⟩,⟨13,72,0⟩,⟨-15,40,-32⟩⟩), (20,⟨⟨5,14,4⟩,⟨-23,18,-36⟩,⟨25,100,8⟩⟩), (24,⟨⟨5,16,2⟩,⟨13,-48,30⟩,⟨35,80,28⟩⟩)]),
  (9,37,.cone [(4,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨37,0,48⟩⟩), (2,⟨⟨9,-16,16⟩,⟨13,72,0⟩,⟨-33,-40,-32⟩⟩), (3,⟨⟨11,28,8⟩,⟨7,-60,24⟩,⟨-33,-40,-32⟩⟩), (3,⟨⟨15,16,16⟩,⟨-17,12,-24⟩,⟨-13,-100,8⟩⟩)]),
  (9,39,.cone [(1,⟨⟨7,-32,16⟩,⟨1,0,0⟩,⟨-41,-80,-32⟩⟩), (2,⟨⟨5,24,0⟩,⟨13,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨9,48,0⟩,⟨-29,0,-36⟩,⟨-11,0,-12⟩⟩), (2,⟨⟨9,16,8⟩,⟨1,-72,18⟩,⟨39,40,38⟩⟩)]),
  (9,41,.cone [(1,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨41,0,48⟩⟩), (2,⟨⟨17,16,16⟩,⟨13,72,0⟩,⟨-19,40,-32⟩⟩), (1,⟨⟨9,32,4⟩,⟨31,0,36⟩,⟨-9,-80,8⟩⟩), (2,⟨⟨11,-24,18⟩,⟨-29,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (9,43,.cone [(13,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨43,0,48⟩⟩), (7,⟨⟨11,-16,16⟩,⟨13,72,0⟩,⟨-37,-40,-32⟩⟩), (4,⟨⟨5,24,0⟩,⟨-29,18,-36⟩,⟨-27,-90,-12⟩⟩), (12,⟨⟨21,16,20⟩,⟨1,-48,12⟩,⟨-7,-80,8⟩⟩)]),
  (9,47,.cone [(4,⟨⟨9,48,0⟩,⟨1,0,0⟩,⟨47,0,48⟩⟩), (2,⟨⟨19,16,16⟩,⟨13,72,0⟩,⟨-23,40,-32⟩⟩), (3,⟨⟨3,-28,8⟩,⟨-35,-60,-24⟩,⟨-23,40,-32⟩⟩), (3,⟨⟨13,-16,16⟩,⟨25,12,24⟩,⟨27,100,8⟩⟩)]),
  (13,1,.cone [(3,⟨⟨9,32,16⟩,⟨1,0,0⟩,⟨21,80,-32⟩⟩), (5,⟨⟨5,16,16⟩,⟨19,72,0⟩,⟨11,40,-32⟩⟩), (4,⟨⟨9,32,-4⟩,⟨1,0,36⟩,⟨21,80,8⟩⟩), (6,⟨⟨7,28,-8⟩,⟨-17,-60,-24⟩,⟨11,40,-32⟩⟩)]),
  (13,3,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (1,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨3,0,48⟩⟩), (2,⟨⟨5,16,16⟩,⟨1,12,-24⟩,⟨-27,-100,8⟩⟩), (2,⟨⟨5,16,16⟩,⟨-11,-48,24⟩,⟨23,80,8⟩⟩)]),
  (13,5,.cone [(5,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-25,-80,-32⟩⟩), (3,⟨⟨3,16,-16⟩,⟨19,72,0⟩,⟨-15,-40,-32⟩⟩), (4,⟨⟨13,46,4⟩,⟨1,18,-36⟩,⟨5,20,8⟩⟩), (6,⟨⟨3,16,-8⟩,⟨-11,-48,24⟩,⟨-25,-80,-32⟩⟩)]),
  (13,7,.cone [(1,⟨⟨11,32,16⟩,⟨1,0,0⟩,⟨17,80,-32⟩⟩), (2,⟨⟨7,16,16⟩,⟨19,72,0⟩,⟨7,40,-32⟩⟩), (1,⟨⟨13,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨7,16,16⟩,⟨-17,-72,18⟩,⟨-13,-40,-22⟩⟩)]),
  (13,9,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨9,32,4⟩,⟨7,0,36⟩,⟨-21,-80,8⟩⟩), (2,⟨⟨3,24,-18⟩,⟨-23,-72,-18⟩,⟨-1,0,-12⟩⟩)]),
  (13,11,.cone [(5,⟨⟨5,32,-16⟩,⟨1,0,0⟩,⟨-29,-80,-32⟩⟩), (1,⟨⟨1,16,-16⟩,⟨19,72,0⟩,⟨-19,-40,-32⟩⟩), (6,⟨⟨3,16,-8⟩,⟨7,48,-24⟩,⟨-29,-80,-32⟩⟩), (6,⟨⟨9,28,8⟩,⟨-11,-60,24⟩,⟨-19,-40,-32⟩⟩)]),
  (13,13,.cone [(11,⟨⟨13,32,16⟩,⟨1,0,0⟩,⟨13,80,-32⟩⟩), (11,⟨⟨9,16,16⟩,⟨19,72,0⟩,⟨3,40,-32⟩⟩), (20,⟨⟨7,24,0⟩,⟨-5,18,-36⟩,⟨-27,-90,-12⟩⟩), (24,⟨⟨7,16,8⟩,⟨-5,-48,30⟩,⟨-27,-80,-22⟩⟩)]),
  (13,15,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (1,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨15,0,48⟩⟩), (2,⟨⟨9,16,16⟩,⟨-5,12,-24⟩,⟨-25,-100,8⟩⟩), (2,⟨⟨9,16,16⟩,⟨-5,-48,24⟩,⟨25,80,8⟩⟩)]),
  (13,17,.cone [(5,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-33,-80,-32⟩⟩), (5,⟨⟨1,-16,16⟩,⟨19,72,0⟩,⟨-23,-40,-32⟩⟩), (8,⟨⟨13,24,18⟩,⟨13,72,-18⟩,⟨-3,0,-12⟩⟩), (12,⟨⟨11,14,20⟩,⟨-17,-78,12⟩,⟨7,20,8⟩⟩)]),
  (13,19,.cone [(5,⟨⟨15,32,16⟩,⟨1,0,0⟩,⟨9,80,-32⟩⟩), (3,⟨⟨11,16,16⟩,⟨19,72,0⟩,⟨-1,40,-32⟩⟩), (4,⟨⟨11,46,-4⟩,⟨19,18,36⟩,⟨-1,-20,8⟩⟩), (6,⟨⟨7,16,8⟩,⟨-23,-48,-24⟩,⟨9,80,-32⟩⟩)])]

private def mask2 : ℕ := 0x3ffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step2 {n : ℕ} (h : Failure n) : Valid n mask2 :=
  batch_sound (L := data2) h (step1 h) (by
    decide +kernel)

private def data3 : List (ℕ × ℕ × Reason) := [
  (13,21,.cone [(3,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨21,0,48⟩⟩), (4,⟨⟨15,32,14⟩,⟨7,0,18⟩,⟨-9,-80,28⟩⟩), (3,⟨⟨3,-16,16⟩,⟨-23,-48,-24⟩,⟨-19,-80,8⟩⟩)]),
  (13,23,.cone [(1,⟨⟨1,32,-16⟩,⟨1,0,0⟩,⟨-37,-80,-32⟩⟩), (2,⟨⟨3,-16,16⟩,⟨19,72,0⟩,⟨-27,-40,-32⟩⟩), (1,⟨⟨11,32,4⟩,⟨-17,0,-36⟩,⟨-17,-80,8⟩⟩), (2,⟨⟨15,24,18⟩,⟨-11,-72,18⟩,⟨-7,0,-12⟩⟩)]),
  (13,25,.cone [(1,⟨⟨17,32,16⟩,⟨1,0,0⟩,⟨5,80,-32⟩⟩), (2,⟨⟨13,16,16⟩,⟨19,72,0⟩,⟨-5,40,-32⟩⟩), (1,⟨⟨7,32,-4⟩,⟨19,0,36⟩,⟨25,80,8⟩⟩), (2,⟨⟨3,-24,18⟩,⟨-29,-72,-18⟩,⟨-5,0,-12⟩⟩)]),
  (13,27,.cone [(3,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (2,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨27,0,48⟩⟩), (4,⟨⟨1,32,-14⟩,⟨-11,0,-18⟩,⟨37,80,28⟩⟩), (3,⟨⟨13,16,16⟩,⟨1,-48,24⟩,⟨27,80,8⟩⟩)]),
  (13,29,.cone [(5,⟨⟨1,-32,16⟩,⟨1,0,0⟩,⟨-41,-80,-32⟩⟩), (3,⟨⟨5,-16,16⟩,⟨19,72,0⟩,⟨-31,-40,-32⟩⟩), (4,⟨⟨15,46,4⟩,⟨-17,18,-36⟩,⟨9,20,8⟩⟩), (6,⟨⟨1,-16,8⟩,⟨1,-48,24⟩,⟨-41,-80,-32⟩⟩)]),
  (13,31,.cone [(1,⟨⟨19,32,16⟩,⟨1,0,0⟩,⟨1,80,-32⟩⟩), (5,⟨⟨15,16,16⟩,⟨19,72,0⟩,⟨-9,40,-32⟩⟩), (6,⟨⟨9,16,8⟩,⟨-29,-48,-24⟩,⟨1,80,-32⟩⟩), (6,⟨⟨17,44,8⟩,⟨13,-12,24⟩,⟨-9,40,-32⟩⟩)]),
  (13,33,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (1,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨33,0,48⟩⟩), (2,⟨⟨7,-16,16⟩,⟨-29,-48,-24⟩,⟨-17,-80,8⟩⟩), (2,⟨⟨7,-16,16⟩,⟨19,12,24⟩,⟨33,100,8⟩⟩)]),
  (13,35,.cone [(11,⟨⟨3,-32,16⟩,⟨1,0,0⟩,⟨-45,-80,-32⟩⟩), (11,⟨⟨7,-16,16⟩,⟨19,72,0⟩,⟨-35,-40,-32⟩⟩), (20,⟨⟨7,24,0⟩,⟨31,18,36⟩,⟨15,90,-12⟩⟩), (24,⟨⟨1,-16,8⟩,⟨-35,-48,-30⟩,⟨5,80,-22⟩⟩)]),
  (13,37,.cone [(5,⟨⟨21,32,16⟩,⟨1,0,0⟩,⟨-3,80,-32⟩⟩), (1,⟨⟨17,16,16⟩,⟨19,72,0⟩,⟨-13,40,-32⟩⟩), (6,⟨⟨11,16,8⟩,⟨31,48,24⟩,⟨-3,80,-32⟩⟩), (6,⟨⟨1,28,-8⟩,⟨-35,-60,-24⟩,⟨-13,40,-32⟩⟩)]),
  (13,39,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨5,32,-4⟩,⟨-29,0,-36⟩,⟨29,80,8⟩⟩), (2,⟨⟨21,24,18⟩,⟨-5,-72,18⟩,⟨-11,0,-12⟩⟩)]),
  (13,41,.cone [(1,⟨⟨5,-32,16⟩,⟨1,0,0⟩,⟨-49,-80,-32⟩⟩), (2,⟨⟨9,-16,16⟩,⟨19,72,0⟩,⟨-39,-40,-32⟩⟩), (1,⟨⟨13,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨9,-16,16⟩,⟨-35,-72,-18⟩,⟨-9,40,-22⟩⟩)]),
  (13,43,.cone [(5,⟨⟨23,32,16⟩,⟨1,0,0⟩,⟨-7,80,-32⟩⟩), (3,⟨⟨19,16,16⟩,⟨19,72,0⟩,⟨-17,40,-32⟩⟩), (4,⟨⟨9,46,-4⟩,⟨37,18,36⟩,⟨3,-20,8⟩⟩), (6,⟨⟨11,16,8⟩,⟨-35,-48,-24⟩,⟨-7,80,-32⟩⟩)]),
  (13,45,.cone [(1,⟨⟨13,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (1,⟨⟨7,24,0⟩,⟨19,72,0⟩,⟨45,0,48⟩⟩), (2,⟨⟨11,-16,16⟩,⟨-35,-48,-24⟩,⟨-15,-80,8⟩⟩), (2,⟨⟨11,-16,16⟩,⟨25,12,24⟩,⟨35,100,8⟩⟩)]),
  (13,47,.cone [(3,⟨⟨7,-32,16⟩,⟨1,0,0⟩,⟨-53,-80,-32⟩⟩), (5,⟨⟨11,-16,16⟩,⟨19,72,0⟩,⟨-43,-40,-32⟩⟩), (4,⟨⟨13,32,4⟩,⟨-35,0,-36⟩,⟨-13,-80,8⟩⟩), (6,⟨⟨15,28,8⟩,⟨7,-60,24⟩,⟨-43,-40,-32⟩⟩)]),
  (17,1,.cone [(2,⟨⟨11,32,-16⟩,⟨1,0,0⟩,⟨-29,-80,-32⟩⟩), (4,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨1,0,48⟩⟩), (3,⟨⟨5,16,-8⟩,⟨-17,-48,24⟩,⟨-29,-80,-32⟩⟩), (3,⟨⟨5,16,-16⟩,⟨-17,-48,-24⟩,⟨-29,-80,8⟩⟩)]),
  (17,3,.cone [(17,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (13,⟨⟨5,16,-16⟩,⟨25,72,0⟩,⟨-17,-40,-32⟩⟩), (6,⟨⟨9,28,-8⟩,⟨-23,-60,-24⟩,⟨13,40,-32⟩⟩), (12,⟨⟨7,16,20⟩,⟨-17,-48,12⟩,⟨-27,-80,8⟩⟩)]),
  (17,5,.cone [(3,⟨⟨13,32,16⟩,⟨1,0,0⟩,⟨25,80,-32⟩⟩), (3,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨5,0,48⟩⟩), (2,⟨⟨7,16,8⟩,⟨19,48,24⟩,⟨25,80,-32⟩⟩), (4,⟨⟨3,14,-20⟩,⟨-29,-78,-12⟩,⟨-5,-20,8⟩⟩)]),
  (17,7,.cone [(1,⟨⟨9,32,-16⟩,⟨1,0,0⟩,⟨-33,-80,-32⟩⟩), (2,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨7,0,48⟩⟩), (1,⟨⟨17,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨11,24,18⟩,⟨-23,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (17,9,.cone [(1,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨3,16,-16⟩,⟨25,72,0⟩,⟨-21,-40,-32⟩⟩), (1,⟨⟨11,32,-4⟩,⟨7,0,36⟩,⟨29,80,8⟩⟩), (2,⟨⟨3,16,-16⟩,⟨-29,-72,-18⟩,⟨9,40,-22⟩⟩)]),
  (17,11,.cone [(2,⟨⟨15,32,16⟩,⟨1,0,0⟩,⟨21,80,-32⟩⟩), (4,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨11,0,48⟩⟩), (3,⟨⟨7,16,8⟩,⟨-23,-48,-24⟩,⟨21,80,-32⟩⟩), (3,⟨⟨9,16,16⟩,⟨-11,-48,24⟩,⟨31,80,8⟩⟩)]),
  (17,13,.cone [(2,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-37,-80,-32⟩⟩), (4,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨13,0,48⟩⟩), (3,⟨⟨3,16,-8⟩,⟨-11,-48,24⟩,⟨-37,-80,-32⟩⟩), (3,⟨⟨1,16,-16⟩,⟨-23,-48,-24⟩,⟨-27,-80,8⟩⟩)]),
  (17,19,.cone [(3,⟨⟨5,32,-16⟩,⟨1,0,0⟩,⟨-41,-80,-32⟩⟩), (3,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨19,0,48⟩⟩), (2,⟨⟨3,16,-8⟩,⟨7,48,-24⟩,⟨-41,-80,-32⟩⟩), (4,⟨⟨13,14,20⟩,⟨-23,-78,12⟩,⟨9,20,8⟩⟩)]),
  (17,21,.cone [(5,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨1,-16,16⟩,⟨25,72,0⟩,⟨-29,-40,-32⟩⟩), (2,⟨⟨5,32,-14⟩,⟨7,0,18⟩,⟨41,80,28⟩⟩), (3,⟨⟨3,-16,20⟩,⟨-23,-48,-12⟩,⟨31,80,8⟩⟩)]),
  (17,23,.cone [(1,⟨⟨19,32,16⟩,⟨1,0,0⟩,⟨13,80,-32⟩⟩), (2,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨23,0,48⟩⟩), (1,⟨⟨9,32,-4⟩,⟨-17,0,-36⟩,⟨33,80,8⟩⟩), (2,⟨⟨9,16,8⟩,⟨-17,-72,18⟩,⟨33,40,38⟩⟩)]),
  (17,25,.cone [(1,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-45,-80,-32⟩⟩), (2,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨25,0,48⟩⟩), (1,⟨⟨13,32,4⟩,⟨19,0,36⟩,⟨-25,-80,8⟩⟩), (2,⟨⟨1,16,-8⟩,⟨-35,-72,-18⟩,⟨5,-40,38⟩⟩)]),
  (17,27,.cone [(5,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (2,⟨⟨3,-16,16⟩,⟨25,72,0⟩,⟨-33,-40,-32⟩⟩), (2,⟨⟨19,32,14⟩,⟨-11,0,-18⟩,⟨-13,-80,28⟩⟩), (3,⟨⟨17,16,20⟩,⟨-11,-48,12⟩,⟨-23,-80,8⟩⟩)]),
  (17,29,.cone [(3,⟨⟨21,32,16⟩,⟨1,0,0⟩,⟨9,80,-32⟩⟩), (3,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨29,0,48⟩⟩), (2,⟨⟨11,16,8⟩,⟨31,48,24⟩,⟨9,80,-32⟩⟩), (4,⟨⟨7,-14,20⟩,⟨-35,-78,-12⟩,⟨-1,-20,8⟩⟩)]),
  (17,35,.cone [(2,⟨⟨23,32,16⟩,⟨1,0,0⟩,⟨5,80,-32⟩⟩), (4,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨35,0,48⟩⟩), (3,⟨⟨11,16,8⟩,⟨-35,-48,-24⟩,⟨5,80,-32⟩⟩), (3,⟨⟨17,16,16⟩,⟨1,-48,24⟩,⟨35,80,8⟩⟩)]),
  (17,37,.cone [(3,⟨⟨1,-32,16⟩,⟨1,0,0⟩,⟨-53,-80,-32⟩⟩), (2,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨37,0,48⟩⟩), (4,⟨⟨17,48,0⟩,⟨13,0,18⟩,⟨-33,0,-42⟩⟩), (3,⟨⟨7,-16,16⟩,⟨-35,-48,-24⟩,⟨-23,-80,8⟩⟩)]),
  (17,39,.cone [(1,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨7,-16,16⟩,⟨25,72,0⟩,⟨-41,-40,-32⟩⟩), (1,⟨⟨15,32,4⟩,⟨-29,0,-36⟩,⟨-21,-80,8⟩⟩), (2,⟨⟨19,16,16⟩,⟨-11,-72,18⟩,⟨-31,-40,-22⟩⟩)]),
  (17,41,.cone [(1,⟨⟨25,32,16⟩,⟨1,0,0⟩,⟨1,80,-32⟩⟩), (2,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨41,0,48⟩⟩), (1,⟨⟨17,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨7,-24,18⟩,⟨-41,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (17,43,.cone [(3,⟨⟨3,-32,16⟩,⟨1,0,0⟩,⟨-57,-80,-32⟩⟩), (3,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨43,0,48⟩⟩), (2,⟨⟨1,-16,8⟩,⟨-5,48,-24⟩,⟨-57,-80,-32⟩⟩), (4,⟨⟨23,14,20⟩,⟨-17,-78,12⟩,⟨13,20,8⟩⟩)])]

private def mask3 : ℕ := 0x3e7e7fffffffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step3 {n : ℕ} (h : Failure n) : Valid n mask3 :=
  batch_sound (L := data3) h (step2 h) (by
    decide +kernel)

private def data4 : List (ℕ × ℕ × Reason) := [
  (17,45,.cone [(3,⟨⟨17,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (3,⟨⟨9,-16,16⟩,⟨25,72,0⟩,⟨-45,-40,-32⟩⟩), (2,⟨⟨23,44,8⟩,⟨19,-12,24⟩,⟨-15,40,-32⟩⟩), (4,⟨⟨13,-16,20⟩,⟨-29,-48,-12⟩,⟨35,80,8⟩⟩)]),
  (17,47,.cone [(2,⟨⟨27,32,16⟩,⟨1,0,0⟩,⟨-3,80,-32⟩⟩), (4,⟨⟨9,24,0⟩,⟨25,72,0⟩,⟨47,0,48⟩⟩), (3,⟨⟨13,16,8⟩,⟨-41,-48,-24⟩,⟨-3,80,-32⟩⟩), (3,⟨⟨21,16,16⟩,⟨7,-48,24⟩,⟨37,80,8⟩⟩)]),
  (21,3,.cone [(4,⟨⟨13,32,-16⟩,⟨1,0,0⟩,⟨-37,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨3,0,48⟩⟩), (3,⟨⟨5,14,-20⟩,⟨-35,-78,-12⟩,⟨-7,-20,8⟩⟩), (3,⟨⟨13,32,-16⟩,⟨13,30,12⟩,⟨33,70,28⟩⟩)]),
  (21,5,.cone [(11,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨5,0,48⟩⟩), (5,⟨⟨9,16,16⟩,⟨31,72,0⟩,⟨15,40,-32⟩⟩), (8,⟨⟨21,48,0⟩,⟨1,0,18⟩,⟨-5,0,-42⟩⟩), (6,⟨⟨11,28,-8⟩,⟨-29,-60,-24⟩,⟨15,40,-32⟩⟩)]),
  (21,7,.cone [(1,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨7,0,48⟩⟩), (2,⟨⟨5,16,-16⟩,⟨31,72,0⟩,⟨-23,-40,-32⟩⟩), (1,⟨⟨15,32,4⟩,⟨-5,0,-36⟩,⟨-33,-80,8⟩⟩), (2,⟨⟨13,24,18⟩,⟨-29,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (21,9,.cone [(1,⟨⟨11,32,-16⟩,⟨1,0,0⟩,⟨-41,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨21,48,0⟩,⟨7,0,36⟩,⟨-1,0,-12⟩⟩), (2,⟨⟨5,16,-8⟩,⟨-35,-72,-18⟩,⟨-11,-40,38⟩⟩)]),
  (21,11,.cone [(3,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨11,0,48⟩⟩), (1,⟨⟨11,16,16⟩,⟨31,72,0⟩,⟨11,40,-32⟩⟩), (8,⟨⟨17,32,14⟩,⟨-5,0,-18⟩,⟨-29,-80,28⟩⟩), (6,⟨⟨21,44,8⟩,⟨1,-12,24⟩,⟨11,40,-32⟩⟩)]),
  (21,15,.cone [(5,⟨⟨9,32,-16⟩,⟨1,0,0⟩,⟨-45,-80,-32⟩⟩), (3,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨15,0,48⟩⟩), (4,⟨⟨19,46,-4⟩,⟨19,18,36⟩,⟨-5,-20,8⟩⟩), (6,⟨⟨9,16,8⟩,⟨-29,-48,-24⟩,⟨25,80,-32⟩⟩)]),
  (21,17,.cone [(3,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨17,0,48⟩⟩), (5,⟨⟨13,16,16⟩,⟨31,72,0⟩,⟨7,40,-32⟩⟩), (4,⟨⟨15,32,4⟩,⟨13,0,36⟩,⟨-33,-80,8⟩⟩), (6,⟨⟨9,28,-8⟩,⟨-35,-60,-24⟩,⟨7,40,-32⟩⟩)]),
  (21,19,.cone [(4,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨19,0,48⟩⟩), (2,⟨⟨1,16,-16⟩,⟨31,72,0⟩,⟨-31,-40,-32⟩⟩), (3,⟨⟨15,28,8⟩,⟨-17,-60,24⟩,⟨-31,-40,-32⟩⟩), (3,⟨⟨13,16,16⟩,⟨-5,12,-24⟩,⟨-41,-100,8⟩⟩)]),
  (21,21,.cone [(4,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-49,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨21,0,48⟩⟩), (3,⟨⟨21,32,16⟩,⟨7,30,-12⟩,⟨-19,-70,28⟩⟩), (3,⟨⟨15,14,20⟩,⟨-29,-78,12⟩,⟨11,20,8⟩⟩)]),
  (21,23,.cone [(1,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨23,0,48⟩⟩), (2,⟨⟨15,16,16⟩,⟨31,72,0⟩,⟨3,40,-32⟩⟩), (1,⟨⟨21,48,0⟩,⟨-17,0,-36⟩,⟨-7,0,-12⟩⟩), (2,⟨⟨15,16,16⟩,⟨-23,-72,18⟩,⟨-27,-40,-22⟩⟩)]),
  (21,25,.cone [(1,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨25,0,48⟩⟩), (2,⟨⟨1,-16,16⟩,⟨31,72,0⟩,⟨-35,-40,-32⟩⟩), (1,⟨⟨21,48,0⟩,⟨19,0,36⟩,⟨-5,0,-12⟩⟩), (2,⟨⟨1,-16,16⟩,⟨-41,-72,-18⟩,⟨5,40,-22⟩⟩)]),
  (21,27,.cone [(4,⟨⟨5,32,-16⟩,⟨1,0,0⟩,⟨-53,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨27,0,48⟩⟩), (3,⟨⟨5,-14,20⟩,⟨-41,-78,-12⟩,⟨-3,-20,8⟩⟩), (3,⟨⟨5,32,-16⟩,⟨19,30,12⟩,⟨47,70,28⟩⟩)]),
  (21,29,.cone [(4,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨29,0,48⟩⟩), (2,⟨⟨17,16,16⟩,⟨31,72,0⟩,⟨-1,40,-32⟩⟩), (3,⟨⟨7,28,-8⟩,⟨-41,-60,-24⟩,⟨-1,40,-32⟩⟩), (3,⟨⟨3,-16,16⟩,⟨19,12,24⟩,⟨49,100,8⟩⟩)]),
  (21,31,.cone [(3,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨31,0,48⟩⟩), (5,⟨⟨3,-16,16⟩,⟨31,72,0⟩,⟨-39,-40,-32⟩⟩), (4,⟨⟨17,32,4⟩,⟨-23,0,-36⟩,⟨-29,-80,8⟩⟩), (6,⟨⟨17,28,8⟩,⟨-11,-60,24⟩,⟨-39,-40,-32⟩⟩)]),
  (21,33,.cone [(5,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-57,-80,-32⟩⟩), (3,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨33,0,48⟩⟩), (4,⟨⟨23,46,4⟩,⟨-17,18,-36⟩,⟨13,20,8⟩⟩), (6,⟨⟨1,16,-8⟩,⟨-5,-48,24⟩,⟨-57,-80,-32⟩⟩)]),
  (21,37,.cone [(3,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨37,0,48⟩⟩), (1,⟨⟨5,-16,16⟩,⟨31,72,0⟩,⟨-43,-40,-32⟩⟩), (8,⟨⟨25,32,14⟩,⟨13,0,18⟩,⟨-13,-80,28⟩⟩), (6,⟨⟨13,44,-8⟩,⟨-23,-12,-24⟩,⟨-43,-40,-32⟩⟩)]),
  (21,39,.cone [(1,⟨⟨1,32,-16⟩,⟨1,0,0⟩,⟨-61,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨21,48,0⟩,⟨-29,0,-36⟩,⟨-11,0,-12⟩⟩), (2,⟨⟨13,16,8⟩,⟨-17,-72,18⟩,⟨49,40,38⟩⟩)]),
  (21,41,.cone [(1,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨41,0,48⟩⟩), (2,⟨⟨21,16,16⟩,⟨31,72,0⟩,⟨-9,40,-32⟩⟩), (1,⟨⟨17,32,4⟩,⟨31,0,36⟩,⟨-29,-80,8⟩⟩), (2,⟨⟨5,-24,18⟩,⟨-47,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (21,43,.cone [(11,⟨⟨21,48,0⟩,⟨1,0,0⟩,⟨43,0,48⟩⟩), (5,⟨⟨7,-16,16⟩,⟨31,72,0⟩,⟨-47,-40,-32⟩⟩), (8,⟨⟨21,48,0⟩,⟨-17,0,-18⟩,⟨-37,0,-42⟩⟩), (6,⟨⟨19,28,8⟩,⟨-5,-60,24⟩,⟨-47,-40,-32⟩⟩)]),
  (21,45,.cone [(4,⟨⟨1,-32,16⟩,⟨1,0,0⟩,⟨-65,-80,-32⟩⟩), (2,⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨45,0,48⟩⟩), (3,⟨⟨29,32,16⟩,⟨1,30,-12⟩,⟨-5,-70,28⟩⟩), (3,⟨⟨25,14,20⟩,⟨-23,-78,12⟩,⟨15,20,8⟩⟩)]),
  (25,1,.cone [(7,⟨⟨17,32,16⟩,⟨1,0,0⟩,⟨41,80,-32⟩⟩), (13,⟨⟨9,16,16⟩,⟨37,72,0⟩,⟨21,40,-32⟩⟩), (4,⟨⟨17,32,-4⟩,⟨1,0,36⟩,⟨41,80,8⟩⟩), (12,⟨⟨7,14,-20⟩,⟨-41,-78,-12⟩,⟨-9,-20,8⟩⟩)]),
  (25,3,.cone [(5,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (11,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨3,0,48⟩⟩), (20,⟨⟨7,14,4⟩,⟨7,18,-36⟩,⟨53,100,8⟩⟩), (24,⟨⟨9,16,2⟩,⟨-23,-48,30⟩,⟨43,80,28⟩⟩)]),
  (25,7,.cone [(1,⟨⟨19,32,16⟩,⟨1,0,0⟩,⟨37,80,-32⟩⟩), (2,⟨⟨11,16,16⟩,⟨37,72,0⟩,⟨17,40,-32⟩⟩), (1,⟨⟨25,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨11,16,16⟩,⟨-35,-72,18⟩,⟨-23,-40,-22⟩⟩)]),
  (25,9,.cone [(1,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨17,32,4⟩,⟨7,0,36⟩,⟨-41,-80,8⟩⟩), (2,⟨⟨9,24,-18⟩,⟨-41,-72,-18⟩,⟨-1,0,-12⟩⟩)]),
  (25,11,.cone [(13,⟨⟨13,32,-16⟩,⟨1,0,0⟩,⟨-49,-80,-32⟩⟩), (7,⟨⟨5,16,-16⟩,⟨37,72,0⟩,⟨-29,-40,-32⟩⟩), (4,⟨⟨25,46,4⟩,⟨1,18,-36⟩,⟨11,20,8⟩⟩), (12,⟨⟨13,16,20⟩,⟨-23,-48,12⟩,⟨-39,-80,8⟩⟩)]),
  (25,13,.cone [(13,⟨⟨21,32,16⟩,⟨1,0,0⟩,⟨33,80,-32⟩⟩), (7,⟨⟨13,16,16⟩,⟨37,72,0⟩,⟨13,40,-32⟩⟩), (4,⟨⟨23,46,-4⟩,⟨19,18,36⟩,⟨-7,-20,8⟩⟩), (12,⟨⟨3,16,-20⟩,⟨-29,-48,-12⟩,⟨43,80,8⟩⟩)]),
  (25,15,.cone [(5,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (10,⟨⟨15,32,-4⟩,⟨-11,0,-36⟩,⟨45,80,8⟩⟩), (3,⟨⟨13,16,16⟩,⟨-17,-48,24⟩,⟨45,80,8⟩⟩), (12,⟨⟨3,16,-16⟩,⟨13,12,24⟩,⟨55,100,8⟩⟩)]),
  (25,19,.cone [(7,⟨⟨23,32,16⟩,⟨1,0,0⟩,⟨29,80,-32⟩⟩), (2,⟨⟨15,16,16⟩,⟨37,72,0⟩,⟨9,40,-32⟩⟩), (15,⟨⟨11,16,8⟩,⟨-35,-48,-24⟩,⟨29,80,-32⟩⟩), (12,⟨⟨7,16,-2⟩,⟨37,48,30⟩,⟨-31,-80,28⟩⟩)]),
  (25,21,.cone [(3,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨21,0,48⟩⟩), (4,⟨⟨23,32,14⟩,⟨7,0,18⟩,⟨-29,-80,28⟩⟩), (3,⟨⟨1,16,-16⟩,⟨-35,-48,-24⟩,⟨-39,-80,8⟩⟩)]),
  (25,23,.cone [(1,⟨⟨9,32,-16⟩,⟨1,0,0⟩,⟨-57,-80,-32⟩⟩), (2,⟨⟨1,16,-16⟩,⟨37,72,0⟩,⟨-37,-40,-32⟩⟩), (1,⟨⟨19,32,4⟩,⟨-17,0,-36⟩,⟨-37,-80,8⟩⟩), (2,⟨⟨21,24,18⟩,⟨-29,-72,18⟩,⟨-7,0,-12⟩⟩)])]

private def mask4 : ℕ := 0xefb7dffbefe7e7fffffffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step4 {n : ℕ} (h : Failure n) : Valid n mask4 :=
  batch_sound (L := data4) h (step3 h) (by
    decide +kernel)

private def data5 : List (ℕ × ℕ × Reason) := [
  (25,25,.cone [(1,⟨⟨25,32,16⟩,⟨1,0,0⟩,⟨25,80,-32⟩⟩), (2,⟨⟨17,16,16⟩,⟨37,72,0⟩,⟨5,40,-32⟩⟩), (1,⟨⟨15,32,-4⟩,⟨19,0,36⟩,⟨45,80,8⟩⟩), (2,⟨⟨3,24,-18⟩,⟨-47,-72,-18⟩,⟨-5,0,-12⟩⟩)]),
  (25,27,.cone [(3,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (2,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨27,0,48⟩⟩), (4,⟨⟨9,32,-14⟩,⟨-11,0,-18⟩,⟨57,80,28⟩⟩), (3,⟨⟨17,16,16⟩,⟨-11,-48,24⟩,⟨47,80,8⟩⟩)]),
  (25,29,.cone [(7,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-61,-80,-32⟩⟩), (2,⟨⟨1,-16,16⟩,⟨37,72,0⟩,⟨-41,-40,-32⟩⟩), (15,⟨⟨3,16,-8⟩,⟨-11,-48,24⟩,⟨-61,-80,-32⟩⟩), (12,⟨⟨9,16,2⟩,⟨7,48,-30⟩,⟨59,80,28⟩⟩)]),
  (25,33,.cone [(5,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (10,⟨⟨19,32,4⟩,⟨25,0,36⟩,⟨-37,-80,8⟩⟩), (3,⟨⟨3,-16,16⟩,⟨-41,-48,-24⟩,⟨-37,-80,8⟩⟩), (12,⟨⟨19,16,16⟩,⟨-11,12,-24⟩,⟨-47,-100,8⟩⟩)]),
  (25,35,.cone [(13,⟨⟨5,32,-16⟩,⟨1,0,0⟩,⟨-65,-80,-32⟩⟩), (7,⟨⟨3,-16,16⟩,⟨37,72,0⟩,⟨-45,-40,-32⟩⟩), (4,⟨⟨27,46,4⟩,⟨-17,18,-36⟩,⟨15,20,8⟩⟩), (12,⟨⟨23,16,20⟩,⟨-17,-48,12⟩,⟨-35,-80,8⟩⟩)]),
  (25,37,.cone [(13,⟨⟨29,32,16⟩,⟨1,0,0⟩,⟨17,80,-32⟩⟩), (7,⟨⟨21,16,16⟩,⟨37,72,0⟩,⟨-3,40,-32⟩⟩), (4,⟨⟨21,46,-4⟩,⟨37,18,36⟩,⟨-3,-20,8⟩⟩), (12,⟨⟨7,-16,20⟩,⟨-35,-48,-12⟩,⟨47,80,8⟩⟩)]),
  (25,39,.cone [(1,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨13,32,-4⟩,⟨-29,0,-36⟩,⟨49,80,8⟩⟩), (2,⟨⟨27,24,18⟩,⟨-23,-72,18⟩,⟨-11,0,-12⟩⟩)]),
  (25,41,.cone [(1,⟨⟨3,32,-16⟩,⟨1,0,0⟩,⟨-69,-80,-32⟩⟩), (2,⟨⟨5,-16,16⟩,⟨37,72,0⟩,⟨-49,-40,-32⟩⟩), (1,⟨⟨25,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨5,-16,16⟩,⟨-53,-72,-18⟩,⟨1,40,-22⟩⟩)]),
  (25,45,.cone [(5,⟨⟨25,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (11,⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨45,0,48⟩⟩), (20,⟨⟨3,14,-4⟩,⟨43,18,36⟩,⟨-45,-100,8⟩⟩), (24,⟨⟨7,16,-2⟩,⟨-53,-48,-30⟩,⟨-15,-80,28⟩⟩)]),
  (25,47,.cone [(7,⟨⟨1,32,-16⟩,⟨1,0,0⟩,⟨-73,-80,-32⟩⟩), (13,⟨⟨7,-16,16⟩,⟨37,72,0⟩,⟨-53,-40,-32⟩⟩), (4,⟨⟨21,32,4⟩,⟨-35,0,-36⟩,⟨-33,-80,8⟩⟩), (12,⟨⟨27,14,20⟩,⟨-29,-78,12⟩,⟨17,20,8⟩⟩)]),
  (29,1,.cone [(5,⟨⟨19,32,-16⟩,⟨1,0,0⟩,⟨-49,-80,-32⟩⟩), (5,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨1,0,48⟩⟩), (8,⟨⟨15,24,18⟩,⟨43,72,-18⟩,⟨1,0,-12⟩⟩), (12,⟨⟨9,14,20⟩,⟨-47,-78,12⟩,⟨11,20,8⟩⟩)]),
  (29,3,.cone [(2,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (4,⟨⟨9,16,-16⟩,⟨43,72,0⟩,⟨-27,-40,-32⟩⟩), (3,⟨⟨11,16,20⟩,⟨-29,-48,12⟩,⟨-47,-80,8⟩⟩), (3,⟨⟨11,16,16⟩,⟨-29,-48,-12⟩,⟨-47,-80,28⟩⟩)]),
  (29,7,.cone [(1,⟨⟨17,32,-16⟩,⟨1,0,0⟩,⟨-53,-80,-32⟩⟩), (2,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨7,0,48⟩⟩), (1,⟨⟨29,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨17,24,18⟩,⟨-41,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (29,9,.cone [(1,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨7,16,-16⟩,⟨43,72,0⟩,⟨-31,-40,-32⟩⟩), (1,⟨⟨19,32,-4⟩,⟨7,0,36⟩,⟨49,80,8⟩⟩), (2,⟨⟨7,16,-16⟩,⟨-47,-72,-18⟩,⟨19,40,-22⟩⟩)]),
  (29,11,.cone [(5,⟨⟨23,32,16⟩,⟨1,0,0⟩,⟨41,80,-32⟩⟩), (3,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨11,0,48⟩⟩), (4,⟨⟨7,14,-4⟩,⟨19,18,36⟩,⟨-59,-100,8⟩⟩), (6,⟨⟨11,16,8⟩,⟨-35,-48,-24⟩,⟨41,80,-32⟩⟩)]),
  (29,13,.cone [(5,⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-57,-80,-32⟩⟩), (3,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨13,0,48⟩⟩), (4,⟨⟨29,46,4⟩,⟨1,18,-36⟩,⟨13,20,8⟩⟩), (6,⟨⟨7,16,-8⟩,⟨-23,-48,24⟩,⟨-57,-80,-32⟩⟩)]),
  (29,15,.cone [(3,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (5,⟨⟨5,16,-16⟩,⟨43,72,0⟩,⟨-35,-40,-32⟩⟩), (4,⟨⟨21,32,4⟩,⟨-11,0,-36⟩,⟨-45,-80,8⟩⟩), (6,⟨⟨19,28,8⟩,⟨-29,-60,24⟩,⟨-35,-40,-32⟩⟩)]),
  (29,19,.cone [(11,⟨⟨13,32,-16⟩,⟨1,0,0⟩,⟨-61,-80,-32⟩⟩), (11,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨19,0,48⟩⟩), (20,⟨⟨15,24,0⟩,⟨25,18,36⟩,⟨49,90,-12⟩⟩), (24,⟨⟨7,16,-8⟩,⟨-41,-48,-30⟩,⟨39,80,-22⟩⟩)]),
  (29,21,.cone [(11,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (5,⟨⟨3,16,-16⟩,⟨43,72,0⟩,⟨-39,-40,-32⟩⟩), (8,⟨⟨13,32,-14⟩,⟨7,0,18⟩,⟨61,80,28⟩⟩), (6,⟨⟨13,28,-8⟩,⟨-47,-60,-24⟩,⟨11,40,-32⟩⟩)]),
  (29,23,.cone [(1,⟨⟨27,32,16⟩,⟨1,0,0⟩,⟨33,80,-32⟩⟩), (2,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨23,0,48⟩⟩), (1,⟨⟨17,32,-4⟩,⟨-17,0,-36⟩,⟨53,80,8⟩⟩), (2,⟨⟨13,16,8⟩,⟨-35,-72,18⟩,⟨43,40,38⟩⟩)]),
  (29,25,.cone [(1,⟨⟨11,32,-16⟩,⟨1,0,0⟩,⟨-65,-80,-32⟩⟩), (2,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨25,0,48⟩⟩), (1,⟨⟨21,32,4⟩,⟨19,0,36⟩,⟨-45,-80,8⟩⟩), (2,⟨⟨5,16,-8⟩,⟨-53,-72,-18⟩,⟨-5,-40,38⟩⟩)]),
  (29,27,.cone [(3,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (1,⟨⟨1,16,-16⟩,⟨43,72,0⟩,⟨-43,-40,-32⟩⟩), (8,⟨⟨27,32,14⟩,⟨-11,0,-18⟩,⟨-33,-80,28⟩⟩), (6,⟨⟨31,44,8⟩,⟨7,-12,24⟩,⟨7,40,-32⟩⟩)]),
  (29,29,.cone [(11,⟨⟨29,32,16⟩,⟨1,0,0⟩,⟨29,80,-32⟩⟩), (11,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨29,0,48⟩⟩), (20,⟨⟨15,24,0⟩,⟨-11,18,-36⟩,⟨-61,-90,-12⟩⟩), (24,⟨⟨15,16,8⟩,⟨-11,-48,30⟩,⟨-61,-80,-22⟩⟩)]),
  (29,33,.cone [(3,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (5,⟨⟨1,-16,16⟩,⟨43,72,0⟩,⟨-47,-40,-32⟩⟩), (4,⟨⟨17,32,-4⟩,⟨25,0,36⟩,⟨53,80,8⟩⟩), (6,⟨⟨11,28,-8⟩,⟨-53,-60,-24⟩,⟨3,40,-32⟩⟩)]),
  (29,35,.cone [(5,⟨⟨31,32,16⟩,⟨1,0,0⟩,⟨25,80,-32⟩⟩), (3,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨35,0,48⟩⟩), (4,⟨⟨5,14,-4⟩,⟨37,18,36⟩,⟨-55,-100,8⟩⟩), (6,⟨⟨15,16,8⟩,⟨-47,-48,-24⟩,⟨25,80,-32⟩⟩)]),
  (29,37,.cone [(5,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-73,-80,-32⟩⟩), (3,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨37,0,48⟩⟩), (4,⟨⟨31,46,4⟩,⟨-17,18,-36⟩,⟨17,20,8⟩⟩), (6,⟨⟨3,16,-8⟩,⟨-11,-48,24⟩,⟨-73,-80,-32⟩⟩)]),
  (29,39,.cone [(1,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨3,-16,16⟩,⟨43,72,0⟩,⟨-51,-40,-32⟩⟩), (1,⟨⟨23,32,4⟩,⟨-29,0,-36⟩,⟨-41,-80,8⟩⟩), (2,⟨⟨23,16,16⟩,⟨-29,-72,18⟩,⟨-41,-40,-22⟩⟩)]),
  (29,41,.cone [(1,⟨⟨33,32,16⟩,⟨1,0,0⟩,⟨21,80,-32⟩⟩), (2,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨41,0,48⟩⟩), (1,⟨⟨29,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨1,-24,18⟩,⟨-59,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (29,45,.cone [(2,⟨⟨29,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (4,⟨⟨5,-16,16⟩,⟨43,72,0⟩,⟨-55,-40,-32⟩⟩), (3,⟨⟨9,-16,20⟩,⟨-41,-48,-12⟩,⟨55,80,8⟩⟩), (3,⟨⟨5,-16,16⟩,⟨-17,-48,12⟩,⟨75,80,28⟩⟩)]),
  (29,47,.cone [(2,⟨⟨35,32,16⟩,⟨1,0,0⟩,⟨17,80,-32⟩⟩), (4,⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨47,0,48⟩⟩), (3,⟨⟨17,16,8⟩,⟨-53,-48,-24⟩,⟨17,80,-32⟩⟩), (3,⟨⟨25,16,16⟩,⟨-5,-48,24⟩,⟨57,80,8⟩⟩)]),
  (33,1,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨1,0,48⟩⟩), (2,⟨⟨11,16,-16⟩,⟨49,72,0⟩,⟨-29,-40,-32⟩⟩), (3,⟨⟨19,28,8⟩,⟨-41,-60,24⟩,⟨-29,-40,-32⟩⟩), (3,⟨⟨11,16,16⟩,⟨7,12,-24⟩,⟨-69,-100,8⟩⟩)]),
  (33,3,.cone [(13,⟨⟨21,32,-16⟩,⟨1,0,0⟩,⟨-57,-80,-32⟩⟩), (17,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨3,0,48⟩⟩), (6,⟨⟨11,16,8⟩,⟨-35,-48,-24⟩,⟨53,80,-32⟩⟩), (12,⟨⟨11,14,20⟩,⟨-53,-78,12⟩,⟨13,20,8⟩⟩)])]

private def mask5 : ℕ := 0x3df7efbdf7efb7dffbefe7e7fffffffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step5 {n : ℕ} (h : Failure n) : Valid n mask5 :=
  batch_sound (L := data5) h (step4 h) (by
    decide +kernel)

private def data6 : List (ℕ × ℕ × Reason) := [
  (33,5,.cone [(5,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨5,0,48⟩⟩), (2,⟨⟨13,16,16⟩,⟨49,72,0⟩,⟨25,40,-32⟩⟩), (2,⟨⟨33,48,0⟩,⟨1,0,18⟩,⟨-5,0,-42⟩⟩), (3,⟨⟨9,16,-20⟩,⟨-35,-48,-12⟩,⟨55,80,8⟩⟩)]),
  (33,7,.cone [(1,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨7,0,48⟩⟩), (2,⟨⟨9,16,-16⟩,⟨49,72,0⟩,⟨-33,-40,-32⟩⟩), (1,⟨⟨23,32,4⟩,⟨-5,0,-36⟩,⟨-53,-80,8⟩⟩), (2,⟨⟨19,24,18⟩,⟨-47,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (33,9,.cone [(1,⟨⟨19,32,-16⟩,⟨1,0,0⟩,⟨-61,-80,-32⟩⟩), (2,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨33,48,0⟩,⟨7,0,36⟩,⟨-1,0,-12⟩⟩), (2,⟨⟨9,16,-8⟩,⟨-53,-72,-18⟩,⟨-21,-40,38⟩⟩)]),
  (33,11,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨11,0,48⟩⟩), (2,⟨⟨15,16,16⟩,⟨49,72,0⟩,⟨21,40,-32⟩⟩), (3,⟨⟨17,28,-8⟩,⟨-47,-60,-24⟩,⟨21,40,-32⟩⟩), (3,⟨⟨7,16,-16⟩,⟨13,12,24⟩,⟨71,100,8⟩⟩)]),
  (33,13,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨13,0,48⟩⟩), (2,⟨⟨7,16,-16⟩,⟨49,72,0⟩,⟨-37,-40,-32⟩⟩), (3,⟨⟨21,28,8⟩,⟨-35,-60,24⟩,⟨-37,-40,-32⟩⟩), (3,⟨⟨15,16,16⟩,⟨1,12,-24⟩,⟨-67,-100,8⟩⟩)]),
  (33,19,.cone [(3,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨19,0,48⟩⟩), (3,⟨⟨5,16,-16⟩,⟨49,72,0⟩,⟨-41,-40,-32⟩⟩), (2,⟨⟨27,44,-8⟩,⟨-17,-12,-24⟩,⟨-41,-40,-32⟩⟩), (4,⟨⟨19,16,20⟩,⟨-29,-48,12⟩,⟨-51,-80,8⟩⟩)]),
  (33,21,.cone [(3,⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-69,-80,-32⟩⟩), (3,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨15,16,8⟩,⟨43,48,24⟩,⟨41,80,-32⟩⟩), (4,⟨⟨1,14,-20⟩,⟨-59,-78,-12⟩,⟨-9,-20,8⟩⟩)]),
  (33,23,.cone [(1,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨23,0,48⟩⟩), (2,⟨⟨19,16,16⟩,⟨49,72,0⟩,⟨13,40,-32⟩⟩), (1,⟨⟨33,48,0⟩,⟨-17,0,-36⟩,⟨-7,0,-12⟩⟩), (2,⟨⟨19,16,16⟩,⟨-41,-72,18⟩,⟨-37,-40,-22⟩⟩)]),
  (33,25,.cone [(1,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨25,0,48⟩⟩), (2,⟨⟨3,16,-16⟩,⟨49,72,0⟩,⟨-45,-40,-32⟩⟩), (1,⟨⟨33,48,0⟩,⟨19,0,36⟩,⟨-5,0,-12⟩⟩), (2,⟨⟨3,16,-16⟩,⟨-59,-72,-18⟩,⟨15,40,-22⟩⟩)]),
  (33,27,.cone [(13,⟨⟨13,32,-16⟩,⟨1,0,0⟩,⟨-73,-80,-32⟩⟩), (17,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨27,0,48⟩⟩), (6,⟨⟨15,16,8⟩,⟨-47,-48,-24⟩,⟨37,80,-32⟩⟩), (12,⟨⟨21,14,20⟩,⟨-47,-78,12⟩,⟨17,20,8⟩⟩)]),
  (33,29,.cone [(3,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨29,0,48⟩⟩), (3,⟨⟨21,16,16⟩,⟨49,72,0⟩,⟨9,40,-32⟩⟩), (2,⟨⟨35,44,8⟩,⟨7,-12,24⟩,⟨9,40,-32⟩⟩), (4,⟨⟨1,-16,20⟩,⟨-41,-48,-12⟩,⟨59,80,8⟩⟩)]),
  (33,35,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨35,0,48⟩⟩), (2,⟨⟨23,16,16⟩,⟨49,72,0⟩,⟨5,40,-32⟩⟩), (3,⟨⟨13,28,-8⟩,⟨-59,-60,-24⟩,⟨5,40,-32⟩⟩), (3,⟨⟨1,-16,16⟩,⟨25,12,24⟩,⟨75,100,8⟩⟩)]),
  (33,37,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨37,0,48⟩⟩), (2,⟨⟨1,-16,16⟩,⟨49,72,0⟩,⟨-53,-40,-32⟩⟩), (3,⟨⟨25,28,8⟩,⟨-23,-60,24⟩,⟨-53,-40,-32⟩⟩), (3,⟨⟨23,16,16⟩,⟨-11,12,-24⟩,⟨-63,-100,8⟩⟩)]),
  (33,39,.cone [(1,⟨⟨9,32,-16⟩,⟨1,0,0⟩,⟨-81,-80,-32⟩⟩), (2,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨33,48,0⟩,⟨-29,0,-36⟩,⟨-11,0,-12⟩⟩), (2,⟨⟨17,16,8⟩,⟨-35,-72,18⟩,⟨59,40,38⟩⟩)]),
  (33,41,.cone [(1,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨41,0,48⟩⟩), (2,⟨⟨25,16,16⟩,⟨49,72,0⟩,⟨1,40,-32⟩⟩), (1,⟨⟨25,32,4⟩,⟨31,0,36⟩,⟨-49,-80,8⟩⟩), (2,⟨⟨1,24,-18⟩,⟨-65,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (33,43,.cone [(3,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨43,0,48⟩⟩), (2,⟨⟨3,-16,16⟩,⟨49,72,0⟩,⟨-57,-40,-32⟩⟩), (4,⟨⟨33,48,0⟩,⟨-17,0,-18⟩,⟨-37,0,-42⟩⟩), (3,⟨⟨25,16,16⟩,⟨-11,-48,24⟩,⟨63,80,8⟩⟩)]),
  (33,45,.cone [(3,⟨⟨7,32,-16⟩,⟨1,0,0⟩,⟨-85,-80,-32⟩⟩), (3,⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨45,0,48⟩⟩), (2,⟨⟨19,16,8⟩,⟨55,48,24⟩,⟨25,80,-32⟩⟩), (4,⟨⟨9,-14,20⟩,⟨-65,-78,-12⟩,⟨-5,-20,8⟩⟩)]),
  (33,47,.cone [(4,⟨⟨33,48,0⟩,⟨1,0,0⟩,⟨47,0,48⟩⟩), (2,⟨⟨27,16,16⟩,⟨49,72,0⟩,⟨-3,40,-32⟩⟩), (3,⟨⟨11,28,-8⟩,⟨-65,-60,-24⟩,⟨-3,40,-32⟩⟩), (3,⟨⟨5,-16,16⟩,⟨31,12,24⟩,⟨77,100,8⟩⟩)]),
  (37,1,.cone [(3,⟨⟨25,32,16⟩,⟨1,0,0⟩,⟨61,80,-32⟩⟩), (5,⟨⟨13,16,16⟩,⟨55,72,0⟩,⟨31,40,-32⟩⟩), (4,⟨⟨25,32,-4⟩,⟨1,0,36⟩,⟨61,80,8⟩⟩), (6,⟨⟨21,28,-8⟩,⟨-47,-60,-24⟩,⟨31,40,-32⟩⟩)]),
  (37,3,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (1,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨3,0,48⟩⟩), (2,⟨⟨13,16,16⟩,⟨7,12,-24⟩,⟨-77,-100,8⟩⟩), (2,⟨⟨13,16,16⟩,⟨-35,-48,24⟩,⟨63,80,8⟩⟩)]),
  (37,5,.cone [(3,⟨⟨23,32,-16⟩,⟨1,0,0⟩,⟨-65,-80,-32⟩⟩), (1,⟨⟨11,16,-16⟩,⟨55,72,0⟩,⟨-35,-40,-32⟩⟩), (8,⟨⟨23,32,-14⟩,⟨1,0,18⟩,⟨65,80,28⟩⟩), (6,⟨⟨33,44,-8⟩,⟨-11,-12,-24⟩,⟨-35,-40,-32⟩⟩)]),
  (37,7,.cone [(1,⟨⟨27,32,16⟩,⟨1,0,0⟩,⟨57,80,-32⟩⟩), (2,⟨⟨15,16,16⟩,⟨55,72,0⟩,⟨27,40,-32⟩⟩), (1,⟨⟨37,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨15,16,16⟩,⟨-53,-72,18⟩,⟨-33,-40,-22⟩⟩)]),
  (37,9,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨25,32,4⟩,⟨7,0,36⟩,⟨-61,-80,8⟩⟩), (2,⟨⟨15,24,-18⟩,⟨-59,-72,-18⟩,⟨-1,0,-12⟩⟩)]),
  (37,11,.cone [(5,⟨⟨21,32,-16⟩,⟨1,0,0⟩,⟨-69,-80,-32⟩⟩), (1,⟨⟨9,16,-16⟩,⟨55,72,0⟩,⟨-39,-40,-32⟩⟩), (6,⟨⟨11,16,-8⟩,⟨31,48,-24⟩,⟨-69,-80,-32⟩⟩), (6,⟨⟨23,28,8⟩,⟨-41,-60,24⟩,⟨-39,-40,-32⟩⟩)]),
  (37,13,.cone [(5,⟨⟨29,32,16⟩,⟨1,0,0⟩,⟨53,80,-32⟩⟩), (1,⟨⟨17,16,16⟩,⟨55,72,0⟩,⟨23,40,-32⟩⟩), (6,⟨⟨15,16,8⟩,⟨43,48,24⟩,⟨53,80,-32⟩⟩), (6,⟨⟨19,28,-8⟩,⟨-53,-60,-24⟩,⟨23,40,-32⟩⟩)]),
  (37,15,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨15,0,48⟩⟩), (1,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨15,0,48⟩⟩), (2,⟨⟨17,16,16⟩,⟨1,12,-24⟩,⟨-75,-100,8⟩⟩), (2,⟨⟨17,16,16⟩,⟨-29,-48,24⟩,⟨65,80,8⟩⟩)]),
  (37,17,.cone [(5,⟨⟨19,32,-16⟩,⟨1,0,0⟩,⟨-73,-80,-32⟩⟩), (3,⟨⟨7,16,-16⟩,⟨55,72,0⟩,⟨-43,-40,-32⟩⟩), (4,⟨⟨37,46,4⟩,⟨1,18,-36⟩,⟨17,20,8⟩⟩), (6,⟨⟨9,16,-8⟩,⟨-29,-48,24⟩,⟨-73,-80,-32⟩⟩)]),
  (37,19,.cone [(1,⟨⟨31,32,16⟩,⟨1,0,0⟩,⟨49,80,-32⟩⟩), (5,⟨⟨19,16,16⟩,⟨55,72,0⟩,⟨19,40,-32⟩⟩), (6,⟨⟨15,16,8⟩,⟨-47,-48,-24⟩,⟨49,80,-32⟩⟩), (6,⟨⟨37,44,8⟩,⟨1,-12,24⟩,⟨19,40,-32⟩⟩)]),
  (37,21,.cone [(3,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (2,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨21,0,48⟩⟩), (4,⟨⟨31,32,14⟩,⟨7,0,18⟩,⟨-49,-80,28⟩⟩), (3,⟨⟨5,16,-16⟩,⟨-47,-48,-24⟩,⟨-59,-80,8⟩⟩)]),
  (37,23,.cone [(1,⟨⟨17,32,-16⟩,⟨1,0,0⟩,⟨-77,-80,-32⟩⟩), (2,⟨⟨5,16,-16⟩,⟨55,72,0⟩,⟨-47,-40,-32⟩⟩), (1,⟨⟨27,32,4⟩,⟨-17,0,-36⟩,⟨-57,-80,8⟩⟩), (2,⟨⟨27,24,18⟩,⟨-47,-72,18⟩,⟨-7,0,-12⟩⟩)]),
  (37,25,.cone [(1,⟨⟨33,32,16⟩,⟨1,0,0⟩,⟨45,80,-32⟩⟩), (2,⟨⟨21,16,16⟩,⟨55,72,0⟩,⟨15,40,-32⟩⟩), (1,⟨⟨23,32,-4⟩,⟨19,0,36⟩,⟨65,80,8⟩⟩), (2,⟨⟨9,24,-18⟩,⟨-65,-72,-18⟩,⟨-5,0,-12⟩⟩)]),
  (37,27,.cone [(3,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (2,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨27,0,48⟩⟩), (4,⟨⟨17,32,-14⟩,⟨-11,0,-18⟩,⟨77,80,28⟩⟩), (3,⟨⟨21,16,16⟩,⟨-23,-48,24⟩,⟨67,80,8⟩⟩)])]

private def mask6 : ℕ := 0x3ffffe7e7fdf7efbdf7efb7dffbefe7e7fffffffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step6 {n : ℕ} (h : Failure n) : Valid n mask6 :=
  batch_sound (L := data6) h (step5 h) (by
    decide +kernel)

private def data7 : List (ℕ × ℕ × Reason) := [
  (37,29,.cone [(1,⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-81,-80,-32⟩⟩), (5,⟨⟨3,16,-16⟩,⟨55,72,0⟩,⟨-51,-40,-32⟩⟩), (6,⟨⟨7,16,-8⟩,⟨-23,-48,24⟩,⟨-81,-80,-32⟩⟩), (6,⟨⟨29,44,-8⟩,⟨-23,-12,-24⟩,⟨-51,-40,-32⟩⟩)]),
  (37,31,.cone [(5,⟨⟨35,32,16⟩,⟨1,0,0⟩,⟨41,80,-32⟩⟩), (3,⟨⟨23,16,16⟩,⟨55,72,0⟩,⟨11,40,-32⟩⟩), (4,⟨⟨33,46,-4⟩,⟨37,18,36⟩,⟨-9,-20,8⟩⟩), (6,⟨⟨17,16,8⟩,⟨-53,-48,-24⟩,⟨41,80,-32⟩⟩)]),
  (37,33,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨33,0,48⟩⟩), (1,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨33,0,48⟩⟩), (2,⟨⟨1,16,-16⟩,⟨-53,-48,-24⟩,⟨-57,-80,8⟩⟩), (2,⟨⟨1,16,-16⟩,⟨25,12,24⟩,⟨83,100,8⟩⟩)]),
  (37,35,.cone [(5,⟨⟨13,32,-16⟩,⟨1,0,0⟩,⟨-85,-80,-32⟩⟩), (1,⟨⟨1,16,-16⟩,⟨55,72,0⟩,⟨-55,-40,-32⟩⟩), (6,⟨⟨7,16,-8⟩,⟨19,48,-24⟩,⟨-85,-80,-32⟩⟩), (6,⟨⟨27,28,8⟩,⟨-29,-60,24⟩,⟨-55,-40,-32⟩⟩)]),
  (37,37,.cone [(5,⟨⟨37,32,16⟩,⟨1,0,0⟩,⟨37,80,-32⟩⟩), (1,⟨⟨25,16,16⟩,⟨55,72,0⟩,⟨7,40,-32⟩⟩), (6,⟨⟨19,16,8⟩,⟨55,48,24⟩,⟨37,80,-32⟩⟩), (6,⟨⟨15,28,-8⟩,⟨-65,-60,-24⟩,⟨7,40,-32⟩⟩)]),
  (37,39,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨21,32,-4⟩,⟨-29,0,-36⟩,⟨69,80,8⟩⟩), (2,⟨⟨33,24,18⟩,⟨-41,-72,18⟩,⟨-11,0,-12⟩⟩)]),
  (37,41,.cone [(1,⟨⟨11,32,-16⟩,⟨1,0,0⟩,⟨-89,-80,-32⟩⟩), (2,⟨⟨1,-16,16⟩,⟨55,72,0⟩,⟨-59,-40,-32⟩⟩), (1,⟨⟨37,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨5,16,-8⟩,⟨-71,-72,-18⟩,⟨1,-40,38⟩⟩)]),
  (37,43,.cone [(1,⟨⟨39,32,16⟩,⟨1,0,0⟩,⟨33,80,-32⟩⟩), (5,⟨⟨27,16,16⟩,⟨55,72,0⟩,⟨3,40,-32⟩⟩), (6,⟨⟨19,16,8⟩,⟨-59,-48,-24⟩,⟨33,80,-32⟩⟩), (6,⟨⟨41,44,8⟩,⟨13,-12,24⟩,⟨3,40,-32⟩⟩)]),
  (37,45,.cone [(1,⟨⟨37,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (1,⟨⟨19,24,0⟩,⟨55,72,0⟩,⟨45,0,48⟩⟩), (2,⟨⟨3,-16,16⟩,⟨-59,-48,-24⟩,⟨-55,-80,8⟩⟩), (2,⟨⟨3,-16,16⟩,⟨31,12,24⟩,⟨85,100,8⟩⟩)]),
  (37,47,.cone [(3,⟨⟨9,32,-16⟩,⟨1,0,0⟩,⟨-93,-80,-32⟩⟩), (5,⟨⟨3,-16,16⟩,⟨55,72,0⟩,⟨-63,-40,-32⟩⟩), (4,⟨⟨29,32,4⟩,⟨-35,0,-36⟩,⟨-53,-80,8⟩⟩), (6,⟨⟨29,28,8⟩,⟨-23,-60,24⟩,⟨-63,-40,-32⟩⟩)]),
  (41,1,.cone [(2,⟨⟨27,32,-16⟩,⟨1,0,0⟩,⟨-69,-80,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨1,0,48⟩⟩), (3,⟨⟨13,16,-8⟩,⟨-41,-48,24⟩,⟨-69,-80,-32⟩⟩), (3,⟨⟨13,16,-16⟩,⟨-41,-48,-24⟩,⟨-69,-80,8⟩⟩)]),
  (41,3,.cone [(13,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨3,0,48⟩⟩), (7,⟨⟨13,16,-16⟩,⟨61,72,0⟩,⟨-37,-40,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨13,18,-36⟩,⟨-77,-90,-12⟩⟩), (12,⟨⟨15,16,20⟩,⟨-41,-48,12⟩,⟨-67,-80,8⟩⟩)]),
  (41,7,.cone [(1,⟨⟨25,32,-16⟩,⟨1,0,0⟩,⟨-73,-80,-32⟩⟩), (2,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨7,0,48⟩⟩), (1,⟨⟨41,48,0⟩,⟨-5,0,-36⟩,⟨-3,0,-12⟩⟩), (2,⟨⟨23,24,18⟩,⟨-59,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (41,9,.cone [(1,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨9,0,48⟩⟩), (2,⟨⟨11,16,-16⟩,⟨61,72,0⟩,⟨-41,-40,-32⟩⟩), (1,⟨⟨27,32,-4⟩,⟨7,0,36⟩,⟨69,80,8⟩⟩), (2,⟨⟨11,16,-16⟩,⟨-65,-72,-18⟩,⟨29,40,-22⟩⟩)]),
  (41,11,.cone [(2,⟨⟨31,32,16⟩,⟨1,0,0⟩,⟨61,80,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨11,0,48⟩⟩), (3,⟨⟨15,16,8⟩,⟨-47,-48,-24⟩,⟨61,80,-32⟩⟩), (3,⟨⟨17,16,16⟩,⟨-35,-48,24⟩,⟨71,80,8⟩⟩)]),
  (41,13,.cone [(2,⟨⟨23,32,-16⟩,⟨1,0,0⟩,⟨-77,-80,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨13,0,48⟩⟩), (3,⟨⟨11,16,-8⟩,⟨-35,-48,24⟩,⟨-77,-80,-32⟩⟩), (3,⟨⟨9,16,-16⟩,⟨-47,-48,-24⟩,⟨-67,-80,8⟩⟩)]),
  (41,17,.cone [(7,⟨⟨33,32,16⟩,⟨1,0,0⟩,⟨57,80,-32⟩⟩), (13,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨17,0,48⟩⟩), (4,⟨⟨41,48,0⟩,⟨13,0,36⟩,⟨-3,0,-12⟩⟩), (12,⟨⟨5,14,-20⟩,⟨-71,-78,-12⟩,⟨-13,-20,8⟩⟩)]),
  (41,19,.cone [(5,⟨⟨21,32,-16⟩,⟨1,0,0⟩,⟨-81,-80,-32⟩⟩), (11,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨19,0,48⟩⟩), (20,⟨⟨41,46,4⟩,⟨1,18,-36⟩,⟨19,20,8⟩⟩), (24,⟨⟨15,16,2⟩,⟨-29,-48,30⟩,⟨79,80,28⟩⟩)]),
  (41,21,.cone [(13,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨21,0,48⟩⟩), (7,⟨⟨7,16,-16⟩,⟨61,72,0⟩,⟨-49,-40,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨31,18,36⟩,⟨71,90,-12⟩⟩), (12,⟨⟨5,16,-20⟩,⟨-47,-48,-12⟩,⟨71,80,8⟩⟩)]),
  (41,23,.cone [(1,⟨⟨35,32,16⟩,⟨1,0,0⟩,⟨53,80,-32⟩⟩), (2,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨23,0,48⟩⟩), (1,⟨⟨25,32,-4⟩,⟨-17,0,-36⟩,⟨73,80,8⟩⟩), (2,⟨⟨17,16,8⟩,⟨-53,-72,18⟩,⟨53,40,38⟩⟩)]),
  (41,25,.cone [(1,⟨⟨19,32,-16⟩,⟨1,0,0⟩,⟨-85,-80,-32⟩⟩), (2,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨25,0,48⟩⟩), (1,⟨⟨29,32,4⟩,⟨19,0,36⟩,⟨-65,-80,8⟩⟩), (2,⟨⟨9,16,-8⟩,⟨-71,-72,-18⟩,⟨-15,-40,38⟩⟩)]),
  (41,27,.cone [(13,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨27,0,48⟩⟩), (7,⟨⟨5,16,-16⟩,⟨61,72,0⟩,⟨-53,-40,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨-5,18,-36⟩,⟨-83,-90,-12⟩⟩), (12,⟨⟨25,16,20⟩,⟨-35,-48,12⟩,⟨-63,-80,8⟩⟩)]),
  (41,29,.cone [(5,⟨⟨37,32,16⟩,⟨1,0,0⟩,⟨49,80,-32⟩⟩), (11,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨29,0,48⟩⟩), (20,⟨⟨9,14,-4⟩,⟨37,18,36⟩,⟨-81,-100,8⟩⟩), (24,⟨⟨13,16,-2⟩,⟨-59,-48,-30⟩,⟨-51,-80,28⟩⟩)]),
  (41,31,.cone [(7,⟨⟨17,32,-16⟩,⟨1,0,0⟩,⟨-89,-80,-32⟩⟩), (13,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨31,0,48⟩⟩), (4,⟨⟨41,48,0⟩,⟨-23,0,-36⟩,⟨-9,0,-12⟩⟩), (12,⟨⟨25,14,20⟩,⟨-59,-78,12⟩,⟨21,20,8⟩⟩)]),
  (41,35,.cone [(2,⟨⟨39,32,16⟩,⟨1,0,0⟩,⟨45,80,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨35,0,48⟩⟩), (3,⟨⟨19,16,8⟩,⟨-59,-48,-24⟩,⟨45,80,-32⟩⟩), (3,⟨⟨25,16,16⟩,⟨-23,-48,24⟩,⟨75,80,8⟩⟩)]),
  (41,37,.cone [(3,⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-93,-80,-32⟩⟩), (2,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨37,0,48⟩⟩), (4,⟨⟨41,48,0⟩,⟨13,0,18⟩,⟨-33,0,-42⟩⟩), (3,⟨⟨1,16,-16⟩,⟨-59,-48,-24⟩,⟨-63,-80,8⟩⟩)]),
  (41,39,.cone [(1,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨39,0,48⟩⟩), (2,⟨⟨1,16,-16⟩,⟨61,72,0⟩,⟨-61,-40,-32⟩⟩), (1,⟨⟨31,32,4⟩,⟨-29,0,-36⟩,⟨-61,-80,8⟩⟩), (2,⟨⟨27,16,16⟩,⟨-47,-72,18⟩,⟨-51,-40,-22⟩⟩)]),
  (41,41,.cone [(1,⟨⟨41,32,16⟩,⟨1,0,0⟩,⟨41,80,-32⟩⟩), (2,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨41,0,48⟩⟩), (1,⟨⟨41,48,0⟩,⟨31,0,36⟩,⟨-9,0,-12⟩⟩), (2,⟨⟨5,24,-18⟩,⟨-77,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (41,45,.cone [(13,⟨⟨41,48,0⟩,⟨1,0,0⟩,⟨45,0,48⟩⟩), (7,⟨⟨1,-16,16⟩,⟨61,72,0⟩,⟨-65,-40,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨49,18,36⟩,⟨65,90,-12⟩⟩), (12,⟨⟨5,-16,20⟩,⟨-53,-48,-12⟩,⟨75,80,8⟩⟩)]),
  (41,47,.cone [(2,⟨⟨43,32,16⟩,⟨1,0,0⟩,⟨37,80,-32⟩⟩), (4,⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨47,0,48⟩⟩), (3,⟨⟨21,16,8⟩,⟨-65,-48,-24⟩,⟨37,80,-32⟩⟩), (3,⟨⟨29,16,16⟩,⟨-17,-48,24⟩,⟨77,80,8⟩⟩)]),
  (45,3,.cone [(5,⟨⟨29,32,-16⟩,⟨1,0,0⟩,⟨-77,-80,-32⟩⟩), (3,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨3,0,48⟩⟩), (4,⟨⟨43,46,-4⟩,⟨19,18,36⟩,⟨-17,-20,8⟩⟩), (6,⟨⟨15,16,8⟩,⟨-47,-48,-24⟩,⟨73,80,-32⟩⟩)]),
  (45,5,.cone [(11,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨5,0,48⟩⟩), (5,⟨⟨17,16,16⟩,⟨67,72,0⟩,⟨35,40,-32⟩⟩), (8,⟨⟨45,48,0⟩,⟨1,0,18⟩,⟨-5,0,-42⟩⟩), (6,⟨⟨25,28,-8⟩,⟨-59,-60,-24⟩,⟨35,40,-32⟩⟩)])]

private def mask7 : ℕ := 0x6deff7bfffffffe7e7fdf7efbdf7efb7dffbefe7e7fffffffbf5afddf7efb1f7ef8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step7 {n : ℕ} (h : Failure n) : Valid n mask7 :=
  batch_sound (L := data7) h (step6 h) (by
    decide +kernel)

private def data8 : List (ℕ × ℕ × Reason) := [
  (45,7,.cone [(1,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨7,0,48⟩⟩), (2,⟨⟨13,16,-16⟩,⟨67,72,0⟩,⟨-43,-40,-32⟩⟩), (1,⟨⟨31,32,4⟩,⟨-5,0,-36⟩,⟨-73,-80,8⟩⟩), (2,⟨⟨25,24,18⟩,⟨-65,-72,18⟩,⟨-3,0,-12⟩⟩)]),
  (45,9,.cone [(1,⟨⟨27,32,-16⟩,⟨1,0,0⟩,⟨-81,-80,-32⟩⟩), (2,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨9,0,48⟩⟩), (1,⟨⟨45,48,0⟩,⟨7,0,36⟩,⟨-1,0,-12⟩⟩), (2,⟨⟨13,16,-8⟩,⟨-71,-72,-18⟩,⟨-31,-40,38⟩⟩)]),
  (45,11,.cone [(3,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨11,0,48⟩⟩), (1,⟨⟨19,16,16⟩,⟨67,72,0⟩,⟨31,40,-32⟩⟩), (8,⟨⟨33,32,14⟩,⟨-5,0,-18⟩,⟨-69,-80,28⟩⟩), (6,⟨⟨43,44,8⟩,⟨-5,-12,24⟩,⟨31,40,-32⟩⟩)]),
  (45,15,.cone [(5,⟨⟨25,32,-16⟩,⟨1,0,0⟩,⟨-85,-80,-32⟩⟩), (5,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨15,0,48⟩⟩), (8,⟨⟨13,16,-8⟩,⟨73,72,18⟩,⟨-25,-40,38⟩⟩), (12,⟨⟨7,14,-20⟩,⟨-77,-78,-12⟩,⟨-15,-20,8⟩⟩)]),
  (45,17,.cone [(3,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨17,0,48⟩⟩), (5,⟨⟨21,16,16⟩,⟨67,72,0⟩,⟨27,40,-32⟩⟩), (4,⟨⟨31,32,4⟩,⟨13,0,36⟩,⟨-73,-80,8⟩⟩), (6,⟨⟨23,28,-8⟩,⟨-65,-60,-24⟩,⟨27,40,-32⟩⟩)]),
  (45,19,.cone [(4,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨19,0,48⟩⟩), (2,⟨⟨9,16,-16⟩,⟨67,72,0⟩,⟨-51,-40,-32⟩⟩), (3,⟨⟨29,28,8⟩,⟨-47,-60,24⟩,⟨-51,-40,-32⟩⟩), (3,⟨⟨21,16,16⟩,⟨1,12,-24⟩,⟨-91,-100,8⟩⟩)]),
  (45,21,.cone [(5,⟨⟨23,32,-16⟩,⟨1,0,0⟩,⟨-89,-80,-32⟩⟩), (3,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨21,0,48⟩⟩), (4,⟨⟨45,46,4⟩,⟨1,18,-36⟩,⟨21,20,8⟩⟩), (6,⟨⟨11,16,-8⟩,⟨-35,-48,24⟩,⟨-89,-80,-32⟩⟩)]),
  (45,23,.cone [(1,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨23,0,48⟩⟩), (2,⟨⟨23,16,16⟩,⟨67,72,0⟩,⟨23,40,-32⟩⟩), (1,⟨⟨45,48,0⟩,⟨-17,0,-36⟩,⟨-7,0,-12⟩⟩), (2,⟨⟨23,16,16⟩,⟨-59,-72,18⟩,⟨-47,-40,-22⟩⟩)]),
  (45,25,.cone [(1,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨25,0,48⟩⟩), (2,⟨⟨7,16,-16⟩,⟨67,72,0⟩,⟨-55,-40,-32⟩⟩), (1,⟨⟨45,48,0⟩,⟨19,0,36⟩,⟨-5,0,-12⟩⟩), (2,⟨⟨7,16,-16⟩,⟨-77,-72,-18⟩,⟨25,40,-22⟩⟩)]),
  (45,27,.cone [(5,⟨⟨21,32,-16⟩,⟨1,0,0⟩,⟨-93,-80,-32⟩⟩), (3,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨27,0,48⟩⟩), (4,⟨⟨41,46,-4⟩,⟨37,18,36⟩,⟨-13,-20,8⟩⟩), (6,⟨⟨19,16,8⟩,⟨-59,-48,-24⟩,⟨57,80,-32⟩⟩)]),
  (45,29,.cone [(4,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨29,0,48⟩⟩), (2,⟨⟨25,16,16⟩,⟨67,72,0⟩,⟨19,40,-32⟩⟩), (3,⟨⟨21,28,-8⟩,⟨-71,-60,-24⟩,⟨19,40,-32⟩⟩), (3,⟨⟨5,16,-16⟩,⟨25,12,24⟩,⟨99,100,8⟩⟩)]),
  (45,31,.cone [(3,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨31,0,48⟩⟩), (5,⟨⟨5,16,-16⟩,⟨67,72,0⟩,⟨-59,-40,-32⟩⟩), (4,⟨⟨33,32,4⟩,⟨-23,0,-36⟩,⟨-69,-80,8⟩⟩), (6,⟨⟨31,28,8⟩,⟨-41,-60,24⟩,⟨-59,-40,-32⟩⟩)]),
  (45,33,.cone [(5,⟨⟨19,32,-16⟩,⟨1,0,0⟩,⟨-97,-80,-32⟩⟩), (5,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨33,0,48⟩⟩), (8,⟨⟨21,16,8⟩,⟨55,72,-18⟩,⟨63,40,38⟩⟩), (12,⟨⟨27,14,20⟩,⟨-65,-78,12⟩,⟨23,20,8⟩⟩)]),
  (45,37,.cone [(3,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨37,0,48⟩⟩), (1,⟨⟨3,16,-16⟩,⟨67,72,0⟩,⟨-63,-40,-32⟩⟩), (8,⟨⟨41,32,14⟩,⟨13,0,18⟩,⟨-53,-80,28⟩⟩), (6,⟨⟨35,44,-8⟩,⟨-29,-12,-24⟩,⟨-63,-40,-32⟩⟩)]),
  (45,39,.cone [(1,⟨⟨17,32,-16⟩,⟨1,0,0⟩,⟨-101,-80,-32⟩⟩), (2,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨39,0,48⟩⟩), (1,⟨⟨45,48,0⟩,⟨-29,0,-36⟩,⟨-11,0,-12⟩⟩), (2,⟨⟨21,16,8⟩,⟨-53,-72,18⟩,⟨69,40,38⟩⟩)]),
  (45,41,.cone [(1,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨41,0,48⟩⟩), (2,⟨⟨29,16,16⟩,⟨67,72,0⟩,⟨11,40,-32⟩⟩), (1,⟨⟨33,32,4⟩,⟨31,0,36⟩,⟨-69,-80,8⟩⟩), (2,⟨⟨7,24,-18⟩,⟨-83,-72,-18⟩,⟨-9,0,-12⟩⟩)]),
  (45,43,.cone [(11,⟨⟨45,48,0⟩,⟨1,0,0⟩,⟨43,0,48⟩⟩), (5,⟨⟨1,16,-16⟩,⟨67,72,0⟩,⟨-67,-40,-32⟩⟩), (8,⟨⟨45,48,0⟩,⟨-17,0,-18⟩,⟨-37,0,-42⟩⟩), (6,⟨⟨33,28,8⟩,⟨-35,-60,24⟩,⟨-67,-40,-32⟩⟩)]),
  (45,45,.cone [(5,⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-105,-80,-32⟩⟩), (3,⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨45,0,48⟩⟩), (4,⟨⟨47,46,4⟩,⟨-17,18,-36⟩,⟨25,20,8⟩⟩), (6,⟨⟨7,16,-8⟩,⟨-23,-48,24⟩,⟨-105,-80,-32⟩⟩)]),
  (45,47,.project ⟨⟨31,16,16⟩,⟨67,72,0⟩,⟨7,40,-32⟩⟩ 69525838373),
  (1,17,.project ⟨⟨1,48,0⟩,⟨13,0,36⟩,⟨-3,0,-12⟩⟩ 275012141605),
  (1,31,.project ⟨⟨11,32,16⟩,⟨1,0,0⟩,⟨-19,80,-32⟩⟩ 69122669067),
  (9,17,.project ⟨⟨7,32,4⟩,⟨13,0,36⟩,⟨-13,-80,8⟩⟩ 275281108499),
  (9,21,.project ⟨⟨1,-32,16⟩,⟨1,0,0⟩,⟨-29,-80,-32⟩⟩ 69122401793),
  (9,27,.project ⟨⟨15,32,16⟩,⟨1,0,0⟩,⟨-3,80,-32⟩⟩ 69122677263),
  (9,31,.project ⟨⟨3,32,-4⟩,⟨-23,0,-36⟩,⟨21,80,8⟩⟩ 275280845339),
  (17,15,.project ⟨⟨11,16,16⟩,⟨25,72,0⟩,⟨5,40,-32⟩⟩ 69525846563),
  (17,17,.project ⟨⟨3,14,-4⟩,⟨19,18,36⟩,⟨-33,-100,8⟩⟩ 71943334433),
  (17,31,.project ⟨⟨7,14,4⟩,⟨-17,18,-36⟩,⟨41,100,8⟩⟩ 71944384025),
  (17,33,.project ⟨⟨5,-16,16⟩,⟨25,72,0⟩,⟨-37,-40,-32⟩⟩ 69525325341),
  (25,5,.project ⟨⟨15,32,-16⟩,⟨1,0,0⟩,⟨-45,-80,-32⟩⟩ 69122393615),
  (25,17,.project ⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨17,0,48⟩⟩ 68987927065),
  (25,31,.project ⟨⟨27,32,16⟩,⟨1,0,0⟩,⟨21,80,-32⟩⟩ 69122664987)]

private def mask8 : ℕ := 0xfdffbedeff7bfffffffe7e7fdf7efbdfffff7dffbeffffffffffffbffffddf7efb1ffff8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step8 {n : ℕ} (h : Failure n) : Valid n mask8 :=
  batch_sound (L := data8) h (step7 h) (by
    decide +kernel)

private def data9 : List (ℕ × ℕ × Reason) := [
  (25,43,.project ⟨⟨13,24,0⟩,⟨37,72,0⟩,⟨43,0,48⟩⟩ 68987928089),
  (29,5,.project ⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨5,0,48⟩⟩ 68987936301),
  (29,43,.project ⟨⟨5,32,-16⟩,⟨1,0,0⟩,⟨-77,-80,-32⟩⟩ 69122401797),
  (33,15,.project ⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨15,0,48⟩⟩ 68987919889),
  (33,17,.project ⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨17,0,48⟩⟩ 68987920913),
  (33,31,.project ⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨31,0,48⟩⟩ 68987928081),
  (33,33,.project ⟨⟨17,24,0⟩,⟨49,72,0⟩,⟨33,0,48⟩⟩ 68987929105),
  (41,5,.project ⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨5,0,48⟩⟩ 68987933193),
  (41,43,.project ⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨43,0,48⟩⟩ 68987915785),
  (45,1,.project ⟨⟨23,24,0⟩,⟨67,72,0⟩,⟨1,0,48⟩⟩ 68987934237),
  (45,13,.project ⟨⟨11,16,-16⟩,⟨67,72,0⟩,⟨-47,-40,-32⟩⟩ 69525329449),
  (45,35,.project ⟨⟨27,16,16⟩,⟨67,72,0⟩,⟨15,40,-32⟩⟩ 69525842441),
  (29,17,.project ⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨17,0,48⟩⟩ 68987930157),
  (29,31,.project ⟨⟨15,24,0⟩,⟨43,72,0⟩,⟨31,0,48⟩⟩ 68987918893)]

private def mask9 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efb1ffff8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step9 {n : ℕ} (h : Failure n) : Valid n mask9 :=
  batch_sound (L := data9) h (step8 h) (by
    decide +kernel)

private def data10 : List (Route) := [
  ⟨1,1,⟨6,-5,⟨1,1,1⟩,⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[⟨1,1,⟨⟨2,2,2⟩,⟨9,-3,0⟩,⟨5,5,-4⟩⟩,6,⟨⟨1,16,16⟩,⟨1,72,0⟩,⟨1,40,-32⟩⟩,69525832193⟩]⟩]

private def mask10 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efb1ffff9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step10 {n : ℕ} (h : Failure n) : Valid n mask10 :=
  routes_sound (R := data10) h (step9 h) (by
    decide +kernel)

private def data11 : List (Route) := [
  ⟨1,5,⟨6,-1,⟨1,1,5⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[⟨1,5,⟨⟨-2,-2,2⟩,⟨9,-3,0⟩,⟨5,5,4⟩⟩,6,⟨⟨1,-16,16⟩,⟨1,72,0⟩,⟨5,40,32⟩⟩,69525309953⟩]⟩]

private def mask11 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efb1ffffd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step11 {n : ℕ} (h : Failure n) : Valid n mask11 :=
  routes_sound (R := data11) h (step10 h) (by
    decide +kernel)

private def data12 : List (ℕ × ℕ × Reason) := [
  (1,43,.project ⟨⟨15,32,16⟩,⟨1,0,0⟩,⟨-27,80,-32⟩⟩ 69122664975)]

private def mask12 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efb3ffffd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step12 {n : ℕ} (h : Failure n) : Valid n mask12 :=
  batch_sound (L := data12) h (step11 h) (by
    decide +kernel)

private def data13 : List (Route) := [
  ⟨1,47,⟨6,-5,⟨-1,-1,1⟩,⟨-1,-1,-1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[⟨1,47,⟨⟨2,2,-2⟩,⟨9,-3,0⟩,⟨-5,-5,-4⟩⟩,6,⟨⟨-15,16,-16⟩,⟨1,72,0⟩,⟨-33,-40,-32⟩⟩,69525315105⟩]⟩]

private def mask13 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efbbffffd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step13 {n : ℕ} (h : Failure n) : Valid n mask13 :=
  routes_sound (R := data13) h (step12 h) (by
    decide +kernel)

private def data14 : List (Route) := [
  ⟨1,3,⟨12,-11,⟨1,1,3⟩,⟨-1,-1,1⟩,⟨1,1,3⟩,⟨1,0,0⟩⟩,[⟨1,3,⟨⟨-4,4,4⟩,⟨3,-9,6⟩,⟨25,5,2⟩⟩,12,⟨⟨1,-16,16⟩,⟨1,12,24⟩,⟨3,100,8⟩⟩,70330615297⟩]⟩]

private def mask14 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efbbfffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step14 {n : ℕ} (h : Failure n) : Valid n mask14 :=
  routes_sound (R := data14) h (step13 h) (by
    decide +kernel)

private def data15 : List (Route) := [
  ⟨1,45,⟨12,-11,⟨-1,-1,3⟩,⟨-1,0,0⟩,⟨1,1,3⟩,⟨1,0,0⟩⟩,[⟨1,45,⟨⟨-4,1,-5⟩,⟨12,-9,-3⟩,⟨-20,-10,2⟩⟩,12,⟨⟨-19,-16,-20⟩,⟨-11,48,-12⟩,⟨5,-80,8⟩⟩,275281093161⟩]⟩]

private def mask15 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7efbffffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step15 {n : ℕ} (h : Failure n) : Valid n mask15 :=
  routes_sound (R := data15) h (step14 h) (by
    decide +kernel)

private def data16 : List (Route) := [
  ⟨5,5,⟨24,-19,⟨5,1,5⟩,⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[⟨5,5,⟨⟨16,0,8⟩,⟨15,-21,-6⟩,⟨35,15,-14⟩⟩,24,⟨⟨5,32,16⟩,⟨1,30,-12⟩,⟨5,70,-28⟩⟩,71944374789⟩]⟩]

private def mask16 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7dffbeffffffffffffbffffddf7effffffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step16 {n : ℕ} (h : Failure n) : Valid n mask16 :=
  routes_sound (R := data16) h (step15 h) (by
    decide +kernel)

private def data17 : List (ℕ × ℕ × Reason) := [
  (5,43,.project ⟨⟨5,48,0⟩,⟨-17,0,-18⟩,⟨-37,0,-42⟩⟩ 549890034187),
  (21,13,.project ⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨13,0,48⟩⟩ 68987921925),
  (21,35,.project ⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨35,0,48⟩⟩ 68987927045)]

private def mask17 : ℕ := 0xfffffffeff7fffffffffffffffffffffffff7ffffeffffffffffffbffffdff7effffffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step17 {n : ℕ} (h : Failure n) : Valid n mask17 :=
  batch_sound (L := data17) h (step16 h) (by
    decide +kernel)

private def data18 : List (Route) := [
  ⟨41,15,⟨72,-67,⟨-7,1,15⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[⟨9,45,⟨⟨-2,-2,-2⟩,⟨9,-3,0⟩,⟨5,5,-4⟩⟩,6,⟨⟨-19,-16,-16⟩,⟨61,72,0⟩,⟨25,40,-32⟩⟩,69525838353⟩, ⟨41,15,⟨⟨8,0,4⟩,⟨15,3,-6⟩,⟨5,-15,-2⟩⟩,12,⟨⟨21,32,16⟩,⟨-11,60,-24⟩,⟨-5,20,-8⟩⟩,70330629665⟩]⟩]

private def mask18 : ℕ := 0xfffffffeffffffffffffffffffffffffffff7ffffeffffffffffffbffffdff7effffffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step18 {n : ℕ} (h : Failure n) : Valid n mask18 :=
  routes_sound (R := data18) h (step17 h) (by
    decide +kernel)

private def data19 : List (ℕ × ℕ × Reason) := [
  (5,31,.project ⟨⟨5,48,0⟩,⟨-23,0,-36⟩,⟨-9,0,-12⟩⟩ 275012132381),
  (9,3,.project ⟨⟨5,24,0⟩,⟨13,72,0⟩,⟨3,0,48⟩⟩ 68987919913),
  (9,45,.project ⟨⟨9,-32,16⟩,⟨1,0,0⟩,⟨-45,-80,-32⟩⟩ 69122393609),
  (21,1,.project ⟨⟨11,24,0⟩,⟨31,72,0⟩,⟨1,0,48⟩⟩ 68987928069),
  (21,47,.project ⟨⟨23,16,16⟩,⟨31,72,0⟩,⟨-13,40,-32⟩⟩ 69525846569),
  (41,33,.project ⟨⟨21,24,0⟩,⟨61,72,0⟩,⟨33,0,48⟩⟩ 68987922953),
  (5,17,.project ⟨⟨3,24,0⟩,⟨7,72,0⟩,⟨17,0,48⟩⟩ 68987923989)]

private def mask19 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem step19 {n : ℕ} (h : Failure n) : Valid n mask19 :=
  batch_sound (L := data19) h (step18 h) (by
    decide +kernel)

set_option maxRecDepth 4096 in
theorem certified : Impossible := by
  intro n h
  exact finish (bits:=mask19) (by decide +kernel) (step19 h)

end SevenMix.Orbit

/- Pentagonal row for the generalized heptagonal conjecture. -/

open OeisA255916

namespace SevenMix.Orbit

theorem orient {n u v w : ℕ} (e : 15*u^2+5*v^2+3*w^2=120*n+47)
    (p : u.gcd (v.gcd w) = 1) (a : u%2=1) (b : v%2=1) (c : w%2=1) :
    ∃ x : V, Point n x := by
  have l : v%3 ≠ 0 := by
    intro h
    have h' : 3 ∣ v^2 := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide)
    omega
  have r : w%5 = 2 ∨ w%5 = 3 := by
    have h : (w%5)^2%5 = 4 := by rw [← Nat.pow_mod]; omega
    have f : w%5=0 ∨ w%5=1 ∨ w%5=2 ∨ w%5=3 ∨ w%5=4 := by omega
    rcases f with t|t|t|t|t <;> rw [t] at h ⊢ <;> first | decide | contradiction
  obtain ⟨y,hy,hv⟩ : ∃ y : ℤ, y.natAbs = v ∧ y%6 = 1 := by
    rcases (by omega : v%6=1 ∨ v%6=5) with g|g
    · exact ⟨v,by simp,by omega⟩
    · exact ⟨-(v : ℤ),by simp,by omega⟩
  obtain ⟨z,hz,hw⟩ : ∃ z : ℤ, z.natAbs = w ∧ z%2 = 1 := by
    rcases (by omega : w%10=7 ∨ w%10=3) with g|g
    · exact ⟨w,by simp,by omega⟩
    · exact ⟨-(w : ℤ),by simp,by omega⟩
  refine ⟨⟨u,y,z⟩,?_,primitive_abs.mpr (by simpa [hy,hz] using p),by dsimp; omega,hv,hw⟩
  have he : 15*(u : ℤ)^2+5*(y.natAbs : ℤ)^2+3*(z.natAbs : ℤ)^2=120*(n : ℤ)+47 := by
    rw [hy,hz]
    exact_mod_cast e
  simp only [Int.natCast_natAbs,sq_abs] at he
  simp only [Q,pair]
  convert he using 1
  ring

theorem good (n : ℕ) :
    ∃ u v w : ℤ, 15*u^2+5*v^2+3*w^2=120*(n:ℤ)+47 ∧
      u%2=1 ∧ v%6=1 ∧ v≤1 ∧ (w%10=3 ∨ w%10=7) := by
  obtain ⟨u,v,w,e,p,a,b,c⟩ := FortySeven.Parity.odd_seed n
  obtain ⟨x,h⟩ := orient e p a b c
  obtain ⟨y,r,s⟩ : ∃ y, Point n y ∧ y.y ≤ 1 := by
    by_contra! g
    exact certified n g x h
  have f : 15*y.x^2+5*y.y^2+3*y.z^2=120*(n:ℤ)+47 := by
    simpa [Q,pair,sq,mul_assoc] using r.norm
  refine ⟨y.x,y.y,y.z,f,r.odd,r.mid,s,?_⟩
  have z := r.last
  have t := congrArg (Int.castRingHom (ZMod 5)) f
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast,
    show (15:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,show (120:ZMod 5)=0 by decide,
    zero_mul,zero_add] at t
  have test : ∀ u : ZMod 5, 3*u^2=47 → u.val=2 ∨ u.val=3 := by decide +kernel
  have g := test _ t
  have s : (((y.z:ZMod 5).val:ℕ):ℤ)=y.z%5 := ZMod.val_intCast _
  omega

end SevenMix.Orbit

namespace SevenMix

theorem pentagon {b : ℤ} (h : b%6=1) (hb : b≤1) :
    ∃ y : ℕ, 24*(Nat.polygonalNumber 5 y:ℤ)+1=b^2 := by
  let y := ((1-b)/6).toNat
  have e : 1-6*(y:ℤ)=b := by dsimp [y];omega
  have f : (1-6*(y:ℤ))^2=b^2 := by rw [e]
  refine ⟨y,?_⟩
  have g := cast_two_mul_polygonal 5 y
  norm_num at g
  linear_combination 12*g+f

theorem five (n : ℕ) : IsSumOfGmPjPk 7 n 3 5 := by
  obtain ⟨a,b,c,h,ha,hb,le,hc⟩ := Orbit.good n
  obtain ⟨z,hz⟩ := hepta hc
  obtain ⟨x,hx⟩ := triangle ha
  obtain ⟨y,hy⟩ := pentagon hb le
  exact ⟨z,x,y,by omega⟩

end SevenMix

/- A failed hexagonal row forces strict positivity after orienting triples. -/
namespace SevenMix.Hex

open Orbit OeisA255916

private def productQ (x y : V) : ℤ := x.x*y.x+5*x.y*y.y+5*x.z*y.z

private def normQ (x : V) : ℤ := productQ x x

private def J : V := ⟨1,1,1⟩

private def red (x : V) (p : ℤ) : V := ⟨x.x%p,x.y%p,x.z%p⟩

private structure Pt (n : ℕ) (x : V) : Prop where
  eqn : normQ x = 40*(n:ℤ)+19
  mod4 : red x 4 = J

private def Fails (n : ℕ) := ¬ IsSumOfGmPjPk 7 n 3 6

theorem Pt.rep {n : ℕ} {x : V} (p : Pt n x) :
    40*(n:ℤ)+19=x.x^2+5*x.y^2+5*x.z^2 := by
  simpa [normQ,productQ,sq,mul_assoc] using p.eqn.symm

theorem Pt.rems {n : ℕ} {x : V} (p : Pt n x) :
    x.x%4=1 ∧ x.y%4=1 ∧ x.z%4=1 :=
  ⟨congrArg V.x p.mod4,congrArg V.y p.mod4,congrArg V.z p.mod4⟩

theorem Pt.swap {n : ℕ} {v : V} (p : Pt n v) : Pt n ⟨v.x,v.z,v.y⟩ := by
  refine ⟨?_,V.ext p.rems.1 p.rems.2.2 p.rems.2.1⟩
  rw [←p.eqn]
  simp only [normQ,productQ]
  ring

theorem pos {n : ℕ} {x : V} (bad : Fails n) (p : Pt n x) : 0<x.y ∧ 0<x.z := by
  constructor
  · by_contra! h
    exact bad (six_of_small p.swap.rep p.rems.2.1 (by change x.y≤1;omega))
  · by_contra! h
    exact bad (six_of_small p.rep p.rems.2.2 (by omega))

private def orient4 (z : ℤ) : ℤ := if z%4=1 then z else -z

theorem make {n : ℕ} {a b c : ℤ} (e : 40*(n:ℤ)+19=a^2+5*b^2+5*c^2) :
    Pt n ⟨orient4 a,orient4 b,orient4 c⟩ := by
  have sq4 (x : ℤ) : (orient4 x)^2=x^2 := by unfold orient4;split <;> simp
  have h := parity e
  constructor
  · rw [e,←sq4 a,←sq4 b,←sq4 c]
    simp only [normQ,productQ]
    ring
  · have ok {x : ℤ} (h : x%2=1) : orient4 x%4=1 := by unfold orient4;split <;> omega
    exact V.ext (ok (by omega)) (ok h.2.1) (ok h.2.2)

theorem start (n : ℕ) : ∃ x, Pt n x := by
  obtain ⟨a,b,c,e⟩ := ternary n
  exact ⟨_,make e⟩

/-- The two lines visible modulo five. -/
private def near (v : V) : Prop := v.y%5=v.z%5 ∧
    (v.x%5=v.y%5 ∨ v.x%5=(-3*v.y)%5)

private def confined (n : ℕ) : Prop := ∀ v, Pt n v → near v

theorem step_plus {n : ℕ} {a b c : ℤ} (h : Pt n ⟨a,b,c⟩)
    (f : b%5=c%5) (g : a%5=b%5) :
    ∃ y : V, Pt n y ∧ 5*(y.y-y.z)= -3*a+2*b+c := by
  obtain ⟨ha,hb,hc⟩ := h.rems
  change a%4=1 at ha
  change b%4=1 at hb
  change c%4=1 at hc
  let s := (-a+4*b+2*c)/5
  let t := (2*a+2*b+c)/5
  have hs : 5*s= -a+4*b+2*c := by unfold s;omega
  have ht : 5*t=2*a+2*b+c := by unfold t;omega
  refine ⟨⟨-b+2*c,s,t⟩,⟨?_,?_⟩,by dsimp;omega⟩
  · rw [←h.eqn]
    simp only [normQ,productQ]
    have ls := congrArg (fun r : ℤ => r^2) hs
    have lt := congrArg (fun r : ℤ => r^2) ht
    apply mul_left_cancel₀ (by decide : (5:ℤ)≠0)
    linear_combination ls+lt
  · apply V.ext <;> simp only [red,J] <;> omega

theorem step_minus {n : ℕ} {a b c : ℤ} (h : Pt n ⟨a,b,c⟩)
    (f : b%5=c%5) (g : a%5=(-3*b)%5) :
    ∃ y : V, Pt n y ∧ 5*(y.y-y.z)= -a+3*b-6*c := by
  obtain ⟨ha,hb,hc⟩ := h.rems
  change a%4=1 at ha
  change b%4=1 at hb
  change c%4=1 at hc
  let s := (-2*a+b-2*c)/5
  let t := (-a-2*b+4*c)/5
  have hs : 5*s= -2*a+b-2*c := by unfold s;omega
  have ht : 5*t= -a-2*b+4*c := by unfold t;omega
  refine ⟨⟨-2*b-c,s,t⟩,⟨?_,?_⟩,by dsimp;omega⟩
  · rw [←h.eqn]
    simp only [normQ,productQ]
    have ls := congrArg (fun r : ℤ => r^2) hs
    have lt := congrArg (fun r : ℤ => r^2) ht
    apply mul_left_cancel₀ (by decide : (5:ℤ)≠0)
    linear_combination ls+lt
  · apply V.ext <;> simp only [red,J] <;> omega

theorem powers {n : ℕ} (h : confined n) (k : ℕ) :
    ∀ v, Pt n v → (5:ℤ)^k ∣ v.y-v.z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨a,b,c⟩ p
    have e : (5:ℤ)^(k+1) ∣ 10*(b-c) := by
      rw [pow_succ']
      exact mul_dvd_mul (by decide) (ih _ p)
    have q : Pt n ⟨a,c,b⟩ := p.swap
    have H := h _ p
    change b%5=c%5 ∧ (a%5=b%5 ∨ a%5=(-3*b)%5) at H
    have next (x : V) (px : Pt n x) : (5:ℤ)^(k+1) ∣ 5*(x.y-x.z) :=
      by rw [pow_succ'];exact mul_dvd_mul_left 5 (ih _ px)
    rcases H with ⟨f,g|g⟩
    · obtain ⟨y,py,ey⟩ := step_plus p f g
      obtain ⟨z,pz,ez⟩ := step_plus q f.symm (by omega)
      have d := dvd_sub (next y py) (next z pz)
      rw [ey,ez,show -3*a+2*b+c-(-3*a+2*c+b)=b-c by ring] at d
      exact d
    · obtain ⟨y,py,ey⟩ := step_minus p f g
      obtain ⟨z,pz,ez⟩ := step_minus q f.symm (by omega)
      have d := dvd_sub e (dvd_sub (next y py) (next z pz))
      rw [ey,ez,show 10*(b-c)-(-a+3*b-6*c-(-a+3*c-6*b))=b-c by ring] at d
      exact d

theorem equal_last {n : ℕ} (h : confined n) {v : V} (p : Pt n v) : v.y=v.z := by
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (v.y-v.z).natAbs (by decide : 1<(5:ℕ))
  have d := Int.natAbs_dvd_natAbs.mpr (powers h k v p)
  rw [Int.natAbs_pow] at d
  exact (not_le_of_gt hk) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) d)

theorem lines {n : ℕ} (h : confined n) {v : V} (p : Pt n v) :
    v.y=v.z ∧ (v.x=v.y ∨ v.x= -3*v.y) := by
  have e := equal_last h p
  refine ⟨e,?_⟩
  rcases h _ p with ⟨f,g|g⟩
  · obtain ⟨u,pu,hu⟩ := step_plus (a:=v.x) (b:=v.y) (c:=v.z) p f g
    rw [equal_last h pu] at hu
    left
    omega
  obtain ⟨u,pu,hu⟩ := step_minus (a:=v.x) (b:=v.y) (c:=v.z) p f g
  rw [equal_last h pu] at hu
  right
  omega

end SevenMix.Hex

/- A quaternion of odd prime norm rules out a nontrivial common
factor across all representations of a sphere. -/

namespace SevenMix.Hex
open Orbit

theorem line_different {r s : ℤ} (hs : s≠0) (eq : 11*r^2=19*s^2) : False := by
  have h : ¬IsSquare (209:ℚ) := by norm_num
  apply h
  refine ⟨11*r/s,?_⟩
  have e : 11*(r:ℚ)^2=19*(s:ℚ)^2 := by exact_mod_cast eq
  have hq : (s:ℚ)≠0 := by exact_mod_cast hs
  field_simp
  linear_combination -11*e

theorem same_scale {a b : ℤ} (ha : 0<a) (hb : 0<b) {m : ℤ}
    (e : m=11*a^2 ∨ m=19*a^2) (f : m=11*b^2 ∨ m=19*b^2) : a=b := by
  rcases e with e|e <;> rcases f with f|f
  · nlinarith
  · exact (line_different (ne_of_gt hb) (e.symm.trans f)).elim
  · exact (line_different (ne_of_gt ha) (f.symm.trans e)).elim
  · nlinarith

theorem scale_form {n : ℕ} {x : V} (h : confined n) (p : Pt n x) :
    (40*(n:ℤ)+19=11*x.y^2 ∨ 40*(n:ℤ)+19=19*x.y^2) ∧
      x.y ∣ x.x ∧ x.y ∣ x.z := by
  obtain ⟨e,g⟩ := lines h p
  have f := p.rep
  rw [←e] at f
  refine ⟨?_,?_,by rw [e]⟩
  · rcases g with g|g
    · left;rw [g] at f;linear_combination f
    · right;rw [g] at f;linear_combination f
  · rcases g with g|g <;> simp [g]

theorem coordinate_divides {n : ℕ} {r : ℤ} (h : confined n) (bad : Fails n)
    (hr : 0<r) (e : 40*(n:ℤ)+19=11*r^2 ∨ 40*(n:ℤ)+19=19*r^2)
    {a b c : ℤ} (f : 40*(n:ℤ)+19=a^2+5*b^2+5*c^2) : r ∣ a ∧ r ∣ b ∧ r ∣ c := by
  have p := make f
  obtain ⟨g,u,v⟩ := scale_form h p
  have hb : r=orient4 b := same_scale hr (pos bad p).1 e g
  have un {w : ℤ} (hw : r ∣ orient4 w) : r ∣ w := by
    unfold orient4 at hw
    split at hw <;> simpa using hw
  rw [←hb] at u v
  exact ⟨un u,un (by rw [←hb]),un v⟩

theorem three_divides {n : ℕ} {r : ℤ} (h : confined n) (bad : Fails n)
    (hr : 0<r) (e : 40*(n:ℤ)+19=11*r^2 ∨ 40*(n:ℤ)+19=19*r^2)
    {x y z : ℤ} (f : x^2+y^2+z^2=40*(n:ℤ)+19) : r ∣ x := by
  have test : ∀ u v w : ZMod 5, u^2+v^2+w^2=19 →
      v^2+w^2=0 ∨ u^2+w^2=0 ∨ u^2+v^2=0 := by decide +kernel
  have g := congrArg (Int.castRingHom (ZMod 5)) f
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,zero_mul,zero_add] at g
  have aux {u v : ℤ} (f : u^2+x^2+v^2=40*(n:ℤ)+19)
      (g : (x:ZMod 5)^2+(v:ZMod 5)^2=0) : r ∣ x := by
    obtain ⟨t,ht,he⟩ : ∃ t : ℤ, t^2=v^2 ∧ 5 ∣ x+2*t := by
      have div : ∀ a b : ZMod 5, a^2+b^2=0 → a+2*b=0 ∨ a-2*b=0 := by decide +kernel
      rcases div _ _ g with l|l
      · refine ⟨v,rfl,?_⟩
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        push_cast
        exact l
      · refine ⟨-v,neg_sq _,?_⟩
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        push_cast
        rw [mul_neg,←sub_eq_add_neg]
        exact l
    obtain ⟨b,hb⟩ := he
    let c := t-2*b
    have hx : x=b-2*c := by unfold c;omega
    have rep : 40*(n:ℤ)+19=u^2+5*b^2+5*c^2 := by
      rw [←f,←ht,show x=5*b-2*t by omega]
      dsimp [c]
      ring
    have d := coordinate_divides h bad hr e rep
    rw [hx]
    exact dvd_sub d.2.1 (dvd_mul_of_dvd_right d.2.2 _)
  rcases test _ _ _ g with l|l|l
  · obtain ⟨b,c,hbc⟩ := divide (y:=y) (z:=z) l
    exact (coordinate_divides h bad hr e (a:=x) (b:=b) (c:=c) (by omega)).1
  · exact aux (u:=y) (v:=z) (by omega) l
  · exact aux (u:=z) (v:=y) (by omega) l

end SevenMix.Hex

/- Excluding the two axes by rotating a smaller sphere. -/
namespace SevenMix.Hex
open Orbit OeisA255916

theorem split_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ 0<a^2+b^2 ∧ a^2+b^2<p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have no (w : ℕ) : p ≠ w^2 := fun e => hp.prime.not_isSquare ⟨w,by rwa [←sq]⟩
  by_cases u : a^2+b^2=0
  · exact ⟨a,c,b,d,by omega,by have := no d;omega,by have := no c;omega⟩
  by_cases v : c^2+d^2=0
  · exact ⟨a,c,b,d,by omega,by have := no b;omega,by have := no a;omega⟩
  exact ⟨a,b,c,d,h,by omega,by omega⟩

set_option maxHeartbeats 1600000 in
theorem spin {a b c d p : ℤ} (e : a^2+b^2+c^2+d^2=p) (x y z : ℤ) :
    let X := (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z
    ∃ Y Z : ℤ, X^2+Y^2+Z^2=p^2*(x^2+y^2+z^2) := by
  let Y := 2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z
  let Z := 2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z
  refine ⟨Y,Z,?_⟩
  rw [←e]
  dsimp [Y,Z]
  ring

theorem subnorm {r : ℤ} (hr : 1<r) (odd : r%2=1) {m : ℤ}
    (e : m=11*r^2 ∨ m=19*r^2) :
    ¬ (∀ x y z : ℤ, x^2+y^2+z^2=m → r ∣ x) := by
  intro div
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show r.toNat≠1 by omega)
  obtain ⟨a,b,c,d,h,lo,hi⟩ := split_prime p hp
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hpR : (p:ℤ) ∣ r := by
    simpa only [Int.toNat_of_nonneg (by omega : 0≤r)] using Int.natCast_dvd_natCast.mpr hpr
  have hp2 : ¬(p:ℤ) ∣ 2 := by
    intro d
    have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp d)
    rw [pe] at hpR
    have pr : (2:ℤ) ∣ r := hpR
    omega
  have f : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast h
  obtain ⟨k,eq⟩ := hpR
  have k0 : k≠0 := by rintro rfl; simp at eq;omega
  obtain ⟨y,z,g⟩ : ∃ y z : ℤ, (p:ℤ)^2*(k^2+y^2+z^2)=m := by
    rcases e with e|e
    · exact ⟨k,3*k,by rw [e,eq];ring⟩
    · exact ⟨3*k,3*k,by rw [e,eq];ring⟩
  let R := (a:ℤ)^2+b^2-c^2-d^2
  let S := 2*(b*(c:ℤ)-a*(d:ℤ))*y+2*(b*(d:ℤ)+a*(c:ℤ))*z
  obtain ⟨u,v,j⟩ := spin f k y z
  obtain ⟨u',v',j'⟩ := spin f (-k) y z
  have plus : r ∣ R*k+S := by
    unfold S
    rw [←add_assoc]
    exact div _ _ _ (j.trans g)
  have minus : r ∣ R*(-k)+S := by
    unfold S
    rw [←add_assoc]
    rw [neg_sq] at j'
    exact div _ _ _ (j'.trans g)
  have dd := dvd_sub plus minus
  rw [eq,show R*k+S-(R*(-k)+S)=2*R*k by ring] at dd
  have dv : (p:ℤ) ∣ R := (hpI.dvd_or_dvd ((mul_dvd_mul_iff_right k0).mp dd)).resolve_left hp2
  have d₂ : (p:ℤ) ∣ 2*((a:ℤ)^2+b^2) := by
    rw [show 2*((a:ℤ)^2+b^2) = p+R by rw [←f]; dsimp [R]; ring]
    exact dvd_add (dvd_refl _) dv
  have dp := (hpI.dvd_or_dvd d₂).resolve_left hp2
  exact (not_le_of_gt hi) (Nat.le_of_dvd lo (by exact_mod_cast dp))

theorem not_confined {n : ℕ} (bad : Fails n) : ¬confined n := by
  intro h
  obtain ⟨x,p⟩ := start n
  obtain ⟨e,_,_⟩ := scale_form h p
  have r := (pos bad p).1
  have l : 1<x.y := by
    by_contra! le
    exact bad (six_of_small p.swap.rep p.rems.2.1 le)
  exact subnorm l (by have := p.rems.2.1;omega) e
    (fun _ _ _ f => three_divides h bad r e f)

end SevenMix.Hex

/- Exact transport of the form with diagonal entries 1, 5, 5. -/
namespace SevenMix.Hex
open Orbit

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

theorem row_dot (r : V) (A : M) (t : V) : (r.row A).dot t=r.dot (A.ev t) := by
  simp only [V.row,V.dot,M.ev,M.c₁,M.c₂,M.c₃];ring

private def aligns (p : ℤ) (u r : V) : Bool :=
  decide (red (u.cross r) p=V.zero) && decide (red u p≠V.zero)

theorem transport {p : ℤ} (hp : Prime p) {u r t : V} (h : aligns p u r)
    (e : p ∣ u.dot t) : p ∣ r.dot t := by
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).x%p=0 from congrArg V.x h.1)
  have h₂ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).y%p=0 from congrArg V.y h.1)
  have h₃ := Int.dvd_iff_emod_eq_zero.mpr (show (u.cross r).z%p=0 from congrArg V.z h.1)
  by_contra hno
  have d {w z b : ℤ} (hz : p∣z) (hb : p∣b)
      (eq : w*r.dot t=z+b) : w%p=0 :=
    Int.dvd_iff_emod_eq_zero.mp ((hp.dvd_or_dvd (eq.symm ▸ dvd_add hz hb)).resolve_right hno)
  apply h.2
  apply V.ext
  · refine d (dvd_mul_of_dvd_left e r.x)
      (dvd_sub (dvd_mul_of_dvd_left h₃ t.y) (dvd_mul_of_dvd_left h₂ t.z)) ?_
    simp only [V.cross,V.dot];ring
  · refine d (dvd_mul_of_dvd_left e r.y)
      (dvd_sub (dvd_mul_of_dvd_left h₁ t.z) (dvd_mul_of_dvd_left h₃ t.x)) ?_
    simp only [V.cross,V.dot];ring
  · refine d (dvd_mul_of_dvd_left e r.z)
      (dvd_sub (dvd_mul_of_dvd_left h₂ t.x) (dvd_mul_of_dvd_left h₁ t.y)) ?_
    simp only [V.cross,V.dot];ring

private def iso (d : ℤ) (A : M) : Bool :=
  decide (normQ A.c₁=d*d) && decide (normQ A.c₂=5*d*d) && decide (normQ A.c₃=5*d*d) &&
  decide (productQ A.c₁ A.c₂=0) && decide (productQ A.c₁ A.c₃=0) && decide (productQ A.c₂ A.c₃=0) &&
  decide (red (A.ev J) 4=red (J.scale d) 4) && decide (d%2=1)

theorem expandQ (A : M) (t : V) :
    normQ (A.ev t) = normQ A.c₁*t.x^2+normQ A.c₂*t.y^2+normQ A.c₃*t.z^2+
      2*(productQ A.c₁ A.c₂*t.x*t.y+productQ A.c₁ A.c₃*t.x*t.z+productQ A.c₂ A.c₃*t.y*t.z) := by
  simp only [normQ,productQ,M.ev,V.dot,M.c₁,M.c₂,M.c₃];ring

theorem advance {d : ℤ} {A : M} (h : iso d A) {t y : V} {n : ℕ}
    (p : Pt n t) (e : A.ev t=y.scale d) : Pt n y := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,f⟩,g⟩,k⟩,r⟩,odd⟩
  have hd : d≠0 := by omega
  constructor
  · rw [←p.eqn]
    apply mul_right_cancel₀ (mul_ne_zero hd hd)
    have he := expandQ A t
    rw [e,a,b,c,f,g,k] at he
    simp only [normQ,productQ,V.scale] at he ⊢
    linear_combination he
  · have e₀ := red_ev (show red t 4=red J 4 from p.mod4) A
    rw [e,r] at e₀
    have hh := red_right e₀ d
    have hd' : (d*d)%4=(1:ℤ)%4 := by
      rw [Int.mul_emod]
      rcases (show d%4=1 ∨ d%4=3 by omega) with f|f <;> rw [f] <;> decide
    rw [scale2,scale2,red_factor _ hd',red_factor _ hd'] at hh
    exact hh

/-- A residue up to a common sign. The sign is used only at five. -/
private def At (t x : V) : Prop := ∃ k : ℤ, (k=1 ∨ k= -1) ∧ red (t.scale k) 5=x

theorem At.move {t x : V} {A : M} (e : At t x)
    (h : red (A.ev x) 5=V.zero) : ∃ y : V, A.ev t=y.scale 5 := by
  obtain ⟨k,hk,rfl⟩ := e
  have g := red_ev (red_self (t.scale k) 5) A
  rw [h,right_scale] at g
  apply get_scale
  have z := red_right (u:=V.zero) g.symm k
  rw [scale2,show k*k=1 by rcases hk with rfl|rfl <;> decide,red_factor _ (p:=5) (k:=1) rfl] at z
  exact z.trans (by simp [V.zero,V.scale,red])

theorem At.reverse {t x : V} (e : At t x) {B : M} {y : V}
    (h : B.ev t=y.scale 5) : red (B.ev x) 5=V.zero := by
  obtain ⟨k,_,rfl⟩ := e
  rw [red_ev (red_self (t.scale k) 5),right_scale,h,scale2,mul_comm,←scale2,red_zero]

theorem At.transfer {t x y : V} {d b : ℤ} {A : M} (e : At t x)
    (hd : d*b%5=1) (h : A.ev t=y.scale d) :
    At y (red ((A.ev x).scale b) 5) := by
  obtain ⟨k,hk,rfl⟩ := e
  refine ⟨k,hk,?_⟩
  rw [red_right (red_ev (red_self (t.scale k) 5) A),right_scale,h,
    scale2 y d k,mul_comm d k,←scale2 y k d,scale2 (y.scale k) d b,red_factor _ hd]

end SevenMix.Hex

/- Linear certificates for sign obstructions. -/
namespace SevenMix.Hex
open Orbit

private def E : V := ⟨0,1,0⟩
private def F : V := ⟨0,0,1⟩

private def Positive (v : V) (C : List V) : Prop := 0 < E.dot v ∧ ∀ r ∈ C, 0 < r.dot v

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
private def conflict (C : List V) (w : ℕ) : Bool :=
  let a := C[w%16]?.getD E
  let b := C[(w >>> 4)%16]?.getD E
  let c := C[(w >>> 8)%16]?.getD E
  let d := C[(w >>> 12)%16]?.getD E
  if (w >>> 8)%16 = 15 then
    witness a b c d (b.dot b) (-(a.dot b)) 0 0
  else if (w >>> 12)%16 = 15 then
    let f := a.cross b
    witness a b c d ((b.cross c).dot f) ((c.cross a).dot f) (f.dot f) 0
  else
    let f := a.cross b
    let g := c.cross d
    witness a b c d |b.dot g| |a.dot g| |d.dot f| |c.dot f|

theorem conflict_false {C : List V} {v : V} {w : ℕ}
    (h : Positive v C) (g : conflict C w) : False := by
  have ok (i : ℕ) : 0 < (C[i]?.getD E).dot v := by
    cases e : C[i]? with
    | none => exact h.1
    | some r => exact h.2 r (List.mem_of_getElem? e)
  unfold conflict at g
  dsimp only at g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  exact witness_false (ok _) (ok _) (ok _) (ok _) g

theorem left_rows {n : ℕ} {t y : V} {A : M} {d : ℤ}
    (bad : Fails n) (py : Pt n y) (e : A.ev t=y.scale d) (hd : 0<d) :
    0<A.v.dot t ∧ 0<A.w.dot t := by
  have h₁ : A.v.dot t=y.y*d := congrArg V.y e
  have h₂ : A.w.dot t=y.z*d := congrArg V.z e
  rw [h₁,h₂]
  exact ⟨mul_pos (pos bad py).1 hd,mul_pos (pos bad py).2 hd⟩

private def ready (x : V) (A : M) : Bool := decide (red (A.ev x) 5 = V.zero)

private def cone (x : V) (L : List M) : List V :=
  [E,F] ++ ((L.filter (ready x)).flatMap fun A => [A.v,A.w])

theorem cone_pos {n : ℕ} {t x : V} {L : List M} (good : L.all (iso 5))
    (bad : Fails n) (p : Pt n t) (e : At t x) : Positive t (cone x L) := by
  have h := pos bad p
  have a : 0<E.dot t := by simpa [E,V.dot] using h.1
  have b : 0<F.dot t := by simpa [F,V.dot] using h.2
  refine ⟨a,?_⟩
  simp only [List.all_eq_true] at good
  intro r hr
  simp only [cone,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap,List.mem_filter,ready,decide_eq_true_eq] at hr
  rcases hr with (rfl|rfl)|⟨A,⟨hA,hx⟩,rfl|rfl⟩
  · exact a
  · exact b
  · obtain ⟨y,hy⟩ := e.move hx
    exact (left_rows bad (advance (good A hA) p hy) hy (by decide)).1
  obtain ⟨y,hy⟩ := e.move hx
  exact (left_rows bad (advance (good A hA) p hy) hy (by decide)).2

private def joinRows (C D : List V) (A : M) := C ++ D.map (fun r => r.row A)

theorem joined {C D : List V} {A : M} {t u : V} {d : ℤ}
    (p : Positive t C) (s : Positive u D) (h : A.ev t=u.scale d) (hd : 0<d) :
    Positive t (joinRows C D A) := by
  refine ⟨p.1,?_⟩
  intro r hr
  simp only [joinRows,List.mem_append,List.mem_map] at hr
  rcases hr with a|⟨w,hw,rfl⟩
  · exact p.2 r a
  rw [row_dot,h,dot_right]
  exact mul_pos hd (s.2 w hw)

end SevenMix.Hex

/- The initial table uses a common change of sign modulo five.
The sign condition itself is tested on the original point. -/
namespace SevenMix.Hex
open Orbit

private def moves : List M := [
  ⟨⟨0,-10,-5⟩,⟨-2,1,-2⟩,⟨-1,-2,4⟩⟩,
  ⟨⟨0,-10,-5⟩,⟨-1,2,-4⟩,⟨2,1,-2⟩⟩,
  ⟨⟨0,-5,-10⟩,⟨-2,-2,1⟩,⟨-1,4,-2⟩⟩,
  ⟨⟨0,-5,-10⟩,⟨-1,-4,2⟩,⟨2,-2,1⟩⟩,
  ⟨⟨0,-5,10⟩,⟨-2,2,1⟩,⟨-1,-4,-2⟩⟩,
  ⟨⟨0,-5,10⟩,⟨-1,4,2⟩,⟨2,2,1⟩⟩,
  ⟨⟨0,10,-5⟩,⟨-2,1,2⟩,⟨-1,-2,-4⟩⟩,
  ⟨⟨0,10,-5⟩,⟨-1,2,4⟩,⟨2,1,2⟩⟩,
  ⟨⟨5,0,0⟩,⟨0,-4,-3⟩,⟨0,-3,4⟩⟩,
  ⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,4,-3⟩⟩]

private def inverses : List M := [
  ⟨⟨0,-10,-5⟩,⟨-2,1,-2⟩,⟨-1,-2,4⟩⟩,
  ⟨⟨0,-5,10⟩,⟨-2,2,1⟩,⟨-1,-4,-2⟩⟩,
  ⟨⟨0,-10,-5⟩,⟨-1,-2,4⟩,⟨-2,1,-2⟩⟩,
  ⟨⟨0,-5,10⟩,⟨-1,-4,-2⟩,⟨-2,2,1⟩⟩,
  ⟨⟨0,-10,-5⟩,⟨-1,2,-4⟩,⟨2,1,-2⟩⟩,
  ⟨⟨0,-5,10⟩,⟨-1,4,2⟩,⟨2,2,1⟩⟩,
  ⟨⟨0,-10,-5⟩,⟨2,1,-2⟩,⟨-1,2,-4⟩⟩,
  ⟨⟨0,-5,10⟩,⟨2,2,1⟩,⟨-1,4,2⟩⟩,
  ⟨⟨5,0,0⟩,⟨0,-4,-3⟩,⟨0,-3,4⟩⟩,
  ⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,-4,-3⟩⟩]

private def keep : List V := [
  ⟨2,0,1⟩, ⟨2,0,3⟩, ⟨2,0,4⟩, ⟨2,1,0⟩, ⟨2,1,1⟩, ⟨2,2,2⟩, ⟨2,3,0⟩, ⟨2,3,3⟩, ⟨2,4,0⟩]

private def localData : ℕ := 0x4320f410f41053100000f41000005210f4100000f41043100000f41053105310f410f410000000000000000053100000f210

private def localWord (x : V) : ℕ := (localData >>> (16*(5*x.y+x.z).toNat))%65536

theorem moves_ok : moves.all (iso 5) := by decide +kernel

theorem classified : ∀ i j : Fin 5, let x : V := ⟨2,i.val,j.val⟩
    x ∈ keep ∨ conflict (cone x moves) (localWord x) := by
  decide +kernel

theorem keys {n : ℕ} {t : V} (bad : Fails n) (p : Pt n t) : ∃ x ∈ keep, At t x := by
  have a := (parity p.rep).1
  obtain ⟨k,hk,hx⟩ : ∃ k : ℤ, (k=1 ∨ k= -1) ∧ t.x*k%5=2 := by
    rcases a with a|a
    · exact ⟨-1,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by omega⟩
  let i : Fin 5 := ⟨(t.y*k%5).toNat,by omega⟩
  let j : Fin 5 := ⟨(t.z*k%5).toNat,by omega⟩
  let x : V := ⟨2,i.val,j.val⟩
  have e : At t x := by
    refine ⟨k,hk,V.ext hx ?_ ?_⟩ <;> dsimp [red,V.scale,x,i,j] <;> omega
  rcases classified i j with yes|no
  · exact ⟨x,yes,e⟩
  exact (conflict_false (cone_pos moves_ok bad p e) no).elim

private def core (x : V) : Bool := decide (x=⟨2,1,1⟩ ∨ x=⟨2,2,2⟩)

theorem core_near {t x : V} (e : At t x) (h : core x) : near t := by
  simp only [core,decide_eq_true_eq] at h
  obtain ⟨k,hk,e⟩ := e
  rcases h with rfl|rfl <;> rcases hk with rfl|rfl <;>
    simp only [red,V.scale,V.mk.injEq] at e <;> unfold near <;> omega

end SevenMix.Hex

/- At an odd prime where the negative of the norm is a square,
a plane through the point supplies an integral neighbor. -/
namespace SevenMix.Hex
open Orbit

private def normalQ (u v y z : ℤ) : V :=
  ⟨-(y^2+z^2),u*(y^2-z^2)+2*v*y*z,v*(z^2-y^2)+2*u*y*z⟩

private def param (u v : ℤ) (i : ℕ) : V :=
  if i=0 then normalQ u v 0 1 else normalQ u v 1 (i-1:ℕ)

theorem root_plane {F : Type*} [Field F] {u v a b c r : F}
    (hu : u^2+v^2+5=0) (h : r^2= -(a^2+5*b^2+5*c^2)) :
    -a-u*b+v*c=0 ∨
    ∃ i : F, -(1+i^2)*a+(u*(1-i^2)+2*v*i)*b+(v*(i^2-1)+2*u*i)*c=0 := by
  let A := -a+u*b-v*c
  let B := u*c+v*b
  let C := -a-u*b+v*c
  have e : B^2-A*C=r^2 := by
    dsimp [A,B,C]
    linear_combination (b^2+c^2)*hu - h
  by_cases hc : C=0
  · exact Or.inl hc
  let i := (r-B)/C
  have ei : i*C=r-B := div_mul_cancel₀ _ hc
  refine Or.inr ⟨i,?_⟩
  have spec : -(1+i^2)*a+(u*(1-i^2)+2*v*i)*b+(v*(i^2-1)+2*u*i)*c=A+2*B*i+C*i^2 := by
    unfold A B C
    ring
  rw [spec]
  apply mul_right_cancel₀ hc
  linear_combination (C*i+B+r)*ei - e

theorem secant {p : ℕ} [Fact p.Prime] {u v : ℤ} {t : V} {r : ZMod p}
    (hu : (u^2+v^2+5)%(p:ℤ)=0) (h : r^2= -(normQ t : ZMod p)) :
    ∃ i : ℕ, i≤p ∧ (p : ℤ) ∣ (param u v i).dot t := by
  obtain ⟨a,b,c⟩ := t
  have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_iff_emod_eq_zero.mpr hu)
  have hx : normQ ⟨a,b,c⟩=a^2+5*b^2+5*c^2 := by simp [normQ,productQ,sq,mul_assoc]
  rw [hx] at h
  push_cast at hu' h
  rcases root_plane hu' h with hc|⟨i,hi⟩
  · refine ⟨0,Nat.zero_le _,?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [param,normalQ,V.dot]
    linear_combination hc
  refine ⟨i.val+1,i.val_lt,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [param,normalQ,V.dot]
  linear_combination hi

private structure Page where
  T : M
  data : ℕ

private structure Book where
  p : ℕ
  b : ℤ
  u : ℤ
  v : ℤ
  pages : List Page

private def Book.page (P : Book) (i : ℕ) : Page := P.pages[i]?.getD ⟨ident,0⟩

private def Book.mat (P : Book) (i : ℕ) := (P.page i).T

private def Book.dir (P : Book) (i : ℕ) := param P.u P.v i

private def Book.legal (P : Book) (i : ℕ) : Bool :=
  let A := P.mat i
  let U := P.dir i
  iso P.p A && aligns P.p U A.u && aligns P.p U A.v && aligns P.p U A.w

private def Book.valid (P : Book) : Bool :=
  decide ((P.p:ℤ)*P.b%5=1) && decide ((P.u^2+P.v^2+5)%(P.p:ℤ)=0) &&
  (List.range (P.p+1)).all (P.legal)

private structure Correct (P : Book) : Prop where
  prime : P.p.Prime
  checked : P.valid

private def On (P : Book) (t : V) (i : ℕ) : Prop :=
  i≤P.p ∧ (P.p:ℤ) ∣ (P.dir i).dot t

theorem Correct.info {P : Book} (h : Correct P) :
    (P.p:ℤ)*P.b%5=1 ∧ (P.u^2+P.v^2+5)%(P.p:ℤ)=0 ∧
      ∀ i : ℕ, i≤P.p → P.legal i := by
  have k := h.checked
  simp only [Book.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at k
  exact ⟨k.1.1,k.1.2,fun i hi => k.2 i (by omega)⟩

theorem Correct.get {P : Book} (h : Correct P) {n : ℕ} {t : V} (p : Pt n t)
    (e : IsSquare (-(40*(n:ZMod P.p)+19))) : ∃ i, On P t i := by
  obtain ⟨r,hr⟩ := e.exists_sq
  have : Fact P.p.Prime := ⟨h.prime⟩
  have g : r^2= -(normQ t : ZMod P.p) := by rw [p.eqn];push_cast;exact hr.symm
  exact secant (t:=t) h.info.2.1 g

theorem Correct.move {P : Book} (h : Correct P) {n : ℕ} {t : V} (p : Pt n t)
    {i : ℕ} (a : On P t i) : ∃ y : V, Pt n y ∧ (P.mat i).ev t=y.scale P.p := by
  have hp := Nat.prime_iff_prime_int.mp h.prime
  have ok := h.info.2.2 i a.1
  simp only [Book.legal,Bool.and_eq_true] at ok
  obtain ⟨x,hx⟩ := transport hp ok.1.1.2 a.2
  obtain ⟨y,hy⟩ := transport hp ok.1.2 a.2
  obtain ⟨z,hz⟩ := transport hp ok.2 a.2
  let w : V := ⟨x,y,z⟩
  have e : (P.mat i).ev t=w.scale P.p :=
    V.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _)) (hz.trans (mul_comm _ _))
  exact ⟨w,advance ok.1.1.1 p e,e⟩

theorem Correct.carry {P : Book} (h : Correct P) {t z : V} {i j : ℕ} (a : On P t i)
    {A : M} (e : A.ev t=z.scale 5) (hj : j≤P.p)
    (ok : aligns P.p (P.dir i) ((P.dir j).row A)) : On P z j := by
  have hp := Nat.prime_iff_prime_int.mp h.prime
  have non : ¬(P.p:ℤ) ∣ 5 := by
    intro h5
    have pe := (Nat.prime_dvd_prime_iff_eq h.prime (by decide : Nat.Prime 5)).mp
      (Int.natCast_dvd_natCast.mp h5)
    have g := h.info.1
    rw [pe] at g
    norm_num at g
  have d := transport hp ok a.2
  rw [row_dot,e,dot_right] at d
  exact ⟨hj,(hp.dvd_or_dvd d).resolve_left non⟩

end SevenMix.Hex

/-
Descent on residue and plane pairs

Some pairs directly force incompatible inequalities. Others have a
move of denominator five whose possible successors all have smaller
rank. Only the two axis classes can survive.
-/
namespace SevenMix.Hex
open Orbit OeisA255916

/-- Each record consists of nine ten-bit signed entries followed by
nine sixteen-bit instructions, one per residue class. Rank zero refers
to four indices in a dictionary. The other ranks give a move and a
plane number, except for rank fifteen reserved for the two axes. -/
private def unpack (n : ℕ) : Page :=
  let a := fun k : ℕ => (((n >>> (10*k))%1024 : ℕ) : ℤ)-512
  ⟨⟨⟨a 0,a 1,a 2⟩,⟨a 3,a 4,a 5⟩,⟨a 6,a 7,a 8⟩⟩,n >>> 90⟩

private def dictionary : ℕ := 0xa72074207640ba1087307630765085209730b9509750875064109850962098209840f953b860fa42a970f842fa43a810f952fb53f943fa52a980f8539830b970f873f764b93086207530fa75f875b530b4209810fb40b63097208530b910f6537620b830fa21f8728410b6209320a3209710f8748710a410a930fa41b710a910b750b410b8108510b650b920a6106210b730b610a510fa929610fa937320f871fb60f960f961fb61f865fa63fa65f971f870f970fb70a82083208610fb71fa53fa74863086506530f7437610f643f652f7527510a920fb316320f610f832f840fa54f854f954fb54f710fb50fb30f932fa32fb51fb32b720b510b960fb52f8437410fb439530b320a2108310a31065109410b2106310f852f621f8419310f950f641fa30f930fa20fa40f820f821f931f921f851fa31fa50fa76f876f640f951f762f850f620fa51f940f763f630fb41f765f731f740f631f941f830fb21f651fa72f920f650f741fb20f831f861fa61b310b820fa609510f860f721fb90fa90f751fa80fa71fb80fb917310f753fa9172109210f720fa81f730fa70fb81f7508210

private def Book.word (P : Book) (i : ℕ) (x : V) : ℕ :=
  ((P.page i).data >>> (16*keep.idxOf x))%65536

private def Book.level (P : Book) (i : ℕ) (x : V) := P.word i x >>> 12

private def Book.constraints (P : Book) (i : ℕ) (x : V) : List V :=
  let A := P.mat i
  let z := red ((A.ev x).scale P.b) 5
  joinRows (cone x moves) (cone z moves) A

private def Book.hop (P : Book) (i : ℕ) (x : V) (g j : ℕ) : Bool :=
  let A := moves[g]?.getD ident
  let B := inverses[g]?.getD ident
  iso 5 A && ready x A && decide (B.mul A=ident.scale 25) &&
    decide (j≤P.p) && aligns P.p (P.dir i) ((P.dir j).row A) &&
    keep.all (fun y => !ready y B || decide (P.level j y < P.level i x))

private def Book.check (P : Book) (i : ℕ) (x : V) : Bool :=
  let w := P.word i x
  if P.level i x ≥ 15 then core x
  else if P.level i x ≠ 0 then P.hop i x (w%16) ((w >>> 4)%256)
  else conflict (P.constraints i x) ((dictionary >>> (16*w))%65536)

/-- Check a range of directions in a separate declaration. -/
private def Interval (P : Book) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∀ x ∈ keep, P.check i x

theorem part {P : Book} {a b : ℕ}
    (test : (List.range (b-a)).all (fun i => keep.all (P.check (a+i)))) :
    Interval P a b := by
  intro i ha hb x hx
  have t := List.all_eq_true.mp test (i-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le ha] at t
  exact List.all_eq_true.mp t x hx

theorem combine {P : Book} {a b c : ℕ}
    (f : Interval P a b) (g : Interval P b c) : Interval P a c := by
  intro i ha hc
  rcases lt_or_ge i b with h|h
  · exact f i ha h
  exact g i h hc

private structure Pass (P : Book) : Prop where
  correct : Correct P
  checked : Interval P 0 (P.p+1)

theorem Pass.ok {P : Book} (h : Pass P) {i : ℕ} {x : V}
    (hi : i≤P.p) (hx : x∈keep) : P.check i x :=
  h.checked i (Nat.zero_le i) (Nat.lt_succ_of_le hi) x hx

theorem back {t z : V} {A B : M}
    (e : A.ev t=z.scale 5) (q : B.mul A=ident.scale 25) :
    B.ev z=t.scale 5 := by
  have s : (B.ev z).scale 5=t.scale 25 := by
    rw [←right_scale,←e,←ev_mul,q,ev_scale,ev_id]
  have a := congrArg V.x s
  have b := congrArg V.y s
  have c := congrArg V.z s
  simp only [V.scale] at a b c
  apply V.ext <;> dsimp only [V.scale] <;> omega

theorem Pass.next {P : Book} (h : Pass P) {n : ℕ} (bad : Fails n)
    {t x : V} {i g j : ℕ} (p : Pt n t) (a : On P t i) (e : At t x) (r : P.hop i x g j) :
    ∃ z y : V, Pt n z ∧ On P z j ∧ y∈keep ∧ At z y ∧ P.level j y < P.level i x := by
  simp only [Book.hop,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at r
  rcases r with ⟨⟨⟨⟨⟨ok,hx⟩,eq⟩,hj⟩,align⟩,less⟩
  let A := moves[g]?.getD ident
  let B := inverses[g]?.getD ident
  obtain ⟨z,hz⟩ := e.move (A:=A) (of_decide_eq_true hx)
  have pz := advance ok p hz
  obtain ⟨y,hy,ey⟩ := keys bad pz
  have onz := h.correct.carry a hz hj align
  have rev : ready y B := decide_eq_true (ey.reverse (back hz eq))
  have s := less y hy
  change (!ready y B || decide (P.level j y < P.level i x)) = true at s
  simp only [rev,Bool.not_true,Bool.false_or,decide_eq_true_eq] at s
  exact ⟨z,y,pz,onz,hy,ey,s⟩

theorem Pass.positive {P : Book} (h : Pass P) {n : ℕ} (bad : Fails n)
    {t x : V} {i : ℕ} (p : Pt n t) (a : On P t i) (e : At t x) :
    Positive t (P.constraints i x) := by
  obtain ⟨z,pz,hz⟩ := h.correct.move p a
  have l := cone_pos moves_ok bad p e
  have r := cone_pos moves_ok bad pz (e.transfer h.correct.info.1 hz)
  exact joined l r hz (Int.natCast_pos.mpr h.correct.prime.pos)

theorem Pass.large {P : Book} (h : Pass P) {n : ℕ} (bad : Fails n) (k : ℕ)
    {t x : V} {i : ℕ} (p : Pt n t) (a : On P t i) (hx : x∈keep) (e : At t x)
    (hk : P.level i x < k) : 15 ≤ P.level i x := by
  induction k generalizing t x i with
  | zero => omega
  | succ k ih =>
    have r := h.ok a.1 hx
    unfold Book.check at r
    dsimp only at r
    split at r
    · assumption
    split at r
    · obtain ⟨z,y,pz,oz,hy,ey,less⟩ := h.next bad p a e r
      have := ih pz oz hy ey (by omega)
      omega
    exact (conflict_false (h.positive bad p a e) r).elim

theorem Pass.holds {P : Book} (h : Pass P) {n : ℕ}
    (sq : IsSquare (-(40*(n:ZMod P.p)+19))) : IsSumOfGmPjPk 7 n 3 6 := by
  by_contra bad
  apply not_confined bad
  intro t p
  obtain ⟨x,hx,e⟩ := keys bad p
  obtain ⟨i,a⟩ := h.correct.get p sq
  have l := h.large bad _ p a hx e (Nat.lt_succ_self _)
  have r := h.ok a.1 hx
  simp only [Book.check,ge_iff_le,l,if_true] at r
  exact core_near e r

end SevenMix.Hex

/- Plane table modulo 3. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book3 : Book := ⟨3,2,0,1,[
  0x140010000fc000000c000800040000000202802018020380205801fe,
  0x30002c000c000c002800240020001c0019fe80201802038020580202,
  0x4000400003c00000380000003c003800360080a0180e0080200815fe,
  0x20002c001c00380028004c004800380046007fa0180e008020081602].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line3_0 : Interval book3 0 4 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test3 : Pass book3 := by
  refine ⟨⟨?_,?_⟩,line3_0⟩
  · change Nat.Prime 3
    norm_num
  · decide +kernel

theorem covers3 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 3)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test3.holds h

end SevenMix.Hex

/- Plane table modulo 7. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book7 : Book := ⟨7,3,0,3,[
  0x580060005c00580058005800540050001e0081e0080a007f5f1801fe,
  0x580058001c001fc00000584010401c001e0081e007fa007f5f180202,
  0x540060006800640064001c0064005c00660780200802027f6007c5fe,
  0x70004c00800078007c007800740070006dfb7fa027f9fb7fa0a7da03,
  0x980098008800940090008c008800800085fe7ee027edfe7f9f682a03,
  0xb000b000a000ac408000a800a400a0009dfb809fe809fb7f9f67da03,
  0xb800c0004c00bc00b800bc004c00b800b5fb80a02809fb80a0a82a03,
  0x401800644014001fc000001c0064001c00660780200801fe7f6007c602].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line7_0 : Interval book7 0 8 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test7 : Pass book7 := by
  refine ⟨⟨?_,?_⟩,line7_0⟩
  · change Nat.Prime 7
    norm_num
  · decide +kernel

theorem covers7 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 7)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test7.holds h

end SevenMix.Hex

/- Plane table modulo 11. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book11 : Book := ⟨11,1,1,4,[
  0xa800cc004c00c800a800c8004c00a800c5fb812047f1f6805ec815fa,
  0xd400d400d000cfc000007c009000d000960482a017ee047f1ec81606,
  0x98009800e400e000dc008c00d800d00091fc7ee04829fc8060585206,
  0xb000b000d000cfc00000a800b400d000e20a81201811fb7f2057b206,
  0xe800ec00f7c00000f000d000ec00e800d1ff82a02829ff80a0a829f7,
  0xfc004c00d000b0008c00b0007400f8006dfb7f2047f20a8061481606,
  0x1800cc0094010400180104009400180102047ee047d9fc806057b1fa,
  0x4c0074007800a8004c00d000d0004c00a9f67fe027fdf67f9f6829f7,
  0xd00108010400f800cc00e400d000c400f9ff829fe829ff7f9f67d9f7,
  0x4000400e80094010c001800e800d00086047da017edfc7f214815fa,
  0xd0001800180084009800940018008400d1ff7da027d9ff7fa0a7d9f7,
  0xec009c00d0007800ec0078004000ec004df6812017f1fb7f205851fa].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line11_0 : Interval book11 0 12 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test11 : Pass book11 := by
  refine ⟨⟨?_,?_⟩,line11_0⟩
  · change Nat.Prime 11
    norm_num
  · decide +kernel

theorem covers11 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 11)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test11.holds h

end SevenMix.Hex

/- Plane table modulo 13. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book13 : Book := ⟨13,2,2,2,[
  0x400040420800d0420800d000d000d000720582204822057f1ec851fd,
  0xd0001000d000d0420000880004420000d20881604816087f2147b1fd,
  0xd0011400d0801400cc011000d000d00019f881604815f8811ec7b1fd,
  0x11c011c012400d0012000d0011c00d0011a087d9ff7d9f97f9fb7da0c,
  0xd00108011c012c00d00108005400d0012a0a7e6028220a7fdfb82a0c,
  0x1c001c0000002c000000d0013001300001f87d9ff829f97f9fb829f4,
  0x4280013c01380114001c012c0054001c01360c81600815f4802008020d,
  0xd000d00020014000200020002000200021f67e6027e20a7fdfb7d9f4,
  0x11c011c00d000d0001c0118011c012400d1f6821ff7e5f67f9f67ee0c,
  0x540148001c01440120013442880138012e05832007d205802008020d,
  0x54010800d0012c00d0012800d0011c0109f982a0282a087fe0a7ee0c,
  0x130001c0130002c00000000001c000000d1f67e1ff7e60a7fa0a7edf4,
  0x2000d0002000200020002000d000200021f97da02829f87fdf67edf4,
  0x6c008c001c0114800000d0008c011c00d1f8815fc815f87f214851fd].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line13_0 : Interval book13 0 14 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test13 : Pass book13 := by
  refine ⟨⟨?_,?_⟩,line13_0⟩
  · change Nat.Prime 13
    norm_num
  · decide +kernel

theorem covers13 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 13)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test13.holds h

end SevenMix.Hex

/- Plane table modulo 17. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book17 : Book := ⟨17,3,2,5,[
  0xdc012c00cc00d000d0000000d0005c00d20a835fe821f67ede7829f4,
  0x42d800d042d4014fc000440400d0003400d20a836027e20a7ede782a0c,
  0xd000d0001c0108015400d00150000000720d7da0282a087edf679df4,
  0x16400e4016c016801640160015c0158008e0a832037f60a7e9e283e08,
  0x4000011c00cc00d000d0001c00d0012400d1f6835fe7e1f67ede77da0c,
  0x17001700170017001700170017001700171f17e200821f18020080211,
  0x180017c007800a800b4017800d8017400aa0a7d2037f5f67ea1e83df8,
  0xfc01880174018400fc01840180008c0179f482a037d9fd7ea0f879f8,
  0xa80090018800c800a800c8016000a801660a7f6067d1f680e0f789f8,
  0x160007c00f4011001840164007c01880101fd82a067d9f480de283df8,
  0xd000d00008014fc00000d042d042dc440e0d82a02829f87ee0a79e0c,
  0x178001800180180009801800018017c0111fd7da067da0c80e1e83e08,
  0x15000d0000001080154008800d0001c00d1f6836028220a7ede77d9f4,
  0x16c01040158015c0178007c0164015c01620c82a03829fd7ea0f78a08,
  0x18c018c018c018c018c018c018c018c018df1822007e1f18020080211,
  0x780078017c0160004c00b80178004c0181f67f606831f680e0f87a08,
  0xd0012c005c00d000d000d000bc00cc00020d829fe7da087ee0a79df4,
  0xd0011c012400d000d000d0400800cc001e0d7d9fe7d9f87edf679e0c].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line17_0 : Interval book17 0 18 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test17 : Pass book17 := by
  refine ⟨⟨?_,?_⟩,line17_0⟩
  · change Nat.Prime 17
    norm_num
  · decide +kernel

theorem covers17 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 17)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test17.holds h

end SevenMix.Hex

/- Plane table modulo 19. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book19 : Book := ⟨19,4,3,9,[
  0xd000d0001c001c001c011c011c011c00aa0a7c2017f1fb7e1dd7b206,
  0x20002c001800d0009800d0001800d00191fc7ee087da10805dd7b1fa,
  0x19c002c00200198014001940020001c00d1fb812088420a8061477606,
  0x8c000000d000d0008c01180000008c00d2107edfc7d9fc7e6058a1fa,
  0x20002c001c0198002000d0019c0020016a047ee0882a10805dd85206,
  0xd0009c0130012c000000600040001c001dfb842048120a7e62881606,
  0x30001c00d000cfc00000d0004800d000d1f7829fa829f77e9e2789ff,
  0xd00020007c01a000b00020007c00d00021f67c201811fb7e1dd851fa,
  0x20002000d001a400d000d000d000200035f77da067d9f77ea1e789ff,
  0xd00020002001a800d00008002000d000d1f67de067ddf67e9e2879ff,
  0x40004001c012c0000001c00d001300062107ee0482a047e6058a206,
  0x11c00d0011c001c001c009400d0001c011df082a017edfc7e1ec77606,
  0x104010400d0002c00d0002c00d0019c002df07edfc829fc7e60576206,
  0x10002000240108001001ac0020001000d1f07ee047da047e605761fa,
  0x200020009c0108004000d0009c004401adfb7c204811f67e5d8815fa,
  0x6c00d000dc00d0006c00d00119fb841fc7f1f67e628815fa,
  0xd000cc0130012c0000011c00d00130001df782a06829f781a1e879ff,
  0xd000e4019c002c00d0002c00c400d0002dfb7c1fc7f20a7e5d881606,
  0x4c002c00d000d0004c01900020004c00d1fb7f208841f6805ec775fa,
  0xe0002000d001b000e0002000d000e00021f07da017ee047e214775fa].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line19_0 : Interval book19 0 20 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test19 : Pass book19 := by
  refine ⟨⟨?_,?_⟩,line19_0⟩
  · change Nat.Prime 19
    norm_num
  · decide +kernel

theorem covers19 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 19)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test19.holds h

end SevenMix.Hex

/- Plane table modulo 23. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book23 : Book := ⟨23,2,0,8,[
  0x580058001c01b801200058011c01b4011a0085e007aa007f5f180216,
  0x58012c001c005800580058011c005000020085e0085a007f5f1801ea,
  0x11c006401b401bc001c01180064001c00661780200801ea7f6007c616,
  0x2000800020006801c4009401c0006400d1fb7aa02809fb7da327da03,
  0x1c001c00058005001c400d00020002000a9ea7ee027ee027d9f68ca03,
  0xd000d000d000d0002001300020002000d1ee7ee067edee7e9e2879f3,
  0xcc009c000001cc00d0011c004000d001ca02852057b2077f219851ee,
  0xd0000000d001d400cc01d000d000d001d1fb84a06849fb81a1e879f3,
  0x10011800d001dc001001d80020001000cdec7fa0581dec8121486612,
  0xc001e0001800d0009800d0001800c00001fb7fa0a859fb80a0a8ca03,
  0x200118009c01e4004000cc009c00d001c9fe7b2057b2078121985212,
  0x4000400d3c00000d001dc00cc4000400e147fa0581e147f1ec86612,
  0x4c01e401f001ec004c013000d0004c01ea027ee0a7edea7f9ce82a03,
  0x41d800d041d401fbc000009400d001f400adfb859fe7f9fb7d9ce7da03,
  0x4000400d001cc00d001d800cc0000011e1480a0581dec7f214865ee,
  0xcc009c400bc00000d04004004000d001e5fe85205852077f2197b212,
  0xd001dc001801e8009801e8001801f00131fb80a0a7a9fb7fa0a73a03,
  0x10002c00d001dc001001dc0020001000cdec80a0581e14811ec865ee,
  0x2000d0002000d0002000d000d000d00131fb7ba067b9fb7ea1e789f3,
  0x20002c009c01e4004000cc009c00d001e6027b20585207812197b1ee,
  0x11c0128001c0108011c00d0011c011c00d1fb849fa849fb7e9e2789f3,
  0xd000d0020001ffc00000ac41d041dc00aa167edfe7edfe7d9f673a03,
  0x4c020400c000d0004c000000c0004c00d1fe7ee0a7ee1680a3282a03,
  0x11c012c00680064006400000064001c00661780200802167f6007c5ea].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line23_0 : Interval book23 0 24 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test23 : Pass book23 := by
  refine ⟨⟨?_,?_⟩,line23_0⟩
  · change Nat.Prime 23
    norm_num
  · decide +kernel

theorem covers23 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 23)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test23.holds h

end SevenMix.Hex

/- Plane table modulo 29. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book29 : Book := ⟨29,4,0,13,[
  0x19c000c000c020c000c854401e002080109f58020c8021d801c4801f5,
  0x218021400580058860002100000011c005200876007d6007d23c801f5,
  0x20400380208020c00380108019c0038854e007d60c8760080200711f5,
  0xac01d801dc000000d000a000d00019f2852078660e809f688de8,
  0xa000a000d001e40000004c000001c800d2147ca0783a1980a237d9e8,
  0x1c022000d046d400d000d000d0001c021e197ea06819ec7dde274e10,
  0x22400d0022402240224022400d002240226147d6087b5ec811ec8a215,
  0x20002000200228002000000020002000d1ec7d6087b6147f2148a215,
  0xd040d0015c441c00d0474440d000d000d2197e9fa7ea147dde274df0,
  0x54005400d000cc022c00d0410800d000d206865fa7b1fa7ddd387a10,
  0x600108019c00d0434000d0005400d0002dec7b5fc7d6147e1d885215,
  0xac002000d0020400ac004c00d002040021ec7ca077ca1980a2382a18,
  0x40d8409000d0441400d000d000d0016c474dfa865fa851fa7ddd3789f0,
  0x54010802340060001c01900054023000621485600855ec802008021d,
  0x20002000200228002000d0002000200001f57b208851ed7f22885215,
  0xd0001001dc008001d8002000f8021801c20e7b2078660e7f9f688e18,
  0x130001001e0023801e000d00004000000820e85207865f27fa0a88de8,
  0xd000d00224022402240224022402240225f5852087b1ed812287b215,
  0x54010802400108023c0060005402340209ec8560085614802008021d,
  0xd000ccc748821c8300024400d000ec023a0686606852067ddd3879f0,
  0xe40040021801c001c801c000d001e40021ec83a0783a197fa237da18,
  0xd04498011c011800d00118011c00d0011a147b6047d5ec7e1d87b215,
  0xd00220001c401400d0021c001c00d000d1fa866067b2067ddd378a10,
  0x4100010800d000cc022c00d0005400d000d219819fa7e9ec7de1e74e10,
  0x54006000d000d04348002c0060019c00d1ed7b1fc851f57e21476215,
  0x11c449000d0011800d0011800d0011c0119ed852047b1f57e1ec76215,
  0xd000cc00e882148308023800d0c74002461981a0681a147de1e74df0,
  0x40004000000238020400800130020400d21483a077ca197fa23829e8,
  0xd0002001e001e000a0002000ac00d00019f27b207865f280a0a88e18,
  0x214011c0064860800680218006402121d80200801f57d2008f1f5].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line29_0 : Interval book29 0 30 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test29 : Pass book29 := by
  refine ⟨⟨?_,?_⟩,line29_0⟩
  · change Nat.Prime 29
    norm_num
  · decide +kernel

theorem covers29 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 29)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test29.holds h

end SevenMix.Hex

/- Plane table modulo 31. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book31 : Book := ⟨31,1,1,5,[
  0x200020015c00d0002000cc002000d00021f678e0284df67d9ce829eb,
  0xcc00d00124011800d00130019c00d00002137da0a7d9e37fa327d9eb,
  0x21800d000d0006000d0010800cc0054001de3829fe82a137d9f6739eb,
  0x1300153c000001c00d0019c001c003e0483e0c87a047f5f18f1f2,
  0xd000d80000011800d0011800dc00d000e9fc7da0d79df07f228725fa,
  0xd000940054011c0020001c008400200112047da0d79e10811d8725fa,
  0xcc00d00054006000d0001c021800d0010a0a78dfe84e0a7d9ce7d9eb,
  0x130000000e800d0013000cc013000d000021382a0a829e380a32829eb,
  0xd000d00004001002480130001c01300011fc79df882a107d6417b206,
  0x4c007400d000d0004c01300020004c00d1e77f2087c1f67d5ec905fa,
  0xe8024c00d0010800e0012c00d000e00131e7811f8841f67d614905fa,
  0x224022400940110008400d00094022401020482a0d79df08122872606,
  0x20002000d000d0002000200020016c00cde37da027da137da0a739eb,
  0xd000f4007c010800b0013000ec00d0012e0479df87da107d641851fa,
  0xa80224022400c800a800c8022400a800d20a8120d7c1e7811c98a206,
  0x19c00d000d0011800d0000000cc01240131f684e0a78df67f9f68c9eb,
  0xd0025000d0002c00cc002c003400d00001e27f1fd8120f7d1f18f20e,
  0xf8002c00d000b0016800b0019c00f800d20a7f20d841e77f1c976206,
  0xd000d000d000d0013401080234005400d21e7f1fd7f20f7d1f1711f2,
  0x20001c00d4008c002000d0001c002000fa0479e08829f07d64185206,
  0xbc00d400d0011800d000ec00d000000119f67f20d7c1e77f1c98a1fa,
  0x1c00d0011c00d0001c00d000d000d0001dfc83e0c78a047f5f17120e,
  0x23400d0005400d0013400d000d000d00109fc879fd83dfc7d1c47c5f2,
  0x200018001800d0009800d0001800d00131fc79e087d9f07d6417b1fa,
  0x19c002c00e400e0015c00d000e400d00091fc82a0d79e107f1d872606,
  0x1c001c002000dc000000e4002000b400d1e7812087c20a7d61490606,
  0x19c002c001fc000001c00140000015000d20f8120c8121e7f63c7c5f2,
  0x8025000d0002c00cc000000d000d0002dfc789fd83e047d23c7c60e,
  0x1c00d0013000400248009c00d000400131e77f1f88420a7d5ec90606,
  0xd000d000d000d00120001c001c011c00d20f7f20c811e27f5c47c60e,
  0x7800780020011c011c00b800d00054001df68120d841e7811c9761fa,
  0x130000000d000d002540000013000ec00ce0a84e0a78e0a80a0a8c9eb].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line31_0 : Interval book31 0 32 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test31 : Pass book31 := by
  refine ⟨⟨?_,?_⟩,line31_0⟩
  · change Nat.Prime 31
    norm_num
  · decide +kernel

theorem covers31 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 31)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test31.holds h

end SevenMix.Hex

/- Plane table modulo 89. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book89 : Book := ⟨89,4,0,23,[
  0x58005800000000001c005801300000000200966006e6007a278801b9,
  0xc002c0020000c000c000c002001e00021b9802188025980188801b9,
  0x130006400000000000000000064000000665980200801b97a2009e1b9,
  0x54465000d000d00258002c0258000000cdec6a9fb86a05769478c9e8,
  0x25853d0000000d0025800cc005400d0002daa7b1fb8161a76a3251de8,
  0x19c002c0000010801300000000001300001f28a223955f282a32abddc,
  0xd04b5000d0012c00cc478400d000d0012e1a956026c21a7cdbf82a54,
  0xd000d0001c012c4a40010840080218011e1a6d5ee8f22e7ae8778a40,
  0x20002000d0002000d000d000d000200021d86e6106c6287f21494251,
  0x25c01c00020501400d0001c002000d00021aa8160a7b21a76de7509e8,
  0x2240224018800d00180011c016002240166148c6206c5ec841b0a81d9,
  0x164017c018800d0000001780130017dec8c6206c6147c250a81d9,
  0x4b400260001c00a0001c00a0011c00a0002daa815f6851e676de750a18,
  0x13000d000d0000000000000013000d1b586a12749c47ade2a1dc0,
  0x19c002c00d0006000d0010800d00054011e2e816228a24a7cd6f9ba24,
  0x20008000d04f1400d00020025c0020001e056aa0a869ec76d4279de8,
  0xd0001c0130002c00d00130000000d00001e66d5ee7122e7ae87879c0,
  0xd0002c0054006000d0011c019c00d0010a058ba2292a287ce6e5be24,
  0x16400d00108002c0158018802180164002dec6c5f08c61478160941d9,
  0xd000d000d000d050c800880234001c00d1e6956029421a7cdbf7d9ac,
  0x11c026000a000ac001c002c4b48001c00a2056a9f679a1476d4279e18,
  0x20002c0208010800200020019c002000d2056da168b9d878d566fddc,
  0x17801780130017c00d0017c0000017c0002317b220851b17c2a0941d9,
  0x20001c023401280020013000000020012e0e76223955f27da32abe24,
  0xd000cc011c002c0260002c00d0019c001dd86c5fc6e6287c1b085251,
  0xd000d000d000d0011c0268011c026400d2288c61c8c6287928c5d209,
  0x224022400d001a400d0022400d0022402263c79a1b749b58199796a40,
  0xd0001c00d04b5400cc026c00d000d00155d88c61c8c5d8871745d209,
  0xd000d0011c01a800000000011c0000011a4a815ea761d278dbfaa9dc,
  0x11c001c026bc00002540268019c01d001d22883a2383a557daaf739dc,
  0x11c011c00080244027000d000bc54c000d255869fe79a507ce0a6fdac,
  0x20002c001c00d0002000cc006000d0850e0579a26959ec7edce51de8,
  0xd000200020010800d00020002000d000d1b9762108a1b17f25085251,
  0x2c00200118013001300020013000d1c486a1b749b57e997969c0,
  0xd0011c0150006000d00190001c00d0002db6815ea8a1d278dbf55a24,
  0x18c018c018c018c018c018c018c018c018dd9942006c1d98020080259,
  0x1c002001280140012c002002340131d883a237ca557daaf8ca24,
  0x200020002000d0002000d0002000d00109e67121b6d62e819a665dc0,
  0x400000d00218012c4000011c00d0001c0109b5869ee8ba3c7ade2a1e40,
  0xd0011c011c011800d0001c015000d000d1b18a204761b97c1ec6c251,
  0xd000d0001c0060001c0118001c011c001db68a1f3815d2779925be24,
  0x1c011c00d0006000d0002c00d001500192056d9ea74a2878d566fe24,
  0x30001c019c002c000000000054000000d1d86d9f38ba057796f9b9dc,
  0xd000d0011c4914001c4a04001c001c01921a8f21b6d62e7e9a665e40,
  0x23400d0001c00d050c000d000d000d000725579a0286a507cdf66fdac,
  0x19c00d000d0023800d0002400cc00f8011e1a81626852567ed478ca18,
  0x3000d000d0021c00d0020800cc531c001e146a9fb79a057694773a18,
  0xd0531000d0012c00cc012c00d000d0478e5586a02869b07ce0a6fe54,
  0x20002c01300118002000d00000002001321a7121b6d5d27ea5a65dc0,
  0x19c002c00d000d0014000080020005400d1d2816227624a7cd6f649dc,
  0x11c00d0000001a40000011800d0011c000205929ea749d878eaa6fddc,
  0x54001c0000002c000000d00048019c0001b6761f38162e77a6e5bddc,
  0x224022400d000cc022400d0022400d000d2286e6106c5d8811ec94251,
  0x1c00d0013000d0000000d001300131b5799ee8b9c47ae1ea1dc0,
  0xd00224022401a800d00224022400d00225e68f21b6d5d281a5a65e40,
  0x19c002c002001280140001c00200234001dd87ca2383a5582aaf73a24,
  0x18c018c018c018c018c018c018c018c018e5076600765b08020080259,
  0x19c012c011c00d0001c00d0011c00d0012e4a816168a22e78dbfaaa24,
  0x20002c00d000d0002001080020002000d1c479a1b8b9b581997699c0,
  0x224022400d000cc022400d0022400d000d1b98a210761b1812507b251,
  0xcc00d000e4023800d0011c019c00d000460586a2695a147ee3251e18,
  0xd000d000d000d0021001185208001c00d255799fe799b07cdf66fe54,
  0x2c0130010801300000019c00000002287ca237ca5582aaf8c9dc,
  0x19c002c00200108001c00d0002002080021b6816167622e78dbf559dc,
  0x11c00d0026400d0000000d000d000d0026a318a21c8a23179174a3209,
  0x1c00d0001c4054001c019000d0011c4a0e3c86a1b8b9b57e99769a40,
  0x23401280218012c530000d00234023400d1d88c5e48c5d87928ca3209,
  0x150011c00d0011800d000d000d0011c001e286c6046e5d87c1b07b251,
  0x19c001c01d3c000013001d0011c0268026a0e8a2239560e7d9ceabddc,
  0x1600224022400d00160016402240188011e31852207b1b1842a06c1d9,
  0x11c002c00d000d0001c012c019c011c00d20592a168ba2878eaa6fe24,
  0x11c011c00d000d084c000000070005400ae05959f6799ec76ebe79de8,
  0xdc011c54c80244000000d0011c003400d21a955fe941e67cdbf829ac,
  0x180017c002c0174001c0178002c0174010a146c6108c5ec781606c1d9,
  0x20002c005400d0002000d0019c00d000360574a22929d87cd925bddc,
  0x130013000d0000000d0000000d000021a6d612711d27ae87789c0,
  0x1c00d00080012c01c0012c0274023400fa0595a0a86a1476ebe79e18,
  0x1c00d0011c0060001c001c00d0001c011a286d9f374a057796f64a24,
  0x2000200024012c002000000020002000d1b579a1274a3c7ae1ea1e40,
  0x27400d00234012c008000e4001c0080012e568160a8521a76de7afa18,
  0x21800d00164002c0174002c016401080189b17b1f08523178250581d9,
  0x2c018801740158002c01080180002c0179b1852107b231781b0581d9,
  0x88011c005400d08b8000ac011c00d0000256815f67b1e676de7af9e8,
  0xd000cc019c002c0260001c00d0011c002db1761fc8a1b97c2146c251,
  0x2000200020012c002000d0002000440001e66d6128f1d27ae8787a40,
  0x520000d0001c00d0021000d000d000d00119e6955fe6c1e67cdbf7da54,
  0x20002c0234001c0020001c019c0020001df2762239560e829ceabe24,
  0xcc00d05314021c00d0001c004800d00209aa851fb815e6769ce51e18,
  0x60002c00d000d0006085040020001c00cde6816267b2567ed47739e8,
  0x20002c020400380038002000380020003a006e6189660080200621b9].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line89_0 : Interval book89 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line89_36 : Interval book89 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line89_72 : Interval book89 72 90 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test89 : Pass book89 := by
  refine ⟨⟨?_,?_⟩,(combine (combine line89_0 line89_36) line89_72)⟩
  · change Nat.Prime 89
    norm_num
  · decide +kernel

theorem covers89 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 89)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test89.holds h

end SevenMix.Hex

/- Plane table modulo 97. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book97 : Book := ⟨97,3,1,24,[
  0xd0002c004c019400740060004c00d000c5a1822087e241781d8581c1,
  0x27800d0010800d000d0010c01300095f890620686087e228a81c1,
  0xc800c800d000cc022400f8022400d000d241822207e1a1822a0761c1,
  0xd000d0006000d0013000cc0000011e3287223935ce7ca46abdd0,
  0x11c00d00134ca1c001c001c00d0011c0021bd8ca1691a3484e0a5be48,
  0xd000cc00e8009c024c002c00e8019c0041a17e1f88224178228581c1,
  0x13000d000d3c00000d0010800ccd3c0d3ce467f61e8c2467ad97a5a34,
  0xd000d00130002c0000011c0130461c002df6691f39360a79a826fe48,
  0x400040015000604ac000d00234001c00d2418c2188c21977188ad1f9,
  0xd002240224022400d00224022400d000d1f882a2b739ad809479b9f4,
  0x130013000d000cc013000d0013000d000d1f66b5ea7e23276ed77d9f4,
  0xd000cc0020012c0130013000d000000021ad7da1673a0876df6b5e0c,
  0x19c00d000d0025000d0013000cc48c0558e3279223936327c9baabe30,
  0x19c002c00d0011800d000d000d00130011a087da2b739ad7f9479ba0c,
  0xd000d0011cca14001c0020011c0134001e326f6168d24684d6f82a48,
  0x54013000d0012c00d0ca0400d002400129bd91a028ca3478e6e97e48,
  0x20002000d0024800d0022400d000200021bd73a16919cc84df65bdb8,
  0x130012c000000d0025400d0000000d0001e4d82a1a82a5c7ce826fdb8,
  0xcc00d00000006000d0011c000000d001321c8ca2373a4d7caaf919d0,
  0x1c001c00d0549c00d0021000d0011c0119f69361a6920a7cdbf5fa48,
  0xd0002c00d0469400cc006000d000d00072198c2248c2417a14c9e1f9,
  0x18400f00130010800d000a8000000d000d2417e220821a17e2a08a1c1,
  0x19c002c00d000d0014001080048015000cdba7f61e742467ad975a9cc,
  0x1c01080230027c014c012c444881c051ce4890600905b88020080261,
  0xd000000054021800d00130013000d000d1ad829ea8ca0876e0ab5e0c,
  0x224011000d000cc022400d0010000d000e60890620685f8821d8a81c1,
  0x2000d0028000d0002000d000d000d000ba1974224742418614c621f9,
  0x2c00d000d00130001c0130000000d20a9361a9720a7cdbfa09b8,
  0xd0002c0130011800d00118019c00d000d1f68222b6b5ce7fa6e51e0c,
  0xcc00d0d3cbc00000d0d3c4013000d00109fd91a1e91a307ae9665e34,
  0x130013000d000cc013000d0013000d000d1ad7d9ea8c9f876df6b5df4,
  0xd000d000d000d0011c01100020028000d1d086624905d086188531f9,
  0xd0008c00d000d000000118008c000000d1d0905e8865d0772b49e1f9,
  0x20002000d000d0002000200020002000d1ba732136f6327aa0a5bdb8,
  0xcc00d00284001c00d00030001c00d0001dba8c1eb7f5ba7896a65e34,
  0x13000000118000000d0000001240002466f5fe731ce78e5f9b9b8,
  0x8d0000d0023895148d00010800d0028890ce5c7c5f47c634771c4531d1,
  0x2c00d000d0013000000130000000d1f18d224971f18323cad1d1,
  0x20002000d000cc002000d0002000d000d1ad78a1278a5c80e5a83e58,
  0xd0002c013000d000d000d0019c00cc00021979228972197e1d8b2221,
  0xd000d00288951c954090c48d0802380109f1971f48d1f17714c711d1,
  0x19c002c00cc00d000d0000000d0013000d1e4866288665c7e2c876221,
  0x13000d04614019c0000002c00d00130011da47d9f382a4d799bfa0a48,
  0x6c00dc000000d0000000d000d000d0011a41741e87421977278ad1f9,
  0xd000cc0000012c0020002000d000200131f66b616821ce76ed77da0c,
  0x19c002c00d000d0000001300020000000cdce8722393632839baabdd0,
  0x1500128001c00d0001c00cc001c00d0002dba741eb7f64678a9665dcc,
  0xd002240224022400d00224022400d000d1ad87a12789a480da683da8,
  0x30002c015000d0002000cc019c00d00109fd6ea1e919d07ad6a65dcc,
  0x20001c00d000d0002000000020002000cdce79223935ce83a46abe30,
  0xd000200020024800d00020002000d00225ce6f6167324684d6f7d9b8,
  0x20002000d0012800d0011800d000200021a47c60c7c5cc771c4ad1d1,
  0x2340010001c00604ac800d00004015000d2309061886630772b4621f9,
  0x224022400d0022400d000d000d0022402261e6b612691e280e0f699a8,
  0x800d002340128024800d0024800000001a4865f88661c76228b2221,
  0x24800d000000218024800000034023400d219691f887219762c88a221,
  0xd000cc013001180000000000d000280001a487a03789ad7ba0f969a8,
  0x2c00200118013000d0002000000119cc7c6247c5a47d14c8f1d1,
  0x200020002000d0002000cc002000d00001e473a2373a4d83aaf91a30,
  0x1c012800d000d0001c002c0150001c00cdd06e9eb919fd78997a59cc,
  0x130013000d0012800d000d000d000000021ad82a16739f876e0ab5df4,
  0x1c00d000d0001c00d0001c00cc0284004a306e9eb6e9fd789975aa34,
  0xd0001c011c549400d00118001c00d002124d7da1a829a47cd7e6fe48,
  0x11c012c00540288011c00d00218011c0061f6971f3935f67997e6fdb8,
  0x18002c00d0016c0018010400d0001800620868608905f878160761c1,
  0x20002c00000118002001180000002000d1f173224691f17d23c531d1,
  0xcc00d048c8025000d05584019c00d00131e48ca238ca4d7caaf6ea30,
  0x544b58019c00d0011c00d0015000d0002dba6f5fe8d1ce78e5f64a48,
  0x20002000d000cc002000d0002000d000d1e26b612971e280e0f96a58,
  0xd000cc001c014c011c001c00d0011c01920a8222b6b6328099251e0c,
  0xd094500030012c00d0001c945000d000d25c87a03879ad7ba0f69a58,
  0x218012c011c0288023c0060011c005400d25c7d9f37da4d799bf5f9b8,
  0xd000200020012800d00020002000d00119f16920c731f1772b4711d1,
  0xd000d00020002000200020002000200021ba6f6027323278e5f649b8,
  0x2000d0002000200020002000d000200021bd6ea028c9cc78d9297db8,
  0xd000d04d884e94022c00244d8841404e965c86608865e4762284e221,
  0x4440010881c8027c014c51c4001c0230012e41922006e2418020080261,
  0xd000cc002801300270000000d0013000021e692036b5e27ba5a83da8,
  0xd001300240012c00d00128005400d0ca0e466f6028d23278e5f9ba48,
  0x9458945800d0012c00d000d000d00048001e1e972036b61e7b9a683e58,
  0x224022400d0022400d000d000d0022402260a7e22b6b5ce80a6e51df4,
  0x4d8000d0414855d4022c4e9c00d04d800046199720879219761388a221,
  0xd000cc011c014c011c019000d0001c001e0882a2b8c9ad8094764a0c,
  0x200020002000d0002000d0002000d00021cc6ea138c9bd7a96f829b8,
  0xd0002c00d0469c00cc008800d000d000623086624906307a278531f9,
  0x4498002c01240118001c011c0108012400d1ba8d2136f5ce7a9f65be48,
  0x130000000d0012800d000d000d0005401320a6b5ea8223276ed782a0c,
  0xd0011c005400d000d000d0011c00cc0226198722869219821d84e221,
  0x19c011c00d000cc020800d0011c00d000d1f67e22b6b6327f99251df4,
  0x11c002c00cc00d000d0022400d0005400d21c86628865a48213876221,
  0xd0001c0000012800d00020013000d000d20a6b6167e1ce76ed7829f4,
  0x13001240118000000000000000000d1bd919fe739cc78e6e97db8,
  0x11c011c00d000cc020800d0019c00d000d1f87da2b8c9ad7f947649f4,
  0x130002c000000d0013000d0000000d00002347c6247c65c832b48f1d1,
  0x1504b5000d000d0023c002c0054019c00d1bd6e9fe73a3478d9297e48,
  0x20002c000000d0002000cc019c00d001321c73a238ca4d83aaf6e9d0,
  0x108010801240118012000d044900124011e346ea13739bd7a96f7da48,
  0xec00cc019c000400f4000400d000ec002df8685f890608781608a1c1].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line97_0 : Interval book97 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line97_36 : Interval book97 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line97_72 : Interval book97 72 98 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test97 : Pass book97 := by
  refine ⟨⟨?_,?_⟩,(combine (combine line97_0 line97_36) line97_72)⟩
  · change Nat.Prime 97
    norm_num
  · decide +kernel

theorem covers97 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 97)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test97.holds h

end SevenMix.Hex

/- Plane table modulo 101. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book101 : Book := ⟨101,1,0,46,[
  0xc002c011c000c000c000c001c01e04a163d80224802658014c8023d,
  0x580058001c011c001c0058011c4740011e00996008f600772b48023d,
  0x1c002c0204003800384a1c0038011c003a008f62499600802005323d,
  0x11c011c00cc00d000d0011c00d0003400d24a905f67620e75d83aaa24,
  0xd0011c000800d000d000d0011c00cc011e41929f6839d875eaa60e24,
  0x70010800d00078007c007800d00070011a647c9ff7c9a17c9fb6ea60,
  0xcc00d0001c011800d00118001c00d0011a5077a17799a17d9837da54,
  0xcc00d0009c004c00400020009c00d00075b67120f7c5de75a9656e10,
  0x20002000d0002000d000d000d000200021f567204851f5752dc7b215,
  0xd0002c00d0028800cc008800d000d00021be906128524277d5b699c8,
  0xcc00d00000002c00d0002c003c00d0001da1779fe79a5079dce9ce54,
  0x170017001700170017001700170017001719d7b2008519d8020080265,
  0xd000cc028c0210005c011c00d0021c011a3d8f1e8711f577188ad21d,
  0xd000d000d000d00134010800bc026800d241909ee6fa1477e5a56dc8,
  0xe80090000000d000e800cc012800e8012e4a7c61e8f1de77e4bb49f0,
  0xd0022400d0022400cc022400d000d002262871620695d8821d8a8245,
  0x80001c005400d0008000d0019c0274010a0e906227624a79d3373a24,
  0x20002c00d000cc002000d0019c00d000d1f5712248f23d8614c9e21d,
  0xcc00d000e4008800c4011c00e400d000a5f188a2a929c483d6a56e10,
  0x128007c00ec00d00184012c00ec000000cdf192a1e77a3c77ed292df0,
  0x130000000d0012c00d000d000d002180021c48f6187d63c772b49e21d,
  0x2240224022400d0002800cc022400d00225b088a17799a1829837d9ac,
  0x30012800d000d0013000000130013000ce22685fe6c1e679e738c9ac,
  0x11c016400d00178020801640000018a50716088f6507f2147619d,
  0x2001600178015800d00020017c00200175b0716088f5b0811ec7619d,
  0x4ad800d000d0029000d0002400cc0234013622686029421a79e738ca54,
  0x9800980020028000d00168002000d000d1f26860e6720e7fdfb6e9a0,
  0xd000cc001c01280130012800d002340131f57b22c991f581214b7215,
  0x1c001c00238022c864000d0019c0154001df2906228a24a79d338c9dc,
  0x5400d00104016800d0000000cc000000f9f1929e2889c477ed292e10,
  0x218001c00d000cfc00000d0001c00d000d1f5991fc7b1f5751247b215,
  0x19c001c027400d001c001080080005400d24183a22929d879dce4ce24,
  0xcc00d00000015c00d000e40054003400024a7c5e27122277e4bb4a10,
  0x27800d000cc013000d0024c00d00095f2671ff6860e7ca467eda0,
  0x224022400d000d0002802240224022400ce226c217685e6829f660dac,
  0xd000d052c8001c011c00d0001c001c0296416da0a7c9d875d5660e24,
  0xd000200020014000d00020002000d000d19c7d6047d614751ecb7215,
  0x1c0108019c002c011c00d04b90011c00d1a5761f88a1c57822858245,
  0x23400d0015000600238555c00d0015000adb68a1e79060e779ce4cddc,
  0xd000d000d000d0028800e84508023800d242906127b24277d5b96a38,
  0xf800d000d0029800f8029800cc00f8011e227c62a7124a83d5b5aa10,
  0xd0022400d0022400cc022400d000d00225c58a220761a5822a076245,
  0xd000cc004c00d800740108004c002c00b5a183a0e83a647fe467ee60,
  0x450000d0023800d0028800d000d000d000ee4190a12909ec77e5a56e38,
  0x18800d00268029c01880158011c01600192508f604716507e2287b19d,
  0x4000400d000d05040001854c8001c00ce3c6da0f889f17595b5a9f0,
  0xcc00d00234029000d001344ad000d00045a188a0286a5079e329ce54,
  0xd000000218012c00d00020013000d000d23d712188f1f577278ad21d,
  0x17c01800020017400d00174002001780021c56c2086c23d811d87b19d,
  0xd000d000d000d0011c01185150001c00d22869608715d87816076245,
  0x2000d000d001ac00d0002000cc002001adde6c2176861a7da0a60dac,
  0x23400d0011c011c9840012c00d0023400d24a9060a8a1f275d83aa9dc,
  0x44c0015000cc00d000d0006000d0005400d1b6905f68a20e75d83559dc,
  0x1c00d000d0011800d0011800cc001c0119de94217685e67d9f660e54,
  0x4b980108011c002c023c00d0001c019c00d1d8695f871628781608a245,
  0x164011c000000d001640188000001640209c5942089423d7f1d88519d,
  0x19c002c00d000cc014000d0002000d000d1c47d6248f63c862785321d,
  0x200020002000d0002000cc002000d00035a177a02869b079dce9cdac,
  0xbc00bc00d000d0014000f40020001c00cdde7c62a8f24a83d5ba59f0,
  0x17801740130017c0000017c0234017c0119b08f5fc715b07e2288519d,
  0xd0010800d0028800cc002000d000d00072416fa1290a1477da656dc8,
  0x20004c00d0028000d000d0007400200195a17ca0e8399c7fdba7eda0,
  0x2000d0002000d0002000d000d000d00131c5762208a1a57e2a08a245,
  0x1000d000d000980010009800cc00100021c46da0f779f17595ba5a10,
  0x15c5590001c001c578000d04308011c00d1be905ee7b1be77d5b69a38,
  0x544d1000a000ac00d0002c00d0019c00a1b6761e7905f277a324ce24,
  0xd000d000d000d0002001300020002000d1d871620696287e228a8245,
  0x1c001c00d000cfc00000d0021800d000d2647d5fc7d5ec751ec49215,
  0xd000d00234012c960000d00234011c012e4192a0a7ca2875eaa60ddc,
  0x1c011800d000d049c0001c0124001c00ce22942176861a82a0a60e54,
  0xd001080088009400900118008800d00085f2991ff685f27c9ba7ee60,
  0x4c0074002000d0004c00cc002000440021b67c61e711de77e4b4ba10,
  0x19c00800154022c8d80001c01c0023800d2417ca2292a2879e324cddc,
  0xd0002c0124011800d0001c019c00d000d2147d62c7d59c7f12485215,
  0x56c000d00004001000d0002c00cc56c00011f16d9e288a3c77d2e92df0,
  0xd000d001500060023800ac023401505556286d9e783a4177933739dc,
  0x19c002c00d0011c00d000d000d00124001df58522c671f57f21449215,
  0xf000f000d000cc000000a8000000d000d19c7c9ff839a17c9fb919a0,
  0x1400d000d0002c00d0001c00cc0000002dde685fe941e679e7373a54,
  0x11c00d00160029c017c019001880268015a3d94204941c57e1ec8a19d,
  0x2340158017c01880130011801780130017e3d6c1fc6c1c57e2148a19d,
  0x20002000d000d0002000080020002000cdde686026c21a79e73739ac,
  0xcc00d0002001ac00d001ac002000d00021b077a17869a17d983829ac,
  0xd000cc021c0210027c011800d0028c011e3c8f5e87d5c4772b46221d,
  0x200018001800d0009800200018002000cdf16da1e779c477d2e92e10,
  0x20006c001c00d0002000cc00dc00d00279f177a2a92a3c83e9656df0,
  0xd0001c011c010800d00108011c00d000d1f58f2247123d7a14c6221d,
  0xd04cd0019c00a000d000a0005400a0002dd86d9e77ca41779338ca24,
  0x515800d0001c00d0011c00d000d000d00119a58a208761c5781d858245,
  0xcc00d056c8004000d0009c56c80040002db67c5e28f22277e4b4b9f0,
  0x43004250011c001c430000d0016c001c00d2416f9ee6f9ec77da656e38,
  0x11c001c00d0010800d000d000d0011c010a3c7d6248f5c47a1885321d,
  0x18c018c018c018c018c018c018c018c018d9d852007b19d8020080265,
  0x1300128013000d0000000cc004800d00001a1889fe799b079e329cdac,
  0xdc00d0026800d002a000d000d000d0010a42905ee851be77d5b969c8,
  0xd000cc023401280254013000d0001c0129ec7d62c7d664812dc85215,
  0x54c0009c001c00d054c000cc004000d0004db68f20f7c6227596a56df0,
  0x1240108001c00d049c800cc001c00d0001e5088a17869a18298382a54,
  0x1800cc002c00d4001800d400d00018010a0e6860e9920e7fdfb91a60,
  0xd00060005400d000d000d044c800cc0062416d9f683a2875d5660ddc,
  0x1c00d0001c001c011c029400d052c000d1b69060a761f275d8355a24,
  0x11c00644748011c001c011c0064001c006665802008023d77200ad23d].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line101_0 : Interval book101 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line101_36 : Interval book101 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line101_72 : Interval book101 72 102 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test101 : Pass book101 := by
  refine ⟨⟨?_,?_⟩,(combine (combine line101_0 line101_36) line101_72)⟩
  · change Nat.Prime 101
    norm_num
  · decide +kernel

theorem covers101 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 101)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test101.holds h

end SevenMix.Hex

/- Plane table modulo 107. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book107 : Book := ⟨107,3,0,40,[
  0x1c00580058010800580108005000540062009ae008fa007653d801c2,
  0x22c4d100058005801200060001c02a40052009ae0070a007653d8023e,
  0x6800640054010800640060001c0064010a6b802008023e766004f5c2,
  0x15048d800d000cc001c00d0001c00d000d21498a116ce28791607764e,
  0x1c48d000d000cc001c00d0015000d000d262852118a1b3791dd5824e,
  0xd000d000000288000000d000480284001e1b991f4672127c63c6d59e,
  0x20002000d000d0002001080020002000cddb712248f1ae7c54c6d5c2,
  0xd000600000011800d00118000000d0011a5f809ea769bf779baaf9c7,
  0xe8012c00cc00d000d0011c00d0001c00d20f98a1294a0f7896a969b7,
  0x1c00d000d0011800d0011800cc001c011dbf949f6709bf7997e73a57,
  0xac00000020001c00ac0128002000ac0045b37b220762627e68c9564e,
  0xd0002c0020010800d00060002000d00061bf80a2676a5f7c956649c7,
  0x2240224022499940224011c022400700226288ae286b9d88667d4e212,
  0x2ac02a80230012c4148012c00d00234011a28989f96ce14781749564e,
  0x11c011c00000234000000d0013040000001db991fc851fe746dc95612,
  0x200020002000d0002000cc002000d00021ae6fe0a6fe3e799cea0a57,
  0xd0002c00d0012c00cc013000d00034012dd87ce2c8999c806cd9422a,
  0x2c00d000d001304204019c000000d1bf89a227fa5f7a9426e9c7,
  0x11c002c4b88005c001c5604019c000000622894a198ae28761389f5ee,
  0xd000d0001c012c0000012c001c013000025f7fa16899bf77a46af9c7,
  0x130011c4008012c00000000011c000000d26476dfc7fa1474655b7212,
  0x1c00d00130012c0000000000d0001c012dfe97e166fe2677abe919c7,
  0x20002c00d044d400d0001c00d00020011e1476e2c7fa64845157b212,
  0x11c00d001240118011c011800d0001c00d19c86df47b99c7c5b571262,
  0x200020002000d0002000cc002000d00021bf70a1a949bf82a32a0a57,
  0x22400d0022400d0022400d000d000d002262676229671f384205b722a,
  0x20002c00d0010800d0006000d000200062026fe2697dda7c992559c7,
  0xd000d002440060013000d0019c015000fa0f94a1e98a0f7b9a6a59b7,
  0xd0000002b000d000d000d0000000cc004a1b6720c992127c5c46d59e,
  0x20002000ac001c00a0002400ac00200129ec6ce20989d87e655a324e,
  0xd000d000d000d0022402240224022400d1d889a297cd9c842dc8162a,
  0x20002c00d000d000200268001c002000d1fe6fe2697e2683a6e559c7,
  0x19c002c002000d0014000d0002000d00265db7b22c9920284614455ee,
  0x2b40228013000d0000000000119da97e0e6fe0276aaa9b9c7,
  0x200020002000d0002000d0002000d00021db672047b1fe7452495612,
  0xcc00d000d0003000d002b000d19c86e0c84a647c5b57119e,
  0xcc00d0001c001c00d0011c001c00d0011a52711f1711db771b55323e,
  0x2c013000d0011800d000d000d0013000219e85211761b3791dda81b2,
  0xd0012c001c00d000d000d000ec00cc011e6283e1283e5278a5a5a9b7,
  0x2c002c0020021c002c00d00020011c00219c80a1176e14751ec455ee,
  0x130002c0130013000000000001c0000538dd88ae28949d88667db21ee,
  0x20002000d000d0002000200020002000cdc26fe1a6fe5282a828ca57,
  0xd000d000d000d0011c012c0054001c00d26489a017ce28751b0b362a,
  0x8012c0124011800d00118023400d000819e8a1f97b1b378255a31b2,
  0x12800d000d0001c00d0001c00cc001c002dc46b9f176e3c772b46d5c2,
  0x22402240088999c0224022402240224011e2b8a228761ae865389f612,
  0x13000d0012c00d0012c00d00060012e6476e04809ec74655b71ee,
  0x2340130002800d000d0001c00d0023400d20f679ee6ba0f78a96969b7,
  0xd0002c0008012c00cc012c00d000d00131f37622c6722680650b362a,
  0xd0002c00d002b800cc006000d000d0001e2889a297ce647c1248162a,
  0xd000d000d000d0014000000020013000d1da8a229671f37c205b71d6,
  0xd000d000d000d0022402240224022400d2287ce2c7699c806cd6c1d6,
  0x20002c00d000d000200264019c002000d1ec76e2c80a6484515851ee,
  0xcc00d0001c001c00d0002c012800d0001dae711f18f1db771b5ad1c2,
  0xd000cc022400600224022400d002240021b38a21c7b19e84560775b2,
  0x20002000d0012c00d000d000d000200021b37621c7b262846a07764e,
  0x200020002000d0002000cc002000d00109c476e246ba3c7c5b5531c2,
  0x20002c011c021c00200020002c002000d20267211851db751157b1ee,
  0x11c000001304854001c00d00000001c00d1da99201761f3752cd941d6,
  0x20002c00205694002000d00020002000d1da76229991f384205491d6,
  0x2000d0013000d0002000d000d000d000022876a297cd9c7c2dc815d6,
  0x22400d0022400d0022400d000d000d00225f38a22c671da805b0b35d6,
  0x19c00d001500060025400e400d0024400d25283e1e83e627ba96699b7,
  0x10800d0019c002c0108002c00d00108002d9c76dfc80a1474655491ee,
  0x1c011800000130013053840130013000022b7622876252866c89f5ee,
  0x1c00d000d0001c00d0011800cc001c011dc4949f176dc47714c6d63e,
  0x20000002bc00c0002000d0000000d002be146ce20679d87e6555d1b2,
  0x1c485c013000d0011c013000d26476a017cdd875250b35d6,
  0x20002000d000d0002000200020002000cdbf6ba0a8f9bf79a8273a57,
  0x19c01280000005c01200060011c4b80560e528a2198a22b7627d4e1ee,
  0xd000d00020011c002c011c0020002c00219c7fa1176dec7521445612,
  0xd00130023400d000d000d002340028001d9e83dee83dae78a5aa59b7,
  0xd000cc022400600224002000d002240226286ce1c679ec845dd581b2,
  0x19c002c00e400d04bc800cc019c00d054963c76e2494a3c7c5b5ad23e,
  0x3000d0028402880000001c00d0000000d26486df48499c7c5b58f19e,
  0xd001080060012c00d0012c000000d0012ddb992047b202746dc955ee,
  0xd000d0011c499c011c0000011c012c011a2697df26fdfe76aaa649c7,
  0xd0002c0020401400d0011c002000d0001ddb8522c991fe845ec45612,
  0x22801300118000002b400d25f76a0e809bf76a6eaa9c7,
  0x20002c0020569c002000d00020002000d1d876a297ce6484124815d6,
  0xd002c00234012c4140011802ac0230012e628a1f9851b3782555d24e,
  0xd00108024400d000d000d0401000cc00621b9920c991ee7c63c6d662,
  0xd000d002240060002000d00224002002260f6ba1e67a0f849a65a9b7,
  0x11c00d0012c49940000011800d0011c00025f899f27f9bf76992aa9c7,
  0xd0002c00d002b800cc001c00d000d00062268a229991f37c2054922a,
  0xcc00d00124011800d0001c019c00d00021bf8fa1a6b9bf7da325fa57,
  0x4018010800cc00d000d0006000d0024400d26486e0c7ba647c5b58f262,
  0x2000d0002c011c0020002000d00020011dfe672117b1db7511585212,
  0x6000d0011800d0011800d00000011a0297dea6fdda77abe6e9c7,
  0x20002000d000d0002000200020002000d19c76e047f9ec7465549212,
  0x200020002002c4002000d0002000200001da6fe2297e0285a46509c7,
  0x2c00dc931c001c0020001c0000012e286ba198add8762c89f612,
  0x200020002002c4002000000020002000d1bf76a2280a5f85942919c7,
  0x5400d0001c00d0011c00d000d000d0012e26992018a1f3752cd6c22a,
  0xcc00d0001c011800d0011c001c00d0011a526fdf66fdc2799ce5fa57,
  0xd000d00108002c001c002c0108019c002ddb671fc8520274524955ee,
  0x234012c00d0012800d0008000340124011a28679f96cdec7828c955b2,
  0x1c002c00009314001c012c000000bc0021ae8a2197622b7627db2212,
  0x1c001c002000d0014000d0002000d00269bf7fa2689a5f839569b9c7,
  0xd002bc000002bc002002bc00d1b3852207619e7e574955b2,
  0x19c00d000d0011800d0002000cc0124001e3e6fe1a6fdae7d97e8ca57,
  0x22400d0002000600224022400d0022400d1ae83e1e83d9e8496a699b7,
  0x19c002c000000d0025400d0000000d0420e266fe2297dfe7a9ba509c7,
  0x19c002c00d000d04bc0549c019c00f800cddb8f2248f2527c6b46d63e,
  0xd000d0001c0118011c00d0011c0124011a1b671f4671ee7c5c46d662,
  0xd000200020012c00d00020002000d000d1d86ce1c989ec845dda824e,
  0xd001300130011800d00020002c00d000d21467a116cdd8792a0775b2,
  0x1c52d002a40064001c0068022c006400626b80200801c2766004f63e].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line107_0 : Interval book107 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line107_36 : Interval book107 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line107_72 : Interval book107 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test107 : Pass book107 := by
  refine ⟨⟨?_,?_⟩,(combine (combine line107_0 line107_36) line107_72)⟩
  · change Nat.Prime 107
    norm_num
  · decide +kernel

theorem covers107 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 107)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test107.holds h

end SevenMix.Hex

/- Plane table modulo 131. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book131 : Book := ⟨131,1,1,16,[
  0xd00224004c019400740224004c00d000c583842107c17e805b081582,
  0x5400e000d0010800d000d000900054009610a0a0160e107c1b08167e,
  0x98009800d000cc0020008c002000d000d1f060e10a09f0806059427e,
  0x1c010800d0026000d0026000d0011c011a1e61dee75e1e728f269a1f,
  0x2000d0026000d0002000d000d000d0011dfc78a3992e6883110a960e,
  0x2340108835402c8944000d04c500244026a479ba02919d774942a09af,
  0x23400d000d0000000d0000000cc0000001e329de0a61e3280a0a8c97f,
  0x13000d00000012c0000012c00d001300131f088e3891998846f5a81fa,
  0x2000d0002001ac0020002000d000200119e261e1275de2728f296a1f,
  0xd0011c001c00d000d000d0001c00cc011e6e75219841ab751654e242,
  0xd000d000d000d00000011c0020026000d1e27f2399a24b832a54420e,
  0xd001300020012800d00130002000d00061ba842316622378255c6206,
  0xd0000001300000012800d0000000d192841e18b1ab7627db71be,
  0x4dc0012c00d0479c00d000d000d04dc0011e827ddfa7de32729e23c9cf,
  0x11c001c0234012c013000d0000002340226467c2316622388255c61fa,
  0xd049900248024800d00130499000d0001e606adf48ca54766a59e25e,
  0x19c000000d0006000d000d000d0001c0002327de367de8281b0e879cf,
  0x20004c00d000cc002000d0007400d0006d837c2107c282806508167e,
  0x20002000cc00d000d0002000d0002000d1d46ae28649f07867d491be,
  0xd000d000d000d0011c4ac4023401d400d1fca09f99cdfc791747758e,
  0x440000d0019c002c4400013000d0019c001dab681f4951ce76588a95a2,
  0x130012c000000d0013000d0000002cc001e686ea1188df0722a0bd606,
  0xd000cc002001ac0020002000d000200131f75fa06739f772b0e789cf,
  0xd002d400d002d000cc47c400d000d0884e049ce1ca0a047e5dda318e,
  0x19c002c011c011801200020011c012400d232682216b1ab7a13d8f25e,
  0x18022400d0016c0018010400d0001802261060e105f9f0806056c182,
  0xd000d001240118022c00d0001c0124011a109b9e16add4761249f642,
  0x108012800d000d00108001c0218010800cd878c9fe8ca777d9f67397f,
  0x200130001c0254002000d0001c002000d20478a3992d987d2f0a960e,
  0x130013001300000000000d0021801240132606ae0c739ac766a59e1a2,
  0x19c00d0001c00d0012000d000d000d000021e812399a24b7d2a5441f2,
  0xd000d000000130001c00d000000000012a10649e16ae2c762dc9f5be,
  0x15002d802a4010bc000001c01500150011a73751ec7520a7259c3b606,
  0x1c0000019c002c001c00d05d08001c01319275de691dba76a0ab99af,
  0xd0002c020800d000d000d0019c00cc0249f06ae2c9ba2c86565b2242,
  0x124002c02dc00d044c00224001c44c000d23298221951ab8613d7125e,
  0xcc00d00000000000d0001c023400d00002778ca0a8c98780a328297f,
  0x130011802240060000000d00224000000d24b7f2306621e8863cc75f2,
  0x23400d001d400d0023c00d000d000d04ace827f1f97f273791dd5d18e,
  0x1c011c005402e002c49e9c02409e9c010a73752148b1f67259c3b5fa,
  0x224022400d0010800d0022400d002240109ba91e2675d928691a7d9af,
  0xd0013000d0021000cc000000d000d0012e6878a2192dfc7423cc760e,
  0x4c58012c024402c8944802680234835c00d26e91e0275e4674a82509af,
  0x130012c00d000d0000001180130000000d19291dfe75dba74a82af9af,
  0x1c0234012c02540224011c023400d1f091a3188d9888318955fa,
  0xd000d0002001ac002001180020002000218778a12789d772a5a3ca1f,
  0xd002240224010800d00108022400d00226476ea26649d7869f6469af,
  0xd000d000d000d0023c02945310013400d1fc9ce1c5fa047e5dd5d272,
  0x5d000000001c002c001c0130001c019c00d1d7649e66ea4776ae6829af,
  0xd0002c001c00d000d000d0001c00cc0021ab8b2287c26e786dc9f642,
  0xd000d001500108002000d0012400200226106ae2c64a2c865654e1be,
  0xd000cc002001ac0020013000d0002000217e7de067ddce729e2c39cf,
  0x224022402240224022400d00224022402262384238661ba84560bd606,
  0x2000d0002c00d0002000d000d000d00119f661e1661df67a9929ba6f,
  0x2000d000204f9c0020006000d000200001d76ea2e64a478097e509af,
  0xd0026400d0000000d000d000d000626887a2192e04741c4c75f2,
  0x20002c00d000cc002000d0019c00d000d1f773a365f9f77ea1e3c9cf,
  0x20013000d000d0002001180020002000d1d778a36789877bb0e69a1f,
  0x13000d0c9c89ddc000001d000d0013001361091a3188e68780e8955fa,
  0x4998499800d0024800d0001c00d002480131ab981f49523276678a965e,
  0x19c002c00cc00d000d0024800d0020800d1ab7c22c8b26e866c859642,
  0xb000b00054010800d000a8005400d000d28284201841837c2056c27e,
  0x19c002c000000d0001c00d0000000d002e64791a269b9d7799f6b99af,
  0x20002000d000d0002000200020002000d1ab6820c6b23276588a965e,
  0xd002e800d002d000cc884400d000d047ce738121c812827e68c7758e,
  0x130012c001c00d0001c00cc000000d0011a7773a0a739877fa327d97f,
  0x124013000200000013002240020013000d1d787a368798784b0e96a1f,
  0xd0002c00d0012c00cc013000d000d001321e7f2396624b832a5bc1f2,
  0x20013000d0010800d0006000d000200132106ea3188d987831895606,
  0xd000d000d000d0011c01180020002c00d1877da167d9877aa6e64a6f,
  0x15002e00150010bc0000118015002a4001dd49cdec829d4724ed67206,
  0x218013001240118027001300130013000d1ab9820c6b1ce76678a95a2,
  0xd000d000204f9400200000002000200061ba75e2e91d92809425f9af,
  0xd000d00130012c0000013001300000012e237c23866246846a0bd5fa,
  0xd000d09408489c023c026802180268984e6e75e1a91e4676a0a469af,
  0x224022402ec021c00d0022400d002240225ce982216b1ab8613d8f1a2,
  0x2c00d000d0001c02e4019c000000d24691e2675e6e79ae67d9af,
  0x2000d000d0002000d0002000cc002000218773a0273a777da0a7397f,
  0x1c00d001240118022c011800d0012400d26e841e1751ab7627d49242,
  0x1c006000cc00d000d0011c00d0001c00d1d49ba196ae107513859642,
  0x58d80150019c02e002f000d00054005400d1fc5f9f99ce047928c77672,
  0x531800d0013400d0011c00d000d000d00296737f21c8117e7e57477672,
  0x12c00d000d0001c01180130001c00cdce9de0a61dce7f9f68c97f,
  0x11c012802f4da1400d0974400d0001c0132469a21184223722f5581fa,
  0x224011800000150022400d00130022400d1fc92e30879988871d8f1f2,
  0x200020002000d0002000d0002000d00021a06ae0c8c9ac766a56225e,
  0xd0419000d0021c00cc011c00d000d0011d87829ea829877a99264a6f,
  0x20013001300000002000d00124002002261e75e3661e1e84a5ac3a1f,
  0xd000d000d000d0001c0000019c001c00d20487a3992e687d110a95f2,
  0xcc00d00020002000d00020002000d00021ce61e029ddce7d9ce8297f,
  0x12400d0002000540140022400d0015000d1ab8422c8b19286538595be,
  0xd000cc00e80094010c011800e801300086105fa0160df07c25081582,
  0x8ec00244022c02f8001c011c01508ec0026a2c9cdec7d9d4724ed991fa,
  0xd000d0019c002c5a00001c4408019c0131a06adf473a54766a5621a2,
  0x22400d0022400d0022400d000d000d001320492e30789988871d7120e,
  0x224011800200000022400d00020022400d18782a168298785a6e9ba6f,
  0x52585c5001344b140238011c023402884b162c9ce1482a2c724ed99206,
  0xd0012c4dc8479400d0011c4dc800d000d1f7a09fa8c9f7728f2789cf,
  0xd0002c00d0012c00cc013000d000d00131fc87a3992d98832f0a95f2,
  0xd0002c0054006000d00130019c00d0010a4675e2e91e6e7fabe5f9af,
  0xd00108011c026000d00118001c00d0026187879ee879d7729a63ca1f,
  0xd000d000d000d0027000600000026400d21e9a2218124b7431d711f2,
  0xd0002c00d0021000cc012c00d000d00001e29a2217f24b7431d8f20e,
  0x11c002c01240118001c00d0019c011c0021a08ca216adac7a23c4f65e,
  0x15002448ec802f8012002688ec8022c011e738b1ec751f6726643b5fa,
  0x2000d000205e540020002000d0002049cdce68221951ab7a13d711a2,
  0xd000d001309dd4001c01340130c9c001d246842319a223782553a1fa,
  0x19c002c00d000cc014000d0002000d000d1ce7de367dd7e7e8f2879cf,
  0x130012c000000d0000000d0013000d0011a47649fe6e9d774abea09af,
  0x20011800d000d0002001080124002000d1f06ea3188e68880e895606,
  0x12c02cc00d00130001c0130000000d1ba9a2117c223722f5a8206,
  0xd00020002000d000d000d0002000cc0021ab752287c192785249f5be,
  0x2000d0002001300020002000d0002000d1d464a196adf0752c8595be,
  0x240011c9e9402d802c40108001c00549e95d49ce147da2c724ed671fa,
  0xd00128001cda1c00d00130011c02f4974e6891a1188e1072160bd5fa,
  0xd000d000d000d0022401300224022400d24b81230661e2885c4c760e,
  0x19c002c00d0006000d0010800d000540131d791a2e9ba477f97eaf9af,
  0x2180128010800d0001c00cc010800d0001e3261dfe9de327d9ce7d97f,
  0x23452500288571402384b1c52500134011e738b2148b20a726643b606,
  0xd000d000205e5c002049c4002000200021a073a216ae547a1c44f5a2,
  0x1c002c00cc00d000d0002000d0001c00d22c6ae289b9f07867db7242,
  0xd00000001c006000d00000019c00d000d1f78ca36a09f781a1ec39cf,
  0x1c011844c800d044c800d0012402dc0226608ca216ae54861c44f65e,
  0xd002240224021c00d00224022402ec02266073a216adac8623c4f5a2,
  0x224022402240224022402240224022400d21088e386e998846f558206,
  0x21800d002684894011c984400d094000269d79ba1a91a477691a829af,
  0x540060005402d802f000d058d0019c00d17e7f1f981273791dda3272,
  0x124002c002000d0010800d0002000d00109ba7c2319a223882553a206,
  0xd000d000200130002000d000200020002192752197c1ab75165b21be,
  0x200130002000d0002000d0002000d00119e275e3661de27b9a6c3a1f,
  0x1c013000200130001c00d00020001c00d1e2812396624b7d2a5bc20e,
  0xec00cc0130007800ec007800d000ec01197e842017c1837c20594182].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line131_0 : Interval book131 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line131_36 : Interval book131 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line131_72 : Interval book131 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line131_108 : Interval book131 108 132 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test131 : Pass book131 := by
  refine ⟨⟨?_,?_⟩,(combine (combine (combine line131_0 line131_36) line131_72) line131_108)⟩
  · change Nat.Prime 131
    norm_num
  · decide +kernel

theorem covers131 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 131)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test131.holds h

end SevenMix.Hex

/- Plane table modulo 137. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book137 : Book := ⟨137,3,2,26,[
  0xd800400218013002040130019c02040021a891a236ea2573aafbe9f4,
  0x130002c02f400640000011000200068001dba89632961ba88eafbea0c,
  0x2240224020001fc02240224022402fc00ba2591a326e9a888d06abdf4,
  0xd00108019c002c00d0011c005400d0002d7e755fe821f670e5f37a0c,
  0x11c002c00d0001c00d0474400d0011c011dd582a3aa0a0884e0a33e0c,
  0xd000d00020002000200020002000200021a468610865bc73124a81c1,
  0x11c00d0011c00d0030000d000d000d0019275919fa6ea6c7ae1e65d80,
  0xd000d000d000d003040190011c011c00d2469d5fa9b1ba7ad9787980,
  0xd002b8013800d000d000d052c800cc030a419c21478241730fc99239,
  0xd000d00234d19401cc0060011c01d002265c8662c6864488250c11c1,
  0xd000d001300108013000d0000060dc011e41641ec882417330499239,
  0x1c4490011c00d0001c00d0011c00d0012e82756028220a70e5fc8a0c,
  0x11c00d0012401185100011800d0012400d2255f9f65f9e07cdce6fe84,
  0x1c011c00d04a1400d000d000d0011c4a16446ea2b82995768f764a30,
  0x224022402fc01f802240110022401f4022646896326a1ba88eaf419f4,
  0x20002000200020002000200020002000d1d55fa02829f870cde97df4,
  0xd000d000d000d0025800200258024800d241652189b21977278ad261,
  0x200020002001ac002000200020002000d1bc68620865a4750fc941c1,
  0x1500060015000d0584800d0030c00d00209a1911e097219751b03f1c1,
  0x20002c011c020c002000d0001c002000d219652249b2418614c9e261,
  0x5518551800d0002c00d000d000d0019c002d956e9ea82a4472d42b5e30,
  0x20002c00d000d000200020019c02dc00ce0a64223a15f67ca46abe6c,
  0x4000408488024401c80268000001c8011e5891a2391a2573aaf41a0c,
  0x1c00d000d0011800d0001c00cc001c011a85789fa789a874de247e5c,
  0x20002000d000d0002000200020002000cda16a2147e1c9722dc4e221,
  0x30c006000d000d0584002080150015000d244685e08665c750fc6c1c1,
  0x1c5790440800d0001c00cc015000d0011a1ea16066a21e74d1f87a5c,
  0xd05cd000d0011800cc011c00d000d0011a756e9fa6e9947ade265e80,
  0x1c02ec00d0000000cc021800d000027082a2382a857caaf6e994,
  0x5400600150471c029c00600218013400d1a1971f09121973160491c1,
  0xd05510019c002c00d0002c551000d000d1ba655ea9120a72ed750a30,
  0x20002c00d000d0002001300130002000ce087263868658852dcb2221,
  0x20002c00d000d000200020019c002000cdf86862c725a8760e899221,
  0xcc00d00020011800d0011c002000d00119c97e2386a1a17b2c849221,
  0x52c002b800cc00d000d0030800d0013800d27090614905e0732643f239,
  0x200130013000d0002000d0013000d0011a196f234691a17c2dc581c1,
  0x1c011800cc00d000d0529c00d0001c00d24188234642418519c3f239,
  0xd000200020014000d00020002000d000d1956ea167d9bc72d42b5dd0,
  0x540108001c0128028801354fc85800012da89a6009a6588020080289,
  0xd0021400d0021c00cc011800d000d0011e6c905e886594772b462261,
  0xd000d0001c006002fc00d0001c01500001e090634906707b30467239,
  0x19c001001e0013001e0002000fc02180132466a223895ba73afaabdf4,
  0xd000d0011c012c0000001c90080130011e82755fe7e1f670e5fc89f4,
  0xd000cc0218012c0000012c00d00000011a46655ea6f20a72ed7af9d0,
  0xd000cc022401cc0310001c00d0001c0226469122b655f689a6e3de30,
  0x130002c00d0030000d0ca8400d00130000244866346865c842a0b71c1,
  0x2000d0002000200020002000d000200021a1692106f219732a0491c1,
  0x11c52d000d000d0001c012c001c011c00d1d5a0a0282a0870f2297e0c,
  0xd000d000d000d0001c001c011c013400d2199b224652417a14c62261,
  0x20002000d000cc002000d0002000d000d1bc6ea2b7d995768f79b9d0,
  0x19c002c02dc00d0000000cc002000d000219082a237da857caaf91a6c,
  0xcc00d0001c012400d00118001c00d0001de2a15fa6a1e274d1f78a5c,
  0xd000d0d3c8dc1c024800d00000001c974e198323ca12197d1c4cb1f9,
  0x1504bd000d000d0001c0118001c440000ce8587a06879a874e1e47e5c,
  0x2000d000d001ac00d0002000cc00200109c96a2287e1a17531867221,
  0xd00000001c00d000d000d0000000cc001d7c865f4865f47123ccb1f9,
  0x218006001344714029c00d00054015000625c685f08664473124581c1,
  0x130012800d000d04c0001080314005400ce8578a0687a5874de247da4,
  0xd0011c011c011c00d00224012400d000d1bc91a2b82995898f7649d0,
  0x130002c002000d0013000cc002000d00131c982238961a1852c8b7221,
  0x15000d001500063c000012c00d0001c00d225a0a0aa09e07ce326fe84,
  0x19c002c002000d0014000cc002000d00021a17e22c6a1c9762643a221,
  0xd0001cdc140248974400d0d3c000d20c8663c866847d32c711f9,
  0x318002c0054010802c50d1c019d0d1c00d1d596a2a96a5c7aed265e58,
  0x3140108005400d04c0800cc013000d00109e2a16069621e74d1f789a4,
  0x20002000d000d0002000200020002000d1d569a2a969a47ad2e65da8,
  0x11c000000cc00d000d0022c00d001d000d225a09f65fa207ce326fd7c,
  0xd0011c011c4a1c00d04a1c001c00d000d1ba9122b6560a769923de30,
  0x234012801300244025400d00000026400d1ba9d6069b2467ad9778980,
  0x20002000200020002000d00020002000217e756027e20a70e5f379f4,
  0xd000d002089fdc0020001c011c00200269f67563a7e28284ccf7d9f4,
  0x130013000d000d0000001180020013000d1bc86634685a47c160b71c1,
  0xcc00d00020001c00d0012c002000d00021907da2382a8583aaf6ea6c,
  0xcc00d00020012800d00130002000d00021a18222c961c98a264c6221,
  0x11c00d0013400d0012000d000d000d0001e6c86624905947a18853261,
  0x130013000d000cc013000d0001c00d000d19591a167da4472ebeb5e30,
  0x1c013000d000cc013000d0013000d000d24665616911f672ed7afa30,
  0xd0002c001c00d000d000d0001c00cc5296209063490590850fc67239,
  0x20002c00d0011800d0002000d00020011a196922c6f1a1783046c1c1,
  0x8918001c010800d0001c00cc001c00d0011a58725d8686087519c3a221,
  0x12802640244013000d00234013000d2756ea0691a6c7ade265d80,
  0x12400d0011c0108011c022400d0028000d1f48663c8657c830d4711f9,
  0xd000d0001c0063c00000d001500150012e828960a782827cdbf8ca84,
  0xd000d000d000d0604001080054604000d27591a06919947ae1e65e80,
  0x1c00d00150006002fc000000d0001c00d241782349c2417b19cc1239,
  0xd000d001240118418000d0011c012401197e895f67817e7cdbf73a84,
  0x20002000d0002000d000d000d000200021ba656166f1f672ed7509d0,
  0x20002000d000cc002000d0002000d000d1ba6f22b655f676a6e3ddd0,
  0xd000cc0000012c0000011800d00218012d95919ea829bc72ebeb5dd0,
  0x54010800d0002c00d0002c00d0019c011dd55f9fe7da0870cde97e0c,
  0x12800d000d3c00000d0010800cc5e005e0df69c223a15f683a46abd94,
  0xd060d401080130011c00d0013000d190905ec9062073264c1239,
  0x11c002c00200108001c00600020001c00d17e7e2137560a71a0a33df4,
  0xd05cd800d0011800cc011800d000d0011dba9d5fa651ba7ad9778a80,
  0xd0002c011c001c00d0011c011c00d0474e0a7563a8228284ccf82a0c,
  0xd0012c005400d000d000d0011c00cc011e848660c8660c7123c351f9,
  0x234001c00d0002c00d0002c00d00128002da6691eb7565a75ad265da8,
  0x218001c00d000d002700000000002ec00ce0a9c223a160a7c9baabd94,
  0x11c00d001d0d19c01cc022400d002340062199722c911a188304941c1,
  0x1c002c0020020c011c00d00020011c00d194866249066c8627853261,
  0xd0001c0128002c00d0002c023400d0002da4699eb969d575997b49a8,
  0x14fc000605808012c0288012c0054001c0136589a6009a5a88020080289,
  0x200020002000d0002000d0002000d00021a67562a6925a7ad974b9a8,
  0x25800d0024800d0025800d000d000d0002194906188666c772b49e261,
  0x1c002c00d000d0002c02600020002c00d17e82213755f6719f633e0c,
  0xd000d002800108011c00d00124011c0226197d23c5f219831c4351f9,
  0x15000d000d0021c00d0011800cc8280001da1961ec821c9721244e221,
  0xd0002c001c00d000d000d0001c00cc00217e8960a882827cdbf7397c,
  0x200020002000d0002000cc002000d00021a868614725f872138b7221,
  0x1c00d000d0010800d049c400cc011c011e85879fa78a5874e1e47da4,
  0x20002c001c0108002000d0011c00200061f85fa13829d5718cf829f4,
  0x124011c00d0011c00d000d000d0011c0226466f22b6560a899923ddd0,
  0xcc00d08288021c00d0001c015000d0011a58685ec726087213849221,
  0x1c012800cc00d000d0002000d0001c00d2255fa0aa0a207cdce6fd7c,
  0x200118005000580020001c013002f400ba256ea326ea5888efaabe0c,
  0x5400d0604800d0604800d000d000d0010a469d606652467ad9787a80,
  0xd0000001d000d000d000d0011c00cc022e82895f68817e7cdbf8c97c,
  0x200020002001ac002000d0002000200021a16f22069219752503f1c1,
  0xd000cc001c01cc0224022400d00224001e4491a2b7d995898f79ba30,
  0xd000d0011c0118001c0118001c001c011a5c699eb699d5759974ba58,
  0x19c00610d14010802c400d0031800550d165a7562a9725a7ad97b4a58,
  0x2000d000d0012800d0002000cc00200132086862c726588a31899221,
  0xcc00d0002001ac00d00108002000d00021a872628685f87519cc6221,
  0x1c00d0001c0118001c011800d0011c0119a6971eb755a67592e65e58,
  0xcc00d05e0bc00000d05e04012800d0010a707da237da8583aaf91994,
  0xd0002c0020011800d00118002000d00021a48662c685bc781b0c11c1,
  0xcc00d000d0001c00d0001c00d2195f1f47d2197132c8f1f9,
  0xcc00d0011c010800d0011c001c00d049ce1ea15fa961e274d1f879a4,
  0x2000d000d0001c00d0002000cc0020012df664223a160a839baabe6c,
  0x11c012c00cc00d000d0011c00d0005400d219a120c83219710d48f1f9,
  0x1c001c00d000d0010801188910010800cdc9961d8821a1750e867221,
  0xd0021400d0021c00cc011c00d000d0011a419b1e86521977188ad261,
  0x2000d000d0011800d0011800cc0020011df872638685a87b124b2221,
  0xd0002c0130030400d00000013000d0ca8e1991234971a1842dca81c1,
  0x11c00d000209fd40140026800d00208001dd57da3aa09f884df633df4,
  0x900000d00130012c0270011c00d0011c001dd5a09fe7d9f870f2297df4,
  0x20002c002c00d0002000d0001c00d00262085fa137d9d5718cf7da0c,
  0x1001d8024401d8011c00048480026a46962238964673906abe0c].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line137_0 : Interval book137 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line137_36 : Interval book137 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line137_72 : Interval book137 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line137_108 : Interval book137 108 138 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test137 : Pass book137 := by
  refine ⟨⟨?_,?_⟩,(combine (combine (combine line137_0 line137_36) line137_72) line137_108)⟩
  · change Nat.Prime 137
    norm_num
  · decide +kernel

theorem covers137 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 137)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test137.holds h

end SevenMix.Hex

/- Plane table modulo 151. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book151 : Book := ⟨151,1,1,30,[
  0x2001180110006c010000200110002000de0a66e325ae0a82a32bea63,
  0x4e000088011c0260001c001c00900260009d6b829f68299b739ce41a63,
  0x980098002001ac002000fc00200020001df65ae0a66df6739068ca63,
  0x20001c00d000d000200020019c002000d20b64a2ea0a3b85956afa63,
  0x31c5ed0488800d0488800d0488800d0002d7e82dde8ee6e76992b9a63,
  0x58d8011c023400d0024400d0011c00d0984e32a21ed9d1bf782b98527e,
  0x20002c0088009400a40020008800200085f666e325adf67d9cebea63,
  0x19c00d0031c00d002c400d000d000d04d4e5f7c2349d1f6755d82c5fa,
  0x1ac011c00cc00d000d0011800d0012400d1b497e285f9c07b61949272,
  0xd0002c0000006000d00108019c00d000d21e82e4282e967eb4a789e3,
  0xd000d000d000d002c44d44019c031c00d1f097e347da74754b1761fa,
  0xd000d000d000d05fc84fc45fc84c9c00d18c97df8829f06f5293f206,
  0xd0001c021c000001d000d0000000d25a82e3666e5a87a96c39c3,
  0x124011800d000d00310011c0224011c00ce546fe3064a188b579351de,
  0xcc00d00128a19c00d00000013000d0012e186fe3c9b9ac796e1bc222,
  0x6300002c001c529c001c5f84001c630000d20b9ba2e5fa3b7a95650a63,
  0x15000d0005400d058c800d000d000d002098c97e087da106f5293f1fa,
  0x48804b5000d000d04880002c031c488000d20b5f9de9ba3b76ae664a63,
  0xd000d000d000d058c002080150005400d25f63208841f66f4fc4a5fa,
  0x218000000cc00d000d0026800d0013000d24c97e28a09c07b619b718e,
  0xd0001c0108551400d00060001c00d055168282e228ed927699246a63,
  0x54010800d000cc02e400d0013000d000d1f6a221d7023772331941ca,
  0x19c001c002000d0011c00d0002000d000219282e2e8ee8285abe55a63,
  0x1c00d00280d614011c001c00d0011c0269ce8ee3aa2df6869ba32a33,
  0xcc00d05d545d5400d00134019c00d0001de89ba2d6fe54740d45e622,
  0xd000d0011800d0011800cc01240119bf7a23c6b19279510b85de,
  0xd000d000d000d049c8425c49c8425c00d18c829d597df0731d82c606,
  0xd00020002000d000d000d0002000cc0021a666e1e82da6728f2a59c3,
  0xd001300130012c00d00000000000d000d2407da3d8dd787c318a45ca,
  0x5b80541801345a945b8000d08848001c00d2967c1fd7c197741f14426a,
  0xd000d001240118002000d00130002001320b69a366999b78b0e5a9c3,
  0x20004c002001ac0020001c0074002000d96b7da0a7d99b73a3241a63,
  0x1c00604c140320011c00080150011c00d18c7d9d597e10732282c5fa,
  0x13000d000d0541400d0006000cc5b9c54166e66df696e6e7a99273973,
  0x11c00d000d00000011c0000000000ce5b9ba169b99b82a6e8c973,
  0xd000d0011c012c01d00130cac802340129cea2df28edf670b22a0a33,
  0xd000d00000021c000000d00000001c01d20b96a369699b87b0ea59c3,
  0xd000200020012800d00020002000d000218c6fe208c9787b6b97b27e,
  0x88405410001c4ed45b8800d05b88013400d1f0a59fd65df0741107c66a,
  0xd000d0001c011c024800d0019c0000011dc097e2ca0a4c815a1b218e,
  0xcac000d00234012c0324012800d0011c01328b739f27da3b70a82c8a33,
  0xcc00d0002081d400d0001c002000d00131bf6b2308626e8b72c5e622,
  0x13000d0012c00d000d000d001300001f69023d5e2377c291c61ca,
  0xa4980128011c023c8b0800d00234021000d25f9d2088420a6f7044a606,
  0x23400d001344a9c001c006000d04a9c00d282901ed6d25f762194918e,
  0x11c455000d000d0011c012c4550011c00ce549b9e56fde871110b8622,
  0xd000cc022400000020000000d00020022637702385e20a87650cc636,
  0xcc00d00124011800d00118000000d00119e86fe3c649ac796e1441de,
  0x198011c00d0006000d000d000d00150001e0aa221d90237723316c236,
  0x6598659800d000d002e4001c0150011c00d28b7d9e673a3b71a46cda33,
  0xd0012c013000d000d000d0021800cc026a5f93228702827b6dc8658e,
  0xd000d00224c39c001c00600224001c02263b9ba265fa0b88a6e46a63,
  0xb0029802600260001c00104e08011c001e0a5adf666e0a7390673a63,
  0x11c010800cc00d000d0019000d0001c00d25f9022c9317e8153868672,
  0x1c00d0002000d0014000d000d000d000219784230842967f6f07c66a,
  0x11c011c00d000d00244984458d0023400d2888c9ed6fe7478214ae67e,
  0x1506590011c00d002e400d0659000d0001df6a2de68edce71b3691a33,
  0x13000d000d0a19400d0012c00cc01280001bf8623c6b26e796f0b8622,
  0xd000cc000002480020026800d000200131f67023da2237842913a1ca,
  0x11c0130000000d0000000cc000000d0012d92951e5861bf712e1bc1de,
  0x1500060011c0320011c00d0001c4c1c0035f6631d58425f730b18a1fa,
  0xd002480130023c00d0001c024800d0001e0aa2e1a8ee3271b366ea33,
  0x20002000d0012800d0002000d000200021bf632205e2327b5ecae67e,
  0x13000d000d00000012c011c000000ce54649e56fe18712f0b85de,
  0x1c002c00d002b800d0026800d0011c00620a8ee3ea2e327ca8237a33,
  0xd000cc011801080124022400d000540135e282e4282d6a818b6789e3,
  0xcc00d00020002000d00020002000d000219b64a0a64a5b7aa3264973,
  0x22400d0001cc3940224022400d0022400626e8ee2682d7e8891a9ba63,
  0x49c000d0425400d049c000d000d000d042560a631d57c25f730b176206,
  0x23401280210011c8b0000d0a490011c00d27497e0882a106f529c1206,
  0xd05590574800d000d000d0015000cc010a5a66de282e5a728f25a9c3,
  0x20002000cc00d000d0002000d0002000d19b69a1e69a0b72a963c9c3,
  0x5fc000d04c9400d05fc000d000d000d04fce5f631f87c20a6f4fc4a606,
  0x2180000013000d0025400cc000000d0011d9296e1666d927d9ce9b973,
  0x11c000000d0000000cc000000d0011e6e96e1666e6e82a329b973,
  0xb80118002000bc00b800bc002000b800219b82a328296b82afa8ca63,
  0x1c00d054945494001c011800d0001c011e828edea82d9274aaa50a63,
  0x1c001c00d0551c00d0551c00d0010800620ba0a2264a3b7691a64a63,
  0x19c002c00d0011800d0002000d00124011a32632255e1bf7f1a1a827e,
  0x19c002c001c02b8012000d0011c41c001363b8ca3a82a8b798ca91a33,
  0xd0002c001c00d000d000d0011c00cc01924097e2c5fa4c815a14e272,
  0x1c00d0012c00d000d000d00130022637902385e1f6875b0cc5ca,
  0xd00130013002b400d0001c012400d000d20a7023d5e23784291c6236,
  0x19c002c00d000cc02c400d0019c00d000d24082a3d8de887c0e8a4636,
  0xd000cc002000000224022400d002240001c08de38829788773194236,
  0xd0002c011c02b800d00060001c00d0026a3b82a3e8ca8b7c8dea0a33,
  0xd000cc005401080118013400d0011802260b78a425aa0b819e22d9e3,
  0xd000d054545454013c00d002340154010a826d2059025f751a14e18e,
  0xd0002c00d096dc00cc0134003c00d0a14e1097e3482a74754b18a206,
  0x19c00d000d04f5400d0001c00cc5d5c01366e7a22d951bf7417935222,
  0x20002c00d000d0002000000020002000cd927a22d6b1bf74179cb1de,
  0x23400d00154545c0148010800d0545c00d1b4a0a0597e40751386858e,
  0xcc00d05b945b9400d0541c013000d000619b9b9f69ba5b7a9ce64973,
  0x130001c00d000cc01c400d0001c00d000d20b5a9fa78a0b6fb4a879e3,
  0x224022402240224022400d00224022402267473a256fd78812a068582,
  0xd000d000d000d00130002c0258013000d1f05a9fd65e10742f07c596,
  0x2000d000d081dc00d0013000cc0020001dac6fe309ba188b579cb222,
  0x150559800cc00d000d0010800d0574000d19b969e296a0b7296a3c9c3,
  0x13000d0012000d0d81c00d0029c00217e8ee1682e6e74aaaafa63,
  0x19c002c00d000cc02c400d0019c00d000d20a9023da22377c2913a236,
  0x1280000011c000001180000000000d288739ed6fd8c781ecae582,
  0x224022402240224022402240224022400d1ce9d2255e1bf811a1a8182,
  0x1c010863085294001c00d06308001c5f8e6e82e2e8ed7e7a94255a63,
  0xd0002c00d0006000cc006000d000d00021977c2308416a7f5107c596,
  0x2000d000d0002000d0002000cc002000219266e0a96d927a9928c973,
  0x130013000d000cc02e400d0005400d000d2887da1d8ddc072250cc5ca,
  0x2240118011c00d0022400cc012400d0011dbf95230861928b4d45e5de,
  0xd0001c0130012c00d00224000000d000d2408de387d978877316c1ca,
  0x32800d0011c91944c00026800d0001c029e329d225a21bf811a15827e,
  0xd000d000d000d000200020001c002000d21065e30a5a107f5f1bc26a,
  0x5400d00000012c013c011c00d0021800d17e901ed9325f76219b7272,
  0x13000d0002001180140013000d0012400d1a682e3666da67896ac39c3,
  0x11c001c459400d0021000d0011c00d045963b7da3e73a8b838de5fa33,
  0x14002c00d096d400cca14400d000d001365f842349d20a756282c606,
  0xd000d0000001180130002000000000011a746fe20739787b6b985182,
  0xd000d00218012c014800d000540000011e405f9ed97e4c762dc86672,
  0xd000d0001c549c0120011c001c549c011a3ba09ea64a0b74942aaa63,
  0xd000cc002002480140013000d000000269c07da3d8de88840e8a45ca,
  0x200020002000d0002000cc002000d00001e864a2d6fdac7432c5e5de,
  0x20002000cc00d000d0002000d0002000d1b45fa0597dc0752c868672,
  0x19c00d00000011c0248011c00d0001c00d25f7022c93282816c86858e,
  0x11c001c00d000d00210459c011c459c00d1f68ee3ea2dce8397e37a33,
  0xd000d0001c919c4c08029c0328011c026a748ca256fe88811606867e,
  0x11c002c41c802b8001c0134019c001c00d2328ee3aa2e0a79a4632a33,
  0x124013000d002b400d000d000d00130001dc082a3d8dd7884318a4636,
  0xd0002c00d0006000cc002000d000d00061f065e305aa107f5f144196,
  0x248024800d0011c00d0001c00d00130001e8b82a1a8ca3b719bacda33,
  0x19c002c00d0006000d000d000d00000010a0b87a42a5a0b7e9e2d29e3,
  0x20002000d000d0002000200020002000d1ce63225a21bf7f1a158182,
  0x45585550011c00d0023c00cc011c00d0012e6e951e57a1bf712e144222,
  0x12c00d000d00130011c0218013000ce5b64a166499b7da6e73973,
  0x12c0000011c000000d0000000000119cea21ed631bf782b97b182,
  0xd0019800d0021c00cc5cc400d000d0021e7497df87d9f06f529c11fa,
  0x4318431800d0491400d000d000d096c049160ba5a0687a0b6f8b6879e3,
  0xd0019800d0021c00cc021c00d000d05cce5f9d1f87c1f66f7044a5fa,
  0xd0011c0150006000d0001c019800d000d28882a1d8de40721b0cc636,
  0x1c001c00d000cc01c400d0013000d000d16a82dfa82de26fa1ed29e3,
  0xd000d04a944a94012000d002340134006240a09ed97db4761248658e,
  0xd0000001180000011800d000000021bf9d2205e1ce7b614ae582,
  0xd0002c0124011800d00118019c00d000218c8ca256fd787f2a06867e,
  0x1986198001c0210011c012c011c023400d28b8ca0e82a3b7097ec8a33,
  0xd000d0011cd61c023c0268001c0280001e3b73a3a7da8b868ca6ea33,
  0xd00060012400d000d000d001ac00cc011a5f6d2287017e7b52486672,
  0x11c619002340210011c00d00198001c012e32a2e0e8ee0a70b225fa33,
  0x130002c02340128000000d0019c001c012e3b64a26a0a0b77a6eb9a63,
  0x25800d0013000d0013000d000d000d0002d6a7c1fd84197741f1bc196,
  0xd0431096c8491c00d0491c431000d000d29682e0682e1e6fa1e2d9e3,
  0x200020002000d0002000d0002000d000218c73a256fe887f16068582,
  0xd00020002000d000d000d0002000cc00217e6d2057025f751a1b2272,
  0xd00130029c001c00d00020000000d0d8163b5fa169ba0b74abeaaa63,
  0x19c002c001c01280000012c0130023400d1928ee2682e8277ae69ba63,
  0x70002c00200078007000780020007000219b7da327d96b7dafa73a63].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line151_0 : Interval book151 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line151_36 : Interval book151 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line151_72 : Interval book151 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line151_108 : Interval book151 108 144 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line151_144 : Interval book151 144 152 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test151 : Pass book151 := by
  refine ⟨⟨?_,?_⟩,(combine (combine (combine (combine line151_0 line151_36) line151_72) line151_108) line151_144)⟩
  · change Nat.Prime 151
    norm_num
  · decide +kernel

theorem covers151 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 151)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test151.holds h

end SevenMix.Hex

/- Plane table modulo 179. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book179 : Book := ⟨179,4,1,50,[
  0xd0000000dc90dc00d00020001c00d000d2385fa319cdc872318bd642,
  0x130011800d0006000d000d000d00000010a7372238722828c718bd5be,
  0x19c012800d000cc02e800d0013000d000d2828e2318e273722f53a1be,
  0x1c00d000d0029c00d0013000cc0000001e9691e1e69e9684a5aa595f,
  0x2000d0002000200020002000d0002000215b7020c8b16a76588a9566,
  0x598000d000d0011800d0001c00cc0124011a8261df669dba7094241a6f,
  0xd000d000d000d0002000200020002000d1a65e221701d36e0c5bc21a,
  0x2c002c00d0012800d000d000d0002c0021577da1a7d95779a825fa9f,
  0x22400d0022402240224022400d0022400d2047ee50559c88067d211fa,
  0x5400d000d0012c00d0012c00cc0054001e40a6de45fa0472515b2272,
  0x20002c5b080060002000d0019c00200136237524ca92467e68c275ca,
  0xd0011c00d0000000d000d000d0012e8874dd069a40706a5da21a,
  0x20002c02605014002000d00000002000d1fb5e234a91ce7a56045582,
  0x11c00d0005400d0011c00d000d000d0010a27aaa1282a276c87a969ff,
  0x5444d800d000cc011c00d0015000d000d2775f9f29ba7777aaa91a9f,
  0x54006000d000d0023801184d1064c000d223a91e48b1ba6e77c77636,
  0x1c000000d090d400d000d000d000bc00217e8e23172273722f5c6242,
  0xd0489000d0012800cc998400d000d0012d92a2211a22737e255762ae,
  0x22400d0022402800224022400d0022400216a902217515b8613d71166,
  0xd000d000d000d0a1800060019c015000d1fba2234a92327a6a04567e,
  0x569800d0001c00d0012000d000d000d00001d3a22307025a70768a95e6,
  0x60001c001c00d0001c00cc001c00d0011e04a6e285fa40744ed5d272,
  0x11c011c00d000d0001c0118001c012400d296702217515b7a13d7129a,
  0xd0011c011c032c00d0002c001c00d000d223591dc5920a7654c4f686,
  0xd0019c00d040d400cc002000d000d040d65a5e221901d36e0c5441e6,
  0x2000d000d0002000d0002000cc00200021a75aa125aa4778a5a5a95f,
  0xd0001c002000d000d000d0002000cc00215681219721fb6d205e41fa,
  0xd000d00020002000200020002000200021c056e0c5aa2c766a562166,
  0xcc00d00124011800d00118598800d0001d87a09f66e9a77090650a6f,
  0xd000d00234021c011c01180054001c6056a488e1c919d46e5dddf1ca,
  0x234006000d0002c00d0002c00d0019c0119ba571f9752236d09da3236,
  0xd0002c012400d000d000d0019c00cc0119ce91e4655dce7c9bad79af,
  0x5240012c00d000cc011c00d0023400d000d223a71dc591f6766b44f57a,
  0x20002c001c013000200000019c0020001df6662419a2738a3454e1ca,
  0xd000ccebc8965ca7c0024400d0a7c0023a9c88e2482a9c7653dad286,
  0x20013001300000002001300130002002260a66241662738a345b2236,
  0x31c00d000d0011800d0001c00cc001c011a9b7f1d87017e7468c3b672,
  0xd0001c00d0a41400cc022400d000d0a7cdf689e4e89d568487a699ff,
  0x19c002c00200150001c013400205b0000d1d488e4c91aa47e49da31ca,
  0xd0002000d0002c00d000d000d000215c7ee2073a887458d3f182,
  0x11c001c012400d001ac00cc011c00d000218791a325f9a776a3232a6f,
  0x11c001c5c8800d05c8800cc001c00d001d29b9021c7f282726c84558e,
  0xd0006000d0011c00cc011c00d000d0011a32571e95e1fb731155827e,
  0x19c002c00cc00d000d0011800d0012400d24773a46739577cb5e6e9af,
  0xd000d000d000d0002000200020002000d17864a119cd7882228956ae,
  0x1c01180118014c012402240118578000d296902218b15b8613d8f29a,
  0xd0001c0150001c012c00d0013000d1fc7ee50aa9c88067ddf206,
  0x60001c00d000d000005e5c011c5e5c00ce9b7f228902827468c3b58e,
  0x2000d000d0012800d0002000cc00200021a75fa269198773b3673a6f,
  0x2c0020501c014000d00020026000d1787ee3473aa47a51558182,
  0x54010800d0029400d000d000d06a80006277a0a0e64a777795691a9f,
  0x130002c00d000cc02d400d0019c00d000d238a0a319ce38720e8bd5be,
  0x234012c00cc00d000d0013400d08bc000d2aa8e201811fb6c27d21206,
  0x19c010800d0006000d000d000d04900010a7764a22a0a777c9baaaa9f,
  0x200020002000d0002000cc002000d00229ba69e3e61e8282afaafa6f,
  0x2000d000d0002000d0002000cc002000217e61e0a69e4670942bea6f,
  0xd000cc001c029c4e80012c00d0001c005e6e9de229dd7e839566ea9f,
  0x224011800cc00d000d0022400d0022400d1fb8e24c7f15686470815fa,
  0x1500150a7540238024400d00248012800d1fba9220a2232747046367e,
  0x19c002c012400d001ac00cc001c00d0011a4669e3e61d7e7d906afa6f,
  0xd000d000d000d0023c0108011c005400d2aa89e1289e0a6ca5a1e9ff,
  0xcc00d00020002000d00020002000d000216a69e1291d6a7896a9695f,
  0x20002000d0015000d0000000d0002000216a702218b15b7a13d8f166,
  0xd0601000d0012800cc012c00d000d0998e8864a119ce887e1d8956ae,
  0x248006001280238024400d00150a75c00d2a47ee208ca887458dc127e,
  0x2000d0002000d0002000d000d000d000217869a2174dc06e2f03161a,
  0xd0006000d0023c00cc011800d000d0011d5c8c9e97ed78731604567e,
  0x118001c5788014c011800d0001c0118022640a5a2156e2c8623c4f69a,
  0x1c001c00d000d05c8001d0011c5c8000ce40a6e1ca09fc72515b218e,
  0xd000cc0088021c0224022400d0022496ce738e2387217e8c4e8bd642,
  0x11c001c001c00d05bc000cc001c00d0011a8269dda61dba739ce32a6f,
  0x20011c011c011c002000d0011c002000d24074e4869a88884c54421a,
  0xd0012c8bc800d000d000d0023400cc013638aaa017ee046c0849f606,
  0xd000d000d000d00108011c0130011c00d26ea22115e2737e2558a152,
  0x13000d0000000000000022400d0000000d2478ca468c95783b5e919af,
  0x130013000200000014002240020013001319882a419cd988a2c8d1636,
  0x540060011c485400000208011c015400d223571e48b2466e484775ca,
  0x234012c00cc00d000d0020800d0031800d23255df291e326e8a26e9af,
  0xd000d000608a54011c00d0010800540136aa812198e1fb6d2051c206,
  0xcc00d00020012c00d00020002000d000217e69e2661e46739cecda6f,
  0x2000d0000000000020000000d0002000d1fb7224c7f2aa8679081606,
  0xcc00d0001c011800d00118031c00d0001dfca6dd85f9c0744eda3272,
  0x15044d000d000cc023c00d0005400d000d17e9ddf29de6e77a46aaa9f,
  0x234002c00d000d001300000019c013000cd6a91e1e69d6a7b9a6a595f,
  0xcc00d00020012800d00224002000d00021876ea32a09a789a32cda6f,
  0xd0002c4908006000d00108019c00d000d1929de229de827caaa6ea9f,
  0xcc00d00054012c00d0001c005400d0012e9b901e48117e726c845672,
  0xd00118022400d000d000d0022400cc0226387ee4c559fc866051c1fa,
  0x2000d0002000d0002000d000d000d00021925e2115e273822558a2ae,
  0xd0002c00d040dc00cc40dc00d000d000217896a2174e406e110315e6,
  0x234012800d000d0011c0288021860dc00cda7a59eea5a47789a65a95f,
  0xd000540054010800d0012c660800d001324056e0ca5a2c766a59e29a,
  0xd0013000d0000000d000d000d0a38e2782a4eaaa277b9a6e19ff,
  0x6600010800d0010800d0013000d00054012d5b9020c8b29676678a969a,
  0x19c002c028fc00002e00330019c022c001e6882a419ce6876138d1636,
  0xcc00d00000029c00d0001c001c00d0013247a5a1ea59a784a969695f,
  0xd0012c031800d000d000d0023400cc0209578c9f28ca476e9ba289af,
  0x1c001c00d000d0001c011c0060001c00ce9b812289017e745743b672,
  0x1c00d000d0021c00d0001c00cc001c011dc0a6e1c5f9fc725154e272,
  0x2000d0002000200020002000d0002000d1ce55e0e91dce6e8a2919af,
  0x11c001c00d000d001ac0020011c012400ce4661e3269d7e768ca8ca6f,
  0x2c0130012c02540000013000000131f69a2416627376345b21ca,
  0x30c5498011c00d0023c00cc011c00d0010a9b701e481282725384558e,
  0x19c002c002001300140001c0020001c0001987da419ce688a138d15ca,
  0xd000cc002002100224022400d0022400215782a1a8295786a82a0a9f,
  0x130002c0000012c01300130000001300002687da419cd98762c8d15ca,
  0x19c011c00d0029000d0002000d0021c011a235721c751ba6e48477636,
  0x150010800d000cc968000d0005400d000d157829e6829577997e5fa9f,
  0x130013001300118027001300130012400d15b901f47516a76678a9566,
  0xcc00d00020002000d00020002000d00021875fa0a919a770afa50a6f,
  0xd0011c021c029000d00118019c00d000215c88e1c6e9d46e5dd21236,
  0x21800d000d04e1c00d0010800cc0134026e9b811d870282745743b58e,
  0xd0001c00d0a41c00cca7c400d000d00226277da4e55a27849a61e9ff,
  0x1c001c00d000d043800118011c001c00cda7a09da6e987738ca73a6f,
  0xd000d000d000d00000012c0000011c00d1d3a21d0901a670768a961a,
  0x54012c000000d0594000d0023400d0001d5c919f988e2c6d174275ca,
  0x5400d0001c021c011c605c00d00234011a23a921c752466e77c775ca,
  0x1c002c00d000d001ac0118019c012400cda791a3e5f9877dabe41a6f,
  0x11c0108019c00d0026000d0024800d0002dc056df4a59d4766a56229a,
  0xd000d001300060001c00d00000001c012dfb7f250722aa8077c9f606,
  0x248010800d000d00260002c011c019c00d15b701f47529676588a969a,
  0x11c011c0020011c014000d00020011c00d1d390248a21a6885103161a,
  0xd000d002240224022400d0022402240225fb8125072156804849f5fa,
  0x20002c00d05f1400d000d000d0002000622359224a71f67654c4f57a,
  0x218001c01300334013000d00000013000d26e5e211a22738225576152,
  0x1c011c00d0032c00d000d000d0011c002d6488ddc829647653d53286,
  0xd065d000d0011c00cc001c00d000d0011aa47ede0739787458dc1182,
  0xd000d000d000d0002000200000002000d1fb57220a21ce744fc63582,
  0xd000cca7c89654a7c8023800d0ebc0024623a7224a720a766b44f686,
  0xd000d00224033802240020022402240226405aa2156dd4861c44f566,
  0x850001280234012c850000d00000001c00d15689dee89df66ca5ae19ff,
  0xd000d000000000013000d00130000002263291e4655e3283a46d79af,
  0xd0002000d0011800cc002000d000d0001dd35e230701a670498a961a,
  0x11c001c5e5400d0027000cc006000d05e55fca6e28a0a40744eda318e,
  0x234006000d000d05948001c0054000000d246571f98b2236d09d5d1ca,
  0x20002000d000d0002002280020002000cda76ea3ea098782abebea6f,
  0xd00000013000d000d000d0000000cc011e3855a017edfc6c37c9f5fa,
  0xd000d000200000001c00d0002000000001c87ee4caa9fc86605e4206,
  0xd000cc001c029c4e88005c00d0001c012e779ba225fa77839ba55a9f,
  0x40c00128019c002c40c000d0001c001c00d1d35e1d09025a70498a95e6,
  0x218012860d400d0023c00cc023400d0028a9669dee91e967896a6995f,
  0xcc00d0001c021c00d0011c001c00d0001e9b7021c7f17e7253845672,
  0x234010800d000cc023c00d0524800d000d29c88ddc7d9647653dad17a,
  0xd000d000d000d00000001c0000001c00d1ce571e9a21fb73115a8182,
  0x2000d0002000d0002000d000d000d0568dc074e4896a88884c5bc1e6,
  0x19c00d00054010853804a8400d00134011e2c88e4c6eaa47e49d5d236,
  0x20001c00cc00d000d0002000d0002000d20455a197edc86d390815fa,
  0xd000d000d000d0001c011c011c001c00d15c7ede08c9787458d3f27e,
  0x4d18006064c800d0023800d0005400d0011aa488de46ea2c6e5dddf236,
  0xd001086a88029400d00060005400d000d2829de0e9dd9277a4655a9f,
  0xd0002c002c012800d00020002c00d000d1f655e1a55df67997ea0a9f,
  0x19c00d0015000d0a18800d000d000d00062887ee348caa47a515a827e,
  0x19c002c022fc00002d8001c019c028c03320a9a2419a273763454e236,
  0x11c00d0001c00d0012000d000d000d0011dfb571e05e232744fc6367e,
  0x1c01300334013000d00218013000d1789ba119ce88821d895552,
  0x13000d0011c00d0005400d000d000d0011e889ba119cd787e22895552,
  0x11c549000d000d0011c0108030c011c00cdc0a6de4a0a04725154e18e,
  0x11c00600154485c001c00d00054011c02095c88de491a2c6e5dd211ca,
  0xd065d800d0011c00cc011800d000d0001dfba91e05e1ce7470463582,
  0x1c0128001c019c40c800d040c8019c00d17874dd096a40706a5261e6,
  0xd0011c019c002c00d00118023400d0002d5c6e9f988dd46d28c27636,
  0xd000200020006000d00020002000d00001c05aa2156e2c7a23c4f566,
  0xd000d000d000d0001c00005690001c00d28874e30969c0706a5da1e6,
  0xd0002c00d0011800cc001c00d000d000217874e30699c0706a52621a,
  0x10800d000548a5c0060013400d0006000d204aaa197ee386d07081606,
  0xd000d000d000d00000a3840000013000d20a89e4e89eaa7bb86699ff,
  0xd000d000d000d0002056840020002000d1d370248a225a886f0315e6,
  0xd0002c00205f1c00d00060002000d000d16488e247da9c7653d5317a,
  0xd0002c0000000000d00108013000d000d1c89ce38a09c88c6f5c61be,
  0xd000d0013401085388011c019c00544a8e238b24ca91ba7e57427636,
  0xd0001c00d0027000d000d000d0001d5c739e97ee88732a045582,
  0xcc00d001344e1400d0026c021800d0010a04a6dd8a09c0744ed5d18e,
  0x2000d000d0012800d0002000cc00200225ba61e3269e8289b368ca6f,
  0x1c011c012400d0001c00d0011c00d00119c0a5a2156dd47a1c44f69a,
  0xd000d000200140002000d00020002000215773a0e73a476ea46289af,
  0x130001c012c850800d08508023400d227559ee7da276cb86969ff,
  0x12c00cc00d000d0011c00d0013000d1568e2017f1fb6c27ddf1fa,
  0x19c012c013000d0010800cc023400d00002475aa1e5a9a77ba966995f,
  0x130013001240118000000d00130013001324056df45a9d4766a59e166,
  0xd000cc0224021c022496c400d000700226389ce385f9c88c6f53a242].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line179_0 : Interval book179 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line179_36 : Interval book179 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line179_72 : Interval book179 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line179_108 : Interval book179 108 144 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line179_144 : Interval book179 144 180 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test179 : Pass book179 := by
  refine ⟨⟨?_,?_⟩,(combine (combine (combine (combine line179_0 line179_36) line179_72) line179_108) line179_144)⟩
  · change Nat.Prime 179
    norm_num
  · decide +kernel

theorem covers179 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 179)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test179.holds h

end SevenMix.Hex

/- Plane table modulo 193. -/
namespace SevenMix.Hex
open Orbit OeisA255916

private def book193 : Book := ⟨193,2,1,90,[
  0xd001080088eadc00d00238001c00d000d2918d234732b97e0fc76299,
  0x128469000d0011c00d000d000d0011c0129ccae608a4634733048a299,
  0x5040002c00d000cc02e000d0019c00d000d1cca4634ae634822283f299,
  0x2000d000d0609400d0002000cc0020010a0d5aa36a59bc74cf247d90,
  0x15000d09ac8012c9ac8011800d00234001e4da59d6879906ef8665e44,
  0xcc00d0019c002c00d0002c005400d0011de0509fb7da0d6a85791a0c,
  0xd0002c015455d400d00268019c00d000d23068648ae6307d23c26199,
  0xd0022400d0021c00cc021c00d000d000ba419c240641a18e3403a221,
  0x218001c00d000d067400130001c013000cd44865f0865bc6c250e41c1,
  0x11c001c89c8a454a540012c011c023402b620ae614906206c39067239,
  0xd002480234012c00d0001c55d000d00131a8aaa0b9ba4d70b279ba84,
  0x2c011c000001300000019c000000d24d9ba3e55a5882e6ec9d7c,
  0x54012800d000d00060013401505e1c00cebc86610866446c2501c1c1,
  0xcc00d002b05f1400d0001c581000d0010a20509fb82a0d6a8576e9f4,
  0xd0012c011c012c00d06e44011c00d000d230ae60c686306e36871199,
  0xcc00d0002002f400d00020002000d00225e05e63c5e6708932cad271,
  0xd000cc00dc02100238006000d0011cd88e34ae5f8a45cc7330476299,
  0x19c002c011c00d0033c00cc019c00d0011e0a83656782be7ec576ea0c,
  0x13062d0019c00d0013000d0670800d0002da15a1e0962196d3403f239,
  0xd000d000200140002000200020002000215d6ea228296872d1ab5d7c,
  0xd0001c01600288017c0288018800d0015abc82a1382aad76a5f50958,
  0x19c011c00d090d400d0001c00d0001c90d64d87a4ea59907ad2e29e44,
  0x20002000200260002000d000200020012da868640866988d37c58239,
  0x20002c0000621c002002900000002000022069a4b96a9d87b775a9bc,
  0x11c001c011c0108011c0118011c4c5c00d29868620865a86d0fc30239,
  0x19c002c015485dca2000000019ca200011e4188250882b97b07099239,
  0xd06810011c011c00d00128012800d000d2b9732088d29173228c1299,
  0xd000000130025400d00000000000d000015d919de7d96872ee6b5d7c,
  0x1c001c00d000d0000002240000013000d26e9623b9355685b368dd7c,
  0x2e4012800d000d0011c0210011c023400ce0daf9f2829e06afae79e0c,
  0xd0002c002000d000d000d0002000cc0131cc7da5364a9d7db4fbea30,
  0xd000d00020012c002000d000200020012dcc64a437da9d8cb9f73a30,
  0xd000cc002000600020006000d000200261d068648ae5d0831c426199,
  0x168019c002c013000d0016c013000d190685c890670700c0c6221,
  0x1c001c013000d0674800cc021800d0013219511f06f2196c390941c1,
  0xd000d00224022402240224022402240226588664c68568880c0c1239,
  0x19c00d000d0024400d002e400cc669c4d8e1991250af2197c1b0e41c1,
  0x13000d0002001280000012c00d002180021688663468658702a0df239,
  0x2000d00020012c0020012c00d0002000d19273243a75f68c9cee7e30,
  0x19c002c001c0108023c0060001c6e5c00d26e6a23b936aa858ca8de84,
  0x11c00d001240118001c011c00d0001c00d244545ec545cc7919c5d2b1,
  0x200020002001ac002000d0002000200131ba5a22b5760a74aaa3dd7c,
  0x20002c00d0028800d0002000d00020010a0a5762ea62468acf7aaa84,
  0xd0011c001c90dc00d090dc019c00d0001e1e9364e642967aca74ba44,
  0xd0001c00d0029000cc5f4400d000d00021517d224832b98614c9e159,
  0x31800d000d0023800d0012c00cc001c001e0da5a36a5a4474f0e47e70,
  0xd0002c013000d000d000d0000000cc012e349ba437da9d73b9f739d0,
  0xd000d00234012c9ac0001c01509ac0011a96935d66421e6ed97e1a44,
  0x13000d0479447944440013000d00234011eaa9620b9359270992c9d7c,
  0x1c002c020800d0001c00cc019c00d0011df683656882be7ec57919f4,
  0x15002185e1400d0015000cc005400d0013619af210912196c070941c1,
  0x2000d0002001280020010800d000200229926a23b935567ab368de84,
  0x19c00d0013000d0013000d000d000d000ee41642409c1a172340c6221,
  0xd0001c00d002b800cc002000d000d05f4df454624ae60c8627853159,
  0x15c015c0130002c013000d00000019c00d1a1641c89c2417031830221,
  0x1c002c00d0ead400d000d000d00070023a34a4634ae5cc7e1d83f299,
  0x2000d000d0021c00d04f4400cc00200226196f25051219841b01c1c1,
  0xd000cc000000d0000000d000d2b9741f4741a16e23cda199,
  0x1c609800d000d0011c01300000000000cd6a6f1d38369672b0e47d90,
  0x6658010800d000cc02c400d0005400d000d1baab6168d2466cc7f649b8,
  0x8600010800d0022000d0020800d04b5c010a4d5a9d687a706ec7a65dbc,
  0xd000600134559400d00118021800d000d246ab5ea8d1ba6cc7f9b9b8,
  0xcc00d00020609c00d00108002000d000216a836366f29674d1f3c990,
  0x21800d000d0011c00d0021000cc011c011e0dafa0e7da206afae79df4,
  0xcc00d06694024400d04d84019c00d002e64486650866bc7c3906c1c1,
  0x11c011c00d000d002548e840130023400d24da5a2a78a706ef8665dbc,
  0xd000cc000000d0000000d000d1d0ae5f4685d06e3688f199,
  0x13000d0499c00d0499c00d00288514d929623b936aa7a8ca8dd7c,
  0x12c00d0013000d0000000d00130000246575de5a1f672ed7b997c,
  0x11c0218023400d0011c00cc02e400d00212be835f27820a6ade7eba0c,
  0x5400d000d0002c00d0011c00cc019c002d42781fb835f66aa4615e0c,
  0x540150001c00d06f8000d056c800d0001d905a9eb78a4d6c8a7b4a44,
  0x2240224022400d0022400d0022400d00225929363e6a15682f2764a84,
  0x19c019c02b00244025800200248023400d24657622a620a72ed7b9a84,
  0x2c00cc00d000d0012c00d0013000d26e8d243a75f6739cee7dd0,
  0xd000d001300000013000d0019c00000001cc9ba4382a9d73b9f8ca30,
  0x4ed80248000000d0013000d0000000d0011d5d6e9de7da9872d1ab5e84,
  0xcc00d00020021c00d00224002000d04f4dbc8665086544840706c1c1,
  0x11c012c00d0012c00d000d000d0011c6e4eb98c20c8c1a16e1c4da199,
  0x224022400d000d0022402240224022400d24d64a3e559a882d92c9e84,
  0x19c002ca20885d49300011c019c015400022090650ae6207b2641c239,
  0x200020002001ac002001300020002000d1686ea2b8295d748f7aa97c,
  0x18c018c018c018c018c018c018c018c018da1aa200561a180200802c1,
  0xd001180020028800d00108002000d000215d82a2e91a988aeaa3de84,
  0x454042d8011c011c02e8011c0234011c0001e0ae5ec905e06c39099239,
  0x20002c00cc00d000d0013000d0002000d1f673253a75927dafad3e30,
  0x13000d002b403340130000000d0000000d20a8d253a759282afad3dd0,
  0x1c00d0002000d0001c00d000d000d0002151832247d2b97a14c62159,
  0xd00060001c001c00d00118005400d000d2ad91a16919cc6ce6e1fe48,
  0xd0002c0288499400d05144000000d049965864a3baaa4d7aa373297c,
  0x19c002c00d0515400d000d000d001540269a18c2488c2b97d0988f199,
  0x19c006000d000cc02d800d0504800d000d291732348d2b9820fc8a299,
  0x20000000cc00d000d0001c00d0002000d20a73253a766e82906d3e30,
  0xd000d000d000d002545fc40218021c00d1f4ae6185460c772b49e159,
  0x1c002c02906f94011c0134011c001c4bce4178250782b98507067239,
  0x20002000cc00d000d0022400d0002000d1517321c9115185264a32b1,
  0xd000cc002000600020026000d000200061a174248742b98309871199,
  0x8300006000d000d08300001c001c011c00cd6a911d38356a728f247e70,
  0xd001084b54022000d00108860800d002096a935d69c21e6ed971e9bc,
  0xd001300020012c00d0012c002000d0012da88664c6869878340c1239,
  0xcc00d00020021c00d00060002000d00021428360e781f66ade714a0c,
  0x19c002c002001280130013000200234001da67824ba75a687a96dde44,
  0x24800d000d00130011c4ed0000000d1ba575dea61f672ed746a84,
  0xd000d000548f9c02480130019c03400135e29364e9c2967aca7b49bc,
  0x188001c00d002880188015800d00160028a0aaf213ab60a7694297d58,
  0xd000d0001c0118001c00d0011c0124011d51911ec7315179174672b1,
  0xcc00d0011c023c00d0011c021800d00212be8360e881f66ade7eb9f4,
  0xd000d00234479c4448011c0130479c013258aaa0b64a4d70b276497c,
  0x2000d0002000200020002000d000200021ba576225a20a72ed74697c,
  0x23442d0011c023c02d400004548011c011eb9781ec782416c264e4239,
  0x11c002c001c6f9c011c4bc4001c02900135e090650ae5e08519c1c239,
  0x1c023449d401300190019c0000012e5a8824ba75a678a96dddbc,
  0xd000d000d000d0013000e8019c013000d190906406867072318d0221,
  0x18c018c018c018c018c018c018c018c018ea8686006855880200802c1,
  0x19c00d0000000000130000000d0013000d26e73243a760a73a32e7e30,
  0x19c002c000002e402600060019c02680001e096a4b96a9d78b775aa44,
  0xd000d000d000d000200020001c002000d20c54624ae5f47a18853159,
  0x670062d800d000d00130002c0130019c00d168685e0866586d0fcd0239,
  0x19c011c474800d0026000d0011c00d05cd65868640865687308458239,
  0x200020002000d0002000cc002000d000217964224881797132c53271,
  0x54015000d0012000d000d000d0001c011a46ab616732466cc7f9ba48,
  0xd000cc02a401b40288001c00d00150011aad6e9ea6e9cc6cd921fe48,
  0x2000d000d002f400d0022400cc00200021797823c9c179892b4cb271,
  0x218006000d0559c00d000d000d00134011aad919ea6ea346ce6e1fdb8,
  0x19c00d0000000600248000000d0005400d1f68d253a766e7d906d3dd0,
  0x1c02fc011c00d0001c00cc011c00d00119799c1dc78179710d453271,
  0x1c002c6e540054011c00d0019c001c0061a89ba3baaa4d85a3732a84,
  0x11c02fc00d000d0001c0118001c011c00ce705e5dc5e5e07114c35271,
  0x581800d000d0451400d0010800cc02b0001d42881fb8360a6a9ba15df4,
  0x11c001c4c540108011c00d0011c011c0119a1a62206a2196d0c03f239,
  0xcc00d0001c023800d0001c031800d0012e96836369129674d1fc3a70,
  0x20002c023401280020001c019c00200131e069a4b69a9d87b77a5a44,
  0xd000d0002c0118012000d0002c0124011a345461c545bc7b174992b1,
  0x22401180158012c017400d00158022401620aab626511f684e5f50aa8,
  0xd00000001c00d000d000d0013000cc01d23464a4382a9d8cb9f8c9d0,
  0x11c011c00d000d002605cdc019c474000d1a1962405a2197316021239,
  0x55d8024800d0023400d0013000d00234001eaa6a20b9366e70a6ec9e84,
  0x180018000d00178027001740128017400d2ad7da267dabc84ebe97d58,
  0x2c00d001240118001c011800d0002c00d1518d21c6f1517b2645d2b1,
  0x19c002c026802e402600000019c000000625a7824ba765a7896adde44,
  0x128016001740164000000d0018000d00175f6ab626af1f684e5faf958,
  0xd0001000d000d0011c01900004011c00d2706863890590700c03a221,
  0x248002c02340244025800d0019c02b000215d91a2282a9872ee6b5e84,
  0xd0022400d0021c00cc011000d000d0021e7090640685908e0e8d0221,
  0x240529000d000d04e40011c0288031800ce0d509f282a206ac5279df4,
  0x19c001c000049dc0130012c0000023401922096a4b69a9d78b77a59bc,
  0xd000d00020012800200228002000200109a864a3b55a4d7aa37cda84,
  0x21800d0021c00d0013000d000d000d05fceb97d2188315177278ad159,
  0xd000540124011800d0011c4fd000d0001e19a61cc6a1a170084a8239,
  0xd000d0011c001c5ec8001c019c001c011dbaa622b575f6749563de84,
  0x1740178002c017c0020017c00d0018002620a51213ab5f676abe97ea8,
  0x19c01300000011c013000d00000011c00026e9363e9615682f279b97c,
  0x20013000d0012c00d0012c00d00020012e196a24ca61a178304d0239,
  0x130000000cc00d000d001d000d0001c00d1928d243a760a8ca32e7dd0,
  0x400040011c00d0011c00d000d000d00191a19c23864241700e830221,
  0x2884510031800d04e4800cc024000d0011d42835f28820a6ade7149f4,
  0x19c002c00d000d0033c011c019c011c00ce0d82a56af9e07edba15e0c,
  0x54010800d000cc02c400d0665000d000d2ad6ea1691a346cd921fdb8,
  0x19c002c005442d402600020011c5b4000d24d5aa2a789906ec7a65e44,
  0x4fd8010800d0011800d0001c00d00124011e98865cc685a8702a021239,
  0x19c00d003408f940248013400d0005401324d78a4ea5a707aed229dbc,
  0xd000d0021801280020002001300020012e195a234961a17037ca8239,
  0x19c00d0001c01205ec0011c00d0011c001e986ea2b7d95d748f755a84,
  0x20002000cc00d000d0002000d0002000d1bc54614546347919ca32b1,
  0x118002000d0014000d0002000d000215d7da2e919688ad563dd7c,
  0x1980150005400604b4801080240a7c000d16a9c1eb9361e6c92e29dbc,
  0xd00020002000d000d000d0002000cc0021516f2148d1517928c672b1,
  0x2000d000d0021c00d0002000cc002000620d50a0e7d9e06ac5279e0c,
  0x12c011c01cc000000d0001c000000d2b9831e87d15177188ad159,
  0xd0016401800188002c02600174002c017d4482a137daad76a5fafaa8,
  0xd000d000540060024800d0019c00000002347da539ba9d7db4f419d0,
  0x2400060a7c800604b4000d001980054010a705a9eb87a4d6c8a74b9bc,
  0x11c001c0234a45c89c002b4011c89c0012eb988214882416c19ce4239,
  0x130011c023400d0013000d0011c00d08e8e969362a9c1e26ed97e19bc,
  0xd000d000000334013000d0013002b400023482a5364a9d82b4fbe9d0,
  0x1c0060011c00d0830800cc830800d0001e445a9d35aa0d7291f3ca70,
  0xcc00d00124011800d00020019c00d0001e205e63c5e590770d4ad271,
  0x56c0006000d000d056c0001c0054001c00d16a641eb935e26cad229e44,
  0x19c00d000d0011800d0001c00cc01240021798823c64179772b435271,
  0x15802240224012c015801600224015800d2ad82a267d94484d4297ea8,
  0x19c002c00d000d00120011c001c020800ce0d7da56afa207ee4615df4,
  0xd00020002000d000d000d0002000cc0225cc5461c546448528c992b1,
  0x20002000d000d0002000200020002000cd905e6245e6207114ccb271,
  0x200020002002600020012c0020002000d1a16a240a62198d160df239,
  0xd000cc015001b40288011800d002a4001dbaab5ea731ba6cc7f64a48,
  0x1c012c000001cc000000d00000011c00d20cae5e8545f4772b462159,
  0xd00000002000d000d000d0002000cc001dcc82a539ba9d82b4f41a30,
  0x2c00206214001c0000002000000291a68824ba765a8796adddbc,
  0x20011800d000d0002000200000002000d1f65762e5a2468acf75597c,
  0x22400d0022401080224022400d002240226199624c5a1a18830430239,
  0x1c013000d0027000d0001c00d00226589ba3b55a4d85a37cd97c,
  0x6090000000d0000000cc001c00d00131bc5a9d3a5a0d7291fc3990,
  0x11c002c5b484054026000d0019c005400216a9362a641e26ed971ea44,
  0xd000cc011c02100238d88400d000bc0062b98d1f873291731d8c1299].map unpack⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_0 : Interval book193 0 36 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_36 : Interval book193 36 72 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_72 : Interval book193 72 108 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_108 : Interval book193 108 144 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_144 : Interval book193 144 180 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem line193_180 : Interval book193 180 194 := part (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 700000000 in
theorem test193 : Pass book193 := by
  refine ⟨⟨?_,?_⟩,(combine (combine (combine (combine (combine line193_0 line193_36) line193_72) line193_108) line193_144) line193_180)⟩
  · change Nat.Prime 193
    norm_num
  · decide +kernel

theorem covers193 {n : ℕ} (h : IsSquare (-(40*(n:ZMod 193)+19))) :
    IsSumOfGmPjPk 7 n 3 6 :=
  test193.holds h

end SevenMix.Hex

/-
A prime factor test for any third summand

A sufficient squarefree part is built using quadratic reciprocity and
the Chinese remainder theorem. Reduction of a positive binary form
of determinant 5 represents twice the residual integer.
-/
namespace SevenMix.Binary

open OeisA255916

private def splitPrime (p : ℕ) := p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9

private def splitPart (t : ℕ) := ∃ d s : ℕ, d^2*s=20*t+7 ∧ Squarefree s ∧
  ∀ p : ℕ, p.Prime → p ∣ s → splitPrime p

theorem reciprocity {p : ℕ} (hp : p%2=1) :
    jacobiSym (-5) p = ZMod.χ₄ p * jacobiSym ((p:ℤ)%5) 5 := by
  have odd := Nat.odd_iff.mpr hp
  rw [show (-5:ℤ)=(-1)*(↑(5:ℕ):ℤ) by norm_num,
      jacobiSym.mul_left,jacobiSym.at_neg_one odd,
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide) odd,
      jacobiSym.mod_left (p:ℤ) 5]
  rfl

theorem root_prime {p : ℕ} (hp : p.Prime) (h : splitPrime p) :
    IsSquare ((-5:ℤ):ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply ZMod.isSquare_of_jacobiSym_eq_one
  unfold splitPrime at h
  rw [reciprocity (by omega)]
  rcases h with h|h|h|h
  · rw [ZMod.χ₄_nat_one_mod_four (by omega),show (p:ℤ)%5=1 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four (by omega),show (p:ℤ)%5=3 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four (by omega),show (p:ℤ)%5=2 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega),show (p:ℤ)%5=4 by omega]
    norm_num

theorem root {s : ℕ} (sf : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → splitPrime p) :
    IsSquare ((-5:ℤ):ZMod s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s=1
    · subst s
      exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd hs
    obtain ⟨r,hr⟩ := root_prime hp (h p hp hps)
    let b := s/p
    have hb : p*b=s := Nat.mul_div_cancel' hps
    have sf' : Squarefree (p*b) := by rwa [hb]
    have hbs : b ∣ s := hb ▸ dvd_mul_left _ _
    obtain ⟨u,hu⟩ := ih b (Nat.div_lt_self (Nat.pos_of_ne_zero sf.ne_zero) hp.one_lt)
      sf'.of_mul_right (fun q hq d => h q hq (d.trans hbs))
    rw [←hb]
    let E := ZMod.chineseRemainder (Nat.coprime_of_squarefree_mul sf')
    refine ⟨E.symm (r,u),E.injective ?_⟩
    rw [map_intCast,map_mul,E.apply_symm_apply]
    exact Prod.ext hr hu

private def Models (m d a b c : ℤ) : Prop :=
  ∀ x y : ℤ, ∃ u v : ℤ, m*(a*x^2 + 2*b*x*y + c*y^2) = u^2+d*v^2

theorem reduce_binary {m d a b c : ℤ} (hd : 0<d) (ha : 0<a)
    (e : b^2+d=a*c) (f : Models m d a b c) :
    ∃ k u v : ℤ, 0<k ∧ 3*k^2≤4*d ∧ m*k=u^2+d*v^2 := by
  generalize hr : a.toNat=r
  induction r using Nat.strong_induction_on generalizing a b c with
  | h r ih =>
    by_cases hc : 3*a^2≤4*d
    · obtain ⟨u,v,h⟩ := f 1 0
      exact ⟨a,u,v,ha,hc,by simpa using h⟩
    let t := (b+a/2)/a
    let z := b-a*t
    let w := a*t^2-2*b*t+c
    have h : z^2+d=a*w := by unfold z w;linear_combination e
    have hw : 0<w := pos_of_mul_pos_right (h ▸ (by positivity : 0<z^2+d)) ha.le
    have hz : -a≤2*z ∧ 2*z≤a := by
      have eu := Int.emod_add_mul_ediv (b+a/2) a
      have low := Int.emod_nonneg (b+a/2) ha.ne'
      have high := Int.emod_lt_of_pos (b+a/2) ha
      unfold z t;omega
    have lt : w<a := by
      by_contra! hn
      nlinarith only [hc,h,mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤a+2*z by omega),
        mul_le_mul_of_nonneg_left hn ha.le]
    refine ih w.toNat (by omega) hw (by rw [mul_comm w];exact h) ?_ rfl
    intro x y
    obtain ⟨u,v,hv⟩ := f (y-t*x) x
    exact ⟨u,v,by unfold w z;linear_combination hv⟩

theorem norm {t : ℕ} (h : splitPart t) :
    ∃ a b : ℤ, 40*(t:ℤ)+14=a^2+5*b^2 := by
  obtain ⟨d,s,hs,sf,hp⟩ := h
  obtain ⟨b,c,e⟩ := Legendre.exists_sq_add_dvd s 5 (root sf hp)
  have f : Models s 5 s b c := by
    intro x y
    exact ⟨s*x+b*y,y,by linear_combination -y^2*e⟩
  have pos : 0 < (s:ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero sf.ne_zero)
  obtain ⟨k,u,v,hk,hk',g⟩ := reduce_binary (by decide) pos e f
  have k2 : k≤2 := by by_contra! hlt;nlinarith
  have e' : (d:ℤ)^2*s=20*(t:ℤ)+7 := by exact_mod_cast hs
  have j : (20*(t:ℤ)+7)*k=(d*u)^2+5*(d*v)^2 := by
    rw [←e']
    linear_combination (d:ℤ)^2*g
  have hk2 : k=2 := by
    by_contra ne
    rw [show k=1 by omega,mul_one] at j
    have a := congrArg (Int.castRingHom (ZMod 5)) j
    simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
      show (20:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at a
    exact (show ∀ x : ZMod 5, 7 ≠ x^2 by decide +kernel) _ a
  rw [hk2] at j
  exact ⟨d*u,d*v,by linear_combination j⟩

theorem convert {t n k y : ℕ} (e : t+Nat.polygonalNumber k y=n)
    (s : splitPart t) : IsSumOfGmPjPk 7 n 3 k := by
  obtain ⟨a,b,f⟩ := norm s
  have h := congrArg (Int.castRingHom (ZMod 40)) f
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 40)=0 by decide,zero_mul,zero_add] at h
  have test : ∀ u v : ZMod 40, u^2+5*v^2=14 →
      (u.val%10=3 ∨ u.val%10=7) ∧ v.val%2=1 := by decide +kernel
  obtain ⟨ha,hb⟩ := test _ _ h.symm
  have sa : (((a:ZMod 40).val:ℕ):ℤ)=a%40 := ZMod.val_intCast a
  have sb : (((b:ZMod 40).val:ℕ):ℤ)=b%40 := ZMod.val_intCast b
  obtain ⟨z,hz⟩ := hepta (a:=a) (by omega)
  obtain ⟨x,hx⟩ := triangle (b:=b) (by omega)
  exact ⟨z,x,y,by omega⟩

theorem prime {t : ℕ} (p : (20*t+7).Prime) : splitPart t := by
  refine ⟨1,_,by simp,p.squarefree,?_⟩
  intro q hq h
  rw [(Nat.prime_dvd_prime_iff_eq hq p).mp h]
  right;right;left;omega

end SevenMix.Binary

/- The prime test is also necessary. -/
namespace SevenMix.Binary
open OeisA255916

theorem inert {p : ℕ} (h : ¬splitPrime p) (h₂ : ¬p ∣ 2) (h₅ : ¬p ∣ 5)
    (hp : p.Prime) : ¬IsSquare ((-5:ℤ):ZMod p) := by
  have u : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (fun e => h₂ (e ▸ dvd_refl _)))
  have v : p%5≠0 := by
    intro h0
    exact h₅ (dvd_of_eq ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [reciprocity u]
  unfold splitPrime at h
  rcases (show p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19 by omega) with g|g|g|g
  · rw [ZMod.χ₄_nat_three_mod_four (by omega),show (p:ℤ)%5=1 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega),show (p:ℤ)%5=3 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_one_mod_four (by omega),show (p:ℤ)%5=2 by omega]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four (by omega),show (p:ℤ)%5=4 by omega]
    norm_num

theorem even_order {p r : ℕ} (hp : p.Prime) (odd : ¬p ∣ 2) (hr : ¬p ∣ r)
    (ns : ¬IsSquare ((-5:ℤ):ZMod p)) {d : ℕ} (hd : 0<d) {a b : ℤ}
    (e : 2*(d:ℤ)^2*((p:ℤ)*r)=a^2+5*b^2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  induction d using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    have ep := congrArg (Int.castRingHom (ZMod p)) e
    simp only [map_mul,map_add,map_pow,map_ofNat,Int.coe_castRingHom,
      Int.cast_natCast,ZMod.natCast_self,zero_mul,mul_zero] at ep
    have zb : (b:ZMod p)=0 := by
      by_contra nb
      apply ns
      refine ⟨a/b,?_⟩
      push_cast
      rw [← sq,div_pow]
      apply (eq_div_iff (pow_ne_zero _ nb)).mpr
      linear_combination ep
    have za : (a:ZMod p)=0 := by
      rw [zb] at ep
      simpa using ep.symm
    obtain ⟨x,ex⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp za
    obtain ⟨y,ey⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp zb
    rw [ex,ey] at e
    have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have eq : 2*(d:ℤ)^2*r=p*(x^2+5*y^2) := by
      apply mul_left_cancel₀ pn
      linear_combination e
    have dv : p ∣ 2*d^2*r := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      exact ⟨_,eq⟩
    have pd := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ((hp.dvd_mul.mp dv).resolve_right hr)).resolve_left odd)
    let k := d/p
    have kd : d=p*k := (Nat.mul_div_cancel' pd).symm
    have pos : 0<k := by
      by_contra! g
      rw [Nat.eq_zero_of_le_zero g,mul_zero] at kd
      omega
    apply ih k (Nat.div_lt_self hd hp.one_lt) pos (a:=x) (b:=y)
    rw [kd] at eq
    push_cast at eq
    apply mul_left_cancel₀ pn
    linear_combination eq

theorem split_of_norm {t : ℕ} {a b : ℤ} (e : 40*(t:ℤ)+14=a^2+5*b^2) : splitPart t := by
  obtain ⟨s,d,eq,sf⟩ := Nat.sq_mul_squarefree (20*t+7)
  refine ⟨d,s,eq,sf,?_⟩
  intro p hp h
  have dv : p ∣ 20*t+7 := by rw [←eq];exact dvd_mul_of_dvd_right h _
  have odd : ¬p ∣ 2 := by
    intro u
    rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp u] at dv
    omega
  have five : ¬p ∣ 5 := by
    intro u
    rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp u] at dv
    omega
  by_contra no
  obtain ⟨r,rfl⟩ := h
  have hr : ¬p ∣ r := by
    intro f
    have v := Nat.coprime_of_squarefree_mul sf
    exact hp.not_dvd_one (v.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) f)
  have hd : 0<d := by
    by_contra! h0
    rw [show d=0 by omega] at eq
    simp at eq
  apply even_order hp odd hr (inert no odd five hp) hd (a:=a) (b:=b)
  have j : (d:ℤ)^2*(p*r)=20*(t:ℤ)+7 := by exact_mod_cast eq
  linear_combination 2*j+e

theorem iff_split {n k : ℕ} : IsSumOfGmPjPk 7 n 3 k ↔
    ∃ y t : ℕ, t+Nat.polygonalNumber k y=n ∧ splitPart t := by
  constructor
  · rintro ⟨z,x,y,rfl⟩
    refine ⟨y,_,rfl,split_of_norm (a:=10*z-3) (b:=2*x+1) ?_⟩
    have positive : 0≤5*z^2-3*z := by
      by_cases hn : z≤0
      · nlinarith only [sq_nonneg z,hn]
      · nlinarith only [mul_nonneg (by omega : 0≤z) (by omega : 0≤z-1)]
    have h : 2 ∣ 5*z^2-3*z := by
      have q := Int.emod_two_eq_zero_or_one z
      rw [Int.dvd_iff_emod_eq_zero, sq, Int.sub_emod, Int.mul_emod, Int.mul_emod 3,
        Int.mul_emod z]
      rcases q with q|q <;> rw [q] <;> decide
    rw [Nat.cast_add]
    change 40*(((((5*z^2-3*z)/2).toNat:ℕ):ℤ)+(Nat.polygonalNumber 3 x:ℤ))+14=_
    rw [Int.toNat_of_nonneg (by omega)]
    have u := cast_two_mul_polygonal 3 x
    norm_num at u
    linear_combination 20*Int.mul_ediv_cancel' h + 20*u
  rintro ⟨y,t,e,s⟩
  exact convert e s

end SevenMix.Binary

/-
Cover consecutive intervals by sums of three polygonal numbers

A set bit witnesses an actual representation. Each tile contains a small
block of signed indices with a common offset. The second mask adds ordinary
k-gonal numbers. As the j-gonal term advances, shift the result by the
difference between consecutive j-gonal numbers. The lower bits now cover
the interval up to the next j-gonal number.
-/
namespace SevenMix.Finite

open OeisA255916

private def signIndex (i : ℕ) : ℤ := if i%2=0 then -((i/2:ℕ):ℤ) else ((i/2:ℕ):ℤ)+1

private def g (m i : ℕ) := Nat.generalizedPolygonalNumber m (signIndex i)

private def delta (j i : ℕ) := (j-2)*i+1

theorem w_succ (j i : ℕ) :
    Nat.polygonalNumber j (i+1)=Nat.polygonalNumber j i+delta j i := by
  cases i with
  | zero => simp [delta]
  | succ n =>
    simp only [Nat.polygonalNumber,Nat.add_one_sub_one,delta]
    have h : (j-2)*(n+1+1)*(n+1)=(j-2)*(n+1)*n+2*((j-2)*(n+1)) := by ring
    rw [h];omega

theorem w_mono (j : ℕ) : Monotone (Nat.polygonalNumber j) :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

theorem band {m j k b skip count blocks shifts d : ℕ} :
    let f := g m
    let w := Nat.polygonalNumber j
    let pen := Nat.polygonalNumber k
    let width := delta j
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
      IsSumOfGmPjPk m n j k := by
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
      exact ⟨t,0,by simpa [pen] using ht⟩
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
    rw [show w (y+1) = w y + width y from w_succ j y,add_assoc]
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
  have mono : Monotone w := w_mono j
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
    exact ⟨signIndex t,y,z,h⟩

theorem glue {m j k a b c : ℕ}
    (left : ∀ n : ℕ, a≤n → n<b → IsSumOfGmPjPk m n j k)
    (right : ∀ n : ℕ, b≤n → n<c → IsSumOfGmPjPk m n j k) :
    ∀ n : ℕ, a≤n → n<c → IsSumOfGmPjPk m n j k := by
  intro n hn hc
  rcases lt_or_ge n b with h|h
  · exact left n hn h
  exact right n h hc

end SevenMix.Finite

namespace SevenMix.Finite
open OeisA255916

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart0 : ∀ n : ℕ, 0≤n → n<27680520 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=0) (skip:=0) (count:=2480)
    (blocks:=5) (shifts:=220) (d:=78079) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=2444) (skip:=36) (count:=2516)
    (blocks:=8) (shifts:=343) (d:=168609) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=4917) (skip:=43) (count:=2523)
    (blocks:=9) (shifts:=398) (d:=266275) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart3 : ∀ n : ℕ, 27680520≤n → n<110714640 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=7400) (skip:=40) (count:=2520)
    (blocks:=11) (shifts:=470) (d:=339985) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=9880) (skip:=40) (count:=2520)
    (blocks:=13) (shifts:=556) (d:=458669) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=12338) (skip:=62) (count:=2542)
    (blocks:=15) (shifts:=649) (d:=923949) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart6 : ∀ n : ℕ, 110714640≤n → n<249102360 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=14832) (skip:=48) (count:=2528)
    (blocks:=16) (shifts:=717) (d:=803662) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=17309) (skip:=51) (count:=2531)
    (blocks:=16) (shifts:=717) (d:=981945) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=19793) (skip:=47) (count:=2527)
    (blocks:=16) (shifts:=702) (d:=983227) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart9 : ∀ n : ℕ, 249102360≤n → n<442843680 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=22262) (skip:=58) (count:=2538)
    (blocks:=19) (shifts:=821) (d:=1421685) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=24748) (skip:=52) (count:=2532)
    (blocks:=19) (shifts:=821) (d:=1427428) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=27235) (skip:=45) (count:=2525)
    (blocks:=19) (shifts:=829) (d:=1349353) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart12 : ∀ n : ℕ, 442843680≤n → n<691938600 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=29712) (skip:=48) (count:=2528)
    (blocks:=20) (shifts:=894) (d:=1529146) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=32166) (skip:=74) (count:=2554)
    (blocks:=21) (shifts:=945) (d:=2537818) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=34668) (skip:=52) (count:=2532)
    (blocks:=22) (shifts:=949) (d:=1846920) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart15 : ∀ n : ℕ, 691938600≤n → n<996387120 → IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (band (m:=7) (j:=3) (k:=6) (b:=37153) (skip:=47) (count:=2527)
    (blocks:=23) (shifts:=1032) (d:=1793401) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=6) (b:=39620) (skip:=60) (count:=2540)
    (blocks:=23) (shifts:=1032) (d:=2474473) (by decide +kernel)))
    (band (m:=7) (j:=3) (k:=6) (b:=42106) (skip:=54) (count:=2534)
    (blocks:=23) (shifts:=1014) (d:=2353348) (by decide +kernel)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem sixPart18 : ∀ n : ℕ, 996387120≤n → n<1000006281 → IsSumOfGmPjPk 7 n 3 6 :=
  (band (m:=7) (j:=3) (k:=6) (b:=44602) (skip:=38) (count:=119)
    (blocks:=23) (shifts:=1014) (d:=1735167) (by decide +kernel))

theorem row6 {n : ℕ} (h : n<1000000001) : IsSumOfGmPjPk 7 n 3 6 :=
  (glue (glue (glue (glue (glue (glue sixPart0 sixPart3) sixPart6) sixPart9) sixPart12) sixPart15) sixPart18) n (Nat.zero_le n) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row7 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 7 :=
  (glue (glue (band (m:=7) (j:=3) (k:=7) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=229) (d:=123337) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=7) (b:=2421) (skip:=59) (count:=2539)
      (blocks:=9) (shifts:=346) (d:=284001) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=7) (b:=4899) (skip:=61) (count:=2541)
      (blocks:=11) (shifts:=437) (d:=454627) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=7) (b:=7371) (skip:=69) (count:=2549)
      (blocks:=14) (shifts:=532) (d:=684195) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row8 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 8 :=
  (glue (glue (band (m:=7) (j:=3) (k:=8) (b:=0) (skip:=0) (count:=2480)
      (blocks:=5) (shifts:=171) (d:=69786) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=8) (b:=2446) (skip:=34) (count:=2514)
      (blocks:=7) (shifts:=244) (d:=160132) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=8) (b:=4917) (skip:=43) (count:=2523)
      (blocks:=9) (shifts:=302) (d:=279887) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=8) (b:=7407) (skip:=33) (count:=2513)
      (blocks:=11) (shifts:=390) (d:=332716) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row9 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 9 :=
  (glue (glue (band (m:=7) (j:=3) (k:=9) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=185) (d:=100833) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=9) (b:=2414) (skip:=66) (count:=2546)
      (blocks:=9) (shifts:=305) (d:=307576) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=9) (b:=4917) (skip:=43) (count:=2523)
      (blocks:=11) (shifts:=353) (d:=310416) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=9) (b:=7385) (skip:=55) (count:=2535)
      (blocks:=12) (shifts:=391) (d:=452401) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row10 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 10 :=
  (glue (glue (band (m:=7) (j:=3) (k:=10) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=205) (d:=104988) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=10) (b:=2424) (skip:=56) (count:=2536)
      (blocks:=10) (shifts:=291) (d:=238762) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=10) (b:=4889) (skip:=71) (count:=2551)
      (blocks:=12) (shifts:=359) (d:=459379) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=10) (b:=7378) (skip:=62) (count:=2542)
      (blocks:=14) (shifts:=444) (d:=544176) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row11 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 11 :=
  (glue (glue (band (m:=7) (j:=3) (k:=11) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=155) (d:=87123) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=11) (b:=2435) (skip:=45) (count:=2525)
      (blocks:=8) (shifts:=239) (d:=204487) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=11) (b:=4914) (skip:=46) (count:=2526)
      (blocks:=10) (shifts:=284) (d:=327344) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=11) (b:=7390) (skip:=50) (count:=2530)
      (blocks:=12) (shifts:=342) (d:=489247) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row12 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 12 :=
  (glue (glue (band (m:=7) (j:=3) (k:=12) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=166) (d:=144823) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=12) (b:=2421) (skip:=59) (count:=2539)
      (blocks:=11) (shifts:=288) (d:=268241) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=12) (b:=4888) (skip:=72) (count:=2552)
      (blocks:=12) (shifts:=320) (d:=392377) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=12) (b:=7377) (skip:=63) (count:=2543)
      (blocks:=15) (shifts:=411) (d:=594340) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row13 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 13 :=
  (glue (glue (band (m:=7) (j:=3) (k:=13) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=168) (d:=126441) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=13) (b:=2420) (skip:=60) (count:=2540)
      (blocks:=10) (shifts:=265) (d:=285681) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=13) (b:=4879) (skip:=81) (count:=2561)
      (blocks:=12) (shifts:=321) (d:=499707) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=13) (b:=7372) (skip:=68) (count:=2548)
      (blocks:=15) (shifts:=399) (d:=571356) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row14 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 14 :=
  (glue (glue (band (m:=7) (j:=3) (k:=14) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=148) (d:=102756) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=14) (b:=2430) (skip:=50) (count:=2530)
      (blocks:=9) (shifts:=232) (d:=219018) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=14) (b:=4901) (skip:=59) (count:=2539)
      (blocks:=11) (shifts:=267) (d:=418807) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=14) (b:=7381) (skip:=59) (count:=2539)
      (blocks:=13) (shifts:=328) (d:=557508) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row15 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 15 :=
  (glue (glue (band (m:=7) (j:=3) (k:=15) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=163) (d:=141696) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=15) (b:=2391) (skip:=89) (count:=2569)
      (blocks:=11) (shifts:=255) (d:=406461) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=15) (b:=4888) (skip:=72) (count:=2552)
      (blocks:=13) (shifts:=308) (d:=530566) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=15) (b:=7366) (skip:=74) (count:=2554)
      (blocks:=15) (shifts:=376) (d:=662977) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row16 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 16 :=
  (glue (glue (band (m:=7) (j:=3) (k:=16) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=153) (d:=152670) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=16) (b:=2411) (skip:=69) (count:=2549)
      (blocks:=10) (shifts:=221) (d:=277129) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=16) (b:=4891) (skip:=69) (count:=2549)
      (blocks:=12) (shifts:=287) (d:=466228) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=16) (b:=7368) (skip:=72) (count:=2552)
      (blocks:=15) (shifts:=341) (d:=717945) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row17 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 17 :=
  (glue (glue (band (m:=7) (j:=3) (k:=17) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=139) (d:=120666) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=17) (b:=2422) (skip:=58) (count:=2538)
      (blocks:=9) (shifts:=203) (d:=245384) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=17) (b:=4902) (skip:=58) (count:=2538)
      (blocks:=12) (shifts:=262) (d:=398592) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=17) (b:=7380) (skip:=60) (count:=2540)
      (blocks:=14) (shifts:=307) (d:=539165) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row18 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 18 :=
  (glue (glue (band (m:=7) (j:=3) (k:=18) (b:=0) (skip:=0) (count:=2480)
      (blocks:=8) (shifts:=161) (d:=134743) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=18) (b:=2401) (skip:=79) (count:=2559)
      (blocks:=10) (shifts:=222) (d:=357910) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=18) (b:=4855) (skip:=105) (count:=2585)
      (blocks:=14) (shifts:=306) (d:=707163) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=18) (b:=7347) (skip:=93) (count:=2573)
      (blocks:=15) (shifts:=337) (d:=887818) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row19 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 19 :=
  (glue (glue (band (m:=7) (j:=3) (k:=19) (b:=0) (skip:=0) (count:=2480)
      (blocks:=8) (shifts:=158) (d:=153928) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=19) (b:=2389) (skip:=91) (count:=2571)
      (blocks:=11) (shifts:=239) (d:=399747) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=19) (b:=4865) (skip:=95) (count:=2575)
      (blocks:=14) (shifts:=292) (d:=677341) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=19) (b:=7294) (skip:=146) (count:=2626)
      (blocks:=17) (shifts:=354) (d:=1386318) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row21 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 21 :=
  (glue (glue (band (m:=7) (j:=3) (k:=21) (b:=0) (skip:=0) (count:=2480)
      (blocks:=8) (shifts:=151) (d:=202141) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=21) (b:=2394) (skip:=86) (count:=2566)
      (blocks:=12) (shifts:=240) (d:=335242) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=21) (b:=4853) (skip:=107) (count:=2587)
      (blocks:=14) (shifts:=292) (d:=764602) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=21) (b:=7338) (skip:=102) (count:=2582)
      (blocks:=16) (shifts:=316) (d:=895759) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row22 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 22 :=
  (glue (glue (band (m:=7) (j:=3) (k:=22) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=135) (d:=164575) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=22) (b:=2362) (skip:=118) (count:=2598)
      (blocks:=12) (shifts:=225) (d:=428826) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=22) (b:=4859) (skip:=101) (count:=2581)
      (blocks:=14) (shifts:=277) (d:=687531) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=22) (b:=7317) (skip:=123) (count:=2603)
      (blocks:=17) (shifts:=332) (d:=1076185) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row23 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 23 :=
  (glue (glue (band (m:=7) (j:=3) (k:=23) (b:=0) (skip:=0) (count:=2480)
      (blocks:=6) (shifts:=116) (d:=121907) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=23) (b:=2418) (skip:=62) (count:=2542)
      (blocks:=10) (shifts:=181) (d:=258451) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=23) (b:=4887) (skip:=73) (count:=2553)
      (blocks:=12) (shifts:=225) (d:=500307) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=23) (b:=7361) (skip:=79) (count:=2559)
      (blocks:=13) (shifts:=250) (d:=715216) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row24 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 24 :=
  (glue (glue (band (m:=7) (j:=3) (k:=24) (b:=0) (skip:=0) (count:=2480)
      (blocks:=8) (shifts:=148) (d:=175608) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=24) (b:=2377) (skip:=103) (count:=2583)
      (blocks:=12) (shifts:=216) (d:=434370) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=24) (b:=4865) (skip:=95) (count:=2575)
      (blocks:=14) (shifts:=254) (d:=632163) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=24) (b:=7347) (skip:=93) (count:=2573)
      (blocks:=18) (shifts:=333) (d:=901351) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row26 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 26 :=
  (glue (glue (band (m:=7) (j:=3) (k:=26) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=120) (d:=159393) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=26) (b:=2406) (skip:=74) (count:=2554)
      (blocks:=11) (shifts:=165) (d:=321432) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=26) (b:=4893) (skip:=67) (count:=2547)
      (blocks:=13) (shifts:=228) (d:=451048) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=26) (b:=7344) (skip:=96) (count:=2576)
      (blocks:=16) (shifts:=283) (d:=908476) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row27 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 27 :=
  (glue (glue (band (m:=7) (j:=3) (k:=27) (b:=0) (skip:=0) (count:=2480)
      (blocks:=9) (shifts:=152) (d:=286218) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=27) (b:=2366) (skip:=114) (count:=2594)
      (blocks:=12) (shifts:=202) (d:=502918) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=27) (b:=4860) (skip:=100) (count:=2580)
      (blocks:=15) (shifts:=267) (d:=697947) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=27) (b:=7295) (skip:=145) (count:=2625)
      (blocks:=18) (shifts:=325) (d:=1398093) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row29 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 29 :=
  (glue (glue (band (m:=7) (j:=3) (k:=29) (b:=0) (skip:=0) (count:=2480)
      (blocks:=7) (shifts:=118) (d:=145602) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=29) (b:=2401) (skip:=79) (count:=2559)
      (blocks:=11) (shifts:=187) (d:=377447) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=29) (b:=4864) (skip:=96) (count:=2576)
      (blocks:=13) (shifts:=214) (d:=679524) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=29) (b:=7349) (skip:=91) (count:=2571)
      (blocks:=15) (shifts:=254) (d:=866864) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem row30 {n : ℕ} (h : n<49208160) : IsSumOfGmPjPk 7 n 3 30 :=
  (glue (glue (band (m:=7) (j:=3) (k:=30) (b:=0) (skip:=0) (count:=2480)
      (blocks:=8) (shifts:=127) (d:=204466) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=30) (b:=2380) (skip:=100) (count:=2580)
      (blocks:=12) (shifts:=191) (d:=476985) (by decide +kernel)))
    (glue (band (m:=7) (j:=3) (k:=30) (b:=4861) (skip:=99) (count:=2579)
      (blocks:=14) (shifts:=238) (d:=737883) (by decide +kernel))
    (band (m:=7) (j:=3) (k:=30) (b:=7313) (skip:=127) (count:=2607)
      (blocks:=18) (shifts:=298) (d:=1245886) (by decide +kernel))))
    n (Nat.zero_le n) (lt_of_lt_of_le h (by decide))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem listed {k : ℕ} (hk : (3,k) ∈ sunPolygonalPairsSet1) (hs : 7≤k) :
    k ∈ ([7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,29,30] : List ℕ) := by
  have test : ∀ p ∈ sunPolygonalPairsSet1, p.1=3 → 7≤p.2 →
      p.2 ∈ ([7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,29,30] : List ℕ) := by decide +kernel
  exact test _ hk rfl hs

theorem small {k n : ℕ} (hk : (3,k) ∈ sunPolygonalPairsSet1) (hs : 7≤k)
    (hn : n<49208160) : IsSumOfGmPjPk 7 n 3 k := by
  have h := listed hk hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row7 hn
  · exact row8 hn
  · exact row9 hn
  · exact row10 hn
  · exact row11 hn
  · exact row12 hn
  · exact row13 hn
  · exact row14 hn
  · exact row15 hn
  · exact row16 hn
  · exact row17 hn
  · exact row18 hn
  · exact row19 hn
  · exact row21 hn
  · exact row22 hn
  · exact row23 hn
  · exact row24 hn
  · exact row26 hn
  · exact row27 hn
  · exact row29 hn
  · exact row30 hn

end SevenMix.Finite

open SevenMix

theorem common {n k : ℕ} (bad : ¬OeisA255916.IsSumOfGmPjPk 7 n 3 k) :
    ∀ t : ℕ, t=n ∨ t+1=n → ¬Binary.splitPart t := by
  intro t ht gt
  apply bad
  rcases ht with ht|ht
  · exact Binary.convert (y:=0) (by simpa [Nat.polygonalNumber] using ht) gt
  · exact Binary.convert (y:=1) (by simpa [Nat.polygonalNumber] using ht) gt

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_2_R1_H1_R1.H1 := by
  intro hexagonal sieve k hk n
  have hk3 : 3≤k := by
    have test : ∀ p ∈ OeisA255916.sunPolygonalPairsSet1, 3≤p.2 := by decide +kernel
    exact test _ hk
  by_contra bad
  have off := common bad
  apply bad
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|rfl|h
  · exact three n
  · exact four n
  · exact five n
  · by_cases lo : n<1000000001
    · exact SevenMix.Finite.row6 lo
    have no : ∀ p ∈ ([3,7,11,13,17,19,23,29,31,89,97,101,107,131,137,151,179,193] : List ℕ),
        ¬IsSquare (-(40*(n:ZMod p)+19)) := by
      intro p hp hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact bad (Hex.covers3 hs)
      · exact bad (Hex.covers7 hs)
      · exact bad (Hex.covers11 hs)
      · exact bad (Hex.covers13 hs)
      · exact bad (Hex.covers17 hs)
      · exact bad (Hex.covers19 hs)
      · exact bad (Hex.covers23 hs)
      · exact bad (Hex.covers29 hs)
      · exact bad (Hex.covers31 hs)
      · exact bad (Hex.covers89 hs)
      · exact bad (Hex.covers97 hs)
      · exact bad (Hex.covers101 hs)
      · exact bad (Hex.covers107 hs)
      · exact bad (Hex.covers131 hs)
      · exact bad (Hex.covers137 hs)
      · exact bad (Hex.covers151 hs)
      · exact bad (Hex.covers179 hs)
      · exact bad (Hex.covers193 hs)
    obtain ⟨a,b,c,e,hc,le⟩ := hexagonal n (by omega) no off
    exact six_of_small e hc le
  by_cases lo : n<49208160
  · exact SevenMix.Finite.small hk h lo
  obtain ⟨y,t,d,s,_,e,g,sf,hp⟩ := sieve k hk h n (le_of_not_gt lo) off
  exact Binary.convert e ⟨d,s,g,sf,hp⟩

end OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1
