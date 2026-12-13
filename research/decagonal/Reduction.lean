import OMAReductions.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction OeisA255916.conjecture_2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @jmillertasirio

/-!
# A255916, one generalized heptagonal number and two squares

This refines @zipzagster's first step. The argument is independent
of the transfer between the two forms in She and Wu, Lemma 2.2(i).

* A sweep with bit masks proves every case through n = 10^9.
* A binary reduction with determinant 10 handles primes and, more
  generally, a square root of -10 modulo m = 40n+9.
* Start with Legendre's theorem as credited below and put the odd
  coordinate first. Its square being 4 mod 5 suffices, by division
  of the other two coordinates by a Gaussian integer of norm 10.
  If m has a nontrivial square factor, a suitable integral quaternion
  rotation achieves this after changing signs or switching coordinates.
* Otherwise a counterexample has, up to symmetry, only the residues
  (1,2,2) and (0,0,2) mod 5. In each case there are two integral
  moves of denominator 5, each with three possible outcomes. Record
  isotropic directions at p perpendicular to the current point. A
  nonzero square root of -m yields two distinct directions. At 3
  one direction suffices. For the harder primes record a short path
  of successive p-moves, skipping a single direction at each step.
  The commutation identities in joined transport these paths at 5.
* The finite certificates eliminate states by decreasing ranks. The
  survivors carry explicit primitive axes. At each move the point
  and axis transform together up to sign, so their cross product is
  divisible by every power of 5. Two rows come from the two moves
  and the third from perpendicularity. Thus a squarefree m would
  equal the norm of the axis, violating its size or congruence.

All transition tables, ranks, axis identities, and finite bounds
are checked in the kernel.
-/

namespace OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1_H1_R1

/-- The unramified tail. At all twelve primes, -m is a nonsquare. -/
def H1 : Prop := ∀ m : ℕ, 40000000009 < m → m%120=49 → Squarefree m →
    ¬m.Prime → ¬IsSquare ((-10:ℤ) : ZMod m) →
    (∀ p ∈ ([7,11,13,17,19,23,31,37,43,47,53,71] : List ℕ),
      ¬ ∃ r : ZMod p, r^2= -(m:ZMod p)) →
    ∃ a b c : ℤ, (m:ℤ)=a^2+10*b^2+10*c^2

/-- The ramified tail. At least one prime divides m, and there is
no nonzero square root at any of the twelve. -/
def H2 : Prop := ∀ m : ℕ, 40000000009 < m → m%120=49 → Squarefree m →
    ¬m.Prime → ¬IsSquare ((-10:ℤ) : ZMod m) →
    (∃ p ∈ ([7,11,13,17,19,23,31,37,43,47,53,71] : List ℕ), p ∣ m) →
    (∀ p ∈ ([7,11,13,17,19,23,31,37,43,47,53,71] : List ℕ),
      ¬ ∃ r : ZMod p, r≠0 ∧ r^2= -(m:ZMod p)) →
    ∃ a b c : ℤ, (m:ℤ)=a^2+10*b^2+10*c^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166). Only the three-square theorem is needed here.

open MeasureTheory

namespace Ten.Legendre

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

end Ten.Legendre

/- Integral triples and normal directions at a prime. -/

namespace Ten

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

private def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

private def V.zero : V := ⟨0,0,0⟩

private def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

private def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
private def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
private def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
private def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
private def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
private def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩

private def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

private def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

private def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

private def pair (u v : V) : ℤ := u.dot v

private def Q (u : V) : ℤ := pair u u

private def V.red (r : V) (m : ℤ) : V := ⟨r.x%m,r.y%m,r.z%m⟩

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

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

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_row (r : V) (A : M) (t : V) : (r.row A).dot t = r.dot (A.ev t) := by
  simp only [V.row, M.c₁, M.c₂, M.c₃, M.ev, V.dot]; ring

theorem red_dot {t u : V} {m : ℤ} (h : t.red m = u.red m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : t.red m = u.red m) (A : M) :
    (A.ev t).red m = (A.ev u).red m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_self (v : V) (m : ℤ) : (v.red m).red m = v.red m := by
  simp [V.red]

theorem V.scale_scale (v : V) (a b : ℤ) :
    (v.scale a).scale b = v.scale (a*b) := by simp [V.scale,mul_assoc]

theorem V.scale_cancel {x y : V} {k : ℤ} (nz : k ≠ 0)
    (e : x.scale k = y.scale k) : x = y :=
  V.ext (mul_right_cancel₀ nz (congrArg V.x e))
    (mul_right_cancel₀ nz (congrArg V.y e)) (mul_right_cancel₀ nz (congrArg V.z e))

private def aligns (p : ℤ) (u r : V) : Bool :=
  decide ((u.cross r).red p=V.zero) && decide (u.red p≠V.zero)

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

private def M.dual (A : M) : M := ⟨A.v.cross A.w,A.w.cross A.u,A.u.cross A.v⟩

theorem dual_cross (A : M) (x y : V) :
    A.dual.ev (x.cross y) = (A.ev x).cross (A.ev y) := by
  apply V.ext <;> simp only [M.dual,M.ev,V.cross,V.dot] <;> ring

theorem cross_scale (x y : V) (c d : ℤ) :
    (x.scale c).cross (y.scale d) = (x.cross y).scale (c*d) := by
  apply V.ext <;> simp only [V.scale,V.cross] <;> ring

theorem perpendicular (x y : V) : x.dot (x.cross y) = 0 := by
  simp only [V.dot,V.cross];ring

private def Multiple (d : ℤ) (x : V) : Prop := d ∣ x.x ∧ d ∣ x.y ∧ d ∣ x.z

theorem Multiple.image {d : ℤ} {x : V} (h : Multiple d x) (A : M) : Multiple d (A.ev x) :=
  ⟨dot_of_dvd _ h.1 h.2.1 h.2.2,dot_of_dvd _ h.1 h.2.1 h.2.2,dot_of_dvd _ h.1 h.2.1 h.2.2⟩

theorem Multiple.scale {d : ℤ} {x : V} (h : Multiple d x) (c : ℤ) :
    Multiple (d*c) (x.scale c) :=
  ⟨mul_dvd_mul h.1 (dvd_refl _),mul_dvd_mul h.2.1 (dvd_refl _),mul_dvd_mul h.2.2 (dvd_refl _)⟩

private def isometry (p : ℤ) (A : M) : Bool :=
  decide (Q A.c₁=p*p) && decide (Q A.c₂=p*p) && decide (Q A.c₃=p*p) &&
  decide (A.c₁.dot A.c₂=0) && decide (A.c₁.dot A.c₃=0) && decide (A.c₂.dot A.c₃=0) &&
  (decide (A.dual=A.scale p) || decide (A.dual=A.scale (-p)))

theorem preserve {p : ℤ} {A : M} (h : isometry p A) {t y : V}
    (hp : p≠0) (e : A.ev t=y.scale p) : Q y=Q t := by
  simp only [isometry,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,_⟩
  apply mul_right_cancel₀ (mul_ne_zero hp hp)
  have he := expand A t
  rw [e,a,b,c] at he
  simp only [Q,pair,V.dot,V.scale] at he d f g ⊢
  rw [d,f,g] at he
  linear_combination he

private def sample (p : ℤ) (A : M) : V :=
  if A.u.red p≠V.zero then A.u else if A.v.red p≠V.zero then A.v else A.w

theorem ev_scaled (A : M) (d : ℤ) (t : V) : (A.scale d).ev t=(A.ev t).scale d := by
  apply V.ext <;> simp only [M.ev,M.scale,V.scale,V.dot] <;> ring

theorem next_power {p : ℤ} {A : M} (h : isometry p A) (hp : p≠0)
    {x t y w : V} (ex : A.ev x=y.scale p ∨ A.ev x=y.scale (-p))
    (et : A.ev t=w.scale p) {k : ℕ} (ih : Multiple (p^k) (y.cross w)) :
    p^(k+1) ∣ (sample p A).dot (x.cross t) := by
  have e := dual_cross A x t
  rw [et] at e
  simp only [isometry,Bool.and_eq_true] at h
  have hh := h.2
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  have he : A.ev (x.cross t)=(y.cross w).scale p ∨
      A.ev (x.cross t)=(y.cross w).scale (-p) := by
    rcases ex with a|a <;> rcases hh with b|b <;> rw [a,b,cross_scale,ev_scaled] at e
    · exact Or.inl (V.scale_cancel hp (by rw [e,V.scale_scale]))
    · right
      apply V.scale_cancel (neg_ne_zero.mpr hp)
      rw [e,V.scale_scale,neg_mul_neg]
    · exact Or.inr (V.scale_cancel hp (by rw [e,V.scale_scale]))
    · left
      apply V.scale_cancel (neg_ne_zero.mpr hp)
      rw [e,V.scale_scale,neg_mul,mul_neg]
  have hd : Multiple (p^(k+1)) (A.ev (x.cross t)) := by
    rw [pow_succ]
    rcases he with a|a
    · rw [a];exact ih.scale _
    rw [a]
    have w' := ih.scale (-p)
    rw [mul_neg] at w'
    simpa only [Multiple,neg_dvd] using w'
  unfold sample
  split
  · exact hd.1
  split
  · exact hd.2.1
  exact hd.2.2

end Ten

/- Intersect an isotropic conic with a plane. The two intersection
parameters are distinct for a nonzero square root of the discriminant. -/
namespace Ten

private def normal (u v y z : ℤ) : V :=
  ⟨-(y^2+z^2),u*(y^2-z^2)+2*v*y*z,v*(z^2-y^2)+2*u*y*z⟩

private def param (u v : ℤ) (i : ℕ) : V :=
  if i=0 then normal u v 0 1 else normal u v 1 (i-1:ℕ)

private def Split (p m : ℕ) : Prop := ∃ r : ZMod p, r≠0 ∧ r^2= -(m:ZMod p)

theorem roots {F : Type*} [Field F] {u v a b c r : F} (h₂ : (2:F)≠0)
    (hu : u^2+v^2+1=0) (h : r^2= -(a^2+b^2+c^2)) :
    let f := fun i : F => -(1+i^2)*a+(u*(1-i^2)+2*v*i)*b+(v*(i^2-1)+2*u*i)*c
    (-a-u*b+v*c=0 ∧ (r≠0 → ∃ i, f i=0)) ∨
      ∃ i j : F, f i=0 ∧ f j=0 ∧ (r≠0 → i≠j) := by
  intro f
  let A := -a+u*b-v*c
  let B := u*c+v*b
  let C := -a-u*b+v*c
  have e : B^2-A*C=r^2 := by
    dsimp [A,B,C]
    linear_combination (b^2+c^2)*hu - h
  have spec (i : F) : f i=A+2*B*i+C*i^2 := by unfold f A B C;ring
  by_cases hc : C=0
  · refine Or.inl ⟨hc,?_⟩
    intro hr
    have hb : B≠0 := by
      intro he
      rw [he,hc,mul_zero,zero_pow (by decide : 2≠0),sub_zero] at e
      exact pow_ne_zero 2 hr e.symm
    refine ⟨-A/(2*B),?_⟩
    rw [spec,hc,zero_mul,mul_div_cancel₀ _ (mul_ne_zero h₂ hb)]
    ring
  let i := (r-B)/C
  let j := (-r-B)/C
  have ei : i*C=r-B := div_mul_cancel₀ _ hc
  have ej : j*C= -r-B := div_mul_cancel₀ _ hc
  refine Or.inr ⟨i,j,?_,?_,?_⟩
  · rw [spec]
    apply mul_right_cancel₀ hc
    linear_combination (C*i+B+r)*ei - e
  · rw [spec]
    apply mul_right_cancel₀ hc
    linear_combination (C*j+B-r)*ej - e
  intro hr hij
  rw [hij] at ei
  apply mul_ne_zero h₂ hr
  linear_combination ej - ei

theorem secant {p : ℕ} [Fact p.Prime] (hp : 2<p) {u v : ℤ} {t : V} {r : ZMod p}
    (hu : (u^2+v^2+1)%(p:ℤ)=0) (h : r^2= -(Q t : ZMod p)) :
    ∃ i j : ℕ, i≤p ∧ j≤p ∧ (r≠0 → i≠j) ∧
      (p : ℤ) ∣ (param u v i).dot t ∧ (p : ℤ) ∣ (param u v j).dot t := by
  obtain ⟨a,b,c⟩ := t
  have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_iff_emod_eq_zero.mpr hu)
  simp only [Q,pair,V.dot,←sq] at h
  push_cast at hu' h
  have h₂ : (2:ZMod p)≠0 := by
    have ne := mt (ZMod.natCast_eq_zero_iff 2 p).mp (show ¬p ∣ 2 by
      intro h; have := Nat.le_of_dvd (by decide) h;omega)
    simpa using ne
  have aff (i : ZMod p)
      (hi : -(1+i^2)*a+(u*(1-i^2)+2*v*i)*b+(v*(i^2-1)+2*u*i)*c=0) :
      (p:ℤ) ∣ (param u v (i.val+1)).dot ⟨a,b,c⟩ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [param,normal,V.dot]
    linear_combination hi
  rcases roots h₂ hu' h with ⟨hc,hi⟩|⟨i,j,hi,hj,hij⟩
  · have h₀ : (p:ℤ) ∣ (param u v 0).dot ⟨a,b,c⟩ := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [param,normal,V.dot]
      linear_combination hc
    by_cases he : r=0
    · exact ⟨0,0,by omega,by omega,fun h => (h he).elim,h₀,h₀⟩
    obtain ⟨i,hf⟩ := hi he
    exact ⟨0,i.val+1,by omega,i.val_lt,by omega,h₀,aff i hf⟩
  refine ⟨i.val+1,j.val+1,i.val_lt,j.val_lt,?_,aff i hi,aff j hj⟩
  intro hr he
  exact hij hr (ZMod.val_injective p (by omega))

end Ten

/- Odd three-square representations of m ≡ 9 (mod 40).
The odd coordinate is singled out. If its square is 4 modulo 5,
the even coordinates give a multiple of the Gaussian norm 10. -/

namespace Ten

private def Rep (m : ℕ) : Prop := ∃ a b c : ℤ, (m:ℤ)=a^2+10*b^2+10*c^2

private structure Gap (m : ℕ) : Prop where
  atEight : m%8=1
  atFive : m%5=4
  fail : ¬Rep m

private def e₁ : V := ⟨1,0,0⟩

private structure Point (m : ℕ) (t : V) : Prop where
  norm : Q t=(m:ℤ)
  parity : t.red 2=e₁

theorem make_point {m : ℕ} (h : m%8=1) : ∃ t : V, Point m t := by
  obtain ⟨a,b,c,he⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree m (by omega)
  have test : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=1 →
    (a.val%2=1 ∧ b.val%2=0 ∧ c.val%2=0) ∨
    (a.val%2=0 ∧ b.val%2=1 ∧ c.val%2=0) ∨
    (a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=1) := by decide +kernel
  have e (i : ℕ) : (i%4)^2 ≡ i^2 [MOD 4] := by rw [Nat.ModEq,←Nat.pow_mod]
  have ht := test ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩
    (Eq.trans (((e a).add (e b)).add (e c)) (by omega))
  dsimp only at ht
  rcases ht with f|f|f
  · refine ⟨⟨a,b,c⟩,?_,V.ext (by dsimp [V.red,e₁];omega)
      (by dsimp [V.red,e₁];omega) (by dsimp [V.red,e₁];omega)⟩
    simp only [Q,pair,V.dot,←sq];exact_mod_cast he
  · refine ⟨⟨b,a,c⟩,?_,V.ext (by dsimp [V.red,e₁];omega)
      (by dsimp [V.red,e₁];omega) (by dsimp [V.red,e₁];omega)⟩
    simp only [Q,pair,V.dot,←sq];rw [add_comm];exact_mod_cast (by omega : c^2+(b^2+a^2)=m)
  refine ⟨⟨c,b,a⟩,?_,V.ext (by dsimp [V.red,e₁];omega)
    (by dsimp [V.red,e₁];omega) (by dsimp [V.red,e₁];omega)⟩
  simp only [Q,pair,V.dot,←sq];exact_mod_cast (by omega : c^2+b^2+a^2=m)

theorem Gap.residue {m : ℕ} (g : Gap m) {t : V} (pt : Point m t) :
    (t.x:ZMod 5)^2 + (t.y:ZMod 5)^2 + (t.z:ZMod 5)^2=4 := by
  have h := pt.norm
  simp only [Q,pair,V.dot,←sq] at h
  have he : (m:ZMod 5)=(↑(4:ℕ):ZMod 5) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr g.atFive
  have hi := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at hi he
  exact hi.trans he

theorem Gap.bad {m : ℕ} (g : Gap m) {t : V} (pt : Point m t) :
    (t.x:ZMod 5)^2 ≠ 4 := by
  intro good
  have h := g.residue pt
  rw [good] at h
  have test : ∀ y z : ZMod 5, 4+y^2+z^2=4 → y+3*z=0 ∨ y-3*z=0 := by decide +kernel
  have choose : ∃ z : ℤ, z^2=t.z^2 ∧ z%2=0 ∧ 5 ∣ t.y+3*z := by
    have he : t.z%2=0 := congrArg V.z pt.parity
    rcases test _ _ h with h|h
    · exact ⟨t.z,rfl,he,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast;exact h)⟩
    refine ⟨-t.z,neg_sq _,by omega,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
    push_cast;linear_combination h
  obtain ⟨z,hz,h2,h5⟩ := choose
  have hy : t.y%2=0 := congrArg V.y pt.parity
  obtain ⟨b,hb⟩ := (show 10 ∣ t.y+3*z by omega)
  obtain ⟨c,hc⟩ := (show 10 ∣ z-3*t.y by omega)
  apply g.fail
  refine ⟨t.x,b,c,?_⟩
  rw [←pt.norm]
  simp only [Q,pair,V.dot,←sq,←hz]
  apply mul_right_cancel₀ (show (10:ℤ)≠0 by decide)
  linear_combination (t.y+3*z+10*b)*hb + (z-3*t.y+10*c)*hc

private def base (a : Bool) : V := if a then ⟨1,2,2⟩ else ⟨0,0,2⟩

theorem initial {m : ℕ} (g : Gap m) : ∃ t : V, ∃ a : Bool, Point m t ∧ t.red 5=base a := by
  obtain ⟨t,pt⟩ := make_point g.atEight
  have test : ∀ x y z : ZMod 5, x^2+y^2+z^2=4 → x^2≠4 →
      (x^2=1 ∧ y^2=4 ∧ z^2=4) ∨ (x^2=0 ∧ (y^2=0 ∨ z^2=0)) := by decide +kernel
  have flip {x : ℤ} {n : ℤ} (hn : n=0 ∨ n=1 ∨ n=2)
      (e : (x:ZMod 5)^2=(n:ZMod 5)^2) :
      ∃ y : ℤ, y^2=x^2 ∧ y%2=x%2 ∧ y%5=n := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · have he : x%5=n%5 := (ZMod.intCast_eq_intCast_iff _ _ _).mp e
      exact ⟨x,rfl,rfl,by omega⟩
    have f : ((-x:ℤ):ZMod 5)=n := by push_cast;rw [e,neg_neg]
    have he : (-x)%5=n%5 := (ZMod.intCast_eq_intCast_iff _ _ _).mp f
    exact ⟨-x,neg_sq _,by omega,by omega⟩
  have hx : t.x%2=1 := congrArg V.x pt.parity
  have hy : t.y%2=0 := congrArg V.y pt.parity
  have hz : t.z%2=0 := congrArg V.z pt.parity
  have hn := pt.norm
  simp only [Q,pair,V.dot,←sq] at hn
  have norm := g.residue pt
  rcases test _ _ _ norm (g.bad pt) with ⟨a,b,c⟩|⟨a,b|c⟩
  · obtain ⟨x,ex,fx,rx⟩ := flip (n:=1) (by decide) (a.trans (by decide))
    obtain ⟨y,ey,fy,ry⟩ := flip (n:=2) (by decide) (b.trans (by decide))
    obtain ⟨z,ez,fz,rz⟩ := flip (n:=2) (by decide) (c.trans (by decide))
    exact ⟨⟨x,y,z⟩,true,⟨by simp only [Q,pair,V.dot,←sq,ex,ey,ez,hn],
      by simp [V.red,e₁,fx,fy,fz,hx,hy,hz]⟩,by simp [V.red,base,rx,ry,rz]⟩
  · have c : (t.z:ZMod 5)^2=4 := by simpa [a,b] using norm
    obtain ⟨x,ex,fx,rx⟩ := flip (n:=0) (by decide) (a.trans (by decide))
    obtain ⟨y,ey,fy,ry⟩ := flip (n:=0) (by decide) (b.trans (by decide))
    obtain ⟨z,ez,fz,rz⟩ := flip (n:=2) (by decide) (c.trans (by decide))
    exact ⟨⟨x,y,z⟩,false,⟨by simp only [Q,pair,V.dot,←sq,ex,ey,ez,hn],
      by simp [V.red,e₁,fx,fy,fz,hx,hy,hz]⟩,by simp [V.red,base,rx,ry,rz]⟩
  have b : (t.y:ZMod 5)^2=4 := by simpa [a,c] using norm
  obtain ⟨x,ex,fx,rx⟩ := flip (n:=0) (by decide) (a.trans (by decide))
  obtain ⟨y,ey,fy,ry⟩ := flip (n:=2) (by decide) (b.trans (by decide))
  obtain ⟨z,ez,fz,rz⟩ := flip (n:=0) (by decide) (c.trans (by decide))
  refine ⟨⟨x,z,y⟩,false,⟨?_,by simp [V.red,e₁,fx,fy,fz,hx,hy,hz]⟩,
    by simp [V.red,base,rx,ry,rz]⟩
  simp only [Q,pair,V.dot,←sq,ex,ey,ez];omega

end Ten

/- Choosing a quaternion by fixing one component before using Legendre. -/

namespace Ten

private def Allowed (p a : ℕ) : Prop :=
  a^2<p ∧ a%5≠0 ∧ p%5≠2*a^2%5 ∧ p%5≠4*a^2%5 ∧ (p-a^2)%25≠0 ∧
  ((p-a^2)%8=1 ∨ (p-a^2)%8=2 ∨ (p-a^2)%8=3 ∨ (p-a^2)%8=5 ∨ (p-a^2)%8=6)

local instance (p a : ℕ) : Decidable (Allowed p a) := by unfold Allowed;infer_instance

theorem choose (p : ℕ) (hp : 1<p) (hp2 : p%2=1) (hp5 : p%5≠0) (h13 : p≠13) (h29 : p≠29) :
    ∃ a, Allowed p a := by
  by_cases he : p<82
  · have test : ∀ r : Fin 82, 1<r.val → r.val%2=1 → r.val%5≠0 → r.val≠13 → r.val≠29 →
        ∃ a : Fin 10, Allowed r.val a.val := by decide +kernel
    obtain ⟨a,ha⟩ := test ⟨p,he⟩ hp hp2 hp5 h13 h29
    exact ⟨_,ha⟩
  have test : ∀ r : Fin 200, r.val%2=1 → r.val%5≠0 →
      ∃ a : Fin 10, Allowed (200+r.val) a.val := by decide +kernel
  obtain ⟨a,ha⟩ := test ⟨p%200,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  refine ⟨a.val,?_⟩
  have hb := Nat.pow_le_pow_left (show a.val≤9 by omega) 2
  simp only [Allowed] at ha ⊢
  omega

theorem quaternion (p : ℕ) (hp : 1<p) (hp2 : p%2=1) (hp5 : p%5≠0) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ a%5≠0 ∧
      p%5≠2*a^2%5 ∧ p%5≠4*a^2%5 ∧ (b%5≠0 ∨ c%5≠0 ∨ d%5≠0) := by
  by_cases h13 : p=13
  · subst p; exact ⟨1,2,2,2,by decide⟩
  by_cases h29 : p=29
  · subst p; exact ⟨2,3,4,0,by decide⟩
  obtain ⟨a,ha,ha5,h₂,h₄,h25,h8⟩ := choose p hp hp2 hp5 h13 h29
  obtain ⟨b,c,d,he⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree (p-a^2) h8
  refine ⟨a,b,c,d,by omega,ha5,h₂,h₄,?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := (show 5 ∣ b by omega)
  obtain ⟨y,hy⟩ := (show 5 ∣ c by omega)
  obtain ⟨z,hz⟩ := (show 5 ∣ d by omega)
  apply h25
  rw [←he,hx,hy,hz,show (5*x)^2+(5*y)^2+(5*z)^2=25*(x^2+y^2+z^2) by ring]
  omega

end Ten

/- Finite-field signs on the first row of a rotation. -/
namespace Ten

theorem row {a b c d p : ℕ} (h : a^2+b^2+c^2+d^2=p) (ha : a%5≠0) (hp : p%5≠0)
    (h₂ : p%5≠2*a^2%5) (h₄ : p%5≠4*a^2%5) (h₅ : b%5≠0 ∨ c%5≠0 ∨ d%5≠0) :
    let r := (a:ℤ)^2+b^2-c^2-d^2
    let s := 2*((b:ℤ)*c-a*d)
    let t := 2*((b:ℤ)*d+a*c)
    5 ∣ r+s+t ∨ 5 ∣ r+s-t ∨ 5 ∣ r-s+t ∨ 5 ∣ r-s-t := by
  have test : ∀ a b c d : ZMod 5, let p := a^2+b^2+c^2+d^2
      a≠0 → p≠0 → p≠2*a^2 → p≠4*a^2 → (b≠0 ∨ c≠0 ∨ d≠0) →
      let r := a^2+b^2-c^2-d^2
      let s := 2*(b*c-a*d)
      let t := 2*(b*d+a*c)
      r+s+t=0 ∨ r+s-t=0 ∨ r-s+t=0 ∨ r-s-t=0 := by decide +kernel
  have neq {x y : ℕ} (e : x%5≠y%5) : (x:ZMod 5)≠(y:ZMod 5) := by
    intro h
    exact e ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  have nz {x : ℕ} (e : x%5≠0) : (x:ZMod 5)≠0 :=
    fun f => e (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp f))
  have he := test a b c d
  have hp' : (p:ZMod 5)=(a:ZMod 5)^2+b^2+c^2+d^2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 5) h.symm
  have h₂' := neq h₂
  have h₄' := neq h₄
  push_cast at h₂' h₄'
  have h₅' : (b:ZMod 5)≠0 ∨ (c:ZMod 5)≠0 ∨ (d:ZMod 5)≠0 := by
    rcases h₅ with e|e|e
    · exact Or.inl (nz e)
    · exact Or.inr (Or.inl (nz e))
    exact Or.inr (Or.inr (nz e))
  dsimp only at he ⊢
  rw [←hp'] at he
  have iff (u : ℤ) : 5 ∣ u ↔ (u:ZMod 5)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).symm
  simp only [iff]
  push_cast
  exact he (nz ha) (nz hp) h₂' h₄' h₅'

end Ten

/- The first row of an integral quaternion rotation can be chosen
so that changing signs or interchanging the two even coordinates
always gives a good first coordinate. -/
namespace Ten

private def avoid (r s t x y z : ZMod 5) : Bool :=
  decide ((r*x+s*y+t*z)^2≠4) && decide ((r*x+s*y-t*z)^2≠4) &&
  decide ((r*x-s*y+t*z)^2≠4) && decide ((r*x-s*y-t*z)^2≠4)

private def balanced (r s t : ZMod 5) : Bool :=
  decide (r+s+t=0) || decide (r+s-t=0) || decide (r-s+t=0) || decide (r-s-t=0)

private def Covers (p r s t : ZMod 5) : Prop :=
  ∀ x y z : ZMod 5, p*(x^2+y^2+z^2)=4 → p*x^2≠4 →
      avoid r s t x y z → avoid r s t x z y → False

local instance (p r s t : ZMod 5) : Decidable (Covers p r s t) := by
  unfold Covers
  infer_instance

set_option maxHeartbeats 800000000 in
theorem signs : ∀ r s t : ZMod 5, let p := r^2+s^2+t^2
    (p=1 ∨ p=4) → balanced r s t → Covers p r s t := by decide +kernel

end Ten

/- A counterexample must be squarefree. A square divisor pays
for a rotation with the first row prescribed by the signs lemma. -/
namespace Ten

theorem rotate_odd {a b c d p : ℕ} (h : a^2+b^2+c^2+d^2=p) (h₂ : p%2=1)
    {m n : ℕ} (hm : m=p*p*n) {x y z : ℤ}
    (hx : x%2=1) (hy : y%2=0) (hz : z%2=0) (he : x^2+y^2+z^2=(n:ℤ)) :
    ∃ t : V, Point m t ∧ t.x=((a:ℤ)^2+b^2-c^2-d^2)*x+2*(b*c-(a:ℤ)*d)*y+2*(b*d+(a:ℤ)*c)*z := by
  let r := (a:ℤ)^2+b^2-c^2-d^2
  let X := r*x+2*(b*c-(a:ℤ)*d)*y+2*(b*d+(a:ℤ)*c)*z
  let Y := 2*(b*c+(a:ℤ)*d)*x+((a:ℤ)^2-b^2+c^2-d^2)*y+2*(c*d-(a:ℤ)*b)*z
  let Z := 2*(b*d-(a:ℤ)*c)*x+2*(c*d+(a:ℤ)*b)*y+((a:ℤ)^2-b^2-c^2+d^2)*z
  zify at h
  refine ⟨⟨X,Y,Z⟩,⟨?_,V.ext ?_ ?_ ?_⟩,rfl⟩
  · rw [hm]
    push_cast
    rw [←h,←he]
    simp only [Q,pair,V.dot,X,Y,Z,r];ring
  · change X%2=1
    have hr : r%2=1 := by dsimp [r];omega
    simp [X,mul_assoc,Int.add_emod,Int.mul_emod,hr,hx]
  · change Y%2=0
    simp [Y,mul_assoc,Int.add_emod,Int.mul_emod,hy]
  change Z%2=0
  simp [Z,mul_assoc,Int.add_emod,Int.mul_emod,hz]

theorem avoids {m n p : ℕ} (g : Gap m) (hm : m=p*p*n) (h₂ : p%2=1)
    {a b c d : ℕ} (h : a^2+b^2+c^2+d^2=p) {x y z : ℤ}
    (hx : x%2=1) (hy : y%2=0) (hz : z%2=0) (he : x^2+y^2+z^2=(n:ℤ)) :
    avoid ((a:ZMod 5)^2+b^2-c^2-d^2) (2*(b*c-(a:ZMod 5)*d)) (2*(b*d+(a:ZMod 5)*c)) x y z := by
  have f {i j : ℤ} (hi : i%2=0) (hj : j%2=0) (ei : i^2=y^2) (ej : j^2=z^2) :
      (((a:ZMod 5)^2+b^2-c^2-d^2)*x+2*(b*c-(a:ZMod 5)*d)*i+
        2*(b*d+(a:ZMod 5)*c)*j)^2≠4 := by
    obtain ⟨t,pt,ht⟩ := rotate_odd h h₂ hm hx hi hj (by rw [ei,ej,he])
    have e := g.bad pt
    rw [ht] at e
    push_cast at e
    exact e
  simp only [avoid,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨f hy hz rfl rfl,?_⟩,?_⟩,?_⟩
  · simpa only [Int.cast_neg,mul_neg,←sub_eq_add_neg] using
      f hy (show -z%2=0 by omega) rfl (neg_sq z)
  · simpa only [Int.cast_neg,mul_neg,←sub_eq_add_neg] using
      f (show -y%2=0 by omega) hz (neg_sq y) rfl
  simpa only [Int.cast_neg,mul_neg,←sub_eq_add_neg] using
    f (show -y%2=0 by omega) (show -z%2=0 by omega) (neg_sq y) (neg_sq z)

theorem squarefree {m : ℕ} (g : Gap m) : Squarefree m := by
  intro p hp
  obtain ⟨n,hm⟩ := hp
  have h8 := g.atEight
  have h5 := g.atFive
  rw [Nat.isUnit_iff]
  by_contra h
  have hp2 : p%2=1 := by
    by_contra h
    obtain ⟨r,hr⟩ := (show 2 ∣ p by omega)
    have h' : m=4*(r^2*n) := by rw [hm,hr];ring
    omega
  have hp5 : p%5≠0 := by
    intro e
    rw [hm,Nat.mul_mod,Nat.mul_mod p p,e] at h5
    simp at h5
  have hn : n%8=1 := by
    have h : (p*p)%8=1 := by
      rw [Nat.mul_mod]
      rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;> rw [h]
    rw [hm,Nat.mul_mod,h,one_mul,Nat.mod_mod] at h8
    exact h8
  obtain ⟨⟨x,y,z⟩,pt⟩ := make_point hn
  have hx : x%2=1 := congrArg V.x pt.parity
  have hy : y%2=0 := congrArg V.y pt.parity
  have hz : z%2=0 := congrArg V.z pt.parity
  have he : x^2+y^2+z^2=(n:ℤ) := by simpa only [Q,pair,V.dot,←sq] using pt.norm
  have ht : Point m ⟨x*p,y*p,z*p⟩ := by
    refine ⟨?_,?_⟩
    · simp only [Q,pair,V.dot,hm]
      push_cast;rw [←he];ring
    have h : (p:ℤ)%2=1 := by omega
    simp [V.red,e₁,Int.mul_emod,hx,hy,hz,h]
  have hn' := g.residue ht
  have hb := g.bad ht
  dsimp only at hn' hb
  push_cast at hn' hb
  simp only [mul_pow,mul_comm _ ((p:ZMod 5)^2),←mul_add] at hn' hb
  obtain ⟨a,b,c,d,ha,h₁,h₂,h₄,h₅⟩ := quaternion p (by omega) hp2 hp5
  have hr := row ha h₁ hp5 h₂ h₄ h₅
  let r := (a:ZMod 5)^2+b^2-c^2-d^2
  let s := 2*(b*c-(a:ZMod 5)*d)
  let t := 2*(b*d+(a:ZMod 5)*c)
  have hbal : balanced r s t := by
    have iff (u : ℤ) : 5 ∣ u ↔ (u:ZMod 5)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).symm
    dsimp only at hr
    simp only [iff] at hr
    push_cast at hr
    simp only [balanced,Bool.or_eq_true,decide_eq_true_eq]
    tauto
  have unit : (p:ZMod 5)^2=1 ∨ (p:ZMod 5)^2=4 := by
    have test : ∀ p : ZMod 5, p≠0 → p^2=1 ∨ p^2=4 := by decide +kernel
    exact test _ (mt (ZMod.natCast_eq_zero_iff p 5).mp (by omega))
  have e : r^2+s^2+t^2=(p:ZMod 5)^2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod 5) ha
    push_cast at h
    rw [←h];unfold r s t;ring
  have u := signs r s t
  dsimp only at u
  rw [e] at u
  exact u unit hbal x y z hn' hb (avoids g hm hp2 ha hx hy hz he)
    (avoids g hm hp2 ha hx hz hy (by omega))

end Ten

/- Small discriminants. Reduce a positive definite integral form
by making the mixed coefficient small and interchanging the
variables. The determinant 10 gives exactly the binary
form needed for a prime and many composite inputs. -/
namespace Ten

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

theorem from_root {m : ℕ} (g : Gap m)
    (h : IsSquare ((-10:ℤ):ZMod m)) : False := by
  let d : ℤ := 10
  have hd : d=10 := rfl
  obtain ⟨b,c,he⟩ := Legendre.exists_sq_add_dvd m d h
  have hm := g.atEight
  have hf := g.atFive
  have f : Models m d m b c := by
    intro x y
    exact ⟨m*x+b*y,y,by linear_combination -y^2*he⟩
  obtain ⟨k,u,v,hk,hk',e⟩ := reduce_binary (by omega) (by omega) he f
  have h3 : k≤3 := by
    by_contra! h
    nlinarith [show d≤10 by omega]
  have h5 : (u^2)%5=(4*k)%5 := by
    have h : d*v^2%5=0 := by
      rw [Int.mul_emod,show d%5=0 by omega];simp
    have t := congrArg (fun s : ℤ => s%5) e
    rw [Int.mul_emod (m:ℤ),show (m:ℤ)%5=4 by omega] at t
    rw [Int.mul_emod 4 k 5]
    omega
  have hu : (u^2)%5=0 ∨ (u^2)%5=1 ∨ (u^2)%5=4 := by
    rw [sq,Int.mul_emod]
    rcases (show u%5=0 ∨ u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 by omega)
      with h|h|h|h|h <;> rw [h] <;> decide
  have h1 : k=1 := by omega
  rw [h1,mul_one] at e
  apply g.fail
  exact ⟨u,v,0,by linear_combination e⟩

theorem not_prime {m : ℕ} (g : Gap m) (hp : m.Prime) : False := by
  have hu := g.atEight
  have hv := g.atFive
  have h4 : m%4=1 := by omega
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have h5 : Odd 5 := Nat.odd_iff.mpr (by decide)
  have : Fact m.Prime := ⟨hp⟩
  have hJ : jacobiSym (-5) m=1 := by
    rw [show (-5:ℤ)=(-1)*(↑(5:ℕ):ℤ) by norm_num,
      jacobiSym.mul_left, jacobiSym.at_neg_one hm, ZMod.χ₄_nat_one_mod_four h4,
      jacobiSym.quadratic_reciprocity_one_mod_four' h5 h4,
      Legendre.jacobi_eq_neg_one _ _ (by omega),jacobiSym.at_neg_one h5,
      ZMod.χ₄_nat_one_mod_four (by decide)]
    norm_num
  have h10 : jacobiSym (-10) m = 1 := by
    rw [show (-10:ℤ)=2*(-5) by norm_num,jacobiSym.mul_left,hJ,jacobiSym.at_two hm,
      ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hu,show m%2=1 by omega]
  exact from_root g (ZMod.isSquare_of_jacobiSym_eq_one h10)

end Ten

/- At 5 every point has two integral moves. After either move,
there are just three possibilities for the signs and the new residue. -/
namespace Ten

private def raw (a d : Bool) : M :=
  if d then
    if a then ⟨⟨3,0,-4⟩,⟨-4,0,-3⟩,⟨0,5,0⟩⟩
    else ⟨⟨3,4,0⟩,⟨-4,3,0⟩,⟨0,0,5⟩⟩
  else ⟨⟨3,-4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩

private def turn (a d : Bool) (k : ℕ) : M :=
  let B := raw a d
  if k=1 then ⟨B.u.scale (-1),B.v.scale (-1),B.w⟩ else B

private def mode (k : ℕ) : Bool := decide (k≠2)

theorem turn_iso (a d : Bool) (k : ℕ) : isometry 5 (turn a d k) := by
  unfold turn
  dsimp only
  split <;> cases a <;> cases d <;> decide

theorem get_raw {t : V} {a : Bool} (ht : t.red 2=e₁) (h : t.red 5=base a) (d : Bool) :
    ∃ w : V, (raw a d).ev t=w.scale 5 ∧ w.red 2=e₁ ∧
      (w.y-2*w.x)%5=0 ∧ w.z%5=2 := by
  obtain ⟨x,y,z⟩ := t
  let v := (raw a d).ev ⟨x,y,z⟩
  refine ⟨⟨v.x/5,v.y/5,v.z/5⟩,?_⟩
  unfold v
  cases a <;> cases d <;>
    simp only [V.red,V.mk.injEq,raw,base,e₁,V.dot,M.ev,V.scale,↓reduceIte,
      Bool.false_eq_true] at ht h ⊢ <;> omega

theorem get_turn {m : ℕ} (g : Gap m) {t : V} (pt : Point m t) {a : Bool}
    (h : t.red 5=base a) (d : Bool) :
    ∃ k : ℕ, k<3 ∧ ∃ y : V, Point m y ∧ y.red 5=base (mode k) ∧
      (turn a d k).ev t=y.scale 5 := by
  obtain ⟨⟨x,y,z⟩,he,h₂,hy,hz⟩ := get_raw pt.parity h d
  dsimp only at hy hz
  have iso : isometry 5 (raw a d) := turn_iso a d 0
  have pw : Point m ⟨x,y,z⟩ := ⟨(preserve iso (by decide) he).trans pt.norm,h₂⟩
  have hx : x%5=1 ∨ x%5=4 ∨ x%5=0 := by
    have test : ∀ x : ZMod 5, x^2≠4 → x=1 ∨ x= -1 ∨ x=0 := by decide +kernel
    have f : (x:ZMod 5)=(↑(1:ℤ):ZMod 5) ∨ (x:ZMod 5)=(↑(-1:ℤ):ZMod 5) ∨
        (x:ZMod 5)=(↑(0:ℤ):ZMod 5) := by push_cast;exact test _ (g.bad pw)
    simp only [ZMod.intCast_eq_intCast_iff,Int.ModEq] at f
    omega
  rcases hx with hx|hx|hx
  · exact ⟨0,by decide,_,pw,V.ext hx (by dsimp [base,mode,V.red];omega) hz,he⟩
  · have h' : (turn a d 1).ev t=(V.mk (-x) (-y) z).scale 5 := by
      have he₁ : (raw a d).u.dot t=x*5 := congrArg V.x he
      have he₂ : (raw a d).v.dot t=y*5 := congrArg V.y he
      have he₃ : (raw a d).w.dot t=z*5 := congrArg V.z he
      refine V.ext ?_ ?_ he₃
      · simp only [turn,↓reduceIte,M.ev,V.scale,V.dot] at he₁ ⊢
        linear_combination -he₁
      simp only [turn,↓reduceIte,M.ev,V.scale,V.dot] at he₂ ⊢
      linear_combination -he₂
    refine ⟨1,by decide,_,⟨(preserve (turn_iso _ _ _) (by decide) h').trans pt.norm,?_⟩,?_,h'⟩
    · simp only [V.red,e₁,V.mk.injEq] at h₂ ⊢;omega
    simp [V.red,base,mode];omega
  exact ⟨2,by decide,_,pw,V.ext hx (by dsimp [base,mode,V.red];omega) hz,he⟩

end Ten

/- A list of rotations of denominator p covering every isotropic
direction. Each matrix fixes the odd coordinate modulo two. -/
namespace Ten

private structure Page where
  tag : ℕ
  A : M

private structure Book where
  p : ℕ
  u : ℤ
  v : ℤ
  keys : ℕ
  pages : List Page
  skip : ℕ

private def field (z i : ℕ) : ℕ := (z >>> (7*i))%128

private def Book.loc (P : Book) (i : ℕ) := field P.keys i
private def Book.get (P : Book) (i : ℕ) := P.pages[i]?.getD ⟨0,ident⟩
private def Book.mat (P : Book) (i : ℕ) := (P.get i).A
private def Book.dir (P : Book) (i : ℕ) := param P.u P.v (P.get i).tag

private def Book.check (P : Book) (i : ℕ) : Bool :=
  let U := P.dir i
  let A := P.mat i
  isometry P.p A && aligns P.p U A.u && aligns P.p U A.v && aligns P.p U A.w &&
    decide ((A.ev e₁).red 2=e₁)

private def Book.valid (P : Book) : Bool :=
  decide (2<P.p) && decide (P.p%5≠0) && decide (P.p%2=1) &&
  decide ((P.u^2+P.v^2+1)%(P.p:ℤ)=0) &&
  (List.range (P.p+1)).all (fun i =>
    P.check i && decide (P.loc i≤P.p) && decide ((P.get (P.loc i)).tag=i))

private def On (P : Book) (t : V) (i : ℕ) : Prop :=
  i≤P.p ∧ (P.p:ℤ) ∣ (P.dir i).dot t

private structure Sound (P : Book) : Prop where
  prime : P.p.Prime
  valid : P.valid

theorem Sound.info {P : Book} (h : Sound P) :
    2<P.p ∧ (P.p:ℤ)%5≠0 ∧ (P.p:ℤ)%2=1 ∧ (P.u^2+P.v^2+1)%(P.p:ℤ)=0 ∧
      ∀ i : ℕ, i≤P.p → P.check i ∧ P.loc i≤P.p ∧ (P.get (P.loc i)).tag=i := by
  have ht := h.valid
  simp only [Book.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ht
  exact ⟨a,by omega,by omega,d,fun i hi =>
    ⟨(e i (by omega)).1.1,(e i (by omega)).1.2,(e i (by omega)).2⟩⟩

theorem Sound.move {m : ℕ} {P : Book} (h : Sound P) {t : V} (pt : Point m t)
    {i : ℕ} (hi : On P t i) : ∃ y : V, Point m y ∧ (P.mat i).ev t=y.scale P.p := by
  have hp := Nat.prime_iff_prime_int.mp h.prime
  obtain ⟨_,_,hn,_,b⟩ := h.info
  have ok := (b i hi.1).1
  simp only [Book.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨iso,hu⟩,hv⟩,hw⟩,red⟩ := ok
  obtain ⟨x,hx⟩ := transport hp hu hi.2
  obtain ⟨y,hy⟩ := transport hp hv hi.2
  obtain ⟨z,hz⟩ := transport hp hw hi.2
  let w : V := ⟨x,y,z⟩
  have e : (P.mat i).ev t=w.scale P.p :=
    V.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _)) (hz.trans (mul_comm _ _))
  have he := (preserve iso hp.ne_zero e).trans pt.norm
  have hr := red_ev (show t.red 2=e₁.red 2 from pt.parity) (P.mat i)
  rw [e,red] at hr
  have hpar : (w.scale P.p).red 2=w.red 2 := by simp [V.red,V.scale,Int.mul_emod,hn]
  rw [hpar] at hr
  exact ⟨w,⟨he,hr⟩,e⟩

private def Enough (two : Bool) (p m : ℕ) : Prop :=
  ∃ r : ZMod p, (two=true → r≠0) ∧ r^2= -(m:ZMod p)

theorem Sound.pair {m : ℕ} {P : Book} (h : Sound P) {t : V}
    (pt : Point m t) {two : Bool} (s : Enough two P.p m) :
    ∃ i j, On P t i ∧ On P t j ∧ (two=true → i≠j) := by
  obtain ⟨r,hr,hq⟩ := s
  have : Fact P.p.Prime := ⟨h.prime⟩
  obtain ⟨hp,_,_,hu,b⟩ := h.info
  have e : r^2= -(Q t : ZMod P.p) := by rw [pt.norm];push_cast;exact hq
  obtain ⟨i,j,hi,hj,hij,h₁,h₂⟩ := secant hp hu e
  have make (w) (hw : w≤P.p) (hd : (P.p:ℤ) ∣ (param P.u P.v w).dot t) :
      On P t (P.loc w) := by
    refine ⟨(b w hw).2.1,?_⟩
    rwa [Book.dir,(b w hw).2.2]
  refine ⟨_,_,make i hi h₁,make j hj h₂,?_⟩
  intro hh same
  have f := (b i hi).2.2
  rw [same,(b j hj).2.2] at f
  exact hij (hr hh) f.symm

private def can (a : Bool) (q : ℤ) (A : M) : Bool :=
  decide (((A.ev (base a)).x^2)%5 ≠ (4*q^2)%5)

theorem can_move {m : ℕ} (g : Gap m) {t w : V} (pw : Point m w) {a : Bool}
    (ht : t.red 5=base a) {q : ℤ} {A : M} (hq : q%5≠0) (e : A.ev t=w.scale q) :
    can a q A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : t.red 5=(base a).red 5 := by rw [←ht,red_self]
  have eq : (w.x*q)%5=(A.ev (base a)).x%5 := by
    have ff := red_ev h A
    rw [e] at ff
    exact congrArg V.x ff
  have e₁ : ((w.x*q:ℤ):ZMod 5)=((A.ev (base a)).x:ZMod 5) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr eq
  unfold can
  apply decide_eq_true
  intro hn
  have e₂ := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr hn
  push_cast at e₁ e₂
  rw [←e₁,mul_pow] at e₂
  have nz : (q:ZMod 5)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd q 5).mp (by omega)
  exact g.bad pw (mul_right_cancel₀ (pow_ne_zero 2 nz) e₂)

end Ten

/- Transport of a direction at p across one of the moves at 5.
A deck can record a single direction or a chain of successive
p-moves. Only the first direction is needed to tell chains apart. -/
namespace Ten

private def casework (f : Bool → Bool → ℕ → Bool) :=
  [false,true].all fun a => [false,true].all fun d => (List.range 3).all (f a d)

theorem casework_at {f : Bool → Bool → ℕ → Bool} (h : casework f)
    (a d : Bool) {k : ℕ} (hk : k<3) : f a d k := by
  simp only [casework,List.all_eq_true,List.mem_range] at h
  exact h a (by cases a <;> simp) d (by cases d <;> simp) k hk

private def code (a d : Bool) (k : ℕ) :=
  (if d then if a then 2 else 4 else 0) + (if k=1 then 1 else 0)

private def dest (P : Book) (T : ℕ) (a d : Bool) (k i : ℕ) : ℕ :=
  field T ((P.p+1)*code a d k+i)

private def directs (P : Book) (W : M) (i j : ℕ) : Bool :=
  decide (j≤P.p) && aligns P.p (P.dir i) ((P.dir j).row W)

private def linked (P : Book) (T : ℕ) : Bool :=
  decide ((5:ℤ)%(P.p:ℤ)≠0) &&
  casework fun a d k =>
    decide (((List.range (P.p+1)).map (dest P T a d k)).Nodup) &&
    (List.range (P.p+1)).all fun i => directs P (turn a d k) i (dest P T a d k i)

theorem linked_inj {P : Book} {T : ℕ} (lnk : linked P T) {a d : Bool} {k i j : ℕ}
    (hk : k<3) (hi : i≤P.p) (hj : j≤P.p) (eq : dest P T a d k i=dest P T a d k j) :
    i=j := by
  have h := casework_at (Bool.and_eq_true_iff.mp lnk).2 a d hk
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact List.inj_on_of_nodup_map e (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    (List.mem_range.mpr (Nat.lt_succ_of_le hj)) eq

theorem linked_next {P : Book} {T i j : ℕ} {x y : V} {W : M}
    (lnk : linked P T) (ok : Sound P) (e : W.ev x=y.scale 5) (hi : On P x i)
    (h : directs P W i j) : On P y j := by
  have nz := of_decide_eq_true (Bool.and_eq_true_iff.mp lnk).1
  have hp := Nat.prime_iff_prime_int.mp ok.prime
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have hd := transport hp hr hi.2
  rw [ev_row,e,dot_right] at hd
  exact ⟨of_decide_eq_true hl,
    (hp.dvd_or_dvd hd).resolve_left (fun hx => nz (Int.dvd_iff_emod_eq_zero.mp hx))⟩

private structure Deck where
  q : ℤ
  mat : ℕ → M
  first : ℕ → ℕ
  pool : Bool → List ℕ
  hop : Bool → Bool → ℕ → ℕ → ℕ

private structure Tracks (P : Book) (T : ℕ) (D : Deck) (m : ℕ) (I : V → ℕ → Prop) : Prop where
  nz : D.q%5≠0
  start : ∀ {t : V} {i : ℕ} {a : Bool}, Point m t → t.red 5=base a → On P t i → ∃ j, I t j ∧ D.first j=i
  hit : ∀ {t : V} {i : ℕ} {a : Bool}, Point m t → t.red 5=base a → I t i →
    i ∈ D.pool a ∧ D.first i≤P.p ∧ ∃ w, Point m w ∧ (D.mat i).ev t=w.scale D.q
  next : ∀ {t y : V} {i k : ℕ} {a d : Bool}, Point m t → t.red 5=base a → I t i →
    k<3 → Point m y → y.red 5=base (mode k) → (turn a d k).ev t=y.scale 5 →
    I y (D.hop a d k i) ∧ D.first (D.hop a d k i)=dest P T a d k (D.first i)

private def single (P : Book) (T : ℕ) : Deck where
  q := P.p
  mat := P.mat
  first := id
  pool := fun a => (List.range (P.p+1)).filter (fun i => can a P.p (P.mat i))
  hop := dest P T

theorem single_tracks {P : Book} {T m : ℕ} (g : Gap m) (h : Sound P) (ht : linked P T) :
    Tracks P T (single P T) m (On P) where
  nz := h.info.2.1
  start := fun _ _ hi => ⟨_,hi,rfl⟩
  hit := by
    intro t i a pt hr hi
    obtain ⟨w,pw,e⟩ := h.move pt hi
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hi.1),
      can_move g pw hr h.info.2.1 e⟩,hi.1,w,pw,e⟩
  next := by
    intro t y i k a d pt hr hi hk py hyr e
    have hl := casework_at (Bool.and_eq_true_iff.mp ht).2 a d hk
    exact ⟨linked_next ht h e hi (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).2 i
      (List.mem_range.mpr (Nat.lt_succ_of_le hi.1))),rfl⟩

end Ten

/- Lift the residue information to a higher power of the same prime.
There are two available directions at every point. At most one
continues back along the preceding edge. The identity C A = A' W
then transports the extra direction through a turn W at 5. -/
namespace Ten

private def child (P : Book) (i j : ℕ) := i*(P.p+1)+j

private def last (P : Book) (i : ℕ) := i%(P.p+1)

private def prev (P : Book) (i : ℕ) := i/(P.p+1)

theorem split_child {P : Book} {j : ℕ} (hj : j≤P.p) (i : ℕ) :
    prev P (child P i j)=i ∧ last P (child P i j)=j := by
  have e : j<P.p+1 := Nat.lt_succ_of_le hj
  unfold prev last child
  rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt e,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e]
  exact ⟨rfl,rfl⟩

private def skip (P : Book) (i : ℕ) := field P.skip (last P i)

private def subdest (P : Book) (U : ℕ) (a d : Bool) (k i j : ℕ) :=
  field U ((P.p+1)*(i*6 + code a d k)+j)

private def joinMat (P : Book) (D : Deck) (i j : ℕ) := (P.mat j).mul (D.mat i)

private def children (P : Book) (D : Deck) (a : Bool) (i : ℕ) :=
  ((List.range (P.p+1)).filter (fun j => decide (j≠skip P i) &&
    can a (D.q*P.p) (joinMat P D i j))).map (child P i)

private def extend (P : Book) (D : Deck) (U : ℕ) : Deck where
  q := D.q*P.p
  mat := fun n => joinMat P D (prev P n) (last P n)
  first := fun n => D.first (prev P n)
  pool := fun a => (D.pool a).flatMap (children P D a)
  hop := fun a d k n =>
    child P (D.hop a d k (prev P n)) (subdest P U a d k (prev P n) (last P n))

private def V.divide (v : V) (r : ℤ) : V := ⟨v.x/r,v.y/r,v.z/r⟩

private def through (q : ℤ) (A R : M) : M :=
  let B := R.mul ⟨A.c₁,A.c₂,A.c₃⟩
  ⟨B.u.divide (q*q),B.v.divide (q*q),B.w.divide (q*q)⟩

private def joinTest (P : Book) (D : Deck) (U : ℕ) (a d : Bool) (k : ℕ) : Bool :=
  (D.pool a).all fun i =>
    let A := D.mat i
    let R := (D.mat (D.hop a d k i)).mul (turn a d k)
    let C := through D.q A R
    decide (C.mul A=R) &&
    (List.range (P.p+1)).all fun j =>
      let j' := subdest P U a d k i j
      decide (j=skip P i) || (decide (j'≠skip P (D.hop a d k i)) && directs P C j j')

private def joined (P : Book) (D : Deck) (U : ℕ) := casework (joinTest P D U)

private def half (P : Book) (D : Deck) (U : ℕ) (a : Bool) :=
  [false,true].all fun d => (List.range 3).all (joinTest P D U a d)

theorem combine {P : Book} {D : Deck} {U : ℕ}
    (h : half P D U false) (g : half P D U true) : joined P D U := by
  change (half P D U false && (half P D U true && true))=true
  rw [h,g];rfl

private def Chain (P : Book) (D : Deck) (m : ℕ) (I : V → ℕ → Prop) (t : V) (n : ℕ) : Prop :=
  ∃ i j w, n=child P i j ∧ I t i ∧ Point m w ∧ (D.mat i).ev t=w.scale D.q ∧
    On P w j ∧ j≠skip P i

theorem extend_tracks {P : Book} {D : Deck} {T U m : ℕ} {I : V → ℕ → Prop}
    (g : Gap m) (ok : Sound P) (lnk : linked P T) (sp : Enough true P.p m)
    (r : Tracks P T D m I) (chk : joined P D U) :
    Tracks P T (extend P D U) m (Chain P D m I) := by
  have hq : (D.q*P.p)%5≠0 := by
    have h := r.nz
    have e := ok.info.2.1
    intro h'
    have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have := hp.dvd_or_dvd (Int.dvd_iff_emod_eq_zero.mpr h')
    omega
  refine ⟨hq,?_,?_,?_⟩
  · intro t b a pt hr hb
    obtain ⟨i,hi,hb'⟩ := r.start pt hr hb
    obtain ⟨w,pw,e⟩ := (r.hit pt hr hi).2.2
    obtain ⟨j,k,hj,hk,hjk⟩ := ok.pair pw sp
    have ex : ∃ j, On P w j ∧ j≠skip P i := by
      by_cases h : j=skip P i
      · exact ⟨k,hk,by intro f;exact hjk rfl (h.trans f.symm)⟩
      exact ⟨j,hj,h⟩
    obtain ⟨l,hl,he⟩ := ex
    exact ⟨_,⟨i,l,w,rfl,hi,pw,e,hl,he⟩,by simp only [extend,(split_child hl.1 i).1,hb']⟩
  · intro t n a pt hr hn
    obtain ⟨i,j,w,rfl,hi,pw,e,hj,hs⟩ := hn
    obtain ⟨hp,hb,_⟩ := r.hit pt hr hi
    obtain ⟨z,pz,f⟩ := ok.move pw hj
    have hf : (joinMat P D i j).ev t=z.scale (D.q*P.p) := by
      rw [joinMat,ev_mul,e,right_scale,f,V.scale_scale,mul_comm]
    obtain ⟨hu,hv⟩ := split_child hj.1 i
    refine ⟨List.mem_flatMap.mpr ⟨i,hp,List.mem_map.mpr ⟨j,?_,rfl⟩⟩,
      by simp only [extend,hu,hb],z,pz,by simp only [extend,hu,hv,hf]⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hj.1),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs,can_move g pz hr hq hf⟩⟩
  intro t y n k a d pt hr hn hk py hyr et
  obtain ⟨i,j,w,rfl,hi,pw,e,hj,hs⟩ := hn
  obtain ⟨hp,_,_⟩ := r.hit pt hr hi
  obtain ⟨hi',hf⟩ := r.next pt hr hi hk py hyr et
  obtain ⟨z,pz,f⟩ := (r.hit py hyr hi').2.2
  let i' := D.hop a d k i
  let j' := subdest P U a d k i j
  let A := D.mat i
  let R := (D.mat i').mul (turn a d k)
  let C := through D.q A R
  have h := List.all_eq_true.mp (casework_at chk a d hk) i hp
  obtain ⟨hc,hj'⟩ := Bool.and_eq_true_iff.mp h
  have ce : C.mul (D.mat i)=R := of_decide_eq_true hc
  have link : j'≠skip P i' ∧ directs P C j j' := by
    have h := List.all_eq_true.mp hj' j (List.mem_range.mpr (Nat.lt_succ_of_le hj.1))
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.resolve_left hs
  have eq : C.ev w=z.scale 5 := by
    have hz := congrArg (fun L : M => L.ev t) ce
    dsimp only [R,i'] at hz
    rw [ev_mul,ev_mul,e,et,right_scale,right_scale,f,V.scale_scale,mul_comm D.q 5,
      ←V.scale_scale] at hz
    exact V.scale_cancel (by have := r.nz;omega) hz
  have hz := linked_next lnk ok eq hj link.2
  obtain ⟨hu,hv⟩ := split_child hj.1 i
  simp only [extend,hu,hv]
  exact ⟨⟨i',j',z,rfl,hi',pz,f,hz,link.1⟩,by rw [(split_child hz.1 i').1];exact hf⟩

end Ten

/- A state consists of the residue at 5 and two paths at p.
The first directions are distinct, except for the test at p = 3. -/
namespace Ten

private structure Node where
  a : Bool
  i : ℕ
  j : ℕ

private structure Arena where
  pool : Bool → List ℕ
  row : Bool → ℕ → List ℕ
  step : Node → Bool → ℕ → Node

private def Present (F : Arena) (s : Node) : Prop :=
  s.i ∈ F.pool s.a ∧ s.j ∈ F.row s.a s.i

private structure Plays (F : Arena) (m : ℕ) (I : V → Node → Prop) : Prop where
  start : ∀ {t a}, Point m t → t.red 5=base a → ∃ i j, I t ⟨a,i,j⟩
  reach : ∀ {s t}, Point m t → I t s → t.red 5=base s.a ∧ Present F s
  next : ∀ {s t y d k}, Point m t → I t s → k<3 → Point m y → y.red 5=base (mode k) →
    (turn s.a d k).ev t=y.scale 5 → I y (F.step s d k)

private def play (D E : Deck) (two : Bool) : Arena where
  pool := D.pool
  row := fun a i => (E.pool a).filter fun j => !two || decide (D.first i ≠ E.first j)
  step := fun s d k => ⟨mode k,D.hop s.a d k s.i,E.hop s.a d k s.j⟩

private def At (D E : Deck) (two : Bool) (I J : V → ℕ → Prop) (t : V) (s : Node) : Prop :=
  t.red 5=base s.a ∧ I t s.i ∧ J t s.j ∧ (two=true → D.first s.i≠E.first s.j)

theorem plays {P : Book} {T m : ℕ} {D E : Deck} {I J : V → ℕ → Prop} {two : Bool}
    (h : Sound P) (l : linked P T) (x : Tracks P T D m I) (y : Tracks P T E m J)
    (sp : Enough two P.p m) : Plays (play D E two) m (At D E two I J) where
  start := by
    intro t a pt hr
    obtain ⟨i,j,hi,hj,e⟩ := h.pair pt sp
    obtain ⟨u,hu,eu⟩ := x.start pt hr hi
    obtain ⟨v,hv,ev⟩ := y.start pt hr hj
    exact ⟨u,v,hr,hu,hv,by dsimp only;rw [eu,ev];exact e⟩
  reach := by
    intro s t pt it
    obtain ⟨hr,hi,hj,ne⟩ := it
    refine ⟨hr,(x.hit pt hr hi).1,List.mem_filter.mpr ⟨(y.hit pt hr hj).1,?_⟩⟩
    cases two
    · rfl
    exact decide_eq_true (ne rfl)
  next := by
    intro s t z d k pt it hk pz hz et
    obtain ⟨hr,hi,hj,ne⟩ := it
    obtain ⟨u,eu⟩ := x.next pt hr hi hk pz hz et
    obtain ⟨v,ev⟩ := y.next pt hr hj hk pz hz et
    refine ⟨hz,u,v,?_⟩
    simp only [play,eu,ev]
    exact fun e f => ne e (linked_inj l hk (x.hit pt hr hi).2.1 (y.hit pt hr hj).2.1 f)

end Ten

/- Two independent moves force parallelism to a prescribed axis.
Each transition gives one more power of p in a linear functional
of the cross product. An invertible three by three matrix recovers
the three components. -/

namespace Ten

theorem unscale_det {p : ℕ} (hp : p.Prime) {A : M} {z : V}
    (hd : A.det%(p:ℤ)≠0) {k : ℕ} (e : Multiple ((p:ℤ)^k) (A.ev z)) :
    Multiple ((p:ℤ)^k) z := by
  have f := e.image A.adj
  rw [adjugate] at f
  have hc : p.Coprime A.det.natAbs := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    apply hd
    exact Int.dvd_iff_emod_eq_zero.mp (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have cancel {a : ℤ} (ha : (p:ℤ)^k ∣ a*A.det) : (p:ℤ)^k ∣ a := by
    apply Int.natAbs_dvd_natAbs.mp
    have h := Int.natAbs_dvd_natAbs.mpr ha
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (hc.pow_left k).dvd_of_dvd_mul_right h
  exact ⟨cancel f.1,cancel f.2.1,cancel f.2.2⟩

theorem high_power {p : ℕ} (hp : p.Prime) {z : V}
    (h : ∀ k : ℕ, Multiple ((p:ℤ)^k) z) : z=V.zero := by
  have vanish {a : ℤ} (h : ∀ k : ℕ, (p:ℤ)^k ∣ a) : a=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  exact V.ext (vanish fun k => (h k).1) (vanish fun k => (h k).2.1)
    (vanish fun k => (h k).2.2)

theorem parallel_mul {b x t : V} (hx : b.dot x=1) (h : x.cross t=V.zero) :
    t=x.scale (b.dot t) := by
  have a : x.y*t.z-x.z*t.y=0 := congrArg V.x h
  have d : x.z*t.x-x.x*t.z=0 := congrArg V.y h
  have e : x.x*t.y-x.y*t.x=0 := congrArg V.z h
  simp only [V.dot] at hx
  apply V.ext <;> simp only [V.scale,V.dot]
  · linear_combination -t.x*hx - b.y*e + b.z*d
  · linear_combination -t.y*hx - b.z*a + b.x*e
  linear_combination -t.z*hx - b.x*d + b.y*a

theorem same_norm {m : ℕ} {x t : V} {k : ℤ} (hs : Squarefree m) (pt : Point m t)
    (e : t=x.scale k) : Q x=(m:ℤ) := by
  subst t
  have ht := pt.norm
  have u : k*k ∣ (m:ℤ) := by
    refine ⟨Q x,?_⟩
    rw [← ht]
    simp only [Q,pair,V.dot,V.scale];ring
  have h : k.natAbs*k.natAbs ∣ m := by
    rw [← Int.natAbs_mul]
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr u
  have hk := Nat.isUnit_iff.mp (hs _ h)
  rcases Int.natAbs_eq_iff.mp hk with rfl|rfl <;>
    simpa [V.scale,Q,pair,V.dot] using ht

end Ten

/- The integer label of a state is an elimination rank below 64.
Its last bit selects a side on which all possible moves decrease
the rank. Larger labels supply a primitive axis. All indexing
functions in the certificate are untrusted. -/
namespace Ten

private structure Axis where
  x : V
  b : V

private structure Index where
  left : ℕ
  right : ℕ
  rows : List ℕ
  slot : ℕ → ℕ → ℕ

private def plain (l r : ℕ) (rows : List ℕ) : Index := ⟨l,r,rows,fun _ j => j⟩

private def sparse (l r : ℕ) (rows : List ℕ) (left right cols offsets : ℕ) : Index :=
  ⟨l,r,rows,fun i j =>
    let a := (left >>> (8*i))%256
    let b := (right >>> (16*j))%65536
    let k := (offsets >>> (12*(a*cols+b/256)))%4096
    if k=0 then 0 else k+b%256⟩

private structure Cert where
  bits : ℕ
  data : Bool → Index
  axes : List Axis

private def label (C : Cert) (s : Node) : ℕ :=
  let z := C.data s.a
  let i := (z.left >>> (12*s.i))%4096
  let j := (z.right >>> (12*s.j))%4096
  if i=0 ∨ j=0 then 0 else
    let k := z.slot i j
    if k=0 then 0 else ((z.rows[i-1]?.getD 0) >>> (C.bits*(k-1))) % (2^C.bits)

private def axis (C : Cert) (s : Node) : Axis :=
  C.axes[label C s - 64]?.getD ⟨V.zero,V.zero⟩

private def remaining (F : Arena) (C : Cert) (s : Node) (d : Bool) : List ℕ :=
  [0,1,2].filter (fun k => decide (64 ≤ label C (F.step s d k)))

private def advance (F : Arena) (C : Cert) (s : Node) (d : Bool) (k : ℕ) : Bool :=
  let w := (turn s.a d k).ev (axis C s).x
  let z := (axis C (F.step s d k)).x
  decide (w=z.scale 5) || decide (w=z.scale (-5))

private def frame (x : V) (a : Bool) (i j : ℕ) : M :=
  ⟨sample 5 (turn a false i),sample 5 (turn a true j),x⟩

private def checkAxis (F : Arena) (C : Cert) (N L : ℕ) (s : Node) (i j : ℕ) : Bool :=
  let b := axis C s
  decide (b.b.dot b.x=1) && decide (Q b.x≤(L:ℤ) ∨ Q b.x%(N:ℤ)≠49%(N:ℤ)) &&
  decide ((frame b.x s.a i j).det%5≠0) &&
  advance F C s false i && advance F C s true j

private def checkNode (F : Arena) (C : Cert) (N L : ℕ) (s : Node) : Bool :=
  let r := label C s
  if r<64 then
    [0,1,2].all fun k => decide (label C (F.step s (decide (r%2=1)) k)<r)
  else match remaining F C s false, remaining F C s true with
    | [i],[j] => checkAxis F C N L s i j
    | _,_ => false

private def checkRows (F : Arena) (C : Cert) (N L : ℕ) (a : Bool) (rows : List ℕ) : Bool :=
  rows.all (fun i => (F.row a i).all fun j => checkNode F C N L ⟨a,i,j⟩)

private def valid (F : Arena) (C : Cert) (N L : ℕ) : Prop :=
  checkRows F C N L false (F.pool false) ∧ checkRows F C N L true (F.pool true)

private def Arrives (s : Node) (m : ℕ) (t : V) (d : Bool) (k : ℕ) : Prop :=
  k<3 ∧ ∃ y : V, Point m y ∧ y.red 5=base (mode k) ∧ (turn s.a d k).ev t=y.scale 5

theorem forced {F : Arena} {C : Cert} {N L m : ℕ} {I : V → Node → Prop}
    (pl : Plays F m I) (g : Gap m) (cert : valid F C N L)
    {t : V} {s : Node} (pt : Point m t) (it : I t s) :
    ∃ i j, Arrives s m t false i ∧ Arrives s m t true j ∧ checkAxis F C N L s i j := by
  have checked {w : V} {z : Node} (pw : Point m w) (iz : I w z) : checkNode F C N L z := by
    have h : checkRows F C N L z.a (F.pool z.a) := by
      cases z.a
      · exact cert.1
      exact cert.2
    obtain ⟨_,hi,hj⟩ := pl.reach pw iz
    exact List.all_eq_true.mp (List.all_eq_true.mp h _ hi) _ hj
  have survive (r : ℕ) {w : V} {z : Node} (pw : Point m w) (iz : I w z)
      (hr : label C z=r) : 64≤r := by
    induction r using Nat.strong_induction_on generalizing w z with
    | h r ih =>
      by_contra! hl
      have h := checked pw iz
      simp only [checkNode,hr,if_pos hl,List.all_eq_true,decide_eq_true_eq] at h
      obtain ⟨k,hk,y,py,hy,e⟩ := get_turn g pw (pl.reach pw iz).1 (decide (r%2=1))
      have le := h k (by simp;omega)
      exact hl.not_ge ((ih _ le py (pl.next pw iz hk py hy e) rfl).trans le.le)
  have next (d : Bool) : ∃ k, Arrives s m t d k ∧ k∈remaining F C s d := by
    obtain ⟨k,hk,y,py,hy,e⟩ := get_turn g pt (pl.reach pt it).1 d
    exact ⟨k,⟨hk,y,py,hy,e⟩,List.mem_filter.mpr ⟨by simp;omega,
      decide_eq_true (survive _ py (pl.next pt it hk py hy e) rfl)⟩⟩
  obtain ⟨i,hi,mi⟩ := next false
  obtain ⟨j,hj,mj⟩ := next true
  have h := checked pt it
  simp only [checkNode,if_neg (survive _ pt it rfl).not_gt] at h
  split at h
  next a b ha hb =>
    rw [ha,List.mem_singleton] at mi
    rw [hb,List.mem_singleton] at mj
    exact ⟨i,j,hi,hj,by rw [mi,mj];exact h⟩
  contradiction

theorem exclude {F : Arena} {C : Cert} {N L m : ℕ} {I : V → Node → Prop}
    (pl : Plays F m I) (g : Gap m) (cert : valid F C N L)
    (hs : Squarefree m) (hn : (m:ℤ)%(N:ℤ)=49%(N:ℤ)) (hl : L < m) : False := by
  have lift (k : ℕ) {w : V} {s : Node} (pw : Point m w) (it : I w s) :
      Multiple ((5:ℤ)^k) ((axis C s).x.cross w) := by
    induction k generalizing w s with
    | zero => simp [Multiple]
    | succ k ih =>
      obtain ⟨i,j,hi,hj,h⟩ := forced pl g cert pw it
      simp only [checkAxis,Bool.and_eq_true,decide_eq_true_eq] at h
      have step {d : Bool} {l : ℕ} (f : Arrives s m w d l) (a : advance F C s d l) :
          (5:ℤ)^(k+1) ∣ (sample 5 (turn s.a d l)).dot ((axis C s).x.cross w) := by
        obtain ⟨hk,y,py,hy,e⟩ := f
        simp only [advance,Bool.or_eq_true,decide_eq_true_eq] at a
        exact next_power (turn_iso _ _ _) (by decide) a e (ih py (pl.next pw it hk py hy e))
      apply unscale_det (p:=5) (by decide) h.1.1.2
      exact ⟨step hi h.1.2,step hj h.2,by simp only [frame,M.ev,perpendicular,dvd_zero]⟩
  obtain ⟨t,a,pt,hr⟩ := initial g
  obtain ⟨i,j,it⟩ := pl.start pt hr
  have he := high_power (p:=5) (by decide) (fun k => lift k pt it)
  obtain ⟨_,_,_,_,h⟩ := forced pl g cert pt it
  simp only [checkAxis,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx := same_norm hs pt (parallel_mul h.1.1.1.1 he)
  have le := h.1.1.1.2
  rw [hx] at le
  omega

end Ten

/- The tables below supply integer witnesses. All claims about
the entries are proved by small computations in the kernel. -/
namespace Ten

private def unpack (s i : ℕ) : ℤ := ((s >>> (5*i))%32:ℕ) - (16:ℤ)

private def page (p : ℤ) (s : ℕ) : Page :=
  let a := unpack s 0
  let x := unpack s 1
  let y := unpack s 2
  let z := unpack s 3
  ⟨s >>> 20,⟨⟨p-2*(y*y+z*z),2*(x*y-a*z),2*(x*z+a*y)⟩,
    ⟨2*(x*y+a*z),p-2*(x*x+z*z),2*(y*z-a*x)⟩,
    ⟨2*(x*z-a*y),2*(y*z+a*x),p-2*(x*x+y*y)⟩⟩⟩

private def makeBook (p : ℕ) (u v : ℤ) (keys skip : ℕ) (pages : List ℕ) : Book :=
  ⟨p,u,v,keys,pages.map (page p),skip⟩

private def bound : ℕ := 40000000009

private structure Stuck (m : ℕ) : Prop where
  g : Gap m
  md : m%120=49
  lt : bound < m

theorem blocked {P : Book} {T m : ℕ} {D E : Deck} {I J : V → ℕ → Prop} {C : Cert}
    (h : Stuck m) (sp : Split P.p m) (ok : Sound P) (l : linked P T)
    (x : Tracks P T D m I) (y : Tracks P T E m J)
    (v : valid (play D E true) C 120 bound) : False := by
  obtain ⟨r,hr,hq⟩ := sp
  have u : Enough true P.p m := ⟨r,fun _ => hr,hq⟩
  exact exclude (plays ok l x y u) h.g v (squarefree h.g) (by have := h.md;omega) h.lt

theorem enough_split {p m : ℕ} (s : Split p m) : Enough true p m := by
  obtain ⟨r,hr,hq⟩ := s
  exact ⟨r,fun _ => hr,hq⟩

end Ten

/- To keep the certificates small, we may first eliminate states
after forgetting the last leg of one or both paths. The same
induction on ranks applies without requiring an axis at this stage. -/
namespace Ten

private def screenRow (F : Arena) (C : Cert) (a : Bool) (is : List ℕ) : Bool :=
  is.all fun i => (F.row a i).all fun j =>
    let s : Node := ⟨a,i,j⟩
    let r := label C s
    decide (64≤r) || [0,1,2].all fun k =>
      decide (label C (F.step s (decide (r%2=1)) k)<r)

private def screen (F : Arena) (C : Cert) : Prop :=
  screenRow F C false (F.pool false) ∧ screenRow F C true (F.pool true)

theorem live {F : Arena} {C : Cert} {m : ℕ} {I : V → Node → Prop}
    (pl : Plays F m I) (g : Gap m) (cert : screen F C)
    {t : V} {s : Node} (pt : Point m t) (it : I t s) : 64≤label C s := by
  generalize hr : label C s=r
  induction r using Nat.strong_induction_on generalizing t s with
  | h r ih =>
    by_contra! hl
    have h : screenRow F C s.a (F.pool s.a) := by
      cases s.a
      · exact cert.1
      exact cert.2
    obtain ⟨e,hi,hj⟩ := pl.reach pt it
    have test := List.all_eq_true.mp (List.all_eq_true.mp h _ hi) _ hj
    simp only [hr,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at test
    obtain ⟨k,hk,y,py,hy,u⟩ := get_turn g pt e (decide (r%2=1))
    have le := (test.resolve_left hl.not_ge) k (by simp;omega)
    exact hl.not_ge ((ih _ le py (pl.next pt it hk py hy u) rfl).trans le.le)

private structure Refines (D D' : Deck) (I I' : V → ℕ → Prop) (back : ℕ → ℕ)
    (kids : Bool → ℕ → List ℕ) : Prop where
  forget : ∀ {t i}, I' t i → I t (back i) ∧ D'.first i=D.first (back i)
  listed : ∀ {a i}, i∈D'.pool a → i∈kids a (back i)

private def alone (_ : Bool) (i : ℕ) : List ℕ := [i]

theorem same (D : Deck) (I : V → ℕ → Prop) : Refines D D I I id alone where
  forget := fun h => ⟨h,rfl⟩
  listed := fun _ => List.mem_singleton.mpr rfl

theorem longer {m : ℕ} {P : Book} {D : Deck} {I : V → ℕ → Prop} {U : ℕ} :
    Refines D (extend P D U) I (Chain P D m I) (prev P) (children P D) where
  forget := by
    rintro t n ⟨i,j,w,rfl,hi,_,_,hj,_⟩
    exact ⟨by rw [(split_child hj.1 i).1];exact hi,rfl⟩
  listed := by
    intro a n hn
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hn
    have h' := h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
    have hj' := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hj).1)
    rw [(split_child hj' i).1]
    exact h

private def refineRows (F G : Arena) (C : Cert) (back : ℕ → ℕ)
    (kids : Bool → ℕ → List ℕ) : Arena where
  pool := G.pool
  row := fun a i =>
    ((F.row a (back i)).filter (fun j => decide (64≤label C ⟨a,back i,j⟩))).flatMap (kids a)
  step := G.step

theorem refined {D E D' E' : Deck} {I J I' J' : V → ℕ → Prop}
    {F G : Arena} {C : Cert} {m : ℕ} {b c : ℕ → ℕ} {u v : Bool → ℕ → List ℕ}
    (g : Gap m) (x : Plays F m (At D E true I J))
    (y : Plays G m (At D' E' true I' J')) (r : Refines D D' I I' b u)
    (s : Refines E E' J J' c v) (h : screen F C)
    (hy : G = play D' E' true) :
    Plays (refineRows F G C b v) m (At D' E' true I' J') where
  start := y.start
  next := y.next
  reach := by
    intro z t pt it
    obtain ⟨hr,hi,hj⟩ := y.reach pt it
    obtain ⟨ia,ib⟩ := r.forget it.2.1
    obtain ⟨ja,jb⟩ := s.forget it.2.2.1
    have ix : At D E true I J t ⟨z.a,b z.i,c z.j⟩ :=
      ⟨hr,ia,ja,fun e => by dsimp only;rw [←ib,←jb];exact it.2.2.2 e⟩
    have hz := live x g h pt ix
    rw [hy] at hj
    exact ⟨hr,hi,List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr
      ⟨(x.reach pt ix).2.2,decide_eq_true hz⟩,s.listed (List.mem_filter.mp hj).1⟩⟩

end Ten

/- The square mask and the generalized heptagonal mask cover
the residual terms as the largest square ranges up to the bound. -/
namespace Ten

private def poly (i : ℕ) : ℕ :=
  let x := i/2
  if i%2=0 then x*(5*x+3)/2 else (x+1)*(5*x+2)/2

private def signIndex (i : ℕ) : ℤ := if i%2=0 then -((i/2:ℕ):ℤ) else ((i/2:ℕ):ℤ)+1

theorem poly_spec (i : ℕ) : 2*(poly i:ℤ)=signIndex i*(5*signIndex i-3) := by
  have div (a : ℕ) (ha : Even a) : 2*((a/2:ℕ):ℤ)=(a:ℤ) := by
    obtain ⟨_,h⟩ := ha
    omega
  unfold signIndex poly
  dsimp only
  split <;> rw [div _ (by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega)] <;>
    push_cast <;> ring

private def w (i : ℕ) := i*i
private def delta (i : ℕ) := 2*i+1

theorem w_succ (i : ℕ) : w (i+1)=w i+delta i := by unfold w delta;ring

theorem w_mono : Monotone w :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

theorem form {n t y z : ℕ} (e : n=w t+w y+poly z) : Rep (40*n+9) := by
  refine ⟨10*signIndex z-3,2*t,2*y,?_⟩
  rw [e]
  unfold w
  push_cast
  linear_combination 20*poly_spec z

theorem band {b k i x j d : ℕ} :
    let tri := fun t : ℕ => w t
    let pen := poly
    let width := delta
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 1 (fun r t => t ||| (1 <<< tri (r+1)))
    let P : ℕ → ℕ := Nat.rec (T x) (fun r t => t ||| (T x <<< pen (r+1)))
    let A := P j &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, w (b+k)≤n → n<w (b+i) →
      Rep (40*n+9) := by
  intro tri pen width low T P A B ok
  let hit := fun n y : ℕ => ∃ t z, tri t+w y+pen z=n
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, tri t=n := by
    induction l with
    | zero =>
      change Nat.testBit 1 n at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨0,h.symm⟩
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< tri (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨l+1,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, tri t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts x n h
      exact ⟨t,0,ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T x <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (w y+n) y := by
    rw [show A=P j &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps j n h.1
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : w y+(width y+n)=w (y+1)+n := by
    rw [w_succ,add_assoc]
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
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := (w_mono (show b+0≤b+k by omega))
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& B i) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<w (b+i)
    · exact ih hc.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := (w_mono (show b+(i+1)≤b+k by omega))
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
    exact form (t:=t) (y:=y) (z:=z) h.symm

end Ten

/- Every interval is checked by kernel reduction. -/

namespace Ten

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval0 : ∀ n : ℕ, 0≤n → n<2190400 →
    Rep (40*n+9) :=
  band (b:=0) (k:=0) (i:=1480) (x:=241) (j:=246) (d:=59320) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval1 : ∀ n : ℕ, 2190400≤n → n<8761600 →
    Rep (40*n+9) :=
  band (b:=1453) (k:=27) (i:=1507) (x:=382) (j:=390) (d:=148663) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval2 : ∀ n : ℕ, 8761600≤n → n<19713600 →
    Rep (40*n+9) :=
  band (b:=2926) (k:=34) (i:=1514) (x:=414) (j:=583) (d:=269740) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval3 : ∀ n : ℕ, 19713600≤n → n<35046400 →
    Rep (40*n+9) :=
  band (b:=4407) (k:=33) (i:=1513) (x:=561) (j:=572) (d:=365815) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval4 : ∀ n : ℕ, 35046400≤n → n<54760000 →
    Rep (40*n+9) :=
  band (b:=5885) (k:=35) (i:=1515) (x:=469) (j:=884) (d:=495716) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval5 : ∀ n : ℕ, 54760000≤n → n<78854400 →
    Rep (40*n+9) :=
  band (b:=7364) (k:=36) (i:=1516) (x:=576) (j:=929) (d:=646307) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval6 : ∀ n : ℕ, 78854400≤n → n<107329600 →
    Rep (40*n+9) :=
  band (b:=8848) (k:=32) (i:=1512) (x:=797) (j:=813) (d:=641071) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval7 : ∀ n : ℕ, 107329600≤n → n<140185600 →
    Rep (40*n+9) :=
  band (b:=10325) (k:=35) (i:=1515) (x:=885) (j:=903) (d:=790813) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval8 : ∀ n : ℕ, 140185600≤n → n<177422400 →
    Rep (40*n+9) :=
  band (b:=11799) (k:=41) (i:=1521) (x:=704) (j:=1136) (d:=1036232) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval9 : ∀ n : ℕ, 177422400≤n → n<219040000 →
    Rep (40*n+9) :=
  band (b:=13285) (k:=35) (i:=1515) (x:=819) (j:=1153) (d:=1031320) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval10 : ∀ n : ℕ, 219040000≤n → n<265038400 →
    Rep (40*n+9) :=
  band (b:=14756) (k:=44) (i:=1524) (x:=784) (j:=1265) (d:=1346042) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval11 : ∀ n : ℕ, 265038400≤n → n<315417600 →
    Rep (40*n+9) :=
  band (b:=16235) (k:=45) (i:=1525) (x:=783) (j:=1477) (d:=1548443) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval12 : ∀ n : ℕ, 315417600≤n → n<370177600 →
    Rep (40*n+9) :=
  band (b:=17724) (k:=36) (i:=1516) (x:=959) (j:=1351) (d:=1380767) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval13 : ∀ n : ℕ, 370177600≤n → n<429318400 →
    Rep (40*n+9) :=
  band (b:=19199) (k:=41) (i:=1521) (x:=829) (j:=1564) (d:=1703504) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval14 : ∀ n : ℕ, 429318400≤n → n<492840000 →
    Rep (40*n+9) :=
  band (b:=20682) (k:=38) (i:=1518) (x:=1028) (j:=1448) (d:=1673813) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval15 : ∀ n : ℕ, 492840000≤n → n<526243600 →
    Rep (40*n+9) :=
  band (b:=22154) (k:=46) (i:=786) (x:=993) (j:=1602) (d:=2142482) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval16 : ∀ n : ℕ, 526243600≤n → n<560742400 →
    Rep (40*n+9) :=
  band (b:=22890) (k:=50) (i:=790) (x:=1250) (j:=1275) (d:=2326055) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval17 : ∀ n : ℕ, 560742400≤n → n<633025600 →
    Rep (40*n+9) :=
  band (b:=23635) (k:=45) (i:=1525) (x:=1035) (j:=1669) (d:=2151910) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval18 : ∀ n : ℕ, 633025600≤n → n<670810000 →
    Rep (40*n+9) :=
  band (b:=25117) (k:=43) (i:=783) (x:=950) (j:=1792) (d:=2210819) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval19 : ∀ n : ℕ, 670810000≤n → n<709689600 →
    Rep (40*n+9) :=
  band (b:=25860) (k:=40) (i:=780) (x:=1101) (j:=1551) (d:=2136362) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval20 : ∀ n : ℕ, 709689600≤n → n<749664400 →
    Rep (40*n+9) :=
  band (b:=26599) (k:=41) (i:=781) (x:=1031) (j:=1663) (d:=2284973) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval21 : ∀ n : ℕ, 749664400≤n → n<790734400 →
    Rep (40*n+9) :=
  band (b:=27340) (k:=40) (i:=780) (x:=1157) (j:=1630) (d:=2232776) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval22 : ∀ n : ℕ, 790734400≤n → n<832899600 →
    Rep (40*n+9) :=
  band (b:=28076) (k:=44) (i:=784) (x:=1097) (j:=1770) (d:=2562020) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval23 : ∀ n : ℕ, 832899600≤n → n<876160000 →
    Rep (40*n+9) :=
  band (b:=28819) (k:=41) (i:=781) (x:=978) (j:=1846) (d:=2406143) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval24 : ∀ n : ℕ, 876160000≤n → n<920515600 →
    Rep (40*n+9) :=
  band (b:=29552) (k:=48) (i:=788) (x:=981) (j:=1851) (d:=2922821) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval25 : ∀ n : ℕ, 920515600≤n → n<965966400 →
    Rep (40*n+9) :=
  band (b:=30296) (k:=44) (i:=784) (x:=1131) (j:=1824) (d:=2729413) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem interval26 : ∀ n : ℕ, 965966400≤n → n<1000014129 →
    Rep (40*n+9) :=
  band (b:=31040) (k:=40) (i:=583) (x:=1355) (j:=1613) (d:=2534291) (by decide +kernel)

theorem checked (n : ℕ) (hn : n≤1000000000) :
    Rep (40*n+9) := by
  by_cases hi0 : n<2190400
  · exact interval0 n (by omega) hi0
  by_cases hi1 : n<8761600
  · exact interval1 n (by omega) hi1
  by_cases hi2 : n<19713600
  · exact interval2 n (by omega) hi2
  by_cases hi3 : n<35046400
  · exact interval3 n (by omega) hi3
  by_cases hi4 : n<54760000
  · exact interval4 n (by omega) hi4
  by_cases hi5 : n<78854400
  · exact interval5 n (by omega) hi5
  by_cases hi6 : n<107329600
  · exact interval6 n (by omega) hi6
  by_cases hi7 : n<140185600
  · exact interval7 n (by omega) hi7
  by_cases hi8 : n<177422400
  · exact interval8 n (by omega) hi8
  by_cases hi9 : n<219040000
  · exact interval9 n (by omega) hi9
  by_cases hi10 : n<265038400
  · exact interval10 n (by omega) hi10
  by_cases hi11 : n<315417600
  · exact interval11 n (by omega) hi11
  by_cases hi12 : n<370177600
  · exact interval12 n (by omega) hi12
  by_cases hi13 : n<429318400
  · exact interval13 n (by omega) hi13
  by_cases hi14 : n<492840000
  · exact interval14 n (by omega) hi14
  by_cases hi15 : n<526243600
  · exact interval15 n (by omega) hi15
  by_cases hi16 : n<560742400
  · exact interval16 n (by omega) hi16
  by_cases hi17 : n<633025600
  · exact interval17 n (by omega) hi17
  by_cases hi18 : n<670810000
  · exact interval18 n (by omega) hi18
  by_cases hi19 : n<709689600
  · exact interval19 n (by omega) hi19
  by_cases hi20 : n<749664400
  · exact interval20 n (by omega) hi20
  by_cases hi21 : n<790734400
  · exact interval21 n (by omega) hi21
  by_cases hi22 : n<832899600
  · exact interval22 n (by omega) hi22
  by_cases hi23 : n<876160000
  · exact interval23 n (by omega) hi23
  by_cases hi24 : n<920515600
  · exact interval24 n (by omega) hi24
  by_cases hi25 : n<965966400
  · exact interval25 n (by omega) hi25
  exact interval26 n (by omega) (by omega)

end Ten

namespace Ten

private def b3 := makeBook 3 1 1 0xc101 0x40c080
  [3720752,509488,1590831,2639409]

set_option maxHeartbeats 800000000 in
theorem b3o : Sound b3 := ⟨by decide +kernel, by decide +kernel⟩

private def t3 := 0x41820200103060010104041800608001040c080

set_option maxHeartbeats 800000000 in
theorem l3 : linked b3 t3 := by decide +kernel

private def c3 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x1
     0x1
     [0x40] else
    plain 0x0
     0x0
     []),
   [⟨⟨2,-1,-1⟩,⟨0,0,-1⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v3 : valid (play (single b3 t3) (single b3 t3) false) c3 40 0 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem three {m : ℕ} (g : Gap m) : m%120=49 := by
  have ht := g.atEight
  have hf := g.atFive
  by_contra hu
  have s : Enough false b3.p m := by
    change Enough false 3 m
    rcases (show m%3=0 ∨ m%3=2 by omega) with h|h
    · have e : (m:ZMod 3)=↑(0:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      exact ⟨0,by simp,by rw [e];decide⟩
    have e : (m:ZMod 3)=↑(2:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    exact ⟨1,by simp,by rw [e];decide⟩
  have tr := single_tracks g b3o l3
  exact exclude (plays b3o l3 tr tr s) g v3 (squarefree g) (by omega) (by omega)

end Ten

namespace Ten

private def b7 := makeBook 7 2 3 0x41c0040614301 0xa103860200182
  [5817935,509521,7915089,3655247,4767311,2604625,1621585,6798927]

set_option maxHeartbeats 800000000 in
theorem b7o : Sound b7 := ⟨by decide +kernel, by decide +kernel⟩

private def t7 := 0x2001030c1c20500041820e182840c082010a003830e0c28008043020814307040c0800a103860608001

set_option maxHeartbeats 800000000 in
theorem l7 : linked b7 t7 := by decide +kernel

private def u7_2 := 0x41c1810c1000506181000e140840c082010a003830e0c28008043020814307040c0800a1038606080010c0c0020a1c2010e08083081828004103000a0c381061438108083000814307040c0800a103860608001000c201041c305020828006183840c082010a003830e0c28008043020814307040c0800a10386060800104040050c0c20706000840e082860c0c0020a1c2010e0808308182800814307040c0800a10386060800102001030c1c20500041820e182840c082010a003830e0c28008043020c1410708040030e101860a0008202001030c1c20500041820e182840a00206020c38208042870008303081c30300141010a183820210180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j7_2 : joined b7 (single b7 t7) u7_2 := by decide +kernel

private def c7 : Cert :=
  ⟨7,(fun a => if a then
    plain 0xc00b00000000a000000000000000009000008007000000000006005000004000000000000000000000000000000000003002000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000
     0x4003002000001000000000
     [0x8a0c100,0x71c100,0x840a780,0x71804f,0x8808003,0x50c002,
      0x402302,0x600147,0x9c02183,0x81c2,0x138145,0xa203] else
    plain 0xc00000b00000a000000009000008000007000000000000000000006000005000004000000003000002000001000000000000000000000000000000000000000000000000000
     0x4003002001000000
     [0x40a680,0x72a600,0x820c100,0x40804c,0x960c04d,0x700002,
      0x602002,0x900014a,0x9200182,0xc141,0x126582,0x120103]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨1,-13,2⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,2,-13⟩,⟨1,0,0⟩⟩,⟨⟨2,-1,-1⟩,⟨0,0,-1⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,
    ⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨5,-10,-7⟩,⟨-3,-3,2⟩⟩,
    ⟨⟨5,-10,7⟩,⟨-3,-3,-2⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,
    ⟨⟨5,10,-7⟩,⟨3,0,2⟩⟩,⟨⟨5,10,7⟩,⟨3,0,-2⟩⟩,⟨⟨11,2,7⟩,⟨1,-5,0⟩⟩,
    ⟨⟨11,7,2⟩,⟨2,-3,0⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v7 : valid (play (extend b7 (single b7 t7) u7_2) (single b7 t7) true) c7 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban7 {m : ℕ} (h : Stuck m) (sp : Split 7 m) : False := by
  have r1 := single_tracks h.g b7o l7
  have r2 := extend_tracks h.g b7o l7 (enough_split sp) r1 j7_2
  exact blocked h sp b7o l7 r2 r1 v7

end Ten

namespace Ten

private def b11 := makeBook 11 1 3 0x40c380101420b0c24501 0x2004090e18284040c58a
  [8897135,574065,12074609,11026031,5817968,6801008,3718768,9944688,7882351,2639473,
    1557105,4768367]

set_option maxHeartbeats 800000000 in
theorem b11o : Sound b11 := ⟨by decide +kernel, by decide +kernel⟩

private def t11 := 0xe1858a102408008141820c1c50b12200010a10103082c1870220009041828a0a281060024088061c20b060820502004091628386040c2840004488142c307

set_option maxHeartbeats 800000000 in
theorem l11 : linked b11 t11 := by decide +kernel

private def c11 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x5004003000000000000002001000000000
     0x5004003000000000000002001000000000
     [0x38416400,0x439310048,0x470402205,0x4000a4c2,0x91e183] else
    plain 0x4003000000000000002001000000
     0x4003000000000000002001000000
     [0x8118180,0x8b04003,0x4020c6,0xa2c0]),
   [⟨⟨0,15,-1⟩,⟨0,0,-1⟩⟩,⟨⟨0,15,1⟩,⟨0,0,1⟩⟩,⟨⟨2,-1,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,⟨⟨8,-9,-9⟩,⟨-1,-1,0⟩⟩,⟨⟨12,-1,9⟩,⟨0,-1,0⟩⟩,
    ⟨⟨12,9,-1⟩,⟨0,0,-1⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v11 : valid (play (single b11 t11) (single b11 t11) true) c11 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban11 {m : ℕ} (h : Stuck m) (sp : Split 11 m) : False := by
  have r1 := single_tracks h.g b11o l11
  exact blocked h sp b11o l11 r1 r1 v11

end Ten

namespace Ten

private def b13 := makeBook 13 0 5 0x4070a3008a0c0020d1624103 0x38608144881a3050b0608001
  [6832754,9978478,1655408,475760,5720655,12143185,7916110,13093458,14174832,2636400,
    8997455,3623505,11061842,4704846]

set_option maxHeartbeats 800000000 in
theorem b13o : Sound b13 := ⟨by decide +kernel, by decide +kernel⟩

private def t13 := 0x40c080122068c16282050c1c1820004488183450b0a103861a04582081450318004090c1c600140c28416086811024386162868c1024080040c2050e1850b183440900041820a10307

set_option maxHeartbeats 800000000 in
theorem l13 : linked b13 t13 := by decide +kernel

private def u13_2 := 0x12182831a1010c1620507000448708086050634508161808008043031a303820a0048816282800e0860d0c0c201122050b060808010242050c1c68c162810300044090a10386183450b0e241041814683102830b00043090614684180840b0e280800a3438b040c0801220506083020c0c281820004488161c28d060808010242050c1c68c162810300044090a10386183450b0e042891418688160010318103000824587182050106086850014107183418602104091628084061868c041c005102450b060808010242050c1c68c162810300044090a10386183450b0018484161c40c02281030a340871214506103400b060820c180c4060e28589041420d0200682101c30b14241840a30001060808010242050c1c68c162810300044090a10386183450b0e182841220001040c60d1628307081448802001821a3050b061050916184071a0828c0200105162450710186030834001040c00110242840e1860d142c182020040908143071a3058a0e182841220001040c60d1628307081448802001821a3050b180c4060e28589041420d0200682101c30b14241840a30001040c00110242840e1860d142c182020040908143071a3058a0e182841220001040c60d1628307081448802001821a3050b0a0038218343030804488142c2010c0c68c0e08280122058a002c40d0c28485021c182181008a103038b1210006040c6850e182841220001040c60d1628307081448802001821a3050b080c48a161838804346050004282122c5070c2018c1a1008014046080e2c2090c001820a345801a2030a0a24381040c20c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c485141840d002c18208300061210587103008a040c28d102400106085871a1430a0830409020010314186040e2c28d14046080e2c2090c001820a345801a2030a0a24381040c20c0c00209161c60814041821a143810a245061a20580040c60418105060608080102438b1a14685161c10300044090c28604002c40d0c28485021c182181008a103038b1210006040c685

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j13_2A : half b13 (single b13 t13) u13_2 false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j13_2B : half b13 (single b13 t13) u13_2 true := by decide +kernel

theorem j13_2 : joined b13 (single b13 t13) u13_2 := combine j13_2A j13_2B

private def u13_3 := 0xe241041814683102830b00043090614684180840b0e28080023410b081418a00304880e1800c0628284042c08d122030714046080e2c2090c001820a345801a2030a0a24381040c20c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e241041814683102830b00043090614684180840b0e28080003018a0a1010b02344880c1c08d042c205062800c1220386162868c1024080040c2050e1850b183440900041820a10307022840c0e2c48400181031a1400b103430a121408706086041220080060838b0a34506181048800041030c2820c161c685162868c1024080040c2050e1850b183440900041820a1030700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012182831a1010c162050700044870808605063450816180801220080060838b0a34506181048800041030c2820c161c685002c40d0c28485021c182181008a103038b1210006040c68512182831a1010c16205070004487080860506345081618080083030a060800112205870a3428d0e2c1030200488141820c14046080e2c2090c001820a345801a2030a0a24381040c20c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1c2051220080060868c142c3860a104880004103183458a1220080060838b0a34506181048800041030c2820c161c68514046080e2c2090c001820a345801a2030a0a24381040c20c12182831a1010c162050700044870808605063450816180801220001040c30a08305871a1448802001820e2c28d1418604002c40d0c28485021c182181008a103038b1210006040c685002c40d0c28485021c182181008a103038b1210006040c6851220001040c30a08305871a1448802001820e2c28d1418604142c60d102400106082840c1c58a1a304090200103081438616006880c282890e041030830501182038b0824300060828d1220001040c30a08305871a1448802001820e2c28d1418604142c60d102400106082840c1c58a1a30409020010308143860e241041814683102830b00043090614684180840b0e280800014107183418602104091628084061868c041c005102450b162868c1024080040c2050e1850b183440900041820a103070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e241041814683102830b00043090614684180840b0e280800a0038218343030804488142c2010c0c68c0e08280122058a002c40d0c28485021c182181008a103038b1210006040c6850e241041814683102830b00043090614684180840b0e28080003018a0a1010b02344880c1c08d042c205062800c122038614046080e2c2090c001820a345801a2030a0a24381040c20c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018484161c40c02281030a340871214506103400b060820c061050916184071a0828c020010516245071018603083400114046080e2c2090c001820a345801a2030a0a24381040c20c162010c083428312185070200508063428c0808487161800118005030a105821a044090e186811608205140c6001024307002c40d0c28485021c182181008a103038b1210006040c6850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0428914186881600103181030008245871820501060868506303080e2848b0a08684000410d0e2030b12282031814080162868c1024080040c2050e1850b183440900041820a10307142018d0a30202121c5860004588043020d0a0c486141c080003018a0a1010b02344880c1c08d042c205062800c1220386162868c1024080040c2050e1850b183440900041820a103070018484161c40c02281030a340871214506103400b060820c1024080040c506181038b0a344090004182161c6850c2820c162868c1024080040c2050e1850b183440900041820a103070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608001122060d142c2840e1810302004881a3058a08143071a14587040c001102430a1810604141818202004090e2c685002c40d0c28485021c182181008a103038b1210006040c6850e182841220001040c60d1628307081448802001821a3050b1024080040c506181038b0a344090004182161c6850c2820c14046080e2c2090c001820a345801a2030a0a24381040c20c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e042891418688160010318103000824587182050106086850414589141c406180c20d00041841424586101c6820a30080002c40d0c28485021c182181008a103038b1210006040c6850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018484161c40c02281030a340871214506103400b060820c102400106085871a1430a0830409020010314186040e2c28d162868c1024080040c2050e1850b183440900041820a103070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e04289141868816001031810300082458718205010608685061050916184071a0828c0200105162450710186030834001162868c1024080040c2050e1850b183440900041820a103070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e182841220001040c60d1628307081448802001821a3050b180c4060e28589041420d0200682101c30b14241840a30001002c40d0c28485021c182181008a103038b1210006040c6850608001122060d142c2840e1810302004881a3058a0814307180c4060e28589041420d0200682101c30b14241840a3000114046080e2c2090c001820a345801a2030a0a24381040c20c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a10386180c4060e28589041420d0200682101c30b14241840a3000116006880c282890e041030830501182038b0824300060828d040c080122068c16282050c1c1820004488183450b0a10386083030a060800112205870a3428d0e2c1030200488141820c022840c0e2c48400181031a1400b103430a12140870608604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a1038602101861a301070014409142c005041c60d0618084102458a162868c1024080040c2050e1850b183440900041820a10307021c485141840d002c18208300061210587103008a040c28d102400106085871a1430a0830409020010314186040e2c28d142c60d102400106082840c1c58a1a30409020010308143860c00209161c60814041821a143810a245061a20580040c60404343880c2c48a080c605020018c0c2038a122c2821a10001142c60d102400106082840c1c58a1a30409020010308143860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e04289141868816001031810300082458718205010608685061050916184071a0828c0200105162450710186030834001022840c0e2c48400181031a1400b103430a121408706086040018484161c40c02281030a340871214506103400b060820c061050916184071a0828c020010516245071018603083400116006880c282890e041030830501182038b0824300060828d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a10386083030a060800112205870a3428d0e2c1030200488141820c16006880c282890e041030830501182038b0824300060828d040c080122068c16282050c1c1820004488183450b0a103860414589141c406180c20d00041841424586101c6820a30080022840c0e2c48400181031a1400b103430a12140870608604040c080122068c16282050c1c1820004488183450b0a1038602101861a301070014409142c005041c60d0618084102458a162868c1024080040c2050e1850b183440900041820a10307000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c485141840d002c18208300061210587103008a040c28d080c48a161838804346050004282122c5070c2018c1a10080142c60d102400106082840c1c58a1a30409020010308143860c00209161c60814041821a143810a245061a20580040c604102400106085871a1430a0830409020010314186040e2c28d142c60d102400106082840c1c58a1a30409020010308143860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e04289141868816001031810300082458718205010608685180c4060e28589041420d0200682101c30b14241840a30001022840c0e2c48400181031a1400b103430a121408706086040018484161c40c02281030a340871214506103400b060820c180c4060e28589041420d0200682101c30b14241840a3000116006880c282890e041030830501182038b0824300060828d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a103861a14587040c001102430a1810604141818202004090e2c685022840c0e2c48400181031a1400b103430a12140870608604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a10386080c48a161838804346050004282122c5070c2018c1a1008016006880c282890e041030830501182038b0824300060828d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00209161c60814041821a143810a245061a20580040c604180c4060e28589041420d0200682101c30b14241840a30001022840c0e2c48400181031a1400b103430a12140870608604121c202181418d142058602004860a0c6840430588141c001023410b081418a00304880e1800c0628284042c08d1220307060808010242050c1c68c162810300044090a10386183450b0c241851a10602102c38a020038904106051a0c40a0c2c0011220001040c30a08305871a1448802001820e2c28d141860416006880c282890e041030830501182038b0824300060828d0e241041814683102830b00043090614684180840b0e28080023410b081418a00304880e1800c0628284042c08d122030714046080e2c2090c001820a345801a2030a0a24381040c20c12182831a1010c16205070004487080860506345081618080023410b081418a00304880e1800c0628284042c08d122030714046080e2c2090c001820a345801a2030a0a24381040c20c0e042891418688160010318103000824587182050106086851220001040c30a08305871a1448802001820e2c28d1418604162868c1024080040c2050e1850b183440900041820a103070018484161c40c02281030a340871214506103400b060820c0a3438b040c0801220506083020c0c281820004488161c28d060808010242050c1c68c162810300044090a10386183450b040c080122068c16282050c1c1820004488183450b0a10386180c4060e28589041420d0200682101c30b14241840a3000116006880c282890e041030830501182038b0824300060828d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c080122068c16282050c1c1820004488183450b0a1038618105060608080102438b1a14685161c10300044090c28604022840c0e2c48400181031a1400b103430a12140870608604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c485141840d002c18208300061210587103008a040c28d1a084070c2c509061028c0004603101838a1624105083408016006880c282890e041030830501182038b0824300060828d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e04289141868816001031810300082458718205010608685080c48a161838804346050004282122c5070c2018c1a10080060808010242050c1c68c162810300044090a10386183450b0018484161c40c02281030a340871214506103400b060820c080c48a161838804346050004282122c5070c2018c1a10080162868c1024080040c2050e1850b183440900041820a103070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e182841220001040c60d1628307081448802001821a3050b061050916184071a0828c020010516245071018603083400116006880c282890e041030830501182038b0824300060828d021c485141840d002c18208300061210587103008a040c28d180c4060e28589041420d0200682101c30b14241840a30001162868c1024080040c2050e1850b183440900041820a10307102c60208341850c2438a000440a1a0c28c04103890c2c08018005030a105821a044090e186811608205140c6001024307022840c0e2c48400181031a1400b103430a1214087060860400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010286830a301040e2430b020040b180820d06143090e28001083030a060800112205870a3428d0e2c1030200488141820c16006880c282890e041030830501182038b0824300060828d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000608001122060d142c2840e1810302004881a3058a08143071a14587040c001102430a1810604141818202004090e2c685022840c0e2c48400181031a1400b103430a121408706086040c00209161c60814041821a143810a245061a20580040c60418105060608080102438b1a14685161c10300044090c28604060808010242050c1c68c162810300044090a10386183450b0c00209161c60814041821a143810a245061a20580040c60404343880c2c48a080c605020018c0c2038a122c2821a10001002c40d0c28485021c182181008a103038b1210006040c6850c00209161c60814041821a143810a245061a20580040c604080c48a161838804346050004282122c5070c2018c1a10080002c40d0c28485021c182181008a103038b1210006040c6850c1c2051220080060868c142c3860a104880004103183458a02101861a301070014409142c005041c60d0618084102458a060808010242050c1c68c162810300044090a10386183450b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00209161c60814041821a143810a245061a20580040c6041220001040c30a08305871a1448802001820e2c28d1418604162868c1024080040c2050e1850b183440900041820a103070e182841220001040c60d1628307081448802001821a3050b1220080060838b0a34506181048800041030c2820c161c685022840c0e2c48400181031a1400b103430a12140870608604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142018d0a30202121c5860004588043020d0a0c486141c0801024080040c506181038b0a344090004182161c6850c2820c16006880c282890e041030830501182038b0824300060828d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162010c083428312185070200508063428c0808487161800108043031a303820a0048816282800e0860d0c0c201122050b022840c0e2c48400181031a1400b103430a12140870608604021c485141840d002c18208300061210587103008a040c28d06303080e2848b0a08684000410d0e2030b12282031814080060808010242050c1c68c162810300044090a10386183450b0608001122060d142c2840e1810302004881a3058a0814307080c48a161838804346050004282122c5070c2018c1a1008016006880c282890e041030830501182038b0824300060828d021c485141840d002c18208300061210587103008a040c28d0a0848b141c3080630684020020312285860e2010d181400114046080e2c2090c001820a345801a2030a0a24381040c20c021c485141840d002c18208300061210587103008a040c28d06303080e2848b0a08684000410d0e2030b1228203181408014046080e2c2090c001820a345801a2030a0a24381040c20c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1c2051220080060868c142c3860a104880004103183458a02101861a301070014409142c005041c60d0618084102458a060808010242050c1c68c162810300044090a10386183450b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j13_3A : half b13 (extend b13 (single b13 t13) u13_2) u13_3 false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j13_3B : half b13 (extend b13 (single b13 t13) u13_2) u13_3 true := by decide +kernel

theorem j13_3 : joined b13 (extend b13 (single b13 t13) u13_2) u13_3 := combine j13_3A j13_3B

private def c13x0 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x2200000000000000002102000000001f01e00000001d01c01b01a01900000000000000001801700000000001600000000001501400000000001301200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000001000f00e00d00c00b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000009000008007000000006000005004000003000000000002000000000000000001
     0x2200000000000000002102000000001f01e00000001d01c01b01a01900000000000000001801700000000001600000000001501400000000001301200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000001000f00e00d00c00b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000009000008007000000006000005004000003000000000002000000000000000001
     [0x102040810480081401008182800c483060c102060810204081000000000,0x10204081042008111800840216142850900102140810204081000000000,0x182060c10306081400a103820d0018d08181830c0c202800c1000000000,0x182801010c0808107040c10204081020608183060c182060c1000000000,0x1820c241078008140261440280102058024183120e0020a0c1000000000,0x2003040840204081020408183040c1408014102042400000000020408102,
      0x503121024008081050428183040c111201018307000000000003060c102,0x3820d001071808105041c10204081028008183081000000000050700102,0x18304081820408102040a00304141050c34102040c00000000020408102,0x200312102880808140042030304201408018183084800000000400610102,0x30380142060c081040418183040c100000000000009030900483060c102,0x182060c10306081400f00a02810018000000000000202080c1090618503,
      0x182060c1030608103040c102040810000000000000182060c103060c102,0x182060c1030608103040c102040810000000000000182060c103060c102,0x303040a0060a0810c0e0a003243c1800000000000030d0410289041a003,0x20030c1020d0808140090038381001800000000000200680420400610203,0x383040828480081050e0830381001800000000000200504460050434283,0x1020408140080810508080000000003060c10206081020408104040c289,
      0x1830408183060810508080000000040803c102800c405040c1840500283,0x10204081060c081400e08000000004080481028008102040814004185c0,0x1c00408182040810204080000000003060c102040c183040c1820408102,0x18304081830608107800800000000060f00102280c340040c188041c403,0x20022b00100000000000001020408102800818380184020e281050610102,0x1020408100000000000020020e10207081c1020e0810204081130416008,
      0x20020d00100000000000003828014285803018380120020a141400f008c0,0x10204081000000000000010204081020408102040810204081020408102,0x10204081000000000000010204081020408102040810204081020408102,0x20020f00100000000000001820c0c240081418306182021810140080c840,0x9828038100000000000001820c0e0041a1818306184020f00107180c204,0x204081020408183040c1050900102041028304104020408102,
      0xe800814005001020408102080818306142028010109080c102,0x400e08106045410204081020c0818307004820c24106800c102,0x2040810204081c0040c103060c102040c183040c1820408102,0x1380081400500183040c1078018183061a0030e2a003060c102] else
    plain 0x3000000000002f00002e00000000002d02c00000000002b00000000002a00002900000002802700000002602500002402302200000000000002102000000001f01e01d00001c01b00000000000001a01900001800001700000000001600000000000001501401300001200000000001100000000000000001000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00d00000000000000000000c00b00a009008000007006000000000000000000005004003002000001
     0x3000000000002f00002e00000000002d02c00000000002b00000000002a00002900000002802700000002602500002402302200000000000002102000000001f01e01d00001c01b00000000000001a01900001800001700000000001600000000000001501401300001200000000001100000000000000001000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00d00000000000000000000c00b00a009008000007006000000000000000000005004003002000001
     [0x800a0031c0c2820500102040810204081020408102061014005001401e08102040810204000000000000,0x808203080c2020410102040810204081020408102061010404101040808102040810204000000000000,0x808203080c2020410102040810204081020408102061010404101040808102040810204000000000000,0x408102040810204081830808104080c1840408204041428406081c00810bc0802c10204000000000000,0xa081850a1a00204141830808104080c1840408204060c183060c183060e016161010204000000000000,0x408102040810204081830808104080c184040820405003040608184081020a2f0010204000000000000,
      0x8008184081020204101830808104080c1840408204060c183060c183060c540805810204000000000000,0x61414005001401c0c102040810204081020408102800a0021e0c2020500000000000000081020408102,0x6101040410104080c1020408102040810204081020808202080c2020410000000000000081020408102,0x6101040410104080c1020408102040810204081020808202080c2020410000000000000081020408102,0xd0010504141030a141830808104080c1840408204060c183060c183060c0000000000005a0041608102,0x408102040810204081830808104080c1840408204040e0040808285061000000000000100b8b8008102,
      0x810104050010308101830808104080c1840408204060c183060c183060c000000000001005168008102,0x408102040810204081830808104080c1840408204040c204080a0060610000000000000282402e08102,0x1414104041814011001830608103060c183040818380260402a000000000203080c204800c2030808102,0x1208303800c50204241830608103060c1830408183070061506000000000183060c102040c203081020f,0x100830b1100282041c1830608103060c1830408183805e040180000000003030a0c102040c2038010240,0x7001040410108160c1830608103060c1830408183080cb89800000000020030a0c204080c1830608102,
      0xe0e0030e0c4c00700102040810204081020408102061204006000000000103040c183060c1030410240,0x6281090424106800c1830608103060c18304081830000000000e00c0654203080c2041e0c1830608102,0xc0a040102828204101830608103060c1830408183000000001004c02b00203080c102040c2030810240,0x80141070420106102c1830608103060c183040818300000000100bc01900203800c204800c3030a08102,0x808403160e00204101830608103060c1830408183000000000101978024183060c102040e0030a10204,0x626040061c1c00e0c1020408102040810204081020000000000c2400700103040c204800c103040c183,
      0x40810204081020408183080810408000000000000040c1830608183060c204081010204102040808102,0x40810204081020408183080810408000000000000040c1830608183060c204081010204102040808102,0x40810204081020408102040810204000000000000040810204081020408102040810204081020408102,0x40810204081020408102040810204000000000000040810204081020408102040810204081020408102,0x40810204081020408183800810408000000000000040c1830608183060c204081010204102040808102,0x40810204081020408183060810306000000000000040c1830608183060c183060c102040c1830608102,
      0x40810204081020408183060810306000000000000040c1830608183060c183060c102040c1830608102,0x408102040810204080000000000000c1840408204040c1830608183060c204081010204102040808102,0x408102040810204080000000000000c1840408204040c1830608183060c204081010204102040808102,0x40810204081020408000000000000081020408102040810204081020408102040810204081020408102,0x40810204081020408000000000000081020408102040810204081020408102040810204081020408102,0x408102040810204080000000000000c1c00408204040c1830608183060c204081010204102040808102,
      0x408102040810204080000000000000c1830408183040c1830608183060c183060c102040c1830608102,0x408102040810204080000000000000c1830408183040c1830608183060c183060c102040c1830608102,0x802204028000000000102040810204081020408102061058407001871300104041418306101050410240,0x1b00114040000000001020408102040810204081020e08402800c582042010404142041c081020408102,0x80141400400000000010204081020408102040810280083020d004020500103040c20480081020408102,0x2c0828880000000000102040810204081020408102070010504241051408102040810204101400410205,
      0x805a0401a0000000001020408102040810204081020e0c40a120c240061814004142048010106040c183,0x360020450102040810204081020408102062c108041c108800810204081020410105041020e,0x1004402900102040810204081020408102800c3c0120c20b061010404142048010105040c183,0x1002820500102040810204081020408102802014005001060c081020408102040c1030410240,0x5810580201020408102040810204081021208282140e002041410405002040a081020408102,0x100b401b001020408102040810204081020612006061c1881228104041818307001050410240]),
   []⟩

private def f13x0 := (play (extend b13 (single b13 t13) u13_2) (extend b13 (single b13 t13) u13_2) true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v13x0A : screenRow f13x0 c13x0 false (f13x0.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v13x0B : screenRow f13x0 c13x0 true (f13x0.pool true) := by decide +kernel

theorem v13x0 : screen f13x0 c13x0 := ⟨v13x0A,v13x0B⟩

private def c13x1 : Cert :=
  ⟨8,(fun a => if a then
    sparse 0xca0c90000000000000000000c80000c70c60c50c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30c20000000000000000c10000000000000c00bf0000000000be0bd0bc0bb0ba0000000000000b90b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b70000000000b60b50b40000000b30000b20b10b00000000000af0000000000000000000ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad0000000000ac0000ab0000000000aa0a90000000000a80000000000a70000a60000000a50a40000000a30a20000a10a009f00000000000009e09d00000009c09b09a00009909800000000000009709600009500009400000000009300000000000009209100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009008f00000000000000000008e08d08c08b08a00008908800000000000000000008708608508400008300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208100000000000000000000008007f07e07d07c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b00000007a00000000007900000000000007807700000007600007507407307200000000000007107000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f06e00006d00000000006c00000000000006b00000000006a00000000006900006806700000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006506400006300000000000000000000000006206100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006005f05e00000005d05c00000000000000000005b00005a05900000005805705605500000000000000000005405300005205105004f04e00000000000000000004d04c04b00004a04900000004804704604504404300000000000004200000000004104003f03e03d03c00000000000000003b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a03900000000000000000003800003703603503400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003303200000000003100000000000000003002f00000000000000000000000000000000000000000002e02d00000000000000002c00000000000002b02a00000000002902802702602500000000000002402300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000002102001f00000001e00000000000000000000000000000000000000000000000000001d01c01b01a00001900000000000001801700000000001600000000000001501400000001301200000000000000000000000000000000000000000000000001100000000001000000000f00000000e00d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000b00a009008007006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000004003002000000000001
     0xca0c90000000000000000000c80000c70c60c50c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30c20000000000000000c10000000000000c00bf0000000000be0bd0bc0bb0ba0000000000000b90b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b70000000000b60b50b40000000b30000b20b10b00000000000af0000000000000000000ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad0000000000ac0000ab0000000000aa0a90000000000a80000000000a70000a60000000a50a40000000a30a20000a10a009f00000000000009e09d00000009c09b09a00009909800000000000009709600009500009400000000009300000000000009209100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009008f00000000000000000008e08d08c08b08a00008908800000000000000000008708608508400008300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208100000000000000000000008007f07e07d07c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b00000007a00000000007900000000000007807700000007600007507407307200000000000007107000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f06e00006d00000000006c00000000000006b00000000006a00000000006900006806700000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006506400006300000000000000000000000006206100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006005f05e00000005d05c00000000000000000005b00005a05900000005805705605500000000000000000005405300005205105004f04e00000000000000000004d04c04b00004a04900000004804704604504404300000000000004200000000004104003f03e03d03c00000000000000003b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a03900000000000000000003800003703603503400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003303200000000003100000000000000003002f00000000000000000000000000000000000000000002e02d00000000000000002c00000000000002b02a00000000002902802702602500000000000002402300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000002102001f00000001e00000000000000000000000000000000000000000000000000001d01c01b01a00001900000000000001801700000000001600000000000001501400000001301200000000000000000000000000000000000000000000000001100000000001000000000f00000000e00d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000b00a009008007006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000004003002000000000001
     [0x202020202020202020202020202020202,0x40204040204020403048d020204070302,0x202020202020202020202020202020202,0x302030302030203030303020203030302,0x602060502620207030505020205050302,0x30203020404050602090a03,
      0x20202020202020202020202,0x20202020202020202020202,0x20202020202020202020202,0x30203020404970502050503,0x30203020303030602095303,0x30203020303030402040403,
      0x30204040404670204020202020202,0x20505040202020202020302060308,0x308834b07040402040203028f0307,0x20303030202020202020302030303,0x30206060604040204020202020202,0x5020204050402,
      0x2020202020202,0x3020203030302,0x5020204650402,0x2020202020202,0x3030303030308060b0404020204040402020a960d0304090602020208,0x402040402040204030404020204040302020202020202020202020202,
      0x703b6070406088a0e0e0402020e8547020208080803045f0602020208,0x302030302030203030303020203030302020202020202020202020202,0x302030302030203030303020203030302020202020202020202020202,0x203040205020404040202020202020202020404040304040402020204,0x203040250020706b70202020202020202020a0f0d0304070602020207,0x202020202020202020202020202020202,
      0x202020202020202020202020202020202,0x404040202020306020704036006020204,0x48e060202020305020505030505020204,0x303030202020303020303030303020203,0x80207020a03030404020204,0x20202020203030303020203,
      0x80207025402020202020202,0x50205020502020202020202,0x20202020203030303020203,0x20202020203030303020203,0x40204020403030404020299,0x30303020302040404030203070802,
      0x56604020302040304040203030302,0x5050402030284094c0602038f0602,0x20202020202020202020202020202,0x40404020302060306060203030302,0x2020202020202,0x4040402020402,
      0x4640502020402,0x2020202020202,0x3030302020302,0x505040202050202980b0c0202020202020207080a0507040202080208,0x404040202020302020202020502050403050502020402020202020202,0x202020202020202020202020202020202020202020202020202020202,
      0x202020202020202020202020202020202020202020202020202020202,0x3030302020303020e0b0c020302050351030706b90306040202060206,0xe05860202480302090909020602b806050789090e0e070402025f0209,0x303030202030302040404020302050304030504040304040202040204,0x202020202020299030302020304,0x5020203034d0202020202020202,
      0x502020303050202020202020202,0x202020202020204030302020304,0x202020202020204030302020304,0x302020303030203030302020303,0x302020303030203030302020303,0x302c9520d020202020202020502020d0d7502080702ca02,
      0x30203030302030203030303030202030303020303020302,0x30203030302030203030303030202030303020303020302,0x30204040402020202020202040202040404020404020402,0x30204040402020202020202040202040404020404020402,0x20202020202040204030303020202020202020202020202,0x2020202020204026c030303020202020202020202020202,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x2030404030302020303030303030302020203,0x202020202040202030304030453050202020a,0x2030303030602020303040304090502020209,0x2036e06030202020202020202020202020202,
      0x2020202028702020303040304060502020206,0xa005040202120202050307020203020304040c020202020202020302030303030e03020204050602060403030404020203030202030203,0x7050402020702060a0a9f060203020304044f780202060408020505020502040eb90202020a06024c040402020202020d04020208020d,0x30303020203020308060b040203020303030304020204040402040402040204090602020208030209030402020202020f040202080296,0x100504020210020207d00b02020302030404c802020202020202040203058b05890702020507060284040403050602020a04020208020a,0x20202020202029a0203070302020202020202030202030303020303030303030703020205020202020202030560020202020202020202,
      0x30203030204020208bb0b020402030404040551020203020303030202,0x202020202020202020202020302030303030603020204020305040202,0x20202020202020202020202040203630605b805020205020305070202,0x302030302040202050505020202020202020202020202020202020202,0x4a02030302030202030303020302030303030603020205020305060202,0x202020202,
      0x206030502,0x26d030502,0x203030302,0x202020202,0x302060304038b020203020202020202020202020202,0x3026303040305040503020204040303ca0402040204,
      0x3020303030303020203020202020202020202020202,0x2020202020302040502020204040303070402040267,0x3020403040304040503020204040303080402040204,0x2020202020202020202020202020202020202020202020202020202020202020202,0x302110612030502020b030204080202020404030375020203034703040303020302,0x30205050503050202bb03020404020202040403030d020203038504040503020702,
      0x3021106a1030502020803020406020202040403030d020203030e04040503020402,0x2020202020202020202020202020202020202020202020202020202020202020202,0x2020202020202020202020202020202020202020202020202020202020202020202,0x3020404040304020204030204780202020404030305020203030404040503028d02,0x203030203,0x202020202,
      0x203030203,0x249030203,0x202020202,0x302030203030303020303030202020202,0x4e02040203030304020404030302040402,0x302030203030303020303030202020202,
      0x302030203030303020303030202020202,0x202020202020202020202020302050402,0x202020202020202020202020302640402,0x402040203030387020604030302040402,0xc040c020276020906cb020302c8034f0c03030202030302,0x40404020204020404040203020403040403030202030302,
      0x40404020204020404040203020403040403030202030302,0x3030302020302030303020302030303036c040202030302,0x20202020202020202020202020202020202020202020202,0x30303020203020303030203020303030304040202030302,0x20202020202020202020202020202020202020202020202,0x302020303030303039702020205,
      0x302020303030303030402020204,0x302020303030303030402020204,0x202020202020202020202020202,0x402020303040303030302020203,0x202020202020202020202020202,0x4020203034e0303030302020203,
      0x20202020202020202020202040202a105120203020406020202040403030d02020202020202020203030e040406020702040503020402,0x7770402020902040404020304020206050602070b0b9f070202040403035204090c0202020cb70403030e030b06034b04040303020302,0x3030302020302050304028c0402021105110203d0060a03020204040303c904090b0202020b060403038a040606038305040703020402,0x50504020205020505040203020202020202020207080a050202020202020204090e020202980704020208020802030805020202020202,0x20202020202020202020202030202030303029a0203060202020303030303020202020202020202030306040303020302036203020402,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x904ba02020a0205030502050202020202500502020402030202020202,0x202020202020202020202020303020203020203030704030503020402,0x30303020203020503610207030302020304040303b604030603020402,0x404040202040203030302030202020202030302020302030202020202,0x202020202020202020202024a03020203020203030704030603020402,
      0x402020303040202020202020402020554020a,0x2020202020202020305050202020202020202,0x88020203030502020303030204020205070207,0x202020202020202036d060202020202020202,0x6020203030502020202020204020205080208,0x203030203,
      0x206030204,0x26e030204,0x203030203,0x202020202,0x20307020502038c0302020302030303030302030303,0x2020202020202020202020202020202020202020202,
      0x2036102050204040402020302030404cb0402040403,0x2030302030205030402020302030404060402056603,0x2030502050205050402020302030404090402050503,0x202020202020202020202020202020202,0x50205020403030202054d020204030204,0x302030203030302020303020265030205,
      0x302030203030302020303020204030204,0x202020202020202020202020202020202,0x202020202020202020202020202020202,0x602880204030302020505020205030205,0x203030203,0x202020202,
      0x203030203,0x249030203,0x202020202,0x2020202020202020202020202020202020202020202030303020203020303030202,0x20403020a0205030902020302030404760210030712034803020202050202020202,0x2020202020202020202020202020202020202020202020202020202020202020202,
      0x2020202020202020202020202020202020202020202020202020202020202020202,0x2040302ba02040304020203020304040c0204030404038603020204040306040202,0x204030204020503770202030203040404020503050503050302020405038e040202,0x20403020902050307020203020304040c02100307a0030e03020204050304040202]
     0x2121212121212120202020201f1f1f1f1f1f1f1e1e1e1e1e1d1d1d1d1d1c1c1c1c1c1b1b1b1b1b1a1a1a1a1a1a1a1919191919191918181818181717171717171716161616161616151515151515151414141414131313131313131212121212111111111110101010100f0f0f0f0f0e0e0e0e0e0d0d0d0d0d0d0d0c0c0c0c0c0c0c0b0b0b0b0b0b0b0a0a0a0a0a0a0a0909090909090908080808080707070707060606060606060505050505040404040404040303030303020202020201010101010101000000000000
     0x2106210521042103210221012100200420032002200120001f061f051f041f031f021f011f001e041e031e021e011e001d041d031d021d011d001c041c031c021c011c001b041b031b021b011b001a061a051a041a031a021a011a001906190519041903190219011900180418031802180118001706170517041703170217011700160616051604160316021601160015061505150415031502150115001404140314021401140013061305130413031302130113001204120312021201120011041103110211011100100410031002100110000f040f030f020f010f000e040e030e020e010e000d060d050d040d030d020d010d000c060c050c040c030c020c010c000b060b050b040b030b020b010b000a060a050a040a030a020a010a0009060905090409030902090109000804080308020801080007040703070207010700060606050604060306020601060005040503050205010500040604050404040304020401040003040303030203010300020402030202020102000106010501040103010201010100000400030002000100000000
     34 0x1e00000001900001200000000000000000000d00000000000000000600000000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000600000000000000000000100000000000000000000000000001200000000d00000600000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000800000000000000000000000000000000100000000000000000001700000001200000000000000000000000000000000000000000d00000000000000000000000000000000000600000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000002c00000000000000000000000000000002500000000002000000000001900001200000000000000b00000600000100000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100001200000000d00000000000000000000000000000000000000000000800000000000100000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000600000000000000000100000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000001901400000000000d00000000000000000000600000000000100000000000000000000000000000000000000000000000000001200d00000000000600000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000001200d00000000000000000000000000600000000000100000000000000003100000000000000000000000002c00002500000001e01900000000000000000000000001200000d00000800100000000000000000000000000f00000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000d00000000600100000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001700000000000000000000000001200000000000000000000000d00800000000000000000000000000000000100000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000600000000000000000000000000000000000000100000000000000000000000800000000000000000000000000000000000000000000000000000100000000000000000000000000000000b00000000000000000000000000000000000000000000000000600100000000000000000000000000000000000000000000000000000000000000001900000001400000000000000d00000000000800000000000000000100000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000600000000000000000000000000000000100000000000000000000000000000000000000000000000000000600000000000000000000000000100000000000000000000000000000000000000000000000000000000000000d000000008000000000000001000000000000000000000000000000000000000000000000000000000 else
    sparse 0x11010f00000000000000000010e00010d10c10b10a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001091080000000001070000000000000001061050000000000000000000000000000000000000000001041030000000000000001020000000000001011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000000000fe0fd0fc0000000fb0000fa0f90f80000000000f70000000000000000000f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f50f40000000000000000000000f30f20f10f00ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee0000000ed0000000000ec0000000000000eb0ea0000000000000000000000000000000000000000000e90e80000000000000e70000000000000000e60e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40e30000e20000000000e10000000000000e00000000000df0000000000de0000dd0dc0000000000db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da0000000000d90000d80000000000d70d60000000000d50000000000d40000d30000000d20d10000000000000000000000000000000000000000000000000d00cf0ce0000cd0cc0000000000000cb0ca0000c90000c80000000000c70000000000000c60c50c40000c30000000000c20000000000000000c10c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf0be0000000000000000000bd0bc0bb0ba0b90000b80b70000000000000000000b60b50b40b30000b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b10000000000b00000af0000000000ae0ad0000000000ac0000000000ab0000aa0000000a90a80000000a70a60000a50a40a30000000000000a20a10000000000000000000000000000000000000000000000a000009f00000000009e00000000000009d09c09b00009a00000000009900000000000000009809700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009609500000000000000000009409309209109000008f08e00000000000000000008d08c08b08a00008900000000000000000000000000000000000000000000000000008800000000000008708600000008508400000000000000000000000000000000000000000000000008300000000008200000008100000008007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00000000000000000000007d07c07b07a07907800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007707607500000000007400000000000000007300000000000007200000000007107006f00000000006e00000006d00000000000000006c06b00000006a06900000000000000000000000000000000000000000000000000006800000000006706600000000006506400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006300000000000000000006206106005f05e05d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c00000000005b00005a05900000005800005705600005500000000005400000000000000005300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005205105000000000000000000000000000004f04e04d04c00004b00000000000000000000000004a04900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804704600000004504400000000000000000004300004204100000004003f03e03d00000000000000000003c03b00003a03903803703600000000000000000003503403300003203100000003002f02e02d02c02b00000000000002a00000000000000000000000000000000000000000000002902802700000000000000000000000000002602502402300002200000000000000000000000002102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f01e01d00000001c01b00000000000000000001a00001901800000001701601501400000000000000000001301200001101000f00e00d00000000000000000000c00b00a000009008000000000000000000000000000000000000000000000000007006005004003002000000000000000001
     0x11010f00000000000000000010e00010d10c10b10a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001091080000000001070000000000000001061050000000000000000000000000000000000000000001041030000000000000001020000000000001011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000000000fe0fd0fc0000000fb0000fa0f90f80000000000f70000000000000000000f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f50f40000000000000000000000f30f20f10f00ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee0000000ed0000000000ec0000000000000eb0ea0000000000000000000000000000000000000000000e90e80000000000000e70000000000000000e60e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40e30000e20000000000e10000000000000e00000000000df0000000000de0000dd0dc0000000000db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da0000000000d90000d80000000000d70d60000000000d50000000000d40000d30000000d20d10000000000000000000000000000000000000000000000000d00cf0ce0000cd0cc0000000000000cb0ca0000c90000c80000000000c70000000000000c60c50c40000c30000000000c20000000000000000c10c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf0be0000000000000000000bd0bc0bb0ba0b90000b80b70000000000000000000b60b50b40b30000b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b10000000000b00000af0000000000ae0ad0000000000ac0000000000ab0000aa0000000a90a80000000a70a60000a50a40a30000000000000a20a10000000000000000000000000000000000000000000000a000009f00000000009e00000000000009d09c09b00009a00000000009900000000000000009809700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009609500000000000000000009409309209109000008f08e00000000000000000008d08c08b08a00008900000000000000000000000000000000000000000000000000008800000000000008708600000008508400000000000000000000000000000000000000000000000008300000000008200000008100000008007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00000000000000000000007d07c07b07a07907800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007707607500000000007400000000000000007300000000000007200000000007107006f00000000006e00000006d00000000000000006c06b00000006a06900000000000000000000000000000000000000000000000000006800000000006706600000000006506400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006300000000000000000006206106005f05e05d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c00000000005b00005a05900000005800005705600005500000000005400000000000000005300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005205105000000000000000000000000000004f04e04d04c00004b00000000000000000000000004a04900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804704600000004504400000000000000000004300004204100000004003f03e03d00000000000000000003c03b00003a03903803703600000000000000000003503403300003203100000003002f02e02d02c02b00000000000002a00000000000000000000000000000000000000000000002902802700000000000000000000000000002602502402300002200000000000000000000000002102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f01e01d00000001c01b00000000000000000001a00001901800000001701601501400000000000000000001301200001101000f00e00d00000000000000000000c00b00a000009008000000000000000000000000000000000000000000000000007006005004003002000000000000000001
     [0x2020202020202020202020202020202020202020202020202020202020202020202,0x204020303030407020c05020403020404031002ad070902070503030a0302020204,0x2c1020303030408020cbc020f03020f060309020907a70208080303790302020205,0x2020202020202020202020202020202020202020202020202020202020202020202,0x2020202020202020202020202020202020202020202020202020202020202020202,0x28202030303040902a209020803020806030e020e070d0209c70303c20302020205,
      0x20b02030303040602080402a80302110603040204040d0206040303050302020205,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x304030202040203020303020303020303,0x304030202040207020804020c06020304,0x3040302025b027e02080602c506020306,
      0x202020202020202020202020202020202,0x30303020203020902a4090206c402030c,0x3020303030202020202,0x402040304050302ab02,0x6026a03040403020402,0x6020603040202020202,
      0x2020202020303020302,0x50205020503040202aa,0x2020202020202020202,0x2020202020202020202,0x69020602050304020205,0x6020602050303020203,
      0x204020303040306020c04020906020304,0x204020303040302020202020202020202,0x2020202020202bf02070c02a508020308,0x20402030358030602be0602097d020307,0x203020303030302020202020202020202,0x2020202020202020202020202020202020202020202020202020202020202020202,
      0xf030f0206c002020303040302080c02bda60802030803037a020205020903020907,0x4030402040402020303040302070c0205090702030503030a02020402100302ac07,0x2020202020202020202020202020202020202020202020202020202020202020202,0x2020202020202020202020202020202020202020202020202020202020202020202,0xa9031102060b02020303040302060802040d06020304030305020205020403020404,0x803080206810202030304030209a302090d090203c60303c3020205020e03020e07,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x40204040303050202aa,0x3020303030202020202,0x6020604030202020202,0x6026b04030304020204,
      0x2020202020303020203,0x303040202020402070802040c02060403,0x303040202020402030302030302030303,0x202020202020202020202020202020202,0x303040202025c027d080206c402060603,0x30303020202030209a502090602c50c03,
      0x402020303030402020202020202020202,0x402020303030402060c02040902060403,0x202020202020202be07020ca402080803,0x302020303030302020202020202020202,0x40202030303570206bf020609027e0703,0x2020202020202020202,
      0x502050502030204ab02,0x2020202020202020202,0x6020605020302030302,0x68020605020302040502,0x2070702050203030302800702030502020202020202020202020207040202070702,0x2070c02050203030302090702030503030a02020205020b0503020e040202ac0902,
      0x2020202020202020202020202020204070a0202027002cd05050202020202020202,0x2030302030203040502030302030302020202020202020202020203030202030302,0x207b2020502030459020807020305040790020202070208cc0b020e040202100902,0x3030203020202020202,0x7420208020202020202,0x6060206020402040204,
      0x2020202020302030203,0x70902080206029b0204,0x30303020202030203030203020202020202020202020202020202020205050202050402,0x202020202020202020202020405b10202020502076f050203025b040402020202020202,0x20202020202020202020202020202020202020202020202020202020202020202020202,0x20202020202020202020202020202020202020202020202020202020202020202020202,
      0x4040402020203020703020703030b020202050207070302030203030303030202030302,0x40505020202030205030256040b05020202b002910a0a02030204040405c20202790a02,0x40572020202030204030204030304020202040204040302030203030303030202030302,0x60203034302020202020202020202,0x20202020204030204020505020502,0x6020303069c030204020606020502,
      0x30203030302020202020202020202,0x20202020206030204026806020502,0x3020303020202020202030302030302020202020202030302030303030202030302,0xd020b0c020207030293040302040404075502020302030502050504c70202080502,0x46020b0c020206030206060302060604070502020302030702070706090202080702,0x2020202020203030203020202020203030302020302020202020202020202020202,
      0xa020a0a0202020202020d0302b40602020202020202030802097f0d0d0202a70902,0x3030203020202020202,0x6060206020402040402,0x41070208020202020202,0x2020202020302030302,0x90702080206029c0402,
      0x70207050202030303027f0207050302020202020202020202020204070202070702,0x7020c050202030303020902070503030a03020205020b02050302040e020209ad02,0x20202020202020202020202020202040a0702026f02cc0205050202020202020202,0x702b3050202035a04020802070503049107020207020802cd0b02040e0202091002,0x3020303020203050402030203030302020202020202020202020203030202030302,0x2020202020202020202020204b005020205020702700502035c02040402020202020202,
      0x30303020203020203030302020202020202020202020202020202020205050202040502,0x20202020202020202020202020202020202020202020202020202020202020202020202,0x20202020202020202020202020202020202020202020202020202020202020202020202,0x5040502020302020305550204050b0202b10290020a0a020304020404c30502020a7a02,0x40404020203020203070702030b03020205020702070302030302030303030202030302,0x50471020203020203040402030403020204020402040302030302030303030202030302,
      0x20202020204030402020505020205,0x60203440302020202020202020202,0x6020306039b030402020606020205,0x30203030302020202020202020202,0x20202020206030402020669020205,0x7020392020403040204020d0b020c045607020202030503020505c6040202050802,
      0x2020202020303030203020303020302020202020202030302030303030202030302,0x3020303020202020202020202020203030302020203020202020202020202020202,0x602030602060306020602450b020c04050702020203070302070709060202070802,0x2020202020d03b50206020a0a020a0202020202020208030209800d0d020209a602,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x2020403030404,0x2020403030404,
      0x2020303030303,0x2020303030303,0x2024003030404,0x2020202020202,0x2020202020202,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x2020403030404,0x2020403030404,0x2020303030303,
      0x2020303030303,0x2024003030404,0x2020202020202,0x2020202020202,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x203020303030306027c040202030303020602060403020202020206060202060402,0x694040303060306020904020ace090303b4020604035905020303110802020f0402,0x3030302020302020202020203030302030202020202040402030302020202020202,0x60b040303740303020303020404cf03030302030303030302030303030202030302,
      0x20b0203030403060208040202040a03020d020604030202020202a80802020f0402,0x2020202020202020202,0x9d020604030802080603,0x2020202020202020202,0x5020504030702070603,0x3020303030902410603,
      0x65d040202030204030402040a0c02030c020306930205030205050904020205bd02,0x2020202020202020202020202020202020202020202020202020202020202020202,0x3030302020302080309027b0a0b02030b0203030302b203020c07a30802020c0c02,0x604050202030206030602060a4502030d0203060702070302070709060202070802,0x2020202020202020202020202020202020202020202020202020202020202020202,0x40302040202030303020204040403,
      0x30302030202030644020203030303,0x503020602020303030202066a0403,0x20202020202020202020202020202,0x503029e0202030606020206060403,0x4af04030304030302030302047306030303030302020203570302040403030202030302,0x30303020203020202020202030303020302020202020202030302030304040202040402,
      0x30303020203020202020202030303020302020202020202030302030303030202030302,0x30303020203020202020202030303020302020202020202030302030303030202030302,0x20502030304030502030402020404030272050402020203020202020202020202020202,0x20a02030304030602030602020606030205050402020203020202020202020202020202,0xa04050303ae030402035e020b0b950303040404020202030403020404810b020204c002,0x2020202020202020202,
      0x9e020603040802060803,0x2020202020202020202,0x3020303030902064203,0x5020503040702060703,0x302020303030302067b020402030303020606020304020202020206060202040602,0x3030302020203020202020203030203030202020202040402030302020202020202,
      0x9506040303030602060902040acf030903b506020304055a02030308110202040f02,0xb0604030303730203030203040403ce030303020303030302030303030202030302,0xb02020303030402060802040204030a020d06020304020202020208a90202040f02,0x2020202020202020202020202020202020202020202020202020202020202020202,0x5e0604020202030403020404020603029203050205050a020c0c0304090202bc0502,0x3030302020203080302097c020303020303b3020c070a020b0b0308a202020c0c02,
      0x2020202020202020202020202020202020202020202020202020202020202020202,0x40605020202030603020606020603020703070207070a02460d0306090202080702,0x30302030202030602430203030303,0x30402040202030302030204040304,0x3050206020203030203026b060304,0x20202020202020202020202020202,
      0x305029d0202030602060206060304,0x30303020202030202020202030302030302020202020202030302030304040202040402,0xae0404030303040203030203047403060303030302020302035802040403030202030302,0x30303020202030202020202030302030302020202020202030302030303030202030302,0x30303020202030202020202030302030302020202020202030302030303030202030302,0x50202030303040205030204020403040271040502020302020202020202020202020202,
      0x40a05030303af020403025d0b0b0394030404040202030203040204040b820202c10402,0xa0202030303040206030206020603060205040502020302020202020202020202020202]
     0x2f2f2f2f2f2f2f2e2e2e2e2e2d2d2d2d2d2c2c2c2c2c2b2b2b2b2b2a2a2a2a2a2a2a2929292929282828282827272727272626262626252525252524242424242323232323232322222222222121212121202020202020201f1f1f1f1f1f1f1e1e1e1e1e1d1d1d1d1d1c1c1c1c1c1c1c1b1b1b1b1b1a1a1a1a1a191919191919191818181818181817171717171616161616151515151515151414141414131313131312121212121111111111101010101010100f0f0f0f0f0e0e0e0e0e0d0d0d0d0d0c0c0c0c0c0b0b0b0b0b0a0a0a0a0a090909090909090808080808080807070707070707060606060605050505050404040404030303030302020202020202010101010101010000000000000000
     0x2f062f052f042f032f022f012f002e042e032e022e012e002d042d032d022d012d002c042c032c022c012c002b042b032b022b012b002a062a052a042a032a022a012a002904290329022901290028042803280228012800270427032702270127002604260326022601260025042503250225012500240424032402240124002306230523042303230223012300220422032202220122002104210321022101210020062005200420032002200120001f061f051f041f031f021f011f001e041e031e021e011e001d041d031d021d011d001c061c051c041c031c021c011c001b041b031b021b011b001a041a031a021a011a0019061905190419031902190119001806180518041803180218011800170417031702170117001604160316021601160015061505150415031502150115001404140314021401140013041303130213011300120412031202120112001104110311021101110010061005100410031002100110000f040f030f020f010f000e040e030e020e010e000d040d030d020d010d000c040c030c020c010c000b040b030b020b010b000a040a030a020a010a00090609050904090309020901090008060805080408030802080108000706070507040703070207010700060406030602060106000504050305020501050004040403040204010400030403030302030103000206020502040203020202010200010601050104010301020101010000060005000400030002000100000000
     48 0x1e00001900001400000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000800000000000000000100000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000600000000000000000000100000000000000000000000000000000000000000000001c00000000001700000000000000000000000000000000000000000001200000000d00000800000000000000000000000000000000000000000000000000000100000000000000001c00001700001200000000000000000000000000000000000000000000d00000000800000000000000000000000000000000000000100000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001e00001901400000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000800000000000000100000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000100000000000001c00000001700000000000000000000000000000000000000000000000000000000000001200000000000000d00000000000800000000000000000000100000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000001c00001701200000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000800000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01900000000001400000000000000000000000000000000000000000000000000000000000000000000000d00000800000000000000000000100000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000100000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000001900001200000d00000000800000000000100000000000000000000000000001e01900000000000000000000000000000000000000000000000000000000000000000000000000001400000d00000800000000000000000000000000000000000000000100000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000001e00000000000001900001400000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000100000b00000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000100000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000001900001200d00000000000000000000000000000000000000000000000000800000000100000000000000600000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00001900000000000000000000000000000000000000000001400000d00800000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000100000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000600000000100000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00001700001200000000000000000000000000000000000000000000000000d00000600000000000000000000100000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000100000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00001700000000000000000001200000000000000000000000000000000000000000000000000000d000008000001000000000000000000000000000000000000000000000000),
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨0,5,-2⟩,⟨0,-1,-3⟩⟩,⟨⟨0,5,2⟩,⟨0,1,-2⟩⟩,
    ⟨⟨0,10,-9⟩,⟨0,1,1⟩⟩,⟨⟨0,10,9⟩,⟨0,1,-1⟩⟩,⟨⟨0,60,-89⟩,⟨0,-43,-29⟩⟩,
    ⟨⟨0,60,89⟩,⟨0,-43,29⟩⟩,⟨⟨1,-938,-218⟩,⟨1,0,0⟩⟩,⟨⟨1,-218,-938⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,2,2⟩,⟨1,0,0⟩⟩,⟨⟨1,12,12⟩,⟨1,0,0⟩⟩,⟨⟨1,562,782⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,782,562⟩,⟨1,0,0⟩⟩,⟨⟨2,-11,-1⟩,⟨0,0,-1⟩⟩,⟨⟨2,-1,-11⟩,⟨0,-1,0⟩⟩,
    ⟨⟨3,-29,36⟩,⟨10,1,0⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨3,36,-29⟩,⟨10,0,1⟩⟩,⟨⟨4,-2,3⟩,⟨0,1,1⟩⟩,⟨⟨4,3,-2⟩,⟨-1,1,-1⟩⟩,
    ⟨⟨5,-50,-26⟩,⟨-5,0,-1⟩⟩,⟨⟨5,-50,26⟩,⟨-5,0,1⟩⟩,⟨⟨5,-10,-2⟩,⟨1,1,-3⟩⟩,
    ⟨⟨5,-10,2⟩,⟨-1,-1,-2⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,
    ⟨⟨5,10,-2⟩,⟨-1,0,-3⟩⟩,⟨⟨5,10,2⟩,⟨1,0,-2⟩⟩,⟨⟨5,50,-26⟩,⟨-5,0,-1⟩⟩,
    ⟨⟨5,50,26⟩,⟨-5,0,1⟩⟩,⟨⟨7,-26,-26⟩,⟨-11,-3,0⟩⟩,⟨⟨7,14,34⟩,⟨5,0,-1⟩⟩,
    ⟨⟨7,24,39⟩,⟨7,-2,0⟩⟩,⟨⟨7,34,14⟩,⟨5,-1,0⟩⟩,⟨⟨7,39,24⟩,⟨-11,2,0⟩⟩,
    ⟨⟨8,-9,6⟩,⟨-1,-1,0⟩⟩,⟨⟨8,6,-9⟩,⟨-4,4,-1⟩⟩,⟨⟨9,-12,8⟩,⟨-3,-3,-1⟩⟩,
    ⟨⟨9,8,-12⟩,⟨1,-1,0⟩⟩,⟨⟨10,-5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,-5,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨10,5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,5,1⟩,⟨0,0,1⟩⟩,⟨⟨11,2,2⟩,⟨1,-5,0⟩⟩,
    ⟨⟨12,-6,-1⟩,⟨0,0,-1⟩⟩,⟨⟨12,-1,-6⟩,⟨0,-1,0⟩⟩,⟨⟨15,-20,-39⟩,⟨-8,-8,1⟩⟩,
    ⟨⟨15,-20,39⟩,⟨-8,-8,-1⟩⟩,⟨⟨15,0,-8⟩,⟨-1,0,-2⟩⟩,⟨⟨15,0,8⟩,⟨-1,0,2⟩⟩,
    ⟨⟨15,20,-39⟩,⟨-8,8,1⟩⟩,⟨⟨15,20,39⟩,⟨-8,8,-1⟩⟩,⟨⟨21,52,72⟩,⟨5,-2,0⟩⟩,
    ⟨⟨21,72,52⟩,⟨-119,34,1⟩⟩,⟨⟨23,-14,26⟩,⟨-3,-5,0⟩⟩,⟨⟨23,26,-14⟩,⟨-9,8,0⟩⟩,
    ⟨⟨25,-15,-36⟩,⟨7,14,-1⟩⟩,⟨⟨25,-15,36⟩,⟨7,14,1⟩⟩,⟨⟨25,-10,-26⟩,⟨5,15,-1⟩⟩,
    ⟨⟨25,-10,26⟩,⟨5,15,1⟩⟩,⟨⟨25,0,-39⟩,⟨-14,0,-9⟩⟩,⟨⟨25,0,39⟩,⟨-14,0,9⟩⟩,
    ⟨⟨25,10,-26⟩,⟨-5,10,-1⟩⟩,⟨⟨25,10,26⟩,⟨-5,10,1⟩⟩,⟨⟨25,15,-36⟩,⟨7,-14,-1⟩⟩,
    ⟨⟨25,15,36⟩,⟨7,-14,1⟩⟩,⟨⟨27,-36,-11⟩,⟨-5,-5,4⟩⟩,⟨⟨27,-11,-36⟩,⟨-2,-5,0⟩⟩,
    ⟨⟨27,24,29⟩,⟨10,-10,-1⟩⟩,⟨⟨27,29,24⟩,⟨14,-13,0⟩⟩,⟨⟨28,-39,96⟩,⟨7,5,0⟩⟩,
    ⟨⟨28,96,-39⟩,⟨70,-20,1⟩⟩,⟨⟨29,-72,48⟩,⟨5,2,0⟩⟩,⟨⟨29,48,-72⟩,⟨5,-3,0⟩⟩,
    ⟨⟨37,-26,34⟩,⟨-7,-10,0⟩⟩,⟨⟨37,34,-26⟩,⟨-11,12,0⟩⟩,⟨⟨43,-34,-14⟩,⟨-15,-19,0⟩⟩,
    ⟨⟨43,-14,-34⟩,⟨1,3,0⟩⟩,⟨⟨43,26,26⟩,⟨-3,5,0⟩⟩,⟨⟨45,-60,-52⟩,⟨-7,-7,2⟩⟩,
    ⟨⟨45,-60,52⟩,⟨-7,-7,-2⟩⟩,⟨⟨45,0,-11⟩,⟨1,0,4⟩⟩,⟨⟨45,0,11⟩,⟨1,0,-4⟩⟩,
    ⟨⟨45,60,-52⟩,⟨-7,7,2⟩⟩,⟨⟨45,60,52⟩,⟨-7,7,-2⟩⟩,⟨⟨48,-89,36⟩,⟨13,7,0⟩⟩,
    ⟨⟨48,1,96⟩,⟨0,1,0⟩⟩,⟨⟨48,36,-89⟩,⟨-37,37,-5⟩⟩,⟨⟨48,96,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨53,-14,-14⟩,⟨-5,-19,0⟩⟩,⟨⟨60,-80,-39⟩,⟨-2,-2,1⟩⟩,⟨⟨60,-80,39⟩,⟨-2,-2,-1⟩⟩,
    ⟨⟨60,80,-39⟩,⟨-2,2,1⟩⟩,⟨⟨60,80,39⟩,⟨-2,2,-1⟩⟩,⟨⟨61,-48,-48⟩,⟨-11,-14,0⟩⟩,
    ⟨⟨72,-71,-36⟩,⟨1,1,0⟩⟩,⟨⟨72,-36,-71⟩,⟨0,-2,1⟩⟩,⟨⟨75,-20,-48⟩,⟨19,76,-2⟩⟩,
    ⟨⟨75,-20,48⟩,⟨19,76,2⟩⟩,⟨⟨75,0,-52⟩,⟨-9,0,-13⟩⟩,⟨⟨75,0,52⟩,⟨-9,0,13⟩⟩,
    ⟨⟨75,20,-48⟩,⟨19,-76,-2⟩⟩,⟨⟨75,20,48⟩,⟨19,-76,2⟩⟩,⟨⟨100,-15,-36⟩,⟨7,49,-1⟩⟩,
    ⟨⟨100,-15,36⟩,⟨7,49,1⟩⟩,⟨⟨100,0,-39⟩,⟨16,0,41⟩⟩,⟨⟨100,0,39⟩,⟨16,0,-41⟩⟩,
    ⟨⟨100,15,-36⟩,⟨7,-49,-1⟩⟩,⟨⟨100,15,36⟩,⟨7,-49,1⟩⟩,⟨⟨145,-890,-338⟩,⟨-5805,-945,-2⟩⟩,
    ⟨⟨145,-890,338⟩,⟨-5805,-945,2⟩⟩,⟨⟨145,890,-338⟩,⟨-5805,945,-2⟩⟩,⟨⟨145,890,338⟩,⟨-5805,945,2⟩⟩,
    ⟨⟨175,-130,-938⟩,⟨-1125,-1500,-2⟩⟩,⟨⟨175,-130,938⟩,⟨-1125,-1500,2⟩⟩,⟨⟨175,130,-938⟩,⟨-1125,1500,-2⟩⟩,
    ⟨⟨175,130,938⟩,⟨-1125,1500,2⟩⟩,⟨⟨209,-842,418⟩,⟨-141,-35,0⟩⟩,⟨⟨209,-62,938⟩,⟨27,91,0⟩⟩,
    ⟨⟨209,418,-842⟩,⟨-141,0,-35⟩⟩,⟨⟨209,938,-62⟩,⟨377,-84,0⟩⟩,⟨⟨449,-782,338⟩,⟨209,120,0⟩⟩,
    ⟨⟨449,338,-782⟩,⟨67,-89,0⟩⟩,⟨⟨625,-730,-62⟩,⟨-175,-150,2⟩⟩,⟨⟨625,-730,62⟩,⟨-175,-150,-2⟩⟩,
    ⟨⟨625,-650,-338⟩,⟨27,27,-2⟩⟩,⟨⟨625,-650,338⟩,⟨27,27,2⟩⟩,⟨⟨625,-470,-562⟩,⟨-675,-900,2⟩⟩,
    ⟨⟨625,-470,562⟩,⟨-675,-900,-2⟩⟩,⟨⟨625,470,-562⟩,⟨-675,900,2⟩⟩,⟨⟨625,470,562⟩,⟨-675,900,-2⟩⟩,
    ⟨⟨625,650,-338⟩,⟨27,-27,-2⟩⟩,⟨⟨625,650,338⟩,⟨27,-27,2⟩⟩,⟨⟨625,730,-62⟩,⟨-175,150,2⟩⟩,
    ⟨⟨625,730,62⟩,⟨-175,150,-2⟩⟩,⟨⟨751,-218,562⟩,⟨9,31,0⟩⟩,⟨⟨751,562,-218⟩,⟨113,-151,0⟩⟩,
    ⟨⟨799,338,418⟩,⟨11,-26,0⟩⟩,⟨⟨799,418,338⟩,⟨-113,216,0⟩⟩,⟨⟨895,-110,-338⟩,⟨945,7695,-2⟩⟩,
    ⟨⟨895,-110,338⟩,⟨945,7695,2⟩⟩,⟨⟨895,110,-338⟩,⟨945,-7695,-2⟩⟩,⟨⟨895,110,338⟩,⟨945,-7695,2⟩⟩,
    ⟨⟨959,-62,-62⟩,⟨15,232,0⟩⟩]⟩

private def f13x1 := (refineRows f13x0 (play (extend b13 (extend b13 (single b13 t13) u13_2) u13_3) (extend b13 (extend b13 (single b13 t13) u13_2) u13_3) true) c13x0 (prev b13) (children b13 (extend b13 (single b13 t13) u13_2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v13x1A : checkRows f13x1 c13x1 120 bound false (f13x1.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v13x1B : checkRows f13x1 c13x1 120 bound true (f13x1.pool true) := by decide +kernel

theorem v13x1 : valid f13x1 c13x1 120 bound := ⟨v13x1A,v13x1B⟩

theorem ban13 {m : ℕ} (h : Stuck m) (sp : Split 13 m) : False := by
  have e : Enough true b13.p m := enough_split sp
  have r1 := single_tracks h.g b13o l13
  have r2 := extend_tracks h.g b13o l13 e r1 j13_2
  have r3 := extend_tracks h.g b13o l13 e r2 j13_3
  have t0 := (plays b13o l13 r2 r2 e)
  have t1 := refined h.g t0 (plays b13o l13 r3 r3 e) longer longer v13x0 rfl
  exact exclude t1 h.g v13x1 (squarefree h.g) (by have := h.md;omega) h.lt

end Ten

namespace Ten

private def b17 := makeBook 17 0 4 0x30b20047111a286070a20004123c103 0x2841e3868b18245080e188900608001
  [5784207,15221393,1557136,574096,4801138,7815790,18366096,8862320,6896240,3689070,
    11029106,17316466,9976430,12012144,14240368,2639504,16335470,13058674]

set_option maxHeartbeats 800000000 in
theorem b17o : Sound b17 := ⟨by decide +kernel, by decide +kernel⟩

private def t17 := 0x1424781001420206408861a3858c0e2048a1e000840a0c111201870d182c4070414590023450e124400c061030f0e20184184400e1234510022c1050c3c4071a383102208185080400f142458c101c70d0c448030410280023c48a182c388

set_option maxHeartbeats 800000000 in
theorem l17 : linked b17 t17 := by decide +kernel

private def c17 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x5000004000000003000000002001
     0x5000004000000003000000002001
     [0x3860c100,0x28408002,0x410800103,0x40012143,0x904103] else
    plain 0x4000000000000000000000000003000000000000002001
     0x4000000000000000000000000003000000000000002001
     [0x408100,0x408002,0x8000102,0x100102]),
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,2,2⟩,⟨1,0,0⟩⟩,⟨⟨2,-1,4⟩,⟨0,-1,0⟩⟩,
    ⟨⟨2,4,-1⟩,⟨0,0,-1⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v17 : valid (play (single b17 t17) (single b17 t17) true) c17 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban17 {m : ℕ} (h : Stuck m) (sp : Split 17 m) : False := by
  have r1 := single_tracks h.g b17o l17
  exact blocked h sp b17o l17 r1 r1 v17

end Ten

namespace Ten

private def b19 := makeBook 19 1 6 0x83869018185880a24111260c380143c901 0x244c8111e3858a1a30386122078e2240080
  [4705904,577136,9945709,6865523,20365937,12173935,15255183,5752465,13158033,10995343,
    3718799,14139025,16301713,18333327,19514992,2541168,17319533,8930931,1592945,7884399]

set_option maxHeartbeats 800000000 in
theorem b19o : Sound b19 := ⟨by decide +kernel, by decide +kernel⟩

private def t19 := 0xc1c68c142c001244c20506088111c3c4090e1860d16280802648284040c8901e38488202870d101821206001010a4c4871e3088b222c78c121c293040418008484061c3480a102470f20441820814913000450b1a30307122078e22401030a10992020058a1834386

set_option maxHeartbeats 800000000 in
theorem l19 : linked b19 t19 := by decide +kernel

private def c19 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x5004003000002000000000000000000000000000001000000000000000
     0x5004003000002000000000000000000000000000001000000000000000
     [0x38810100,0x2050c002,0x420a02184,0x30014144,0x708103] else
    plain 0x8007000000006005004003000000002001000000000000
     0x8007000000006005004003000000002001000000000000
     [0x4083c60408180,0x40a2870408003,0xd220040800102,0x8e182410010102,0x40c20082103c6,0x6080040902287,
      0x4001030d20102,0x81828e18102]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨2,-11,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨2,-1,-11⟩,⟨0,-1,0⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨10,-5,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨10,-5,1⟩,⟨0,0,1⟩⟩,⟨⟨10,5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,5,1⟩,⟨0,0,1⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v19 : valid (play (single b19 t19) (single b19 t19) true) c19 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban19 {m : ℕ} (h : Stuck m) (sp : Split 19 m) : False := by
  have r1 := single_tracks h.g b19o l19
  exact blocked h sp b19o l19 r1 r1 v19

end Ten

namespace Ten

private def b23 := makeBook 23 2 8 0x100850e18003101610a92220c6931250b870a3cb01 0x224070f1834b96285428408141822e5868c1220890
  [19316338,638574,23547503,11095665,15190637,3721843,18269810,4834926,24596081,7949935,
    22625907,16203373,20433523,10013293,21483122,2674286,17418863,11979377,13059693,8996467,
    6868594,14143086,1690225,5687919]

set_option maxHeartbeats 800000000 in
theorem b23o : Sound b23 := ⟨by decide +kernel, by decide +kernel⟩

private def t23 := 0x200284060868c285450b0e188901e38b9610249920004205040c60d2a5058a0c1c8111c3cb171220913225078d0e284052604b832c08900121030b1c30815205470c0c2c4842400b022e0c981101438a1e3489426484092e5878e2240386142ca151a301820a10080244c4882c5c70f20443071628a9418341030814001

set_option maxHeartbeats 800000000 in
theorem l23 : linked b23 t23 := by decide +kernel

private def u23_2 := 0x2a4cb832c28889181c28f104880b1c1868128002022848b022e2c8081a1820e124c88a1e1c6002a042831a2c0161e24b812a0ca0208483912614806182870818280971c20b002808a830a4c31024108871a2c7890004205040c60d2a5058a0c1c8111c3cb1712209130200284060868c285450b0e188901e38b9610249922450116165c4100c3470426245110e3c00c0254185265419714584910e3078524205900c3808d005010406185081a4090f2c10a002a04b8526386111624107041c589184498e2e14a812800b04243c69014201860004205040c60d2a5058a0c1c8111c3cb1712209130200284060868c285450b0e188901e38b9610249922450116165c4100c3470426245110e3c00c0254185265419714584910e3078524205900c3808d00501041430b811038016045019526148060848391163448f1634b00123c097065411424108870a4c310143040e2c5c913285450b060868c204430710240011e382052e589922a5058a040c60d224038612200801c3c2842a4cb832c28889181c28f104880b1c1868128002022848b022e2c8081a1820e124c88a1e1c6002a042830e0848b22307130a5c09500502161e4880d10283030c0c40a2034792085801402542971c4c88c122c3822c5c913285450b060868c204430710240011e382052e589922a5058a040c60d224038612200801c3c2840614095003038f14449891c1030d104059704589140410014023430e16409081e1438c1244516065c995284468f141c288024c197045801208245861838a902a4060e16182090048116065c0930a205071a3ca11081478e00044090c1c8111a30182142ca15244cb170a1070f02004880e1889018341031628a942648b960808a001a04706202c4120a3c6072224b0a2e0ca930a0ca811800787222849308386862020b8b2c08a121e2468b221c9040c402932a0ca022c00708025c60a1c2060a20189850e442122808a832e04789005868b081478e00044090c1c8111a30182142ca15244cb170a1070f02004880e1889018341031628a942648b960a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb17041c589184498e2e14a812800b04243c690142018606185081a4090f2c10a002a04b85263861116241072818b122a1408d183c711101c5092e2c19300101102a1cb93281000c1a3879012185882c2811202141910a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb1722347901210a960a50617002c192020898e0e2050620307111014a1708546960228113000c90f0c245870e5499708506001c3480f0c2440b14589020a048830c509160a546811e3088e0e2048a165c98308008020a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb17205470c0c2c4842400b022e0c981101438a1e34894225078d0e284052604b832c08900121030b1c308150e5499708506001c3480f0c2440b14589020a048830c509160a546811e3088e0e2048a165c98308008020a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb17184088e0a20b942a10b0d14049820600792121838b1a4480f0824b152814b8c16009030404713101c30a2818b122a1408d183c711101c5092e2c19300101102a1cb93281000c1a3879012185882c2811202141912008200260c5971228388223878c1a042952458314220c2812408516102c309203c70d1800214265c3950c0c40a2034792085801402542971c4c88c122c3820e0848b22307130a5c09500502161e4880d10283030200284060868c285450b0e188901e38b9610249920004205040c60d2a5058a0c1c8111c3cb17122091306440850448b0a16204861e4068e0030a042e4ca870440004064cb8b14244071c4460f0234a852c48a060c284071c4c101240c5802e30a052c54209203c6910e2c4861e4818026085012c34a842e5028822386100200284060868c285450b0e188901e38b9610249920004205040c60d2a5058a0c1c8111c3cb1712209130004205040c60d2a5058a0c1c8111c3cb1712209130200284060868c285450b0e188901e38b961024992041c589184498e2e14a812800b04243c690142018606185081a4090f2c10a002a04b85263861116241070440004064cb8b14244071c4460f0234a852c48a0606440850448b0a16204861e4068e0030a042e4ca870004205040c60d2a5058a0c1c8111c3cb1712209130200284060868c285450b0e188901e38b961024992161c309243c003044c08a1a58215285c4051c4480c14183882638082064800b185c2942a584841e4088d220c2812408516102c309203c70d1800214265c3952008200260c5971228388223878c1a04295245831406440850448b0a16204861e4068e0030a042e4ca870440004064cb8b14244071c4460f0234a852c48a062a4060e16182090048116065c0930a205071a3ca11284468f141c288024c197045801208245861838a902c5c913285450b060868c204430710240011e382052e589922a5058a040c60d224038612200801c3c2842008200260c5971228388223878c1a042952458314220c2812408516102c309203c70d1800214265c39514183882638082064800b185c2942a584841e4088d161c309243c003044c08a1a58215285c4051c4480c2c5c913285450b060868c204430710240011e382052e589922a5058a040c60d224038612200801c3c2842818b122a1408d183c711101c5092e2c19300101102a1cb93281000c1a3879012185882c28112021419106185081a4090f2c10a002a04b8526386111624107041c589184498e2e14a812800b04243c69014201860a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb170e5499708506001c3480f0c2440b14589020a048830c509160a546811e3088e0e2048a165c983080080220307111014a1708546960228113000c90f0c2458722347901210a960a50617002c192020898e0e205060a1070f02004880e1889018341031628a942648b96081478e00044090c1c8111a30182142ca15244cb17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j23_2 : joined b23 (single b23 t23) u23_2 := by decide +kernel

private def c23 : Cert :=
  ⟨8,(fun a => if a then
    plain 0x8408308208108007f07e07d07c07b07a00000000000000000000000000000000000000000000007900007800007700007600007507407307207107006f00000000000000000006e06d06c00006b06a06906806706606506400000000000000000000000000000000000006300000000006200006100006000005f00005e05d05c05b05a05905805705605505405300005200005100000000005000004f00004e00000000000000000000000000000000000004d04c04b04a00004904804704604504404300000000000000000000004204104003f03e00000000000000000000000000000000000003d03c03b03a03903800000000000000000000000000000000000000000000000000000000000000000000000003703603500003403300000000000000000000000000000000000003203103002f02e02d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00002b00002a00002900002800002700000002602502402302200000000000000000000000000000000000000000000000000000000000000000000000002102001f01e01d01c00000000000000000000000000000000000001b00001a01901801700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600001500001400001300001200001101000f00000e00d00c00000000000000000000000000000000000000000000000000000000000000000000000000000b00a009008007000006000005000004000003000002000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     0xc00b00a009008007006000005000004000003000002000001000000000000000000000
     [0x202078902020305050b0200,0x5708090908070709066a0500,0x40502860408060504020400,0x20207040202060404060200,0x2027c07020205070a090200,0x202058a0202040303030200,
      0x458096b0403030704060400,0x130305120c11090303030300,0x40502060403030504020400,0x202090602020305050a0200,0x50408060603030414060500,0x60802040504040506020004,
      0x30402030305050405020003,0x40605020607020202080002,0xb0702040504041505020004,0x854020a070303070702000a,0x7d0804060603030908040008,0x39503030305050405120003,
      0x309030303050407050d0003,0x30603020308020202100002,0x3090203030404059b020003,0x60896550581060750120006,0x20207040202490404000209,0x880409029803020202000402,
      0x50909020705020202000c02,0x40708020707020202000d02,0x30403020304020202000402,0x30403020304020202000402,0x5080b040a060c0404000a6a,0x30403030304050705000403,
      0x37f030303480c4607000a03,0x202030302020a0404000203,0x70852090803030b0600070b,0x30403030399081000045003,0xb110a081304094a000a110c,0x20214120202040d00120214,
      0x707020580070a0800020905,0x50411060603030b001c0513,0x20245060202030b00100215,0x20203030202060a00040203,0x20203030202831200060203,0x30702030306060500029b03,
      0x30403030306061000050503,0x20207060202040900070213,0x701202040903030008021304,0x20203030202060007040203,0x30502030307070007020503,0x30d02030305050004020403,
      0xe1002040904040008021a04,0x30f0303038785000d460403,0x30f0303030608000d040403,0x17120204150404000a021504,0xd7e08100b0405004a0e0d0e,0x41005050403030006050405,
      0x2020456020206000f040204,0x2024d040202000303030205,0x40702060406000804020408,0xa0302190d0f000303020307,0xa0302144411000303020307,0x1603047b1711000303030309,
      0x3050203030e000604020403,0x39702030310008504020403,0xc03050e0e53000303030309,0x30503030310000783040403,0x3040303030f000708040503,0x20203030202000404490203,
      0x470b0d020600020202488102,0x30c03030300090406060603,0xa06020a0700530608020908,0x30502030300088799020503,0x50b0d6905000a040b070905,0x30503020300020202050502,
      0x30503020300020202050502,0x4030b020500020202030302,0x5034c080500060303030305,0x60504020400020202040502,0x30d03030300080406040803,0xc0305140013150303030313,
      0x115109020005020202980502,0xa040212001c100406020507,0x4b10080d000b0b0a12051009,0x9080a040003030680060604,0x130382020006020202030302,0x49a07020003020202060602,
      0xa0302140011440303020307,0x80305120006060303030306,0xb0307020005020202030302,0x110407020004020202070402,0x80406000769085609060908,0x60304000b087b0303030306,
      0x4030200040a060303020386,0x2020500020204030303028a,0x40507000403030505080489,0x50306000507060303030305,0x40502000403030504020406,0x50402001507090407020507,
      0x6050200050708050502556b,0x2020800020204120d100212,0x4030200040a080303020306,0x60400028204020202110402,0x20200060202030b0c0e0218,0x4030002054c020202030302,
      0x202000402024d0303030205,0x840500020503020202119602,0x2020008020205171610027c,0x20200080202040d0f52020f,0x704000205030202020f0402,0x80500090503030505070607,
      0x604000209040202020e0402,0x20200060202030b45100215,0x50004020413020202049502,0x40005029a03020202050802,0x80002090905057e07020907,0x600060651129707047f0958,
      0x6000402040c020202040802,0x30003020311020202080702,0x30003030309040506060703,0x40005050703030704050905,0x140004050403030a04040605,0x600020a060303090602540b,
      0x50004020403020202040502,0x504020403020202040c02,0xc040f4b0f090c0a047d11,0x306020605020202030302,0x307050e05050303030357,0x584020c47020202880e02,
      0x1405040b03031614051304,0x1b05050903030f08051105,0x509020c05020202070e02,0x1202040903037008021304,0x502040704040505021104,0x406020603020202060402] else
    plain 0x8408308208108007f00007e00007d00007c00007b00007a00000000000000000000007900007807707607500007400007300007200007100007000006f00000000000000000006e06d06c00006b06a00006900006800006700006600006500006400000000000000000006306200006106005f05e00005d00005c00005b00005a00005900000000000000000000000000000000000000000005800005700005600005500005400005300005205105004f04e00000000000000000004d00004c00004b00004a00004900004800004700004604504404300000000000000000004200004100004000003f00003e00003d00003c00003b03a03903800000000000000000000003700003600003500003400003300003200003103002f02e02d00000000000000000002c00002b00002a00002900002800002700002602500002402302200000000000000000000002100002000001f00001e00001d00001c01b01a01900001801700001601501401301201100001000000f00000e00000d00000c00000000000000000000000b00000a009008007000006000005000004000003000002000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     0xc00b00a009008007006005004003002001000000000000000000
     [0x21102710204050204040200,0xc7703030e13110e13110400,0x40403038f05050702020600,0x20a02030214080208050200,0x20c020302160f0261050200,0x20902050203030203040200,
      0x44f060e0c0b090c09070600,0x30f05055e03030503040300,0x40406078d05050902020600,0x20f02050204050204040200,0x50c030305141b0512050400,0x110272020402020504040002,
      0x780c0303130e0e1111130004,0x4040303058e070502020006,0xa0203021402020805080002,0xc0203021602020f05640002,0x90205020302020304030002,0xf030505035f050304030003,
      0x4e040e060b0c0c0907090006,0xf0205020402020504040002,0x40407060590090502020006,0xc0503031405051b05120004,0x20602040268070208000206,0x20402030205040205000204,
      0x60204020802020809000602,0x27302050205050205000209,0x204028b0203030203000204,0x30241020502020403000302,0xb0203021702020d05000b02,0xc0203021602020f05006402,
      0xe11030310110f6f0700100e,0x20402030266040206000204,0x180205027602020f07001502,0x40203020502020400050402,0x60204026502020700080602,0x20602040208080200090206,
      0x4028c020302020300030402,0x740205020502020500050902,0x20302400205040200030203,0x20b020302170d020005020b,0x20c020302160f0200050261,0x110e030311106e0f00070e10,
      0x40203026702020400060402,0x218020502750f0200070215,0x63020b020402020004040702,0xa0d07040a0404000202040c,0xc0203020c0202000a6f0502,0x3020b024202020003090302,
      0x70206020402020004040502,0x30879090b03030003070309,0x304075a0503030002020305,0x307085c0a03030002020307,0x920703030604040002020405,0x940708040804040002020409,
      0x30209020402020003040302,0xd0a0407040a000402020c04,0x262020b0204000204040207,0x203020b0243000209030203,0x20c0203020c00026e0a0205,0x20702060204000204040205,
      0x803097a030b000307030903,0x4035b070305000302020503,0x7035908030a000302020703,0x79303030406000402020504,0x79104080408000402020904,0x20302090204000204030203,
      0x50d030305000b0506050b0c,0x6030405030005030a035f03,0x2030208020043020a030203,0x4030b6d03000d0302020d03,0x40305050300050307030603,0x208020602000a0275080209,
      0x20402030200040206660204,0x206020302000b0208680206,0x40403030500070502028e06,0x50803030500090509059006,0x20302050200050208030203,0x306050400030305030a035e,
      0xd0503030005050b05060c0b,0x3046c0b0003030d0202030d,0x302080200020242030a0302,0x30405050003030503070306,0x80206020002020a08760902,0x40203020002020467060402,
      0x60203020002020b65080602,0x4040303000505070202068f,0x8050303000505090509068d,0x30205020002020503080302,0x14030600030e7a0304031903,0x30407000503035a02020305,
      0x110f06000e6d111002020f10,0x60030400030e170302020d03,0xa030400030c160302020a03,0x20302000205040240030203,0x204020002030302038b0204,0x30804000403030403040371,
      0x70308000309090305030703,0x30504000403030402020304,0x30708000603035c03040307,0x31400060e03037903040319,0x403000703055b0302020503,0xf1100066c0e10110202100f,
      0x35d00040e0303170202030d,0x30a00040c0303160202030a,0x30200020502020403410302,0x80300040304040304037203,0x4020002030202038c030402,0x30700080903030903050307,
      0x70300080306590304030703,0x50300040304040302020403,0x30004050403030403730310,0x5001210100f0f1202020d77,0x70003030406930402020504,0x3000904090303150202030b,
      0x3005d040e0303170202030d,0x20002050203030203040208,0x7000806080d0d0a070f044f,0x2000205020462020404020e,0x70003030408910406060505,0x3000405040303040304030e,
      0x50013041a0404150202040d,0x305040304040374031003,0x510120f10120f0202780d,0x703030604049202020405,0x304090309150302020b03,0x30460030e170302020d03,
      0x205020302020304030802,0x205020402026304040e02,0x706080d080a0d0f074e04,0x305040304040304030e03,0x703030804049406060505,0x50413041a150402020d04]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨0,15,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨0,15,1⟩,⟨0,0,1⟩⟩,⟨⟨2,-21,-11⟩,⟨-10,-1,0⟩⟩,⟨⟨2,-11,-21⟩,⟨-5,-1,0⟩⟩,
    ⟨⟨2,-11,-1⟩,⟨0,0,-1⟩⟩,⟨⟨2,-1,-11⟩,⟨0,-1,0⟩⟩,⟨⟨2,49,49⟩,⟨-24,1,0⟩⟩,
    ⟨⟨3,-29,36⟩,⟨10,1,0⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨3,36,-29⟩,⟨10,0,1⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,⟨⟨6,-13,-3⟩,⟨-2,-1,0⟩⟩,⟨⟨6,-3,-13⟩,⟨0,4,-1⟩⟩,
    ⟨⟨7,24,39⟩,⟨7,-2,0⟩⟩,⟨⟨7,39,24⟩,⟨-11,2,0⟩⟩,⟨⟨8,-9,-9⟩,⟨-1,-1,0⟩⟩,
    ⟨⟨8,16,91⟩,⟨-34,0,3⟩⟩,⟨⟨8,31,41⟩,⟨4,-1,0⟩⟩,⟨⟨8,41,31⟩,⟨-5,1,0⟩⟩,
    ⟨⟨8,91,16⟩,⟨-34,3,0⟩⟩,⟨⟨10,-55,-74⟩,⟨-75,-15,1⟩⟩,⟨⟨10,-55,-41⟩,⟨40,8,-1⟩⟩,
    ⟨⟨10,-55,41⟩,⟨40,8,1⟩⟩,⟨⟨10,-55,74⟩,⟨-75,-15,-1⟩⟩,⟨⟨10,-5,-21⟩,⟨0,4,-1⟩⟩,
    ⟨⟨10,-5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,-5,1⟩,⟨0,0,1⟩⟩,⟨⟨10,-5,21⟩,⟨0,4,1⟩⟩,
    ⟨⟨10,5,-21⟩,⟨0,-4,-1⟩⟩,⟨⟨10,5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,5,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨10,5,21⟩,⟨0,-4,1⟩⟩,⟨⟨10,55,-74⟩,⟨-75,15,1⟩⟩,⟨⟨10,55,-41⟩,⟨40,-8,-1⟩⟩,
    ⟨⟨10,55,41⟩,⟨40,-8,1⟩⟩,⟨⟨10,55,74⟩,⟨-75,15,-1⟩⟩,⟨⟨12,-1,9⟩,⟨0,-1,0⟩⟩,
    ⟨⟨12,9,-1⟩,⟨0,0,-1⟩⟩,⟨⟨14,3,3⟩,⟨-1,5,0⟩⟩,⟨⟨15,-20,-39⟩,⟨-8,-8,1⟩⟩,
    ⟨⟨15,-20,39⟩,⟨-8,-8,-1⟩⟩,⟨⟨15,20,-39⟩,⟨-8,8,1⟩⟩,⟨⟨15,20,39⟩,⟨-8,8,-1⟩⟩,
    ⟨⟨18,11,11⟩,⟨-3,5,0⟩⟩,⟨⟨20,-25,-41⟩,⟨8,8,-1⟩⟩,⟨⟨20,-25,41⟩,⟨8,8,1⟩⟩,
    ⟨⟨20,25,-41⟩,⟨8,-8,-1⟩⟩,⟨⟨20,25,41⟩,⟨8,-8,1⟩⟩,⟨⟨25,-15,-36⟩,⟨7,14,-1⟩⟩,
    ⟨⟨25,-15,36⟩,⟨7,14,1⟩⟩,⟨⟨25,0,-39⟩,⟨-14,0,-9⟩⟩,⟨⟨25,0,39⟩,⟨-14,0,9⟩⟩,
    ⟨⟨25,15,-36⟩,⟨7,-14,-1⟩⟩,⟨⟨25,15,36⟩,⟨7,-14,1⟩⟩,⟨⟨27,-36,-11⟩,⟨-5,-5,4⟩⟩,
    ⟨⟨27,-11,-36⟩,⟨-2,-5,0⟩⟩,⟨⟨27,24,29⟩,⟨10,-10,-1⟩⟩,⟨⟨27,29,24⟩,⟨14,-13,0⟩⟩,
    ⟨⟨28,-64,61⟩,⟨-105,-45,1⟩⟩,⟨⟨28,31,31⟩,⟨10,-9,0⟩⟩,⟨⟨28,61,-64⟩,⟨24,-11,0⟩⟩,
    ⟨⟨32,-41,-1⟩,⟨0,0,-1⟩⟩,⟨⟨32,-1,-41⟩,⟨0,-1,0⟩⟩,⟨⟨32,59,64⟩,⟨24,-13,0⟩⟩,
    ⟨⟨32,64,59⟩,⟨24,0,-13⟩⟩,⟨⟨38,-74,41⟩,⟨-40,-20,1⟩⟩,⟨⟨38,-49,31⟩,⟨-9,-7,0⟩⟩,
    ⟨⟨38,31,-49⟩,⟨9,-11,0⟩⟩,⟨⟨38,41,-74⟩,⟨-14,13,0⟩⟩,⟨⟨38,41,41⟩,⟨-14,13,0⟩⟩,
    ⟨⟨45,0,-11⟩,⟨1,0,4⟩⟩,⟨⟨45,0,11⟩,⟨1,0,-4⟩⟩,⟨⟨50,-25,-74⟩,⟨0,-3,1⟩⟩,
    ⟨⟨50,-25,-41⟩,⟨0,18,-11⟩⟩,⟨⟨50,-25,41⟩,⟨0,18,11⟩⟩,⟨⟨50,-25,74⟩,⟨0,-3,-1⟩⟩,
    ⟨⟨50,25,-74⟩,⟨0,3,1⟩⟩,⟨⟨50,25,-41⟩,⟨0,-18,-11⟩⟩,⟨⟨50,25,41⟩,⟨0,-18,11⟩⟩,
    ⟨⟨50,25,74⟩,⟨0,3,-1⟩⟩,⟨⟨52,-1,-1⟩,⟨0,0,-1⟩⟩,⟨⟨62,-31,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨62,-1,-31⟩,⟨0,-1,0⟩⟩,⟨⟨68,16,61⟩,⟨-15,60,1⟩⟩,⟨⟨68,61,16⟩,⟨-26,29,0⟩⟩,
    ⟨⟨82,-41,14⟩,⟨0,1,3⟩⟩,⟨⟨82,14,-41⟩,⟨20,-120,-1⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v23 : valid (play (extend b23 (single b23 t23) u23_2) (single b23 t23) true) c23 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban23 {m : ℕ} (h : Stuck m) (sp : Split 23 m) : False := by
  have r1 := single_tracks h.g b23o l23
  have r2 := extend_tracks h.g b23o l23 (enough_split sp) r1 j23_2
  exact blocked h sp b23o l23 r2 r1 v23

end Ten

namespace Ten

private def b31 := makeBook 31 4 13 0x1850484301c1150a58b903820586003c19f2274d9a243450e324cf01 0xc1c284040c00118348901024a941628b171e389133c7ce9c346cc19
  [16239281,576175,26660462,14274162,29970029,24596083,17349295,27769521,19351217,31016623,
    5818030,18335410,33111727,6766257,4769458,15189678,21544622,12041906,7947953,2573999,
    32030386,25673390,23543471,22625969,28887729,3656367,9031278,9883250,20532851,10964589,
    1555119,13154993]

set_option maxHeartbeats 800000000 in
theorem b31o : Sound b31 := ⟨by decide +kernel, by decide +kernel⟩

private def t31 := 0xa10c1902008111a30d9a1220a940c1ce1d1e38f9e040c58a244cb960814c9800048901834d1b1024a150e18e9c1c3cf1f060850b2648b1738245812460f8d04403152e1479b1c68b040e501913c309991400e883a205002664f0c06443942c1071a1e6cb850c541103e349181604e092e5891316281033e7878e38743072a50488366868c204408030642842c5c992142c1823c7c70f3a703862854409346c60d22400013260205

set_option maxHeartbeats 800000000 in
theorem l31 : linked b31 t31 := by decide +kernel

private def c31 : Cert :=
  ⟨7,(fun a => if a then
    plain 0xa009000000000000008007006000000005004000000000003000002000000000001000000000000000000000000000
     0xa009000000000000008007006000000005004000000000003000002000000000001000000000000000000000000000
     [0x30060718602080a680,0x5cab01f3822a0804d,0x10304081c70400102,0x2f8a91841020008a84,0x1030408180051c102,0x24d70408003040f38c,
      0x2ce1a00102c2083c6,0x1e60034102900ac03,0xa00cd3ab83140e506,0x140616482be085e0] else
    plain 0xc00b00000000000000a009000000008007000000000000006005000000004003000000000000002001000000
     0xc00b00000000000000a009000000008007000000000000006005000000004003000000000000002001000000
     [0x872ede20408253aa20700,0x990b1dc040aa04115800e,0xb59200c08101832402b08,0xcb6464108101830048455,0x60c2858974880060c253,0x60c285bd14011060ea04,
      0xb4410220022dd0810102,0xa4141020042f440810102,0xa02498004082858232e62,0x133c013040828519031db,0x1e027890b44183b39214b,0x3c4d0a414183cb6a643]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨0,35,-69⟩,⟨0,2,1⟩⟩,
    ⟨⟨0,35,69⟩,⟨0,2,-1⟩⟩,⟨⟨0,75,-19⟩,⟨0,-1,-4⟩⟩,⟨⟨0,75,19⟩,⟨0,-1,4⟩⟩,
    ⟨⟨2,-11,-11⟩,⟨-5,-1,0⟩⟩,⟨⟨2,-1,-1⟩,⟨0,0,-1⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,
    ⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,⟨⟨7,14,24⟩,⟨7,0,-2⟩⟩,⟨⟨7,24,14⟩,⟨7,-2,0⟩⟩,
    ⟨⟨10,-25,-7⟩,⟨-6,-3,2⟩⟩,⟨⟨10,-25,7⟩,⟨-6,-3,-2⟩⟩,⟨⟨10,-5,-11⟩,⟨0,2,-1⟩⟩,
    ⟨⟨10,-5,11⟩,⟨0,2,1⟩⟩,⟨⟨10,5,-11⟩,⟨0,-2,-1⟩⟩,⟨⟨10,5,11⟩,⟨0,-2,1⟩⟩,
    ⟨⟨10,25,-7⟩,⟨-6,3,2⟩⟩,⟨⟨10,25,7⟩,⟨-6,3,-2⟩⟩,⟨⟨14,-7,23⟩,⟨0,-10,-3⟩⟩,
    ⟨⟨14,23,-7⟩,⟨5,-3,0⟩⟩,⟨⟨15,-20,-14⟩,⟨-3,-3,1⟩⟩,⟨⟨15,-20,14⟩,⟨-3,-3,-1⟩⟩,
    ⟨⟨15,20,-14⟩,⟨-3,3,1⟩⟩,⟨⟨15,20,14⟩,⟨-3,3,-1⟩⟩,⟨⟨25,0,-14⟩,⟨-5,0,-9⟩⟩,
    ⟨⟨25,0,14⟩,⟨-5,0,9⟩⟩,⟨⟨26,7,7⟩,⟨3,-11,0⟩⟩,⟨⟨28,-69,21⟩,⟨-32,-13,0⟩⟩,
    ⟨⟨28,21,-69⟩,⟨10,-10,1⟩⟩,⟨⟨60,-45,-19⟩,⟨-5,-5,-4⟩⟩,⟨⟨60,-45,19⟩,⟨-5,-5,4⟩⟩,
    ⟨⟨60,45,-19⟩,⟨-5,5,-4⟩⟩,⟨⟨60,45,19⟩,⟨-5,5,4⟩⟩,⟨⟨72,-21,19⟩,⟨12,42,1⟩⟩,
    ⟨⟨72,19,-21⟩,⟨-5,19,0⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v31 : valid (play (single b31 t31) (single b31 t31) true) c31 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban31 {m : ℕ} (h : Stuck m) (sp : Split 31 m) : False := by
  have r1 := single_tracks h.g b31o l31
  exact blocked h sp b31o l31 r1 r1 v31

end Ten

namespace Ten

private def b37 := makeBook 37 0 6 0x41e1a1c48126451192071212145028b3a94b20301071a1e18b95007d19b1884103 0x79024450952c70d9e3a142070c7d01f40183a44a3058e1a54b082248d190608001
  [7881423,34095825,1557200,574160,15159951,22631057,10996372,36227724,39337680,35014290,
    24790670,21445298,3750574,37173934,14236338,12046994,28889742,32033428,25676428,33177230,
    23477906,8800911,18500241,10045076,16205452,29840017,13193871,4672178,27871918,20400814,
    38357682,6965903,17189521,2639568,31014548,5717644,26792594,19387022]

set_option maxHeartbeats 800000000 in
theorem b37o : Sound b37 := ⟨by decide +kernel, by decide +kernel⟩

private def t37 := 0x2a5880f425098002081870c6ce0a12102a34491291247d01d3c20c17326868e182cb151e410932804003041839c362450508891a548488a03e78e882e60d191c3458c3a5119b1a64a91047c00414608240e943171e144a0024819a2c3911c3c4c421182cf13447071a2c481a002144971e943240e60804147c0110464a8d466ce94108458c3268c171074f1f40449244a8d1040a2849b381c3020600094268480f2a5868e1630d192e6041e3a80f92229522246142091470d860e0c101004ca211e40b151c3460b

set_option maxHeartbeats 800000000 in
theorem l37 : linked b37 t37 := by decide +kernel

private def u37_2 := 0x3434597183c9880e0022514591181248f940c1500148851992a78e91206c1031c70c8e186059028203010a90495465c511404c3843e012a14468b1d3c4879c060869b26891a41844c94100c78e3e2490416792974028d9a0484a9030742860e58e0d0004a234494592344c402203500a221461d4860f8938641a12c3cb9e081c3153638080284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d1c64c0c16508061014089488ca8a2e80887267c2250089096347491e383c103363469a2e2c6131e1c40400292a22c24c1f2418a200a900a34254c9e2274d900608e0e2c2c687364c7822e044a048689230888299227d280140cc1420707062a304213a78a8c1c18e14200cc00147d29922882a3086892048044822e4c79b1a1cb0b1084f1d284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d2240497384c38334510843c8c28e147cda40c2d2882a3c1222c34920326061d020090f1460d940c08c934214ea208344a0389438c4820b10068ca8e227cd171678001185430e3840a1806280253e44c8544111923491009025c10f266c38d16590883a785960e34d8f265c109029101234111854444ca53e280180640a1c0c386154220f1d2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e1e48c0a3618a19048499d0a111091a710074a90616100c8154638f912e68f0b02008112e24e0726681a12878205462871b3e1922516544021e5910d4048c193a3000126551060634d84481d1893e5c88a409428b3a60908420009a2008b141e6461e1c70a16461c10e381528644290182424fa40830f17222108100647832a4c81a167469b2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e1e40911422c609145cc040a1c3244a80f8d1c8d10206040162a20d192650d9c3a7880f224908c16284982e142060e9521f40386a2460c1000254b083268a13386cf1d46512a2166890826401201a4450c0a90e9f307048332590971e783842a1871b0005113488c6192220a0f067c712122c2253c80b9b1408d15426081d0c14b071a700802650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002044b89381c99a0684a1e081518a1c6cf864894595100879644350123064e8c00047923028d8628641212674284442469c401d2a41858403205518e3e44b9a3c2c0801e64b1404688000221098242cea50a290172224f87461120d360d106265461e383881a2a4c1991e04008425c88c3c902093e6090a40191054a38e02461ca161674d8d32386181640a080c042a4125519714450130e10f804a8511a2c74f121e701821a6cd0d165c60f2620380089451644604923e5030540052214664a9e3a4481b040c71c32609201a88b0f0420a8b4a9031f36385230a10f14420cd130e70497224061d0004d17227c7232a401882c312250e80e0d12882053a4d082325031b146090f16780802a4c322066c6a4088c39f1244ba0141529d1648c2110040103408a16323cf0c3838b140e8c11c1c942a20c80512307c48448786112e84400023cc832654d103a2cd8d284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d2e68f911c551832058424181d29c402468444742a12664106286cc0a1e48f0b0004c19404869644087951094586486cf8a1c1519e0884a1a061c99c2e248113a30080165838d363c99704240a44048d0446151113294f8a0060190287030e18550883c746150c38e10286018a0094f9132151044648d244024097043c99b0e345964220e9e284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d3434597183c9880e0022514591181248f940c1500148851992a78e91206c1031c70c8e186059028203010a90495465c511404c3843e012a14468b1d3c4879c060869b185430e3840a1806280253e44c8544111923491009025c10f266c38d16590883a785960e34d8f265c109029101234111854444ca53e280180640a1c0c386154220f1d2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e1c64c0c16508061014089488ca8a2e80887267c2250089096347491e383c103363469a2e2c6131e1c40400292a22c24c1f2418a200a900a34254c9e2274d900608e0e0e582863a40c212a6810a365d01e4a105892438f831e5041132311a42688e0d0200315081cf0f2e84b190624e183e75205182888d40088131048d0b4494a2336380012650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e2a307063850803300051f4a648a20a8c21a24812011208b931e6c6872c2c4213c74b0b1a1cd931e08b81128121a248c2220a6489f4a00503305081c1c18a8c1084e9e364089d3c54ca342900a00a18a1f2424c222c29284001c4131e30b8b1a681821c70e0f2478e9634890a5007c207268088a2e8ca894814086105080b3030719040c69b2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e26891a41844c94100c78e3e2490416792974028d9a0484a9030742860e58e0d0004a234494592344c402203500a221461d4860f8938641a12c3cb9e081c31536380801e70f123a68b2144012843e4c391405c51546904810a20310282c6183238182363481b3a44f192a8518148150140c48f98125912514002080e3c98c165cd0d040ce0e364089d3c54ca342900a00a18a1f2424c222c29284001c4131e30b8b1a681821c70e0f2478e9634890a5007c207268088a2e8ca894814086105080b3030719040c69b2c2c687364c7822e044a048689230888299227d280140cc1420707062a304213a78a8c1c18e14200cc00147d29922882a3086892048044822e4c79b1a1cb0b1084f1d2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e1e70f123a68b2144012843e4c391405c51546904810a20310282c6183238182363481b3a44f192a8518148150140c48f98125912514002080e3c98c165cd0d040ce0e288d1251648d13100880d402888518752183e24e190684b0f2e782070c54d8e02009a2469061132504031e38f89241059e4a5d00a36681212a40c1d0a1839638340012650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d2c2c687364c7822e044a048689230888299227d280140cc1420707062a304213a78a8c1c18e14200cc00147d29922882a3086892048044822e4c79b1a1cb0b1084f1d1a68b8b184c787101000a4a88b09307c90628802a4028d095327889d364018238387193030594201840502252232a28ba0221c99f08940224258d1d2478e0f040cd8d284cc9a1054b00020c122463869f40952060e142182e2848c1684892203ce1b3a7899434644162a04002068d10d1c80fa44a1c3040a5cc09142c62124447903670f1d2a183843c5c796420cc9c127cc243a302911480690042099a242d2a2465071b0200b070c14e982055082346c5202e94f0b084849f1c3c188286488c488d1131a7000132386181640a080c042a4125519714450130e10f804a8511a2c74f121e701821a6cd0d165c60f2620380089451644604923e5030540052214664a9e3a4481b040c71c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e48c0a3618a19048499d0a111091a710074a90616100c8154638f912e68f0b02008112e24e0726681a12878205462871b3e1922516544021e5910d4048c193a300012068a93066478100210972230f240824f982429006441528e3809187285859d36347992c5011a2000088426090b3a9428a405c8893e1d1844834d8344189951878e0e3434597183c9880e0022514591181248f940c1500148851992a78e91206c1031c70c8e186059028203010a90495465c511404c3843e012a14468b1d3c4879c060869b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032609201a88b0f0420a8b4a9031f36385230a10f14420cd130e70497224061d0004d17227c7232a401882c312250e80e0d12882053a4d082325031b146090f16780802a307063850803300051f4a648a20a8c21a24812011208b931e6c6872c2c4213c74b0b1a1cd931e08b81128121a248c2220a6489f4a00503305081c1c18a8c1084e9e2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e2e68f911c551832058424181d29c402468444742a12664106286cc0a1e48f0b0004c19404869644087951094586486cf8a1c1519e0884a1a061c99c2e248113a300802c503a304707250a883201448c1f121121e1844ba1100008f320c9953440e8b3634a930c8819b1a902230e7c4912e805054a7459230844010040d022858c8f3c30e0e2650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e1e40911422c609145cc040a1c3244a80f8d1c8d10206040162a20d192650d9c3a7880f224908c16284982e142060e9521f40386a2460c1000254b083268a13386cf1d2c1c3053a608154208d1b1480ba53c2c212127c70f0620a192231223444c69c0004a860e10f171e59083327049f3090e8c0a445201a40108266890b4a891941c6c0802650d191058a8100081a344347203e912870c10297302450b18849111e40d9c3c74a1332684152c00083048918e1a7d02548183850860b8a12305a1224880f386ce9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e40911422c609145cc040a1c3244a80f8d1c8d10206040162a20d192650d9c3a7880f224908c16284982e142060e9521f40386a2460c1000254b083268a13386cf1d2a183843c5c796420cc9c127cc243a302911480690042099a242d2a2465071b0200b070c14e982055082346c5202e94f0b084849f1c3c188286488c488d1131a70001364089d3c54ca342900a00a18a1f2424c222c29284001c4131e30b8b1a681821c70e0f2478e9634890a5007c207268088a2e8ca894814086105080b3030719040c69b1e40911422c609145cc040a1c3244a80f8d1c8d10206040162a20d192650d9c3a7880f224908c16284982e142060e9521f40386a2460c1000254b083268a13386cf1d165838d363c99704240a44048d0446151113294f8a0060190287030e18550883c746150c38e10286018a0094f9132151044648d244024097043c99b0e345964220e9e1e70f123a68b2144012843e4c391405c51546904810a20310282c6183238182363481b3a44f192a8518148150140c48f98125912514002080e3c98c165cd0d040ce0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206ce913c64aa1460520540503123e604964494500082038f26305973434103383879c3c48e9a2c851004a10f930e4501714551a412042880c40a0b1860c8e0608d8d1e64b1404688000221098242cea50a290172224f87461120d360d106265461e383881a2a4c1991e04008425c88c3c902093e6090a40191054a38e02461ca161674d8d1c64c0c16508061014089488ca8a2e80887267c2250089096347491e383c103363469a2e2c6131e1c40400292a22c24c1f2418a200a900a34254c9e2274d900608e0e383c91e3a58d22429401f081c9a02228ba32a252050218414202cc0c1c641031a6cd902274f15328d0a40280286287c9093088b0a4a10007104c78c2e2c69a060871c28591870438e054a1910a40609093e9020c3c5c88842040191e0ca93206859d1a6c995441818d36112074624f9722290250a2ce98242108002688022c50799187871c3434597183c9880e0022514591181248f940c1500148851992a78e91206c1031c70c8e186059028203010a90495465c511404c3843e012a14468b1d3c4879c060869b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j37_2A : half b37 (single b37 t37) u37_2 false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j37_2B : half b37 (single b37 t37) u37_2 true := by decide +kernel

theorem j37_2 : joined b37 (single b37 t37) u37_2 := combine j37_2A j37_2B

private def c37x0 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x1000f00e00000000000000000000d00c00b00a000009000008000007000000000000000006000005004000000000000003000000002001
     0x1000f00e00000000000000000000d00c00b00a000009000008000007000000000000000006000005004000000000000003000000002001
     [0x70014006081832b0019e047c100,0x3e0a0020452002060a0023c08002,0x801418b81002c080183c0800011f,0x8010386810024080085400100f02,0x803821281020408100b00810011e,0x261204009020403b00016141e003,
      0xa18140300828522020400418140,0x81001c081002c00044ec08100195,0x8100c85810030080160408100103,0x1f0038581000060a160400816003,0x801081c8002040800a0408100a02,0x801c240010204080602408100103,
      0x2f02000807028581020120c2c140,0x80100400840399060a0040e0e002,0x80002400e12040801820e0814140,0x10201781007c080149c08100f83] else
    plain 0x1000f00000000e00000000000000000000000000d00c00b00a009008007006000000000000000000000000005000000004003000000002001
     0x1000f00000000e00000000000000000000000000d00c00b00a009008007006000000000000000000000000005000000004003000000002001
     [0x800c103802010313001020500100,0x7001400608409060a0028008002,0x81001c0350204080181038000140,0x810019a810204080083030102002,0x40a002040c1820408100060c102,0x806c14080086050e080020c0a002,
      0x370014080301070a001020418140,0x81001031b0204000143828100189,0x810010d0702000801c2828100483,0x81001840d0004080086038100402,0x8100186080204080301038100108,0xe0c10300103031b0200280681c0,
      0x61c100061820d07020023502003,0x408002040c1820408140060c102,0x800010707020408100d828102003,0x1001030f02040806e00281001c0]),
   []⟩

private def f37x0 := (play (single b37 t37) (single b37 t37) true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v37x0A : screenRow f37x0 c37x0 false (f37x0.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v37x0B : screenRow f37x0 c37x0 true (f37x0.pool true) := by decide +kernel

theorem v37x0 : screen f37x0 c37x0 := ⟨v37x0A,v37x0B⟩

private def c37x1 : Cert :=
  ⟨8,(fun a => if a then
    plain 0xf00000000000000ef0ee0000ed0000000000000000ec0000eb0000ea0000e90000e80e70000000000000000000e60e50e40000000000e30e20000e10000000000e00df0de0000000000000000dd0000dc0000db0000000000da0d90000d80000000000000000d70d60000d50000000d40d30d20d10000000d00000000000000000000000000cf0ce0cd0cc0cb0ca0c90000000000000000000000000000c80000000c70c60000000c50c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30000000000000c20c10000000000000000000000c00000bf0000be0000bd0bc0bb0ba0000000000000000000b90b80b70000000000b60b50b40b30000000b20000000000000000000000000b10b00af0ae0ad0ac0ab0aa0000000000000000000000000a90000000000a80000000a70a60000a50000000000a40a30a20000000000000000a10000a000009f00009e00009d09c00009b00000000000000009a09900000000000009809700009600000000009509409300000000000000009200009100009000008f00008e08d00008c00000000000000000008b00008a00000008908800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008708600008500000000000000008408300000000000000000000000008208100000000000008007f00007e07d00000007c07b07a07900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007800000000000007700000007600000000000000007500007400007300007207107006f00000000000000000006e06d06c00000000006b06a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006906800006706600000000000006506400000000000000000000000006306200000000000006106000005f00000000005e05d05c05b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a00000000000005905800005700000000000000005600005500005400005305205100000000000000000000005004f04e00000000004d04c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000000000004a04900004800000000000000004700000000004600004504404304200000000000000000004104003f00000000003e03d03c03b00000003a00000000000000000000000003903800003703603503403300000000000000000000000003200000003103000000002f02e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d02c00002b02a00000000000002900000000000000000000000000002802700000000000002602500002402300000002202102001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d01c01b00000000000000001a00001900001800001700001601500001400000000000000001301200001100000001000000f00000e00d00000000000000000c00000b00a000009000008000007000006000000000000000005004003000000000002000000000000001
     0x1000f00e00000000000000000000d00c00b00a000009000008000007000000000000000006000005004000000000000003000000002001
     [0x20002000000000002000000000000,0x40004000000000006000000000000,0xa0006000000000005000000000000,0x20002000000000002000000000000,0x20002000000000002000000000000,0x60008000000000082000000000000,
      0x50005000000000007000000000000,0x20002000000000002000000000000,0x20002000000000002000000000000,0x20002000000000002000000000000,0x30003000000000003000000000000,0x6006d000000000005000000000000,
      0x940007000000000007000000000000,0x20002000000000002000000000000,0x20002000000000002000000000000,0x200000002000000020000000000,0x40000000b000000070000000000,0x8300000007000000090000000000,
      0x300000003000000030000000000,0x300000003000000030000000000,0x600000004000000040000000000,0x300000003000000030000000000,0x600000095000000060000000000,0x300000003000000030000000000,
      0x200000002000000020000000000,0x200000002000000020000000000,0x4000000070000006c0000000000,0x600000005000000050000000000,0x300000003000000030000000000,0x200000002000000020000000000,
      0x2000000040300060200000308000000,0x2000000020200020200000202000000,0x3000000030200030300000302000000,0x3000000030200030300000302000000,0x2000000040300040200000304000000,0x2000000020200020200000202000000,
      0x2000000038a00030200000403000000,0x600000005a6000f7800000505000000,0x6000000050200bbaf00000502000000,0x2000000040300050200000354000000,0x2000000030400030200005e03000000,0x2000000720300750200000304000000,
      0xc8000000b102004b0c0000c602000000,0x2000000030400030200000603000000,0x2000000050700060200000605000000,0x2000000070300050200000300080000,0x3000000020300020300000200020000,0x40000000e770004a500000700040000,
      0xc7000000490d00b2030000c900030000,0x2000000020200020200000200020000,0x3000000030300030300000300030000,0x7000000070300040600000300040000,0x2000000040300050200000300540000,0x5f000000020300020400000200020000,
      0x4000000bcb000040300000700030000,0x2000000050300050200000300050000,0x7000000020300020500000200020000,0x2000000020200020200000200020000,0x4000000020300028b00000200020000,0x2000000760300710200000300050000,
      0x3000000030203030408000002060000,0x2000000030302030202000003030000,0x5000000050e040803030000c9030000,0x30000000302030304b9000002050000,0x2000000030302030202000003030000,0x400000004029e060704000002040000,
      0x5b000000060204070303000002030000,0x200000003c4020302020000035e0000,0x5000000050505050303000005030000,0x4000000040205be0303000002030000,0x6000000060209060706000002060000,0x4000000080507060303000007030000,
      0x3000000030203034c04000002040000,0x2000000ae04027e0202000004030000,0x70000000702044e0405000002c60000,0x20600020502005c000000000200,0x302000203020002000000000300,0x304000305040002000000000300,
      0x4f70000205020007000000000500,0x802000203020002000000006c00,0x80600b405050002000000000500,0xb05000203020003000000000800,0x304000304040002000000000300,0x404000404040002000000000400,
      0x305000309850005000000000200,0x379000380080008000000000200,0x5905000553060002000000000a00,0x408000206020006000000000400,0x705000503030002000000000400,0x80a000604050004000000000200,
      0x5a0000000000000c0300000003,0x2000000000000020200000002,0x2000000000000020200000002,0x2000000000000020200000002,0x52000000000000030400000082,0x2000000000000020200000002,
      0x9000000000000070300000003,0x5000000000000030400000007,0x900000000000004080000000c,0x5000000000000050300000003,0x2000000000000020200000002,0x6000000000000060600000005,
      0x700000000000003b900000005,0x2000000000000020200000002,0xa0000000000005c0300000003,0x3070003030200030000000402050000,0x2020002020200020000000202020000,0x50300046e0200040000000302070000,
      0x6060004050800040000000405060000,0x4020002020300020000000204020000,0x50a0005050800050000000705050000,0x50300040603000400000003a5070000,0xe02000202a400020000000204020000,0x40300b3040200060000000302040000,
      0x8030006070300d3000000038b780000,0x3040003030200030000004c02040000,0x3860003030200030000000702050000,0x4030007040300050000000304040000,0xc5020002020300020000000204020000,0x3050003034800030000000403af0000,
      0x2a70000050600000200030907030000,0x2020000020200000200020202020000,0x3020000030200000300020302030000,0x3020000030200000300020302030000,0x2060000050600000200050606060000,0x2030000040300000200850306080000,
      0x602000005020000060002be02bb0000,0x2040000046f00000200030406030000,0x2030000040300000200090371050000,0x6060000050400000600044e04750000,0x2050000070500000200037eb2030000,0xad020000bd020000d300020b024b0000,
      0x2030000500300000200060307060000,0x2020000020200000200020202020000,0x2040000040700000200030408030000,0x20000020200000000020200000200,0x30000080200000000800300000200,0x50000030200000000039e00000200,
      0x20000020400000000030200000400,0x40000040500000000530600009500,0x20000020400000000040200000400,0x50000030500000000030700000700,0x470000030200000000030400000200,0x40000038400000000030500000500,
      0x30000a80200000000040300000200,0x30000060200000000060300000200,0x40000030400000000030400000400,0x20000020400000000030200000400,0x400000409000000000b0500000500,0x30000050300000000050300000300,
      0x5000000020006020300020204020000,0x2000000030002030200030303030000,0x6000000020084020300020204020000,0x2000000070002050200b40505030000,0x2000000040002050200060405050000,0x4a000000020005020300020204020000,
      0x2000000d200020602000709778a0000,0x5000000050007040800040707040000,0x2000000040002070200050406a60000,0x300000003000303a400030f03040000,0x2000000030002030200030503050000,0x600000004000a040800040404040000,
      0x40000000200040248000202b0020000,0x20000000400026f0200050406030000,0x200000003000203020003c403050000,0x2000003000302030200000303030000,0x80000020002a8040600000302060000,0xbf0000030007030403000007bc030000,
      0x2000002000202020200000202020000,0x7000004000307040700000307070000,0x3000003000303030300000303030000,0x2000008000302050200000304720000,0x7f000002000204060400000302b10000,0x4d000004000706040500000776050000,
      0xa00000300d203bd030000ae49030000,0x2000087000302050200000309070000,0x5000002000205050600000302090000,0x2000002000202020200000202020000,0x5000002000205046e00000302070000,0x2000006000302500200000307060000,
      0x20200020000000202020000000002,0x45d00030000000202070000000002,0x70700030000000305090000000004,0x50300050000000202040000000002,0x810900090000000202790000000002,0x51030007000000045a04000000000b,
      0x50300050000000505050000000005,0x80400870000000202040000000002,0x40600030000000352700000000004,0x4030004000000b308060000000004,0x2020002000000030a040000000008,0x2020002000000030903000000006d,
      0x40300040000000202050000000002,0x405000400000007090b0000000003,0x20200020000000406040000000005,0x3000002000000000000030000000300,0x200000c000000000000590000000200,0x3000003000000000000030000000300,
      0x6000007000000000000070000000400,0x2000002000000000000020000000200,0x3000003000000000000030000000300,0x4000002000000000000040000000600,0x2000004000000000000040000000200,0x9000005000000000000080000000c00,
      0x3000003000000000000030000000300,0x50000020000000000004f0000008300,0x200005d0000000000000a0000000200,0x2000002000000000000020000000200,0x2000006000000000000080000000200,0xba000002000000000000060000000400,
      0x2000081000002090200000000000002,0x3000002000003020300000000000003,0x400000a000005050800000000000004,0x2000007000002070200000000000002,0x4000002000047020300000000000003,0x5000002000004020400000000000005,
      0x2000005000002a70200000000000002,0x4000002000005028600000000000004,0x6000002000004020400000000000006,0x3000005000003030500000000000005,0x3000002000003020500000000000005,0x7000051000004050400000000000094,
      0x2000004000002040200000000000002,0x9f000002000004020300000000000003,0x3000002000003020500000000000004,0x20200020200020200000202020000,0x20900020500020300000207020000,0x20500024a00020300000204020000,
      0x40200040200040400000402040000,0x80700070600070300000707030000,0x60200060200090400000502060000,0x40200bf0200040300000402030000,0x2ba00020500020300000204020000,0x50200060200070300005b02030000,
      0x2030002030002c50000025f020000,0x20200020200020200000202020000,0x9f0500070600050300000504030000,0x40200090200040f00000402c80000,0x504004d04000603000006c7030000,0x302007f0200ad0400000302050000] else
    plain 0xf00000000000000ef0ee0000ed0000000000000000ec0000eb0000ea0000e90e80000e70000000000000000000e60e50e40000000000e30e20000e10000000000e00df0de0000000000000000dd0000dc0000db0000da0000000d90000d80000000000000000d70d60000d50000000d40d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d20d10000000000000000000000000000000000d00cf0ce0cd0cc0cb0ca0c90000000000000000000000000c80000000c70c60000000c50c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30000000000000c20c10000c00000000000000000bf0000be0000bd0000bc0bb0ba0b90000000000000000000000b80b70000000000b60b50000b40000000000b30b20b10000000000000000b00000af0000ae0000ad0000ac0ab0000aa0000000000000000a90000000a80000000a70a60000a50000000000a40000a30000000000000000a20000a10000a000009f00009e09d00009c00000000000000009b09a00009900000009809709600000000000000009500009400000000000000009300009200009100009008f08e08d00000000000000000008c08b08a00000000008908800008700000000008600008500000000000000008400008300008200008100008007f00007e00000000000000007d07c00007b00000007a07907800000000000000007700007600000000000000007500007400007300007207107006f00000000000000000006e06d06c00000000006b06a00006900000000006806706600000000000000006500006400006300006200006106000005f00000000000000005e00000005d00000005c05b05a00000000000005905800005700000000000000005600005500005400005305205105000000000000000000000004f04e00000000004d04c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b04a00000004900000000000000000000000004804704604504404304204100000000000000000000000000000000004003f00000003e03d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c03b03a00000000000000000003900003803700003600003500003400000000000000003300003203100000000000003000000002f02e02d00002c02b00000000000000002a00002900000002800002700002600002500000000000000002402302200000000002100000000002001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01d00001c01b00000000000001a01900000000000000000000000001801700000000000001601500001401300000001201101000000000000f00e00000d00c00000000000000b00a000000000000000000000000009008000000000000007006000005004000000003002000001
     0x1000f00000000e00000000000000000000000000d00c00b00a009008007006000000000000000000000000005000000004003000000002001
     [0x2000000020000000002000000020000,0x2000000020000000002000000020000,0x2000000020000000002000000020000,0x3000000030000000003000000030000,0x60000007c0000000005000000050000,0x4000000040000000006000000b70000,
      0x2000000020000000002000000020000,0x6000000080000000006000000040000,0x3000000030000000003000000030000,0x2000000020000000002000000020000,0x5000000070000000009000000060000,0x3000000030000000003000000030000,
      0xb6000000070000000005000000050000,0x400000004000000007b000000070000,0x2000000020000000002000000020000,0x20002000000000000020002000000,0x20002000000000000020002000000,0x20002000000000000020002000000,
      0x6007d000000000000050005000000,0x30003000000000000030003000000,0x20002000000000000020002000000,0x400040000000000000600b8000000,0x30003000000000000030003000000,0x60008000000000000060004000000,
      0x50007000000000000090006000000,0x20002000000000000020002000000,0xb50007000000000000050005000000,0x30003000000000000030003000000,0x20002000000000000020002000000,0x400040000000000007a0007000000,
      0x2020002000303020200000003000002,0x2020002000202020200000002000002,0x6070006000402608d00000002000004,0x20200020006a1020200000006000002,0x306000500ac640503000000d1000003,0x5050005000505050500000005000005,
      0x7030003000402030700000002000004,0x45030003000402030500000002000004,0x45700040005cd040700000005000005,0x40300030007060305000000060000b7,0x20200020006c1020200000006000002,0x5060098000508090700000005000004,
      0x2020002000606020200000006000002,0x2020002000505020200000005000002,0x403000300690b0390000000d0000009,0x2020000020202020200000000020200,0x2020000020303020200000000030200,0x70600000602048c6100000000020400,
      0x60300000565ab030500000000d00300,0x202000002a006020200000000060200,0x5050000050505050500000000050500,0x3070000030204070300000000020400,0x3460000030204050300000000020400,0x5604000004cc05070400000000050500,
      0x304000003060705030000000006b800,0x202000002c006020200000000060200,0x6050000990805070900000000050400,0x2020000020505020200000000050200,0x2020000020606020200000000060200,0x3040000030b68910300000000d10900,
      0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,
      0x300000000000000000000000000,0x300000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,0x200000000000000000000000000,
      0x4000000000000000000000000000,0x300000000000000000000000000,0x300000000000000000000000000,0x2000002020000000000000000000200,0x7000003580000000000000000000300,0x9b000003070000000000000000000300,
      0x3000005030000000000000000000500,0x3000044030000000000000000000800,0x3000005030000000000000000000500,0x4000008080000000000000000000900,0x6000003060000000000000000000300,0x3000004030000000000000000000600,
      0x2000002020000000000000000000200,0x2000002020000000000000000000200,0xa00000a880000000000000000007a00,0x3000004030000000000000000000500,0x5000004060000000000000000000600,0x2000002020000000000000000000200,
      0x70055030000000000000000000003,0x20002020000000000000000000002,0x9a0007030000000000000000000003,0x30003050000000000000000000005,0x30003430000000000000000000008,0x40008080000000000000000000009,
      0x30003050000000000000000000005,0x60006030000000000000000000003,0x30003040000000000000000000006,0x20002020000000000000000000002,0x20002020000000000000000000002,0xa00890a000000000000000000007b,
      0x50006040000000000000000000006,0x30003040000000000000000000005,0x20002020000000000000000000002,0x2020000000202020000000002020000,0x7060000000203070000000003020000,0x4cb0000000274040000000004020000,
      0x4040000000302040000000002030000,0x6070000000303060000000003030000,0x4050000000602040000000002050000,0xe6600000004029d00000000028d0000,0x620d00000003039c0000000003030000,0x4040000000204040000000004020000,
      0x4a30000000502040000000002900000,0xa9030000000204030000000061020000,0x2020000000202020000000002020000,0x4070000000704040000000004060000,0x7c30000000302070000000002030000,0x4030000004202030000000002050000,
      0x6070000000302000700000002030000,0x2020000000202000200000002020000,0xca040000007302000400000002040000,0x7060000000303000600000003030000,0x4040000000203000400000003020000,0x5040000000206000400000005020000,
      0xd630000000303009d00000003030000,0x670e0000000204009c0000008c020000,0x4040000000402000400000002040000,0xa2040000000205000400000091020000,0x3aa0000000402000300000002600000,0x2020000000202000200000002020000,
      0x7040000000407000400000006040000,0xc2070000000203000700000003020000,0x3040000000241000300000005020000,0x2020000000200020200000002020000,0x2020000000600020200000006070000,0x4030000000500037400000005cd0000,
      0x2020000000500020200000005050000,0x2020000000600020200000006060000,0x3040000000400070300000005040000,0x393000000970005030000000f640000,0x20200000096000202000000680c0000,0x4030000000500030500000005050000,
      0x38e0000000500040300000005a10000,0x6b0300000002000304000000ab020000,0x3030000000200030300000003020000,0x5070000000500060500000005060000,0x2020000000600020200000006c10000,0x3040000000200410300000005020000,
      0x2020000000006020200000007060000,0x2020000000002020200000002020000,0x30400000000057303000000cc050000,0x2020000000006020200000006060000,0x2020000000005020200000005050000,0x4030000000004030700000004050000,
      0x202000000009702020000000c690000,0x920300000000960305000000650f0000,0x3040000000005050300000005050000,0x8f0300000000050304000000a0050000,0x36a0000000002040300000002ac0000,0x3030000000002030300000002030000,
      0x7050000000005050600000006050000,0x20200000000060202000000c0060000,0x4030000000002034200000002050000,0x2580006000002,0x2020002000002,0x2060099000002,
      0x4020002000004,0x43020002000009,0x8090005000008,0x4020002000004,0x2070007000002,0x5020002000007,
      0x2030003000002,0x2020002000002,0xb88000a00007c,0x5060004000007,0x4020002000004,0x3020002000003,
      0x2020000020200,0x55020000060200,0x6020000980200,0x2040000020400,0x2440000020900,0x2040000020400,
      0x9080000050800,0x7020000070200,0x2050000020700,0x3020000030200,0x2020000020200,0x890b00000a7d00,
      0x2040000020400,0x6050000040700,0x2030000020300,0x200000000,0x200000000,0x200000000,
      0x200000000,0x4000000000,0x200000000,0x200000000,0x300000000,0x300000000,
      0x200000000,0x200000000,0x200000000,0x200000000,0x300000000,0x300000000,
      0x2000000000202020202000002020200,0x3000000000203030302000003020300,0xce00000000028e630a02000005020800,0x4000000000302040403000002030200,0x6000000000303070703000003030300,0x400000000080604099a000004060400,
      0x700000000030207c303000002030200,0x700000000020406060200000502b500,0x400000000050604cb05000004570400,0x3000000000204050302000046020500,0x3000000000206050302000006020500,0x4000000000404040404000004040400,
      0xcf000000000402aa6604000002070200,0x700000000030307a303000003030300,0x3000000006a93050307000007060500,0x30000000302030300020002030003,0x20000000202020200020002020002,0xcf0000008f020a6200020002050008,
      0x60000000303070700030003030003,0x40000000203040400030003020002,0x400000006080904009b0006040004,0x70000000203c20700030003020002,0x700000004020606000200020500b6,0x40000000605ca0400050056040004,
      0x30000000402030500020002450005,0x30000000602030500020002060005,0x40000000404040400040004040004,0x70000000303a20700030003030003,0xce000000020467a900040007020002,0x3000000926b030500070006070005]),
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,
    ⟨⟨0,10,-9⟩,⟨0,1,1⟩⟩,⟨⟨0,10,9⟩,⟨0,1,-1⟩⟩,⟨⟨0,15,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨0,15,1⟩,⟨0,0,1⟩⟩,⟨⟨1,2,2⟩,⟨1,0,0⟩⟩,⟨⟨1,12,12⟩,⟨1,0,0⟩⟩,
    ⟨⟨2,-11,4⟩,⟨-5,-1,0⟩⟩,⟨⟨2,-1,4⟩,⟨0,-1,0⟩⟩,⟨⟨2,4,-11⟩,⟨-5,0,-1⟩⟩,
    ⟨⟨2,4,-1⟩,⟨0,0,-1⟩⟩,⟨⟨2,4,29⟩,⟨-14,0,1⟩⟩,⟨⟨2,29,4⟩,⟨-14,1,0⟩⟩,
    ⟨⟨3,-64,6⟩,⟨-21,-1,0⟩⟩,⟨⟨3,-4,-4⟩,⟨-1,-1,0⟩⟩,⟨⟨3,-4,36⟩,⟨-1,-1,0⟩⟩,
    ⟨⟨3,6,-64⟩,⟨-21,0,-1⟩⟩,⟨⟨3,36,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,
    ⟨⟨5,0,-36⟩,⟨-7,0,-1⟩⟩,⟨⟨5,0,-4⟩,⟨1,0,1⟩⟩,⟨⟨5,0,4⟩,⟨1,0,-1⟩⟩,
    ⟨⟨5,0,36⟩,⟨-7,0,1⟩⟩,⟨⟨7,-26,14⟩,⟨-11,-3,0⟩⟩,⟨⟨7,14,-26⟩,⟨-11,0,-3⟩⟩,
    ⟨⟨8,-9,-9⟩,⟨-1,-1,0⟩⟩,⟨⟨8,-9,6⟩,⟨-1,-1,0⟩⟩,⟨⟨8,6,-9⟩,⟨-4,4,-1⟩⟩,
    ⟨⟨9,-12,8⟩,⟨-3,-3,-1⟩⟩,⟨⟨9,8,-12⟩,⟨1,-1,0⟩⟩,⟨⟨10,-25,-52⟩,⟨-42,-21,2⟩⟩,
    ⟨⟨10,-25,52⟩,⟨-42,-21,-2⟩⟩,⟨⟨10,-20,-19⟩,⟨-2,-2,1⟩⟩,⟨⟨10,-20,19⟩,⟨-2,-2,-1⟩⟩,
    ⟨⟨10,-5,-4⟩,⟨0,-1,1⟩⟩,⟨⟨10,-5,4⟩,⟨0,-1,-1⟩⟩,⟨⟨10,5,-4⟩,⟨0,1,1⟩⟩,
    ⟨⟨10,5,4⟩,⟨0,1,-1⟩⟩,⟨⟨10,20,-19⟩,⟨2,0,1⟩⟩,⟨⟨10,20,19⟩,⟨2,0,-1⟩⟩,
    ⟨⟨10,25,-52⟩,⟨-42,21,2⟩⟩,⟨⟨10,25,52⟩,⟨-42,21,-2⟩⟩,⟨⟨12,-6,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨12,-1,-6⟩,⟨0,-1,0⟩⟩,⟨⟨12,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨12,9,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨13,-24,-24⟩,⟨-11,-6,0⟩⟩,⟨⟨14,-52,23⟩,⟨121,33,1⟩⟩,⟨⟨14,23,-52⟩,⟨5,-3,0⟩⟩,
    ⟨⟨15,0,-8⟩,⟨-1,0,-2⟩⟩,⟨⟨15,0,8⟩,⟨-1,0,2⟩⟩,⟨⟨18,-149,-99⟩,⟨58,7,0⟩⟩,
    ⟨⟨18,-99,-149⟩,⟨165,33,-2⟩⟩,⟨⟨22,4,19⟩,⟨-9,45,1⟩⟩,⟨⟨22,19,4⟩,⟨-6,7,0⟩⟩,
    ⟨⟨23,-14,-14⟩,⟨-3,-5,0⟩⟩,⟨⟨25,-10,-14⟩,⟨-3,-9,1⟩⟩,⟨⟨25,-10,14⟩,⟨-3,-9,-1⟩⟩,
    ⟨⟨25,10,-14⟩,⟨3,-6,1⟩⟩,⟨⟨25,10,14⟩,⟨3,-6,-1⟩⟩,⟨⟨26,7,52⟩,⟨3,-11,0⟩⟩,
    ⟨⟨26,52,7⟩,⟨3,0,-11⟩⟩,⟨⟨27,-46,-36⟩,⟨-17,-10,0⟩⟩,⟨⟨27,-36,-46⟩,⟨5,5,-1⟩⟩,
    ⟨⟨27,4,24⟩,⟨-1,7,0⟩⟩,⟨⟨27,24,4⟩,⟨-1,1,1⟩⟩,⟨⟨41,-208,-68⟩,⟨-71,-14,0⟩⟩,
    ⟨⟨41,-188,112⟩,⟨-55,-12,0⟩⟩,⟨⟨41,-68,-208⟩,⟨5,3,0⟩⟩,⟨⟨41,112,-188⟩,⟨41,-15,0⟩⟩,
    ⟨⟨45,0,-46⟩,⟨-1,0,-1⟩⟩,⟨⟨45,0,46⟩,⟨-1,0,1⟩⟩,⟨⟨46,-28,-23⟩,⟨33,55,-1⟩⟩,
    ⟨⟨46,-23,-28⟩,⟨0,-11,9⟩⟩,⟨⟨50,-165,-51⟩,⟨-100,-30,-1⟩⟩,⟨⟨50,-165,51⟩,⟨-100,-30,1⟩⟩,
    ⟨⟨50,-20,-23⟩,⟨-7,-21,3⟩⟩,⟨⟨50,-20,23⟩,⟨-7,-21,-3⟩⟩,⟨⟨50,20,-23⟩,⟨7,-14,3⟩⟩,
    ⟨⟨50,20,23⟩,⟨7,-14,-3⟩⟩,⟨⟨50,165,-51⟩,⟨-100,30,-1⟩⟩,⟨⟨50,165,51⟩,⟨-100,30,1⟩⟩,
    ⟨⟨53,6,36⟩,⟨-1,9,0⟩⟩,⟨⟨53,36,6⟩,⟨17,-25,0⟩⟩,⟨⟨65,-970,-74⟩,⟨225,15,1⟩⟩,
    ⟨⟨65,-970,74⟩,⟨225,15,-1⟩⟩,⟨⟨65,-100,-188⟩,⟨225,150,-2⟩⟩,⟨⟨65,-100,188⟩,⟨225,150,2⟩⟩,
    ⟨⟨65,100,-188⟩,⟨225,-150,-2⟩⟩,⟨⟨65,100,188⟩,⟨225,-150,2⟩⟩,⟨⟨65,970,-74⟩,⟨225,-15,1⟩⟩,
    ⟨⟨65,970,74⟩,⟨225,-15,-1⟩⟩,⟨⟨79,8,208⟩,⟨-1,10,0⟩⟩,⟨⟨79,208,8⟩,⟨79,-30,0⟩⟩,
    ⟨⟨90,-45,-149⟩,⟨0,-53,16⟩⟩,⟨⟨90,-45,149⟩,⟨0,-53,-16⟩⟩,⟨⟨90,45,-149⟩,⟨0,53,16⟩⟩,
    ⟨⟨90,45,149⟩,⟨0,53,-16⟩⟩,⟨⟨97,-686,-686⟩,⟨-99,-14,0⟩⟩,⟨⟨102,-51,139⟩,⟨0,-30,-11⟩⟩,
    ⟨⟨102,139,-51⟩,⟨15,-11,0⟩⟩,⟨⟨119,8,188⟩,⟨-1,15,0⟩⟩,⟨⟨119,188,8⟩,⟨79,-50,0⟩⟩,
    ⟨⟨130,-75,-99⟩,⟨-80,-140,1⟩⟩,⟨⟨130,-75,99⟩,⟨-80,-140,-1⟩⟩,⟨⟨130,75,-99⟩,⟨-80,140,1⟩⟩,
    ⟨⟨130,75,99⟩,⟨-80,140,-1⟩⟩,⟨⟨138,-99,-59⟩,⟨-100,-140,1⟩⟩,⟨⟨138,-59,-99⟩,⟨3,7,0⟩⟩,
    ⟨⟨143,586,766⟩,⟨209,-51,0⟩⟩,⟨⟨143,766,586⟩,⟨75,-14,0⟩⟩,⟨⟨162,-51,59⟩,⟨120,380,-1⟩⟩,
    ⟨⟨162,59,-51⟩,⟨-4,11,0⟩⟩,⟨⟨169,-112,-92⟩,⟨-55,-83,0⟩⟩,⟨⟨169,-92,-112⟩,⟨-43,-79,0⟩⟩,
    ⟨⟨175,-80,-112⟩,⟨-225,-495,2⟩⟩,⟨⟨175,-80,112⟩,⟨-225,-495,-2⟩⟩,⟨⟨175,80,-112⟩,⟨-225,495,2⟩⟩,
    ⟨⟨175,80,112⟩,⟨-225,495,-2⟩⟩,⟨⟨191,-68,92⟩,⟨-21,-59,0⟩⟩,⟨⟨191,92,-68⟩,⟨-13,27,0⟩⟩,
    ⟨⟨287,574,734⟩,⟨289,0,-113⟩⟩,⟨⟨287,734,574⟩,⟨289,-113,0⟩⟩,⟨⟨383,-634,-634⟩,⟨293,177,0⟩⟩,
    ⟨⟨383,466,766⟩,⟨-73,60,0⟩⟩,⟨⟨383,766,466⟩,⟨-73,0,60⟩⟩,⟨⟨415,-670,-574⟩,⟨2415,1495,1⟩⟩,
    ⟨⟨415,-670,574⟩,⟨2415,1495,-1⟩⟩,⟨⟨415,670,-574⟩,⟨2415,-1495,1⟩⟩,⟨⟨415,670,574⟩,⟨2415,-1495,-1⟩⟩,
    ⟨⟨527,-586,574⟩,⟨-149,-134,0⟩⟩,⟨⟨527,574,-586⟩,⟨-171,157,0⟩⟩,⟨⟨607,-686,334⟩,⟨-165,-146,0⟩⟩,
    ⟨⟨607,334,-686⟩,⟨-115,209,0⟩⟩,⟨⟨737,74,634⟩,⟨-25,249,0⟩⟩,⟨⟨737,634,74⟩,⟨277,-322,0⟩⟩,
    ⟨⟨785,-70,-574⟩,⟨575,6440,1⟩⟩,⟨⟨785,-70,574⟩,⟨575,6440,-1⟩⟩,⟨⟨785,70,-574⟩,⟨575,-6440,1⟩⟩,
    ⟨⟨785,70,574⟩,⟨575,-6440,-1⟩⟩,⟨⟨815,-530,-74⟩,⟨-195,-300,1⟩⟩,⟨⟨815,-530,74⟩,⟨-195,-300,-1⟩⟩,
    ⟨⟨815,530,-74⟩,⟨-195,300,1⟩⟩,⟨⟨815,530,74⟩,⟨-195,300,-1⟩⟩,⟨⟨913,-334,-74⟩,⟨15,41,0⟩⟩,
    ⟨⟨913,-74,-334⟩,⟨3,37,0⟩⟩]⟩

private def f37x1 := (refineRows f37x0 (play (extend b37 (single b37 t37) u37_2) (single b37 t37) true) c37x0 (prev b37) alone)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v37x1A : checkRows f37x1 c37x1 120 bound false (f37x1.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v37x1B : checkRows f37x1 c37x1 120 bound true (f37x1.pool true) := by decide +kernel

theorem v37x1 : valid f37x1 c37x1 120 bound := ⟨v37x1A,v37x1B⟩

theorem ban37 {m : ℕ} (h : Stuck m) (sp : Split 37 m) : False := by
  have e : Enough true b37.p m := enough_split sp
  have r1 := single_tracks h.g b37o l37
  have r2 := extend_tracks h.g b37o l37 e r1 j37_2
  have t0 := (plays b37o l37 r1 r1 e)
  have t1 := refined h.g t0 (plays b37o l37 r2 r1 e) longer (same _ _) v37x0 rfl
  exact exclude t1 h.g v37x1 (squarefree h.g) (by have := h.md;omega) h.lt

end Ten

namespace Ten

private def b43 := makeBook 43 1 16 0x1c5890f22a41234a112281a64a0834243172a9901f068558b369d11c3c3001826283900a75501 0x2013a652a11a24a910a03260e1d2e58f9e36688901a30a941c3c992162838612201820a115aa
  [9880237,639667,39470767,20334257,36325041,3557039,26857101,5688979,30002835,27709069,
    6731440,17413808,11063985,33018543,45627059,42481325,4769452,41404084,43569839,7852721,
    30983860,24626860,44613292,25673396,8958641,31961775,28884660,16236204,13127341,2641587,
    12104367,21476017,22466224,19517104,14268045,38188691,35239571,37140109,23740079,15089329,
    34225841,40255151,1491635,18465453]

set_option maxHeartbeats 800000000 in
theorem b43o : Sound b43 := ⟨by decide +kernel, by decide +kernel⟩

private def t43 := 0x10241823c7d5aa00054293874b9630650a0285478e20452a4183420526493273669123142c38612201033e7952b02014a83a70b1732610212a5070f22412251a30284244d3a6346d1a21628307185c21c208530036ac9a8140c3881e5111e4a61219467c7150c2458224a4d2a4e048a00a746961a5829d228138134a892916083091c5519f486529844787940e2050326a0dab4c0082108706170e1850b448cd9a4c9c992081460d4a908111e38a154280c192e58e1d50a400156a8f1f06084090c1c58a4688d1b4e989130a1068c48948901c3ca944084c982c5ce9c52a008054acf9e040c488

set_option maxHeartbeats 800000000 in
theorem l43 : linked b43 t43 := by decide +kernel

private def c43 : Cert :=
  ⟨7,(fun a => if a then
    plain 0xe00000000000000d00000000c00b00a000000000000009000000000000008000000007000000000000000000006005004003000002000001000000000000
     0xe00000000000000d00000000c00b00a000000000000009000000000000008000000007000000000000000000006005004003000002000001000000000000
     [0x387041618505241050408100,0x1820408103040c1020710002,0x1820408103040c1020602202,0x30204081030418102000c182,0x483040c40304101000408105,0x240206081020a100020408102,
      0x2103060c30308002040c0c1c9,0x302060810200102820408102,0x1830410380040c103060c185,0x306051c00704181080408143,0x1830402384040c1030408105,0x1820008102060c1820408102,
      0x180040c303040c1030408107,0x3060c3030d0a4090c0c187] else
    plain 0xc00b00000000000000a009000000008007000000000000000000000000000000000000000000000000000000000000006005000000004003000000000000002001
     0xc00b00000000000000a009000000008007000000000000000000000000000000000000000000000000000000000000006005000000004003000000000000002001
     [0x801020406141850408200,0x9042040a0c2830408004,0xa1410204081020600102,0xa141020408102000c102,0x41010305141000408185,0x8081828c080020408283,
      0x41010304001450408185,0x808182000a3020408283,0x40c100040c1030408204,0x60800206081820408204,0x80010304101040a16084,0x1018208082020a14240]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,
    ⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,⟨⟨6,-13,-3⟩,⟨-2,-1,0⟩⟩,⟨⟨6,-3,-13⟩,⟨0,4,-1⟩⟩,
    ⟨⟨14,3,3⟩,⟨-1,5,0⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v43 : valid (play (single b43 t43) (single b43 t43) true) c43 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban43 {m : ℕ} (h : Stuck m) (sp : Split 43 m) : False := by
  have r1 := single_tracks h.g b43o l43
  exact blocked h sp b43o l43 r1 r1 v43

end Ten

namespace Ten

private def b47 := makeBook 47 2 18 0x1c681081a18a17507060a1e4ce9f468131b00acaa4241c2a23245684065939e58bd4aa30252901685701 0x3a7068c4894b17428152b06093a636697ae3e7830750a48900200a9412216ac081478e306450b4688992
  [28921517,478899,47697615,16305873,17219281,22658767,44676786,23508654,46779053,6736563,
    38387409,3587791,39302863,45659857,49924787,37145261,4769485,19384019,24727219,36130477,
    43566803,26724045,15126190,42585778,7780018,20559534,48807629,29867731,40449709,35075763,
    13156051,34062029,32094893,2538163,21483217,33083087,25806543,5686993,31046323,14072493,
    41537198,9883314,8832719,27903697,12039889,18396879,1652403,10958509]

set_option maxHeartbeats 800000000 in
theorem b47o : Sound b47 := ⟨by decide +kernel, by decide +kernel⟩

private def t47 := 0x2014293a70f9e5cbc81158b4c98142d1234c9cb171e395aa0a103864a909134280a15040cd9a183440900054a83874f1f5eb88905ab0c1916291a24e98b961c3d52b081430748949924084a940608d1b1a304884a6509024b07960a8862836744015698a2e0e2811f067830b2abd5271200d1c1aa42231c5c9ad4045218486101126b4717088c6a93470480549caaf0c2c19e047c38a28b95a61004d9d18a02a21e5892c4241299102460d366810328550a0244d2a40e1828456a878e2c5d327448c50b326162d204572f3e78e9c50a4080122068c346c1822a5102126492250c1c20554ac70f2e593a6468858a30656ac22417ae3c7ce1d52a0001

set_option maxHeartbeats 800000000 in
theorem l47 : linked b47 t47 := by decide +kernel

private def c47 : Cert :=
  ⟨8,(fun a => if a then
    plain 0x1200001101000f00e00000000000000d00000c00000b00000a000000000009008000000000007000000000006005000000000004000003000000002000001000000000000000000
     0x1200001101000f00e00000000000000d00000c00000b00000a000000000009008000000000007000000000006005000000000004000003000000002000001000000000000000000
     [0x2038103050202035508770a030553030200,0x69025a0450477d5f02037f02570206020002,0x263064e06020204060305805b4507000203,0x6005070549040471040605044f6a00070653,0x26e04060402024b04054c767e006a450205,0x5e48037c0703056802030302007e4f5b5703,
      0x2030203540202020956040002760480020a,0x4a0344036b6f070304050004034c05057f77,0x303060305516c0306000556030506030308,0x252026d0702020200060409020404060255,0x465c03596103040002030302684b71045f03,0x58024d0404070004026c0702050204027d02,
      0x5d0262030400070302516f02030204024702,0x700506050004046107056b54070449065005,0x4060300050304596d0303037c06054e0403,0x503000306624d0302064402030407065a81,0x20003060502025c52030303486e05630203,0x20504705d584602034a025e0260026902] else
    plain 0xc00b00a009000000008007000000000000000000000000000000000000006005000000004003002001000000000000000000000000000000
     0xc00b00a009000000008007000000000000000000000000000000000000006005000000004003002001000000000000000000000000000000
     [0x420279020203050303640300,0x24302780302030565030003,0x7a0340047203050303000364,0x37b04410373030500036503,0x30275020204030005030503,0x20302740402000303050305,
      0x40204020200020473030203,0x20402040002040203720302,0x26602000402740241047802,0x670200020204027504400279,0x2000266040203027b034302,0x2670202040203037a0242]),
   [⟨⟨0,15,-1⟩,⟨0,0,-1⟩⟩,⟨⟨0,15,1⟩,⟨0,0,1⟩⟩,⟨⟨0,55,-87⟩,⟨0,19,12⟩⟩,
    ⟨⟨0,55,87⟩,⟨0,19,-12⟩⟩,⟨⟨6,-13,-3⟩,⟨-2,-1,0⟩⟩,⟨⟨6,-3,-13⟩,⟨0,4,-1⟩⟩,
    ⟨⟨8,-9,-9⟩,⟨-1,-1,0⟩⟩,⟨⟨12,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨12,9,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨14,3,3⟩,⟨-1,5,0⟩⟩,⟨⟨44,-87,33⟩,⟨2,1,0⟩⟩,⟨⟨44,33,-87⟩,⟨8,-8,1⟩⟩,
    ⟨⟨64,-57,-57⟩,⟨-8,-9,0⟩⟩,⟨⟨84,-57,-17⟩,⟨-12,-18,1⟩⟩,⟨⟨84,-17,-57⟩,⟨-1,-5,0⟩⟩,
    ⟨⟨96,-33,17⟩,⟨-6,-18,-1⟩⟩,⟨⟨96,17,-33⟩,⟨-3,17,0⟩⟩,⟨⟨258,-1809,671⟩,⟨-1568,-224,-1⟩⟩,
    ⟨⟨258,671,-1809⟩,⟨-13,5,0⟩⟩,⟨⟨382,609,1809⟩,⟨-110,69,0⟩⟩,⟨⟨382,1809,609⟩,⟨412,-87,0⟩⟩,
    ⟨⟨1218,-609,1391⟩,⟨0,-201,-88⟩⟩,⟨⟨1218,1391,-609⟩,⟨-595,521,0⟩⟩,⟨⟨1498,-879,-879⟩,⟨-71,-121,0⟩⟩,
    ⟨⟨1602,-671,879⟩,⟨-80,-191,0⟩⟩,⟨⟨1602,879,-671⟩,⟨-13888,25312,1⟩⟩,⟨⟨248737664,1641832403,6255883448⟩,⟨-793522696,120218715,0⟩⟩,
    ⟨⟨248737664,6255883448,1641832403⟩,⟨-219960173613008546,8745747936692407,3⟩⟩,⟨⟨266951236,-6324633448,1349559397⟩,⟨-221141558091456783,-9333981605234079,1⟩⟩,⟨⟨266951236,1349559397,-6324633448⟩,⟨375126247,-74202303,0⟩⟩,
    ⟨⟨919476776,-6324633448,1023296627⟩,⟨26986982127638910,3923374140921605,3⟩⟩,⟨⟨919476776,1023296627,-6324633448⟩,⟨-489096916,439474971,0⟩⟩,⟨⟨1164223324,1184089573,6255883448⟩,⟨335470675,-329842263,0⟩⟩,
    ⟨⟨1164223324,6255883448,1184089573⟩,⟨42192331285928661,-7852015879982082,1⟩⟩,⟨⟨1184936704,-4958533192,3987785773⟩,⟨365675401363313520,87385157676145655,-3⟩⟩,⟨⟨1184936704,3987785773,-4958533192⟩,⟨637499433,-189427547,0⟩⟩,
    ⟨⟨1636432000,-4155391955,-4684908728⟩,⟨119294664361130892,46979348351222901,-2⟩⟩,⟨⟨1636432000,-4155391955,4684908728⟩,⟨119294664361130892,46979348351222901,2⟩⟩,⟨⟨1636432000,4155391955,-4684908728⟩,⟨119294664361130892,-46979348351222901,-2⟩⟩,
    ⟨⟨1636432000,4155391955,4684908728⟩,⟨119294664361130892,-46979348351222901,2⟩⟩,⟨⟨2342454364,3802380773,4684908728⟩,⟨-1509302106,929804645,0⟩⟩,⟨⟨2342454364,4684908728,3802380773⟩,⟨-1509302106,0,929804645⟩⟩,
    ⟨⟨2479266596,3340620827,4958533192⟩,⟨134082468,-99510301,0⟩⟩,⟨⟨2479266596,4958533192,3340620827⟩,⟨134082468,0,-99510301⟩⟩,⟨⟨4185472996,-3875136283,-3059198648⟩,⟨1174223633,1268260249,0⟩⟩,
    ⟨⟨4185472996,-3059198648,-3875136283⟩,⟨-212761076401371523,-291091178554232079,1⟩⟩,⟨⟨4306172764,1184089573,4684908728⟩,⟨185826372,-675793859,0⟩⟩,⟨⟨4306172764,4684908728,1184089573⟩,⟨37744883156914443,-34693522812781533,1⟩⟩,
    ⟨⟨4677788576,-3987785773,2027170552⟩,⟨-441569834,-517974245,0⟩⟩,⟨⟨4677788576,2027170552,-3987785773⟩,⟨-153649956099898920,354554286829936495,3⟩⟩,⟨⟨4855464160,-3952520200,-1641832403⟩,⟨-22227087792015141,-27304813813551939,13⟩⟩,
    ⟨⟨4855464160,-3952520200,1641832403⟩,⟨-22227087792015141,-27304813813551939,-13⟩⟩,⟨⟨4855464160,3952520200,-1641832403⟩,⟨-22227087792015141,27304813813551939,13⟩⟩,⟨⟨4855464160,3952520200,1641832403⟩,⟨-22227087792015141,27304813813551939,-13⟩⟩,
    ⟨⟨4958642716,-3875136283,-1512859208⟩,⟨1308205281,1673985665,0⟩⟩,⟨⟨4958642716,-1512859208,-3875136283⟩,⟨31934601883758961,104670864401587624,1⟩⟩,⟨⟨5219877500,-3581219080,-1349559397⟩,⟨30737371774853953,44801871025632759,7⟩⟩,
    ⟨⟨5219877500,-3581219080,1349559397⟩,⟨30737371774853953,44801871025632759,-7⟩⟩,⟨⟨5219877500,3581219080,-1349559397⟩,⟨30737371774853953,-44801871025632759,7⟩⟩,⟨⟨5219877500,3581219080,1349559397⟩,⟨30737371774853953,-44801871025632759,-7⟩⟩,
    ⟨⟨5611392824,-1023296627,3059198648⟩,⟨-105414694,-578056491,0⟩⟩,⟨⟨5611392824,3059198648,-1023296627⟩,⟨-16294644318669195,29888758698030350,-3⟩⟩,⟨⟨5996901764,-2027170552,-1349559397⟩,⟨-72748562345037981,-215209313012663694,-1⟩⟩,
    ⟨⟨5996901764,-1349559397,-2027170552⟩,⟨419349375,1863420767,0⟩⟩,⟨⟨6075294656,-1641832403,-1512859208⟩,⟨759200559,2809280101,0⟩⟩,⟨⟨6075294656,-1512859208,-1641832403⟩,⟨-34563971079664954,-138800958925998777,-3⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v47 : valid (play (single b47 t47) (single b47 t47) true) c47 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban47 {m : ℕ} (h : Stuck m) (sp : Split 47 m) : False := by
  have r1 := single_tracks h.g b47o l47
  exact blocked h sp b47o l47 r1 r1 v47

end Ten

namespace Ten

private def b53 := makeBook 53 0 23 0xc1f48b09b3463991136206852c41725083d331027979a402ce0012495b42a294226ab581d52195170e9c6143284103 0xa940e198315eb88111e3860d4e982843e810a24674f1b3858b983269ab4264962d56a9429162840966c92a40608001
  [25707250,33047278,1655536,475888,37310162,42421966,10994380,7914196,44580564,24657612,
    19285712,27936464,5720787,43600589,48906959,36061905,40450765,46611155,23638736,51884752,
    4798162,20395726,41536206,8833746,56118000,3590862,30001874,45634257,26759887,13120207,
    31994577,54966994,28949198,2636528,17414866,49724110,54087374,38227666,35181264,6804176,
    18434771,12012237,10109649,22430415,52902605,15284947,39206608,31080144,14173900,34096852,
    47694548,50905804,21575374,16201426]

set_option maxHeartbeats 800000000 in
theorem b53o : Sound b53 := ⟨by decide +kernel, by decide +kernel⟩

private def t53 := 0x367162d66c89922e58fa0000458a68d468c42a14840ac580e1e601034e992a432697ae0c1d5aa3c7448828551232240e1b5ab1933244cb17407c080142dab418350a95014230623c71806093274894d195cbc38654ace9e1024a9446888110434f3312b128b32018840c5d5931ca0a1b449da2f3eb90266a8ca9c1ea55120e59805340520a10b4eb20630c21224018c3ac842d4828d01601439654487a92a711a66ab902f3e9da22286c728564c3176210c804a2c4ac3ccc10d308481128544883c755aa0c1d7ae32692a44e9810330387b160102a8528468c68d458a0004fa02e5899266c962d36711232044a941024e9e54ac3865cbcd1948953270608c0f1cc188508a54211835ab4142c080407cb17244d9335ab0e1b4688890

set_option maxHeartbeats 800000000 in
theorem l53 : linked b53 t53 := by decide +kernel

private def u53_2 := 0x42447080ea0c934a043236214d8b3cb102b68291124898a2e2c10d0f3830eaf12d59172a00fa7664153030a41821ab50901e2432934492000e898043828ead3ea9a8b464d2a72abcb853238d8d3cb84346658a01409991156c4c28040c62c4ab8f2d503ceb4643530952c4b2b6a0c91a4084bb35e283223064fa704107231041813581c29c544461b1651215000522f3ab148e3cd598c4e214302ea9a022664fa12cc970b0e8cc1a40981851e884916249686086d5901a705154a5008028544883c755aa0c1d7ae32692a44e9810330387b160102a8528468c68d458a0004fa02e5899266c962d36711232044a941024e9e54ac3865cbcd1948953270608c0f1cc188508a54211835ab4142c080407cb17244d9335ab0e1b4688890208448f521891a009110708c051c5a7551f6a8c5a526553975e147191a6d71e6820b33025132022c98ab506018258308a1103940726640a546182b1166d61e5681a2214909144c597041e6861c5e75a892ec80154e7c83360a9498040d68d0630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c308489028544883c755aa0c1d7ae32692a44e9810330387b160102a8528468c68d458a0004fa02e5899266c962d36711232044a941024e9e54ac3865cbcd1948953270608c0f1cc188508a54211835ab4142c080407cb17244d9335ab0e1b468889000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026814ab3a34b8f502590b66b4f04428d20a4ad01a762209020a517952c61a9b1819707604552258707103298f9a000491f50a8f0c2c39488662992c3a150a24a2d2350499809260c2155c50b9868706875e19890568d69b1e44d2740640801eac828602178b6a14a2400053932c89491043161746c831c3c0cc215c28f992a9531212c4e9b543998734802345a3472a22a58895c29a042a940804c48ba3504018d5a591330e6ce82308578b4068a244e4c4303c7158f6418c9f0ad560c30a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042407890ca4d1248003a26010e0a3ab4faa6a2d1934a9caaf2e14c8e3634f2e10d1996280502664455b130a010318b10911c203a8324d2810c8d885362cf2c40ada0a444922628b8b04343ce0c3abc4b5645ca803e9d99054c0c2906086ad282cd8c22a8e050eb09b0202118e080939f326110614bd9974280d1206d559662a44a61ac9a1d1ea169e5c94aa40004a8a383482b361032d24c4889443c2834c80d18461c5ae645909f324c134545d828109c6336a7872958757a428940802a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c811228440e501c99902951860ac459b58795a0688852424513165c1079a187179d6a24bb2005539f20cd82a52601035a34821123d4862468024441c230147169d547daa316949954e5d7851c6469b5c79a082ccc0944c808b262ad418060960c0630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c30848902a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c81100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048958b0386c78e64cc58a3e80a94264810342a958910d1a9022616ac08157ae0200c9a46893a60e1860d3a78b1750a52a460c4d9c1c3d9b2142d01f285491306090ab54204b5684481858b42845cbc00134651234c9c3071a30f1d2e594a84ab8f2d503ceb4643530952c4b2b6a0c91a4084bb35e283223064fa704107231041813581c29c544461b1651215000522f3ab148e3cd598c4e214302ea9a022664fa12cc970b0e8cc1a40981851e884916249686086d5901a705154a500803a7860d0e193a64688c9a02017ae08156ac30408b46a2442a56841032648a943e8058a64cc78e386d8b04894b1752a0f1d1a303074c9d12334640015cbc28458b4c1120d5a0812ad5210608913285501f142d9b21c3cd9c60c52a42e59429386d6ac64cc9132c5d01f020050b6ad060d42a540508c188f1c601824c9d225346572f0e1952b3a784092a511a22044d9c58b59b22648b963e800011629a351a310a852102b16038798040d3a64a90c9a5eb830756a8f1d1220a15448c890165061b544429c581d81310407230410fa73288c0a0ccd7a12e8091a6a0cb2b52c53096434eb4503cf2d4ab921502005151a71590086d68662484911e881854098d23302c3b25c84b1f2665a022ea94304e2198c3cd548e3ab122f4a5000142407890ca4d1248003a26010e0a3ab4faa6a2d1934a9caaf2e14c8e3634f2e10d1996280502664455b130a010318b10911c203a8324d2810c8d885362cf2c40ada0a444922628b8b04343ce0c3abc4b5645ca803e9d99054c0c2906086ad386d6ac64cc9132c5d01f020050b6ad060d42a540508c188f1c601824c9d225346572f0e1952b3a784092a511a22044d9c58b59b22648b963e800011629a351a310a852102b16038798040d3a64a90c9a5eb830756a8f1d1220a15448c8900434f3312b128b32018840c5d5931ca0a1b449da2f3eb90266a8ca9c1ea55120e59805340520a10b4eb20630c21224018c3ac842d4828d01601439654487a92a711a66ab902f3e9da22286c728564c3176210c804a2c4ac3ccc10d3084811228440e501c99902951860ac459b58795a0688852424513165c1079a187179d6a24bb2005539f20cd82a52601035a34821123d4862468024441c230147169d547daa316949954e5d7851c6469b5c79a082ccc0944c808b262ad418060960c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c6480e38b112a22c03ae0c30db53058aaf281411210c53836894524468421e5acc5b212a07971a755a9404cd1f000539a223cdad46ac8310cbc38d38d0c1728b8a84064c4b04c09aa416951210a7563214cc4291c5861e54a0f9232800803e643321eace1e60209a74850d2016bd0980474d876688b2d1a0c828465c926000529508d052e12c54915439a85583101a0ecc72a36758892499295327c52e426019e38199232eb060222a5116269c08048502b516bc430504158f681168d50618ab22c93200250b33682171e1a6c7190a5d7954e949a316d551f5a7451c08c1107009091a521848f208418218b149860a88334e7c0152ec9a895e7461c1e682165c513242488534568161e166c2b146180a5266540710388a1040c6ad30a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d48bceac5238f35663138850c0baa68089993e84b325c2c3a3306902606147a212458925a1821b564069c145529402012ae3cb540f3ad190d4c254b12cada8324690212ecd78a0c88c193e9c1041c8c410604d6070a71511186c59448540012a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c811526182a20cd39f0054bb26a2579d187079a08597144c9092214d15a0587859b0ac51860294999501c40e22841031ab541862ac8b24c800942ccda085c7869b1c642975e553a5268c5b5547d69d1470230441c0242469486123c821060862c0434f3312b128b32018840c5d5931ca0a1b449da2f3eb90266a8ca9c1ea55120e59805340520a10b4eb20630c21224018c3ac842d4828d01601439654487a92a711a66ab902f3e9da22286c728564c3176210c804a2c4ac3ccc10d30848112a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c81148958b0386c78e64cc58a3e80a94264810342a958910d1a9022616ac08157ae0200c9a46893a60e1860d3a78b1750a52a460c4d9c1c3d9b2142d01f285491306090ab54204b5684481858b42845cbc00134651234c9c3071a30f1d2e594a8145469c564021b5a1989212447a20615026348cc0b0ec97212c7c9996808baa50c13886630f355238eac48bd2940004594186d5110a71607604c4101c8c1043e9cca230283335e84ba02469a832cad4b14c2590d3ad140f3cb52ae48540803a7860d0e193a64688c9a02017ae08156ac30408b46a2442a56841032648a943e8058a64cc78e386d8b04894b1752a0f1d1a303074c9d12334640015cbc28458b4c1120d5a0812ad5210608913285501f142d9b21c3cd9c60c52a42e59429349c7915a6d5a362417861a1da1c2e617142a0c2092699835049128b4288e8564b198a5220b0e3c3142a247d0190004ca61c4161c54898115c1c6066a6cb185e54a020a2092762d01a548290a33c119ad642d4092e3ce8d52ac9a03e680800434f3312b128b32018840c5d5931ca0a1b449da2f3eb90266a8ca9c1ea55120e59805340520a10b4eb20630c21224018c3ac842d4828d01601439654487a92a711a66ab902f3e9da22286c728564c3176210c804a2c4ac3ccc10d30848112a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c8114c6480e38b112a22c03ae0c30db53058aaf281411210c53836894524468421e5acc5b212a07971a755a9404cd1f000539a223cdad46ac8310cbc38d38d0c1728b8a84064c4b04c09aa416951210a7563214cc4291c5861e54a0f9232800801ca88a9622570a6810aa502013122e8d410063569644cc39b3a08c215e2d01a289139310c0f1c563d906327c2b558307ab20a18085e2da8528900014e4cb22524410c585d1b20c70f03308570a3e64aa54c484b13a6d50e661cd2008d168d2a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c8114e6888f36b51ab20c432f0e34e34305ca2e2a1019312c13026a905a5448429d58c853310a471618795283e48ca002013192038e2c44a88b00eb830c36d4c162abca0504484314e0da2514911a108796b316c84a81e5c69d56a5013347c001563d41010c05af0ad521402009a744588a904b06232e1991e380d09814b8c9f4a549266224d9d1ca83b34069a041ab550e52444b114b82344a54001249919720a01ad1a88b076674d8242605af3481214269d80838787ab0cc8f996a1462c28544883c755aa0c1d7ae32692a44e9810330387b160102a8528468c68d458a0004fa02e5899266c962d36711232044a941024e9e54ac3865cbcd1948953270608c0f1cc188508a54211835ab4142c080407cb17244d9335ab0e1b46888903298710587152260457071819a9b2c617952808288249d8b4069520a428cf0466b590b5024b8f3a354ab2680f9a0200d271e4569b568d8905e186876870b985c50a8308249a660d41244a2d0a23a1592c66294882c38f0c50a891f40640010630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c308489028544883c755aa0c1d7ae32692a44e9810330387b160102a8528468c68d458a0004fa02e5899266c962d36711232044a941024e9e54ac3865cbcd1948953270608c0f1cc188508a54211835ab4142c080407cb17244d9335ab0e1b46888900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003298710587152260457071819a9b2c617952808288249d8b4069520a428cf0466b590b5024b8f3a354ab2680f9a0200d271e4569b568d8905e186876870b985c50a8308249a660d41244a2d0a23a1592c66294882c38f0c50a891f4064001327d906563cf1c10c1393289101a5e2cc21046ceb30e5910d5a0d4102e8d3120200aa5681170a62248a91ca82b518b0d20661d50e3a6c4b14c48aa53e6570a308419c3cc831746316025244b224e4c0012891a855e2d80820a07ab08d06ad30a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d386d6ac64cc9132c5d01f020050b6ad060d42a540508c188f1c601824c9d225346572f0e1952b3a784092a511a22044d9c58b59b22648b963e800011629a351a310a852102b16038798040d3a64a90c9a5eb830756a8f1d1220a15448c8905e9161d1ca5a9e18cc42760a151704d0c933e590ae641c59846693200a0d10f22249310cb4d8420ace0d2a28a2500057255a787a868746b212998a956581b5344901742bd98614611194e7c202463880826c03ac38148aa3630a0b2a9008030a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d386d6ac64cc9132c5d01f020050b6ad060d42a540508c188f1c601824c9d225346572f0e1952b3a784092a511a22044d9c58b59b22648b963e800011629a351a310a852102b16038798040d3a64a90c9a5eb830756a8f1d1220a15448c8900630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c3084890526182a20cd39f0054bb26a2579d187079a08597144c9092214d15a0587859b0ac51860294999501c40e22841031ab541862ac8b24c800942ccda085c7869b1c642975e553a5268c5b5547d69d1470230441c0242469486123c821060862c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c6480e38b112a22c03ae0c30db53058aaf281411210c53836894524468421e5acc5b212a07971a755a9404cd1f000539a223cdad46ac8310cbc38d38d0c1728b8a84064c4b04c09aa416951210a7563214cc4291c5861e54a0f9232800801ca88a9622570a6810aa502013122e8d410063569644cc39b3a08c215e2d01a289139310c0f1c563d906327c2b558307ab20a18085e2da8528900014e4cb22524410c585d1b20c70f03308570a3e64aa54c484b13a6d50e661cd2008d168d42407890ca4d1248003a26010e0a3ab4faa6a2d1934a9caaf2e14c8e3634f2e10d1996280502664455b130a010318b10911c203a8324d2810c8d885362cf2c40ada0a444922628b8b04343ce0c3abc4b5645ca803e9d99054c0c2906086ad3e49528187871610a453358c829d44845a54809ab04c4c4840654a2e305ce340e3432f20c51ab36b488f4e68ca0000501356a469d1e5c4a816c96b308791a1149128368c539210141142abcc1636d430c0eb88b044a8e2c2039319347c0800630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c30848902a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c81126814ab3a34b8f502590b66b4f04428d20a4ad01a762209020a517952c61a9b1819707604552258707103298f9a000491f50a8f0c2c39488662992c3a150a24a2d2350499809260c2155c50b9868706875e19890568d69b1e44d2740640801eac828602178b6a14a2400053932c89491043161746c831c3c0cc215c28f992a9531212c4e9b543998734802345a3472a22a58895c29a042a940804c48ba3504018d5a591330e6ce82308578b4068a244e4c4303c7158f6418c9f0ad560c2a504093a7952b0e1972f34652254c9c182303c7306214229508460d6ad050b020101f2c5c91364cd6ac386d1a22240a151220f1d56a83075eb8c9a4a913a6040cc0e1ec58040aa14a11a31a3516280013e80b9626499b258b4d9c448c811000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349c7915a6d5a362417861a1da1c2e617142a0c2092699835049128b4288e8564b198a5220b0e3c3142a247d0190004ca61c4161c54898115c1c6066a6cb185e54a020a2092762d01a548290a33c119ad642d4092e3ce8d52ac9a03e68080327d906563cf1c10c1393289101a5e2cc21046ceb30e5910d5a0d4102e8d3120200aa5681170a62248a91ca82b518b0d20661d50e3a6c4b14c48aa53e6570a308419c3cc831746316025244b224e4c0012891a855e2d80820a07ab08d06ad30a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d4c6480e38b112a22c03ae0c30db53058aaf281411210c53836894524468421e5acc5b212a07971a755a9404cd1f000539a223cdad46ac8310cbc38d38d0c1728b8a84064c4b04c09aa416951210a7563214cc4291c5861e54a0f923280080327d906563cf1c10c1393289101a5e2cc21046ceb30e5910d5a0d4102e8d3120200aa5681170a62248a91ca82b518b0d20661d50e3a6c4b14c48aa53e6570a308419c3cc831746316025244b224e4c0012891a855e2d80820a07ab08d06ad526182a20cd39f0054bb26a2579d187079a08597144c9092214d15a0587859b0ac51860294999501c40e22841031ab541862ac8b24c800942ccda085c7869b1c642975e553a5268c5b5547d69d1470230441c0242469486123c821060862c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000367162d66c89922e58fa0000458a68d468c42a14840ac580e1e601034e992a432697ae0c1d5aa3c7448828551232240e1b5ab1933244cb17407c080142dab418350a95014230623c71806093274894d195cbc38654ace9e1024a944688811145469c564021b5a1989212447a20615026348cc0b0ec97212c7c9996808baa50c13886630f355238eac48bd2940004594186d5110a71607604c4101c8c1043e9cca230283335e84ba02469a832cad4b14c2590d3ad140f3cb52ae485408030a55306640fa72a0191712d4eaf3830d0f08b8b26284920a44d102b3cb0d8b62143234a04c930ea070842441825a34c2856c59114098a0166584343cb8d8d32382af2e9ca934a2d1b53ea8ead38298040e8920034483291e25090040d60c367162d66c89922e58fa0000458a68d468c42a14840ac580e1e601034e992a432697ae0c1d5aa3c7448828551232240e1b5ab1933244cb17407c080142dab418350a95014230623c71806093274894d195cbc38654ace9e1024a9446888110630eb210b520a34058050e595121ea4a9c4699aae40bcfa76888a1b1ca15930c5d884320128b12b0f330434c21204410d3ccc4ac4a2cc806210317564c728286d12768bcfae4099aa32a707a954483966014d01482842d3ac818c308489050618ab22c93200250b33682171e1a6c7190a5d7954e949a316d551f5a7451c08c1107009091a521848f208418218b149860a88334e7c0152ec9a895e7461c1e682165c513242488534568161e166c2b146180a5266540710388a1040c6ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042407890ca4d1248003a26010e0a3ab4faa6a2d1934a9caaf2e14c8e3634f2e10d1996280502664455b130a010318b10911c203a8324d2810c8d885362cf2c40ada0a444922628b8b04343ce0c3abc4b5645ca803e9d99054c0c2906086ad327d906563cf1c10c1393289101a5e2cc21046ceb30e5910d5a0d4102e8d3120200aa5681170a62248a91ca82b518b0d20661d50e3a6c4b14c48aa53e6570a308419c3cc831746316025244b224e4c0012891a855e2d80820a07ab08d06ad526182a20cd39f0054bb26a2579d187079a08597144c9092214d15a0587859b0ac51860294999501c40e22841031ab541862ac8b24c800942ccda085c7869b1c642975e553a5268c5b5547d69d1470230441c0242469486123c821060862c228440e501c99902951860ac459b58795a0688852424513165c1079a187179d6a24bb2005539f20cd82a52601035a34821123d4862468024441c230147169d547daa316949954e5d7851c6469b5c79a082ccc0944c808b262ad418060960c1eac828602178b6a14a2400053932c89491043161746c831c3c0cc215c28f992a9531212c4e9b543998734802345a3472a22a58895c29a042a940804c48ba3504018d5a591330e6ce82308578b4068a244e4c4303c7158f6418c9f0ad560c30a15b16445026280599610d0f2e3634c8e0abcba72a4d28b46d4faa3ab4e0a60103a24800d120ca478942401035830c2954c19903e9ca80645c4b53abce0c343c22e2c98a12482913440acf2c362d8850c8d281324c3a81c21091060968d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j53_2A : half b53 (single b53 t53) u53_2 false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem j53_2B : half b53 (single b53 t53) u53_2 true := by decide +kernel

theorem j53_2 : joined b53 (single b53 t53) u53_2 := combine j53_2A j53_2B

private def c53x0 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x1400001300000000000000000000000000001200000000000000000000000001100000000001000000f00000e00d00c00b00000a000009000008007006000005004000000000000003000000002001
     0x1400001300000000000000000000000000001200000000000000000000000001100000000001000000f00000e00d00c00b00000a000009000008007006000005004000000000000003000000002001
     [0x800e0408016003070014080160020700300,0x8008202810204080101c081020030408006,0x121a0400e1a04005001400c220020c00140,0xf004830a24307042010408202820018103,0x8081020408203060a004040c2000408182,0x801604081020408100240801c0040b02040,
      0x8022005802a04081001c008003831022005,0x8012040810200609001400012002081a040,0x80103408102040810020081020040902040,0x80810204082030608004040c2400408182,0x80205c08100687080014081020021100240,0x8008202810204000101c00902003040a003,
      0x801c4830f00400801c1c00d020030f02003,0x801a0408100008803424081020040d02040,0x182600580020408100140802a002121a005,0x80142850102007810014081020020a1e040,0x800e0000a16003050014080160020700140,0x80240400b02009082c10681020021300240,
      0xe004830a24307042010408202828018103,0x1e0408032040810024081020040e26040] else
    plain 0x1000f00000000000000000000000000000000e00d00000000000000000000c00b00a000000000000009008007000000000000000000006005000000000000000000000000000000004003000000002001
     0x1000f00000000000000000000000000000000e00d00000000000000000000c00b00a000000000000009008007000000000000000000006005000000000000000000000000000000004003000000002001
     [0x800c2400c0a040061a0050500300,0x7020040d0010380182c08008006,0x810014004086820c0a0400400140,0x81020020434106040a040000a002,0x7020060b0200380142808102005,0x800c3400b02040061400581002c0,
      0x408204800810306002850408306,0x632040060a003000c1c0041a003,0x180e0400700100060e0030c081c0,0x61c1400408002800a0400434140,0xe0e0020400140040a0401a0a002,0x408204000810307002850408306,
      0x8100200080a04080120060500240,0x810000409001408010340800a004,0x602040040c38318081c08102003,0xe040041c18c060a00381001c0]),
   []⟩

private def f53x0 := (play (single b53 t53) (single b53 t53) true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x0A : screenRow f53x0 c53x0 false (f53x0.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x0B : screenRow f53x0 c53x0 true (f53x0.pool true) := by decide +kernel

theorem v53x0 : screen f53x0 c53x0 := ⟨v53x0A,v53x0B⟩

private def c53x1 : Cert :=
  ⟨7,(fun a => if a then
    plain 0x16400016300000000000000000000000000016200000000000000000000000016100000000016000015f00015e15d15c00000015b00015a00015915815700015615500000000000015400000015315200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015100000015000000014f14e14d00014c00014b00014a14914814714600000014500014400000000014300000000000000000000000014200000000000000000000000000000000014100000014013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e00013d00000000000000000000000000013c00000000000000000000000013b00000000013a00013900013813713613500013400013300013200013100013012f00000000000012e00000012d12c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b12a00000000000000000012912800012700000000000000000000000000000012612512412300000000000000000012212100000000000000000000000012011f11e11d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00011b00000000000000000000000000011a00000000000000000000000011900000000000000011800000011711611511411300011200011100011010f10e00000010d00000010c00000000010b10a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090001080000000000000000000000000001070000000000000000000000001060000000001050001040000001031021010001000000ff0000fe0fd0fc0000fb0fa0000000000000f90000000f80f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f60000f50000000000000000000000000000f40000000000000000000000000f30000000000f20000000000f10f00ef0ee0000ed0000ec0000eb0ea0e90000e80e70000000000000e60000000e50e40e30e20000000000000000000000000000000e10e00000000000000000000df0de0dd0000000000000000dc0db0000000000000000000da0d90000000000000000000000000000000d80d70000000d60d50000d40000000000000000000000000000000d30d20000000000000000000d10d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000000000c50000000000000000000000000000c40000000000000000000000000c30000000000c20000c10000c00bf0be0bd0000bc0000bb0000ba0b90b80000b70b60000000000000b50000000b40b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b20000b10000000000000000000000000000b00000000000000000000000000af0000000000ae0000ad0000ac0ab0aa0a90000000000a80000a70a60a50000a40a30000000000000a20000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00000000000000000009e09d09c09b00000000000000000000000000000009a09909809700000000000000000009609500000000000000000000000009409309209100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000008f00000008e08d08c00000000008b00008a08908808708600000008500008400000000008300000000000000000000000008200000000000000000000000000008100008000000007f07e00007d00007c00000000000000000000000000000000000000000000000000000007b00000000007a00007900007807707607500007400007300007207107000006f06e00000000000006d00000006c06b06a06900000000000000000000000000000000006800000000000000000006706606500000000000006406306200000000000000000006106000000000000000000000000000000005f05e00000005d05c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00005a00000000000000000000000000005900000000000000000000000005800000000005700005600005505405305200005100005000004f04e04d00000004c00000000000004b00000004a04904800004700000000000000000000000000004600000000000000000000000004500000000004400004300000004204104003f03e00003d00003c00003b03a03900000000000000003800000000003703600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003503400000000000000000003300003203100000000000000000000000000000003002f02e02d00000000000000000002c02b00000000000000000000000002a02902802700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002600002500000000000000000000000000002400000000000000000000000002300000000002200002100000002001f01e01d01c00001b00001a00001901801700000001600000001500000000001400000001300000001200000001101000f00000e00000d00000c00b00a009008000000007000006000000000005000000000000000000000000004000000000000000000000000000003000002000000000001
     0x1400001300000000000000000000000000001200000000000000000000000001100000000001000000f00000e00d00c00b00000a000009000008007006000005004000000000000003000000002001
     [0x8002040600280000c00506002800010000,0x4001820a00100010000210001000008000,0x4001020400100000800204001000008000,0x4002820a00100002800214001000008000,0x60018b0a0018000280031e00200000c000,0x8002048000580003800a2a020000010000,
      0x8002040800200001000408002000010000,0x4001020400100000800204001000008000,0x400182140010000280020e001000008000,0x800028b1e0058001000081600400002c000,0x4001020400100000800204001000008000,0x4001820600100000c00206001000008000,
      0x400302160010000200020a001000008000,0xc0058e2800300003800408002000018000,0x60018a800018000500031202000000c000,0x600184080018000100030800200000c000,0x4001820600100000c00206001000008000,0x4001020400100000800204001000008000,
      0x4001820a0010000180020e001000008000,0x80000004082050a0000404142000000000,0x400000060c102060000306081000000000,0x400000060c102060000306081000000000,0x4000000408102040000204081000000000,0x600000142c183060000308101800000000,
      0x6000000820183060000314181800000000,0x1400000283c2850a0004080105800000000,0x4000001050102140004080081000000000,0x4000000408102040000204081000000000,0x4000001c2c102140000508081000000000,0xa000000a142850a000050a142800000000,
      0x4000001100102060000308081000000000,0x4000000c1c102060000308081000000000,0x1400000150200a14000091c104000000000,0xe00000083c3871e000052a282800000000,0x60000004081830600003040c1800000000,0x4000000a141020a0000508081000000000,
      0x400000060c102060000306081000000000,0x4000000c28102060000316081000000000,0x1020000102000800200001000000002,0x2040000783000c01300002000000004,0x1020000102000800200001000000002,0x1020000102000800200001000000002,
      0x1020000102000800200001000000002,0x5400000c83000c0400000300000000a,0x1020000102000800200001000000002,0x1020000102000800200001000000002,0x1830000183000c00300001800000003,0x1020000102000800200001000000002,
      0x2830000387001400500001800000003,0x2830000686001400500001800000003,0x2030000340001000500001800000003,0x5400000685002400c00003000000007,0x3060000504001400400002800000006,0xc0000000000000000000000000000000,
      0x80000000000000000000000000000000,0x1c0000000000000000000000000000000,0x80000000000000000000000000000000,0x240000000000000000000000000000000,0x100000000000000000000000000000000,0x140000000000000000000000000000000,
      0x140000000000000000000000000000000,0x80000000000000000000000000000000,0xc0000000000000000000000000000000,0x240000000000000000000000000000000,0x1c0000000000000000000000000000000,0x180000000000000000000000000000000,
      0x200000000000000000000000000000000,0x100000000000000000000000000000000,0x80000000000000000000000000000000,0x200000000000000000000000000000000,0x1000000000000000000000000000000000,0x180000000000000000000000000000000,
      0x18000000000000000,0x10000000000000000,0x18000000000000000,0x10000000000000000,0x20000000000000000,0x10000000000000000,
      0x10000000000000000,0x20000000000000000,0x200000000000000000,0x10000000000000000,0x10000000000000000,0x10000000000000000,
      0x20000000000000000,0x10000000000000000,0x10000000000000000,0x18000000000000000,0x18000000000000000,0x10000000000000000,
      0x20000000000000000,0x8001020408203060800404000000008182,0x8000188101091017000050800000000c284,0x4001020408102040800204000000008102,0x402008141440704140080a000000018108,0xc001852d020111a3400c1400000000c30a,
      0x8002040a0c30306140060a000000010186,0x6001020408183060800304000000008182,0x800010204086402e0800c04000000008402,0x1000306060c883060c0080600000001c184,0x4001020408102040800204000000008102,0x400289140c28304340051a000000014140,
      0x6001020408183060800304000000008182,0x8001020408204080800404000000008202,0x400183181061204300040800000000c103,0x400388060c383040c00706000000034140,0x12003800600809801c00700000000000200,0x4001800800183041000200000000000100,
      0xe001000400c07180800900000000000400,0x6001000400183060800300000000000200,0x4001000400102040800200000000000100,0x8000100040060a0a0800600000000000200,0x6001000400183060800300000000000200,0x6001808000183062000300000000000300,
      0x80020008002060a1000400000000000300,0x4001000400102040800200000000000100,0x6001800e00183062c00300000000000200,0x4001800800183041000200000000000100,0x6001000400183060800300000000000380,0x1e0010004009060a0804000000000000300,
      0x6001800c00183063000300000000000200,0x6001800a00183061400300000000000200,0x1800100040050f800800900000000002000,0x6001000400183060800300000000000200,0x260010004020190a0800d00000000000580,0x800283800c280002001b00004000002003,
      0xe001050810380001000800002000000104,0x4001820414100000800300001000000288,0x4001820414100000800300001000000205,0x4020020414100000800400001000000207,0x6001400610180001000300002000000104,0x8002040b00300001800f00002800002005,
      0x8003848100500002000f00004800000505,0x4001820414100000800300001000000207,0x4001820420100000800300001000000206,0xa003050a2c380010000900002800000485,0x400282040c100000800400001000000203,0x4001020408100000800200001000000102,
      0x4002820428100000801100001000000d0b,0x6001850620180001000300002000000485,0x6001840614180001400300002800000205,0x4001020408100000800200001000000102,0x4001820414100000800300001000000205,0x4001820414100000800300001000000207,
      0x260000a0b02002121000012082000044284,0x800002060c2830608000060c2000008182,0x400002060c102060800006081000008182,0x400002060c102060800006081000008182,0x800000c163038209000002e086000040587,0xa00004060c283060c000060c2800010185,
      0x1a00016060e002040c00006086000100109,0x600003060c182060c0000608180000c183,0x600003060c183060c000060c180000c183,0x1a000030a3018204140001a08280004c103,0x12000030810187121000017004800018483,0xc00002040818c12080000418300000a002,
      0x200000204084860e08000041c4000008282,0x800002183018410080001610200000a002,0xc0000208102850a0800008143000008302,0x30000000,0x20000000,0x30000000,
      0x20000000,0x400000000,0x40000000,0x20000000,0x20000000,0x40000000,
      0x20000000,0x20000000,0x20000000,0x40000000,0x20000000,0x20000000,
      0x30000000,0x30000000,0x20000000,0x40000000,0x800003043c00000000401a103800010003,0x4000020e20000000000204081000008006,
      0xe00008041c0000000007121c480001c009,0x600004041400000000030c10300000c006,0x4000020810000000000204081000008003,0x800004810000000000060c10300001000a,0x6000040e1400000000030c10300000c040,0x600006043c00000000030824480000c009,
      0xc000061c6c0000000004084c6800014040,0x4000020810000000000204081000008003,0x600004042400000000038010380000c007,0x4000021814000000000204081000008008,0x60000a101400000000030c14300000c014,0xc000068034000000000a1816000001400f,
      0x600004041800000000030c10300000c006,0x600004041800000000030c10300000c006,0x80000030454000000000c12144800014003,0x1400010050000000000102c144000014013,0x600004041400000000030c10300000c006,0x4000000c14102000000500081000000280,
      0x60000004081830000003000c1800000180,0x4000008014102000000500081000000280,0x16000000408340000000801003800000880,0x600000060c1830000003000c1800000180,0xe000000c1e007000000900343800000580,0x4000000408102000000200081000000100,
      0x400000060c102000000300081000000180,0x8000000408207000000400182000000300,0x400000060c102000000300081000000180,0xe0000004083850000005001c3800000280,0x4000000408102000000200081000000100,0x4000000c24102000000600081000000300,
      0xc000000408340000000700142800000e00,0x600000060c1830000003000c1800000180,0x1c0000000080000a0000500149000008280,0x600000000c0000600003000c180000c180,0x4000000008000040000200081000008100,0xc000000010000040000200102000018100,
      0x600000000c0000600003000c180000c180,0x180000000200008000006002c6800010300,0x60000000080000600003000c1800008180,0x60000000080000600003000c1800008180,0x4000000008000040000200081000008100,0xe000000010000040000200102000100100,
      0x60000000080000600003000c1800008180,0x300000000080008000007002e0000008580,0x160000000100000e00004001c2000014380,0x600000000c0000400002000c180000c100,0x1800000001000004000020010200001c100,0xa00205060c0000600005060c2800014185,
      0x1c02009081000004000090c4a000005410b,0x8001020408000080000304102000008202,0x8001020408000080000304102000008202,0x4001020408000040000204081000008102,0xc0010204080001e000050444280000a002,0x8001020408000080000804102000008202,
      0x800020d0c18000160004012248000024486,0x8000183081000014000030e3c880001c403,0x4001020408000040000204081000008102,0xc002041c2000028000400f00d000010708,0x1600183081000004000030844580002c103,0x8001020408000080000304102000008202,
      0xc0010204080008000003042c4800008282,0x16003060b0000010000070e5c3800024507,0x80010204080000600005040c2000008182,0x800183101400008000030a109000010203,0x8001020408000080000304102000008202,0x8001020408000080000304102000008202,
      0x180060010206200030c001000000380,0x2001800284043800606020000000100,0x2000e00102161000712001000000a80,0x2000c001020a1000606001000000300,0x1800600183041000308001800000100,0x9000a003840e6800c1c002800002000,
      0x2002e00584230000906008800000900,0x2800e00102081c00706001000000300,0x2800e00285090000780003800000580,0x1800600183041000308001800000100,0x2800e001020a1c00706001000000380,0x2001002004045000806006800000100,
      0x3001000306101800806003000000400,0x28080001020a2000606001000000300,0x4000a001020e3800806001000000400,0x180060010206100031a001000000480,0x2000c001020a100060c001000002000,0x2000c001020a1000606001000000300,
      0x2001a003840e3004080005800000700,0xc00000001430008140050a0c4800000203,0x800000002428004080098010d000000140,0x400000000c100061000304081000000304,0x400000000c100061000304081000000204,0x4000000008100040800204081000000102,
      0x600000000c180061000307002800000305,0x600000000c180062c0030610800000051b,0xc00000001c200090000408147000000240,0x4000000014100082400404081000000208,0x4000000008100040800204081000000102,0x4000000014100801000504081000000283,
      0x1400000002428009000088018700000020b,0x400000000c100061000304081000000484,0x400000000c100061000304081000000304,0xc0000001002000828004081c4000000208,0x600000000c180040800306102000000104,0x4000000010100081000404081000000204,
      0x400000000c100061000304081000000204,0x400000000c100062400304081000000385,0x4001000000100000800204001000008002,0x600180000018000100030c00200000c004,0x4001000000100000800204001000008002,0x4001000000100000800204001000008002,
      0x4001000000100000800204001000008002,0x600180000018000200030c00380000c007,0x4001000000100000800204001000008002,0x4001000000100000800204001000008002,0x600180000018000100038000200000c004,0x4001000000100000800204001000008002,
      0xe020000000500000c00606004800100010,0xa003800000280000c00506002800018007,0xc003000000300000c00606002000010004,0x8000600000030000180060c00400001800a,0xe002000000380000c0040600300010001c,0x400002001410000000000a081000008003,
      0x22000400018400000000004183000020005,0x400002000c100000000006081000008006,0x400002000c100000000006081000008005,0x600003000c1800000000040c180000c003,0xa00004001428000000000a14280001c007,0x4000020010100000000008081000008004,
      0x1a00004000e0000000000060c300002c005,0x600003000c1800000000040c180000c003,0x400002003410000000000e081000008005,0x1600040000c6000000000040c4000038040,0x320000d000c3000000000060c4000018009,0x8000004000c9000000000060c600006000a,
      0x400002002810000000000c081000008005,0x4000020024100000000080081000008007,0x400002001410000000000a081000008003,0x400002000c100000000006081000008005,0x400002000c100000000006081000008005,0x2600004000c7000000000060e000001c007,
      0x600000,0x400000,0xc00000,0x1000000,0x400000,0x800000,
      0x1000000,0xc00000,0xe00000,0x1200000,0x600000,0x400000,
      0xa00000,0xa00000,0x800000,0x1200000,0x400000,0x8000000,
      0xe00000,0x9830c0071410140400b004000000503,0x1020400204080800404102000000202,0x2850600283040c00506081000000104,0x2850600283040c00506081000000104,0x1020400102040800204081000000102,
      0x70b0c0200604140100a081000000109,0x2850800285041001312081000000104,0xb090c005080f00006081c300000030b,0x80e0600383060c004060c20000001c0,0x1020400102040800204081000000102,0x10204002030608004040c2000000182,
      0x2850600283040c00506081000000104,0x2850600283040c00506081000000105,0x20150c003850a2401b1e16000000040f,0x40a1002008181c0110e160000000388,0x803080050a041000a0a081000000103,0x2850600283060c005060c4000000184,
      0x2850600283040c00506081000000104,0x5400600383040c00806081000000104] else
    plain 0x12000011f00000000000000000000000000011e00000000000000000000000011d00000000011c00011b00011a11900011800011700011600011511411300011211100000000000011000000010f10e10d00010c00000000000000000000000000010b00000000000000000000000010a0000000001090001080000001071061050001040001030001020001011000ff0000000fe0000000fd0000000000fc0fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0000f90000000000000000000000000000f80000000000000000000000000f70000000000f60000f50000f40f30f20f10000f00000ef0000ee0ed0000000ec0eb0000000000000ea0000000e90e80e70000e60000000000000000000000000000e50000000000000000000000000e40000000000e30000e20000000e10e00df0de0dd0000dc0000db0000000da0d90000000d80000000d70000000000d60d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40d30000000000000000000000000000000d20d10000000000000000000000d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000c50000000c40000000c30c20c10000c00000bf0000be0bd0bc0bb0000000000ba0000b90000000000b80000000000000000000000000b70000000000000000000000000000b60000b50000000b40b30b20000000000000b10b00000af0ae0ad0000ac0000ab0000aa0a90000a80000a70000a60000000000a50000000000000000000000000a40000000000000000000000000000a30000a20000000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00009e00000000000000000000000000009d00000000000000000000000009c00000000009b00009a00009900009809700009600009500009409309200009109000000000000008f00000008e08d08c00008b00000000000000000000000000008a00000000000000000000000008900000000008800008700000000008608508408300008200008100008007f07e00000007d00000007c00000000007b07a07907800000000000000000000000000000007707600000000000000000007507407300000000000007207100000000000000000000007006f00000000000000000000000000000006e06d00000006c06b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a00000006900000006806700000006600006500006406306206106000000005f00005e00000000005d00000000000000000000000005c00000000000000000000000000005b00005a00000005905805700000000000005605500000005405300005200005100005004f04e04d00004c00004b00000000004a00000000000000000000000004900000000000000000000000000004800004700000000004604500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000004300000004204104000003f00003e00003d00003c03b03a00000003900003800000000003700000000000000000000000003600000000000000000000000000003500003400000003303203100000000000003002f00002e02d02c00002b00002a00002900002802700002600002500000000002400000000000000000000000002300000000000000000000000000002200002100000000002001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01d00000000000000000001c01b01a01900000000000000000000000000000001801701601500000000000000000001401300000000000000000000000001201101000000000000000000000000000000f00e00000000000000000000d00c00b00a000000000000000000000000000000009008007006000000000000000000005004000000000000000000000000003002000001
     0x1000f00000000000000000000000000000000e00d00000000000000000000c00b00a000000000000009008007000000000000000000006005000000000000000000000000000000004003000000002001
     [0x800004000018200002000010000,0x800004000018200002000010000,0x800004000018200002000010000,0x800004000018500002800010000,0xe0000b000060b0002000002c000,0x60000300001830000180000c000,
      0x40000c000011800005000008000,0x40000b000010300003000008000,0x400003000010300001800008000,0x400002000010200001000008000,0x400006000010300005000008000,0x60000b0000c020000600000c000,
      0x400002000010200001000008000,0x1400040000050d00005000018000,0x800004000020200002000010000,0x10200000c00004000040800000,0x10200000c00004000040800000,0x10200000c00004000040800000,
      0x1c580003000016000401600000,0x10200000c0000a000050800000,0x86000008000300000a0400000,0xc180000c00006000030600000,0x8180000800006000030400000,0x8580000800006000060400000,
      0x83000008000060000a0400000,0x8100000800004000020400000,0x8100000800004000020400000,0xc5800060000040000c0600000,0x10200001000004000040800000,0x2a00000280001a0000a0c00000,
      0x408002000000000001020000002,0x8300040000000000049c0000004,0x628006000000000001870000003,0x60c003000000000001830000003,0x80c004000000000002830000004,0x408002000000000001020000002,
      0x800c006000000000003030000006,0x80c004000000000005030000004,0x624040000000000001870000003,0x700008000000000001c00000003,0x80c004000000000002830000004,0x408002000000000001020000002,
      0x824004000000000003860000004,0x80c004000000000002830000004,0x70000a0000000000018c0000003,0x618006000000000001840000003,0x408002000000000001020000002,0x60c003000000000001830000003,
      0x60c003000000000001830000003,0x181020000000000000e090000200,0x408100000000000001020000100,0x140c300000000000003830000180,0x60c180000000000001830000180,0x610200000000000001850000200,
      0x408100000000000001020000100,0x700300000000000001860000300,0x6102000000000000018a0000200,0x800c400000000000020030000180,0x120e000000000000003830000180,0x610200000000000001850000200,
      0x408100000000000001020000100,0x1210200000000000003070000200,0x610200000000000001850000200,0xc0c300000000000002030000180,0x800c500000000000006030000180,0x408100000000000001020000100,
      0x60c180000000000001830000180,0x60c180000000000001830000180,0x24680000838080000000500480,0xc380002410006000000608300,0x2498001004800a000000e1a000,0x10200000c10004000000808200,
      0x100200000c38008000000818200,0x2420000083800a000000424480,0x24b80000c10016000001a08480,0x12000000c10008000000e08200,0x1e000003480008000001218500,0x18800010010004000002608580,
      0xc800005810004000000608300,0x10600000c1001800000120a000,0xc10000082000600000040c100,0x14480003040008000000a18200,0x10400000c10018000000a08280,0x18300001810008000000c08300,
      0xc10000082000600000040c100,0x10200000c10004000000808200,0x1c300000c3000a000000c30300,0x60000700084830000000040c006,0x120000d001c14000000008008009,0x1200013002600500000000c1c040,
      0x800004000818200000000410004,0x8000004001c18400000000c10004,0x1200004001c10500000001208009,0x1200017000818b00000000434009,0x80004000081840000000041c004,0xc00010000a0020000000044c00b,
      0xe00040004068400000000c2400a,0x80000c000818c00000000424040,0x6000100008b020000000040c006,0x600002001010300000000608002,0xa00009002060400000000c14004,0x800008000818c00000000414005,
      0xc00006000830400000000418006,0x600002001010300000000608002,0x800004000818200000000410004,0xe00006001818500000001818006,0xc0000000000000000000,0xc0000000000000000000,
      0x40000000000000000000,0x40000000000000000000,0x80000000000000000000,0x80000000000000000000,0x40000000000000000000,0x40000000000000000000,
      0x60000000000000000000,0x60000000000000000000,0x800000000000000000000,0xa0000000000000000000,0xa0000000000000000000,0x40000000000000000000,
      0x40000000000000000000,0x587000010000000060000280,0x103000018000000030000100,0x109000200000000070000100,0x104000020000000060000100,0x183000010000000030000180,
      0x5870000200000000c0000580,0x2004000020000000050000900,0x106000028000000040000100,0x386000028000000070000280,0x183000010000000030000180,0x2007000010000000400000880,
      0x104000020000000070000100,0x406000030000000080000400,0x104000020000000060000100,0x104000020000000050000100,0x103000018000000030000100,0x109000028000000060000100,
      0x104000020000000060000100,0xc0d000038000000080000900,0x182000c00000001800000002,0x38b000800000003000000005,0x482010000000003800000002,0x202001000000003000000002,
      0x183000800000001800000003,0x240001000000002800000012,0x38b00100000000600000000b,0x302001400000002000000002,0x307001400000003800000005,0x183000800000001800000003,
      0x202001000000003800000002,0x3c0000800000020000000011,0x308001800000004000000008,0x202001000000003000000002,0x202001000000002800000002,0x182000c00000001800000002,
      0x482001400000003000000002,0x202001000000003000000002,0x698001c00000004000000012,0x2000000004001020000002,0x7000000006005060000004,0x900000000c00c8c0000012,
      0x6000000008001850000003,0x6000000008001880000003,0x2000000004001020000002,0x400000000a001840000003,0x7000000008001850000003,0x900000000e004860000009,
      0x40000000006020060000010,0x6000000008001850000003,0x2000000004001020000002,0x6000000008003070000004,0x5000000008001870000003,0xc00000000a00506000000a,
      0x400000000a020040000013,0x2000000004001020000002,0x6000000008001850000003,0x6000000080001880000003,0x3800000003000030a0000200,0x100000000200001020000100,
      0x480000000600006190000900,0x300000000400002830000180,0x300000000400004030000180,0x100000000200001020000100,0x200000000500002030000180,0x380000000400002830000180,
      0x480000000700003090000480,0x300000000400002830000180,0x2000000000300003400000800,0x100000000200001020000100,0x300000000400003860000200,0x280000000400003830000180,
      0x200000000500002400000980,0x6000000005000030a0000500,0x100000000200001020000100,0x300000000400002830000180,0x300000004000004030000180,0x180000000000,
      0x180000000000,0x80000000000,0x80000000000,0x100000000000,0x100000000000,0x1000000000000,
      0x80000000000,0x80000000000,0xc0000000000,0xc0000000000,0x140000000000,0x140000000000,
      0x80000000000,0x80000000000,0x408000000010806003000008007,0x70000000020020c006000020008,0xe3400000002020e003800018007,0xa0c000000018206002800014005,
      0x408000000010308001800008003,0xe0c00000002070600380001c007,0x80c000000068206004800010004,0x81c000000028c10004000010005,0x408000000010308001800008003,0x408000000011706008800008007,
      0x100c000000068206006800014040,0x101c000000028c2202000001800b,0x240c00000001c00600880001c00a,0xc0c000000028206020000014005,0x180c00000005020600b000020008,0x62000000002020c002800020008,
      0xa1c00000002020c002800100005,0xa0c000000018206002800014005,0xc1c000000024010009000020040,0x800c0000100006040000c1000400,0x408000000800310000060400380,0x1a1c000001000704000070c00380,
      0x614000000c00304000050a00280,0x408000000800406000030400180,0x61c00000100030e000070e00380,0x610000003400304000090800200,0xe10000001400818000080800280,0x408000000800406000030400180,
      0x6200000034003040000d0a02000,0x40800000080032e000110400380,0x648000000c00380000110e00500,0xe20000001401118000400c00580,0x618000001400304000400a00280,0x630000002800304000161000400,
      0x100c000001000604000051000400,0xe14000001000604000058000280,0x614000000c00304000050a00280,0xe18000001000880000121002000,0x41c000000000000050a34280,0x182000000000000030608180,
      0x102000000000000020408100,0x102000000000000020408100,0x10300000000000003040c100,0x10d0000000000000b0500100,0x10500000000000007041c100,0x202000000000000040808200,
      0x307000000000000050a20280,0x10300000000000003040c100,0x202000000000000040808200,0x106000000000000400420100,0x140000000000000090500100,0x502000000000000050a08280,
      0x302000000000000068008300,0x102000000000000020408100,0x202000000000000040808200,0x102000000000000020408100,0x10600000000000007042c100,0x10300000000000180040c003,
      0xe08000000000002801a14005,0x102000000000001000408002,0x102000000000001000408002,0x182000000000001800608002,0x282000000000003800e08002,0x682000000000005808008002,
      0x104000000000002000410004,0x386000000000002801014005,0x182000000000001800608002,0x104000000000002000410004,0x2002000000000004808008002,0x302000000000020001008002,
      0x10a000000000002800414005,0x106000000000003000500006,0x102000000000001000408002,0x104000000000002000410004,0x102000000000001000408002,0x302000000000003801608002]),
   []⟩

private def f53x1 := (refineRows f53x0 (play (extend b53 (single b53 t53) u53_2) (single b53 t53) true) c53x0 (prev b53) alone)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x1A : screenRow f53x1 c53x1 false (f53x1.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x1B : screenRow f53x1 c53x1 true (f53x1.pool true) := by decide +kernel

theorem v53x1 : screen f53x1 c53x1 := ⟨v53x1A,v53x1B⟩

private def c53x2 : Cert :=
  ⟨8,(fun a => if a then
    plain 0x16400016300000000000000000000000000016200000000000000000000000016100000000016000015f00015e15d15c00000015b00015a00015915815700015615500000000000015400000015315200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015100000015000000014f14e14d00014c00014b00014a14914814714600000014500014400000000014300000000000000000000000014200000000000000000000000000000000014100000014013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e00013d00000000000000000000000000013c00000000000000000000000013b00000000013a00013900013813713613500013400013300013200013100013012f00000000000012e00000012d12c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b12a00000000000000000012912800012700000000000000000000000000000012612512412300000000000000000012212100000000000000000000000012011f11e11d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00011b00000000000000000000000000011a00000000000000000000000011900000000000000011800000011711611511411300011200011100011010f10e00000010d00000010c00000000010b10a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090001080000000000000000000000000001070000000000000000000000001060000000001050001040000001031021010001000000ff0000fe0fd0fc0000fb0fa0000000000000f90000000f80f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f60000f50000000000000000000000000000f40000000000000000000000000f30000000000f20000000000f10f00ef0ee0000ed0000ec0000eb0ea0e90000e80e70000000000000e60000000e50e40e30e20000000000000000000000000000000e10e00000000000000000000df0de0dd0000000000000000dc0db0000000000000000000da0d90000000000000000000000000000000d80d70000000d60d50000d40000000000000000000000000000000d30d20000000000000000000d10d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000000000c50000000000000000000000000000c40000000000000000000000000c30000000000c20000c10000c00bf0be0bd0000bc0000bb0000ba0b90b80000b70b60000000000000b50000000b40b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b20000b10000000000000000000000000000b00000000000000000000000000af0000000000ae0000ad0000ac0ab0aa0a90000000000a80000a70a60a50000a40a30000000000000a20000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00000000000000000009e09d09c09b00000000000000000000000000000009a09909809700000000000000000009609500000000000000000000000009409309209100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000008f00000008e08d08c00000000008b00008a08908808708600000008500008400000000008300000000000000000000000008200000000000000000000000000008100008000000007f07e00007d00007c00000000000000000000000000000000000000000000000000000007b00000000007a00007900007807707607500007400007300007207107000006f06e00000000000006d00000006c06b06a06900000000000000000000000000000000006800000000000000000006706606500000000000006406306200000000000000000006106000000000000000000000000000000005f05e00000005d05c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00005a00000000000000000000000000005900000000000000000000000005800000000005700005600005505405305200005100005000004f04e04d00000004c00000000000004b00000004a04904800004700000000000000000000000000004600000000000000000000000004500000000004400004300000004204104003f03e00003d00003c00003b03a03900000000000000003800000000003703600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003503400000000000000000003300003203100000000000000000000000000000003002f02e02d00000000000000000002c02b00000000000000000000000002a02902802700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002600002500000000000000000000000000002400000000000000000000000002300000000002200002100000002001f01e01d01c00001b00001a00001901801700000001600000001500000000001400000001300000001200000001101000f00000e00000d00000c00b00a009008000000007000006000000000005000000000000000000000000004000000000000000000000000000003000002000000000001
     0x16400016300000000000000000000000000016200000000000000000000000016100000000016000015f00015e15d15c00000015b00015a00015915815700015615500000000000015400000015315200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015100000015000000014f14e14d00014c00014b00014a14914814714600000014500014400000000014300000000000000000000000014200000000000000000000000000000000014100000014013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e00013d00000000000000000000000000013c00000000000000000000000013b00000000013a00013900013813713613500013400013300013200013100013012f00000000000012e00000012d12c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b12a00000000000000000012912800012700000000000000000000000000000012612512412300000000000000000012212100000000000000000000000012011f11e11d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00011b00000000000000000000000000011a00000000000000000000000011900000000000000011800000011711611511411300011200011100011010f10e00000010d00000010c00000000010b10a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090001080000000000000000000000000001070000000000000000000000001060000000001050001040000001031021010001000000ff0000fe0fd0fc0000fb0fa0000000000000f90000000f80f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f60000f50000000000000000000000000000f40000000000000000000000000f30000000000f20000000000f10f00ef0ee0000ed0000ec0000eb0ea0e90000e80e70000000000000e60000000e50e40e30e20000000000000000000000000000000e10e00000000000000000000df0de0dd0000000000000000dc0db0000000000000000000da0d90000000000000000000000000000000d80d70000000d60d50000d40000000000000000000000000000000d30d20000000000000000000d10d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000000000c50000000000000000000000000000c40000000000000000000000000c30000000000c20000c10000c00bf0be0bd0000bc0000bb0000ba0b90b80000b70b60000000000000b50000000b40b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b20000b10000000000000000000000000000b00000000000000000000000000af0000000000ae0000ad0000ac0ab0aa0a90000000000a80000a70a60a50000a40a30000000000000a20000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00000000000000000009e09d09c09b00000000000000000000000000000009a09909809700000000000000000009609500000000000000000000000009409309209100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000008f00000008e08d08c00000000008b00008a08908808708600000008500008400000000008300000000000000000000000008200000000000000000000000000008100008000000007f07e00007d00007c00000000000000000000000000000000000000000000000000000007b00000000007a00007900007807707607500007400007300007207107000006f06e00000000000006d00000006c06b06a06900000000000000000000000000000000006800000000000000000006706606500000000000006406306200000000000000000006106000000000000000000000000000000005f05e00000005d05c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00005a00000000000000000000000000005900000000000000000000000005800000000005700005600005505405305200005100005000004f04e04d00000004c00000000000004b00000004a04904800004700000000000000000000000000004600000000000000000000000004500000000004400004300000004204104003f03e00003d00003c00003b03a03900000000000000003800000000003703600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003503400000000000000000003300003203100000000000000000000000000000003002f02e02d00000000000000000002c02b00000000000000000000000002a02902802700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002600002500000000000000000000000000002400000000000000000000000002300000000002200002100000002001f01e01d01c00001b00001a00001901801700000001600000001500000000001400000001300000001200000001101000f00000e00000d00000c00b00a009008000000007000006000000000005000000000000000000000000004000000000000000000000000000003000002000000000001
     [0x0,0x2020202020c0808020306029f05030202060200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x20202040402020b020202040b0402020267030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d030202050204020206030802030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x4040403080c05040202a10a0409020404020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406030404070602040261090404020406020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x5040402080404080302087e09040204040203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302029002030202050a0302040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x604057c090203020203020202030203030203030a02040503030a050204030302660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x49102020202020302030b030303050404020409080203080404087b0204040502030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0xd03a009030303020302040303060203090207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x6050503080507020502040407600205070203040404030a0504020d020809049e02040402030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x8e06040509020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020303030347040c0202020c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x0,0x7030502024a0202020403060203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x706040593020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x74b0209040505020309070608040208060203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x4020303020204020202040202044902030203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x20203029805020203020305020202020204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040603040464060204020d090404020409020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x9a02020202020c0808020306020503020206020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa02020202020608020307020a050302027f02020204020502020804020904020202020268030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x202030207820202030203060202020202040500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202044803020203030d030202030d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x20202049004020202080202040b0402020203,
      0x0,0x0,0x0,0x20202030304020202080202047d0302020205,0x305020207020402020d030e0203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x202030205050202030203070202020202047900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x202020407020206020202050463020202040300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x0,0x50407069b02030202030202020302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x30502020702060202040373020302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202030a040202050202020403030202020500000000000000000000000000000000000000,0x0,0x4040403080504024e020a09040b02040402030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2020203040202080202020403030202029605000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030402050a03030504020a6603030203030200000000000000000000000000000000000000,
      0x0,0x0,0x0,0x30303056206030302070203040502030302050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x306030303025002020602020206020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa0306060303030203028503030402030902040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007030302030304040304027b0307040203030200000000000000000000000000000000000000,
      0x20202030402028102020204030302020209054f020202020203030204060203070402020302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x5050306060505029c0204040506020505020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x650505030805080205020505070c0205070203020203020402020304020399020202020209050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x30303090505030302020304050802030302690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b0903030a0302030204030306020307028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x2020302070202038302030602020202020405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c03030302030202470202020c020000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0xd030903039b0302030204030306020309020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x202020305090202050202027c03030202020400000000000000000000000000000000000000,
      0x0,0x303050205090303050502910a03030203030200000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x4020303020204020202490402020402030203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x20202020405030303038002020204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x50404020a04040e040209840804020404020504030404030303020302970303080203040208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60203020702050302020a020202080a029f02,0x0,
      0x2020204090502020261020204040802020203,0x0,0x2020205040202029c020208060402020204030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x30304020603034d0402050903030203030205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c02020b02030202050d0502640200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x303030407090303020203a40405020303020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc0202020202060b020307026b050302020802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x303040204030304510204040303020303020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x202070b03020203039203020203050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503730303050302030205030304020309020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x404040305a3040207020707040502040402030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x202048f03020203030603020203050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,
      0x0,0x306020205020402020703920203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x4054a0607020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x38f0202050204020206030802030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204030202034803030d02020d0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x7020202020209060902037a0205030202080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030702020302030202036806020a0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x2020203079e0202050202020503030202020400000000000000000000000000000000000000,0x0,
      0x20205026a06020204020408020202020204030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005030903030303030c050702020499000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x303030a0d050303030203070572020303040e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x20202020303030383050702020204000000000000000000000000000000000000004e030a03030c0302030204030306020307020900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x30502020702040202a303060203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7020202020206a5020305020b070302020502000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x30402020302030202037f0502040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x303050204600303050902080503030203030200000000000000000000000000000000000000,
      0x36b0a03030c0302030204030306020307020900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x20202020205050502030902059703020208020000000000000000000000000000000000000000000000000000000000000000000004040205080902030b04040f850404040504030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x2020502a502020408020406020202020204030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x30304029d030309040205070303020303020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0xa030302030307a00309020603040b0203030200000000000000000000000000000000000000,0x0,
      0x40a0202040c030303030c0303036502020205040202020602024f080402020204030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x202020303020202050202090503020202049600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202040b040202020b020204670402020203,0x0,0x0,0x0,
      0x202020506020204070204630202020202040300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x2020202020b08070203050207840302020502000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050203027e0206030202060202020505020502,0x0,0x0,0x302060202030203020603025102060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x2020202024d0303020406020307040202030200000000000000000000000000000000000000000000000000000000000000000000020202030302020205020281050302020204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x4040403059d04020702070704050204040203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x20202040502020205020204045002020205030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x40202020202040874020304020403020205020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000693030303020302020a02020204020000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0xa205050306060505020204040506020505020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x507030303020302028e02020204020000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x40c06050f020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,
      0x2020302060202030402030402020202027a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x405060774020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020203030b02020205020204040302020204,0x0,0x4040403084c050402020a09040b020404020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x30302030305020506030307040262030302050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x7030202050206020204039a02030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x64b08020408060709030205050409020702030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x2020202070603030303690202020a000000000000000000000000000000000000000803080303060302030204030379020306020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x20204020602020b0402720c02020202020e050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x30aa40303060302030206030304020307020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20202030306020202a1020204040302020204,0x0,0x0,
      0x0,0x0,0xc02020202024c060b020307020503020208020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020403020203820303060202050300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3030304090303020602036a0405020303020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204030202080c0304060202980400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x4a2060507020302020302020203020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] else
    plain 0x12000011f00000000000000000000000000011e00000000000000000000000011d00000000011c00011b00011a11900011800011700011600011511411300011211100000000000011000000010f10e10d00010c00000000000000000000000000010b00000000000000000000000010a0000000001090001080000001071061050001040001030001020001011000ff0000000fe0000000fd0000000000fc0fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0000f90000000000000000000000000000f80000000000000000000000000f70000000000f60000f50000f40f30f20f10000f00000ef0000ee0ed0000000ec0eb0000000000000ea0000000e90e80e70000e60000000000000000000000000000e50000000000000000000000000e40000000000e30000e20000000e10e00df0de0dd0000dc0000db0000000da0d90000000d80000000d70000000000d60d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40d30000000000000000000000000000000d20d10000000000000000000000d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000c50000000c40000000c30c20c10000c00000bf0000be0bd0bc0bb0000000000ba0000b90000000000b80000000000000000000000000b70000000000000000000000000000b60000b50000000b40b30b20000000000000b10b00000af0ae0ad0000ac0000ab0000aa0a90000a80000a70000a60000000000a50000000000000000000000000a40000000000000000000000000000a30000a20000000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00009e00000000000000000000000000009d00000000000000000000000009c00000000009b00009a00009900009809700009600009500009409309200009109000000000000008f00000008e08d08c00008b00000000000000000000000000008a00000000000000000000000008900000000008800008700000000008608508408300008200008100008007f07e00000007d00000007c00000000007b07a07907800000000000000000000000000000007707600000000000000000007507407300000000000007207100000000000000000000007006f00000000000000000000000000000006e06d00000006c06b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a00000006900000006806700000006600006500006406306206106000000005f00005e00000000005d00000000000000000000000005c00000000000000000000000000005b00005a00000005905805700000000000005605500000005405300005200005100005004f04e04d00004c00004b00000000004a00000000000000000000000004900000000000000000000000000004800004700000000004604500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000004300000004204104000003f00003e00003d00003c03b03a00000003900003800000000003700000000000000000000000003600000000000000000000000000003500003400000003303203100000000000003002f00002e02d02c00002b00002a00002900002802700002600002500000000002400000000000000000000000002300000000000000000000000000002200002100000000002001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01d00000000000000000001c01b01a01900000000000000000000000000000001801701601500000000000000000001401300000000000000000000000001201101000000000000000000000000000000f00e00000000000000000000d00c00b00a000000000000000000000000000000009008007006000000000000000000005004000000000000000000000000003002000001
     0x12000011f00000000000000000000000000011e00000000000000000000000011d00000000011c00011b00011a11900011800011700011600011511411300011211100000000000011000000010f10e10d00010c00000000000000000000000000010b00000000000000000000000010a0000000001090001080000001071061050001040001030001020001011000ff0000000fe0000000fd0000000000fc0fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0000f90000000000000000000000000000f80000000000000000000000000f70000000000f60000f50000f40f30f20f10000f00000ef0000ee0ed0000000ec0eb0000000000000ea0000000e90e80e70000e60000000000000000000000000000e50000000000000000000000000e40000000000e30000e20000000e10e00df0de0dd0000dc0000db0000000da0d90000000d80000000d70000000000d60d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40d30000000000000000000000000000000d20d10000000000000000000000d00cf0000000000000ce0cd0cc0000000000000000000cb0ca0000000000000000000000000000000c90c80000000c70c60000c50000000c40000000c30c20c10000c00000bf0000be0bd0bc0bb0000000000ba0000b90000000000b80000000000000000000000000b70000000000000000000000000000b60000b50000000b40b30b20000000000000b10b00000af0ae0ad0000ac0000ab0000aa0a90000a80000a70000a60000000000a50000000000000000000000000a40000000000000000000000000000a30000a20000000000a10a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f00009e00000000000000000000000000009d00000000000000000000000009c00000000009b00009a00009900009809700009600009500009409309200009109000000000000008f00000008e08d08c00008b00000000000000000000000000008a00000000000000000000000008900000000008800008700000000008608508408300008200008100008007f07e00000007d00000007c00000000007b07a07907800000000000000000000000000000007707600000000000000000007507407300000000000007207100000000000000000000007006f00000000000000000000000000000006e06d00000006c06b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a00000006900000006806700000006600006500006406306206106000000005f00005e00000000005d00000000000000000000000005c00000000000000000000000000005b00005a00000005905805700000000000005605500000005405300005200005100005004f04e04d00004c00004b00000000004a00000000000000000000000004900000000000000000000000000004800004700000000004604500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000004300000004204104000003f00003e00003d00003c03b03a00000003900003800000000003700000000000000000000000003600000000000000000000000000003500003400000003303203100000000000003002f00002e02d02c00002b00002a00002900002802700002600002500000000002400000000000000000000000002300000000000000000000000000002200002100000000002001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e01d00000000000000000001c01b01a01900000000000000000000000000000001801701601500000000000000000001401300000000000000000000000001201101000000000000000000000000000000f00e00000000000000000000d00c00b00a000000000000000000000000000000009008007006000000000000000000005004000000000000000000000000003002000001
     [0x0,0x0,0x0,0x0,0x6040206040402065d0a090409040404860706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x890505050805080b54070305040703050706070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x60402060404025a06090a04090404048706070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x8805050508050b080757030504070305070706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x20204024205020204020504020202020205030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x80371080303030603020204030302030608020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80202020202950802030602070c0302020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000502030202060302020206020205050205028c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x402020202020804020304020459030202020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x202040241050202040205040202020202030500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x802020202020894020306020c0703020206020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005020302020603020206020202050502058d02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8037008030306030203020403030203060208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x0,0x40202020202040802030402580403020205020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x80202020202080253030702050c03020202060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303020407030602038c070303020303070a02000000000000000000000000000000000000000000000000000000000000,0x0,0x303020704030602750307030302030307020a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006040c020202020203020387030303000000000000000000000000000000,0x0,
      0x70202020202066f02030502070b030202020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x40404030a460504020d020809040204040203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6050503080544070205020404070205070203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x303020655030402060309030302030309020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x802020202030303030a055a020202000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x802020202020852020307020c050302020602000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302070403060203078d030302030307020a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3030204070306020376070303020303070a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406020c0202020202038603030303,
      0x0,0x702020202026e06020305020b0703020205020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x40404030a4504050d020208090402040403020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3030256060304020306090303020303090402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x60505030805074305020204040702050703020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2080202030203030a035d05020202,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x202050503030202400404020206060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x0,0x0,0x0,0x6d040205050404020403070405020404060302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x80202020202085c0702030502070302020502000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x780202020202050505020309020503020208020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020404020208020202040b0402020203530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x6c04020505040402030407040502040406020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x802020202025b0802070305020703020202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x77020202020205050205030902050302020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020404020202080202040b040202025203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x30303040a0503030902020305040203035f020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030204030802040304040303020303760208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,
      0x3030206030402060309560303020303090204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x70405030404060402020505040402046d030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x30303040a050303020902030504020303025e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302040308020304040403030203037508020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,
      0x30302060304020306550903030203030904020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x70405030404060204020505040402046c02030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x0,0x0,0x0,0x0,0x2020505400303020204040202060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x602020202028a06020307020506030202020a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302040c030602035f090303020303090702000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x454020b0202020202030903030303,0x6040206040402030443060409020404070203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80202020202080702030502075b03020205020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4040204080902030c0404450a020404050203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x30302060a0304020307710303020303060402000000000000000000000000000000000000000000000000000000000000,0x0,0x6020202020206770203070206050302020a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002890202030203030c030704020202,0x60202020202068b0203070206050302020a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303020c040306025e0309030302030309020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x57040b020202020203020309030303000000000000000000000000000000,0x0,0x802020202020802070305025c07030202020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60402060404020403064404090204040703020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40402040809020c030404460a0204040503020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,
      0x0,0x303020a06030402037007030302030306020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x602020202020602780307020506030202020a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008802020202030303030c0407020202000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x3030205590304020309050303020303050402000000000000000000000000000000000000000000000000000000000000,0x0,0x0,
      0x0,0x0,0x0,0x6020302020503020202070202096f020902080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4030404030303070302020703030203048a0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302060d0306020395090303020303090702000000000000000000000000000000000000000000000000000000000000,0x0,
      0x303020303040402040303044102040303020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x303025805030402030509030302030305020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x0,0x0,0x0,0x403040403030703020302070303020304028b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303020d06030602030994030302030309020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6020302020503020207020202096e02090802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x0,0x3030203030404020403030442020403030402000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0]),
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨0,5,-2⟩,⟨0,-1,-3⟩⟩,⟨⟨0,5,2⟩,⟨0,1,-2⟩⟩,
    ⟨⟨0,10,-21⟩,⟨0,-2,-1⟩⟩,⟨⟨0,10,21⟩,⟨0,-2,1⟩⟩,⟨⟨0,690,-389⟩,⟨0,-84,-149⟩⟩,
    ⟨⟨0,690,389⟩,⟨0,-84,149⟩⟩,⟨⟨1,-13,2⟩,⟨1,0,0⟩⟩,⟨⟨1,2,-13⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,2,2⟩,⟨1,0,0⟩⟩,⟨⟨1,12,12⟩,⟨1,0,0⟩⟩,⟨⟨2,-1,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨3,-14,6⟩,⟨5,1,0⟩⟩,⟨⟨3,-4,36⟩,⟨-1,-1,0⟩⟩,⟨⟨3,6,-14⟩,⟨5,0,1⟩⟩,
    ⟨⟨3,36,-4⟩,⟨-1,0,-1⟩⟩,⟨⟨4,-2,3⟩,⟨0,1,1⟩⟩,⟨⟨4,3,-2⟩,⟨-1,1,-1⟩⟩,
    ⟨⟨5,-240,-252⟩,⟨101,0,2⟩⟩,⟨⟨5,-240,252⟩,⟨101,0,-2⟩⟩,⟨⟨5,-10,-18⟩,⟨7,7,-2⟩⟩,
    ⟨⟨5,-10,-7⟩,⟨-3,-3,2⟩⟩,⟨⟨5,-10,7⟩,⟨-3,-3,-2⟩⟩,⟨⟨5,-10,18⟩,⟨7,7,2⟩⟩,
    ⟨⟨5,0,-36⟩,⟨-7,0,-1⟩⟩,⟨⟨5,0,36⟩,⟨-7,0,1⟩⟩,⟨⟨5,10,-18⟩,⟨-7,0,-2⟩⟩,
    ⟨⟨5,10,-7⟩,⟨3,0,2⟩⟩,⟨⟨5,10,7⟩,⟨3,0,-2⟩⟩,⟨⟨5,10,18⟩,⟨-7,0,2⟩⟩,
    ⟨⟨5,240,-252⟩,⟨101,0,2⟩⟩,⟨⟨5,240,252⟩,⟨101,0,-2⟩⟩,⟨⟨8,6,21⟩,⟨-10,10,1⟩⟩,
    ⟨⟨8,21,6⟩,⟨8,-3,0⟩⟩,⟨⟨9,-12,8⟩,⟨-3,-3,-1⟩⟩,⟨⟨9,8,-12⟩,⟨1,-1,0⟩⟩,
    ⟨⟨11,-18,2⟩,⟨5,3,0⟩⟩,⟨⟨11,2,-18⟩,⟨1,-5,0⟩⟩,⟨⟨11,2,7⟩,⟨1,-5,0⟩⟩,
    ⟨⟨11,7,2⟩,⟨2,-3,0⟩⟩,⟨⟨12,-6,19⟩,⟨0,3,1⟩⟩,⟨⟨12,19,-6⟩,⟨8,-5,0⟩⟩,
    ⟨⟨13,-24,-24⟩,⟨-11,-6,0⟩⟩,⟨⟨13,6,6⟩,⟨1,-2,0⟩⟩,⟨⟨15,0,-8⟩,⟨-1,0,-2⟩⟩,
    ⟨⟨15,0,8⟩,⟨-1,0,2⟩⟩,⟨⟨20,-675,-414⟩,⟨2822,83,1⟩⟩,⟨⟨20,-675,414⟩,⟨2822,83,-1⟩⟩,
    ⟨⟨20,675,-414⟩,⟨2822,-83,1⟩⟩,⟨⟨20,675,414⟩,⟨2822,-83,-1⟩⟩,⟨⟨21,2,2⟩,⟨1,-10,0⟩⟩,
    ⟨⟨27,4,24⟩,⟨-1,7,0⟩⟩,⟨⟨27,24,4⟩,⟨-1,1,1⟩⟩,⟨⟨35,-70,-314⟩,⟨-9,-9,1⟩⟩,
    ⟨⟨35,-70,314⟩,⟨-9,-9,-1⟩⟩,⟨⟨35,70,-314⟩,⟨9,0,1⟩⟩,⟨⟨35,70,314⟩,⟨9,0,-1⟩⟩,
    ⟨⟨52,-771,174⟩,⟨-341,-23,0⟩⟩,⟨⟨52,174,-771⟩,⟨3850,-1155,-1⟩⟩,⟨⟨77,14,314⟩,⟨45,-225,-1⟩⟩,
    ⟨⟨77,154,274⟩,⟨121,0,-34⟩⟩,⟨⟨77,274,154⟩,⟨121,-34,0⟩⟩,⟨⟨77,314,14⟩,⟨-53,13,0⟩⟩,
    ⟨⟨108,146,771⟩,⟨-8855,6545,1⟩⟩,⟨⟨108,771,146⟩,⟨2450,-343,-1⟩⟩,⟨⟨131,-228,-228⟩,⟨47,27,0⟩⟩,
    ⟨⟨173,-154,226⟩,⟨73,82,0⟩⟩,⟨⟨173,226,-154⟩,⟨81,-62,0⟩⟩,⟨⟨189,-252,148⟩,⟨-47,-47,-20⟩⟩,
    ⟨⟨189,148,-252⟩,⟨65,-83,0⟩⟩,⟨⟨195,-140,-252⟩,⟨-505,-707,2⟩⟩,⟨⟨195,-140,252⟩,⟨-505,-707,-2⟩⟩,
    ⟨⟨195,140,-252⟩,⟨-505,707,2⟩⟩,⟨⟨195,140,252⟩,⟨-505,707,-2⟩⟩,⟨⟨205,-250,-14⟩,⟨33,27,1⟩⟩,
    ⟨⟨205,-250,14⟩,⟨33,27,-1⟩⟩,⟨⟨205,250,-14⟩,⟨33,-27,1⟩⟩,⟨⟨205,250,14⟩,⟨33,-27,-1⟩⟩,
    ⟨⟨227,-226,-46⟩,⟨1,1,0⟩⟩,⟨⟨227,-46,-226⟩,⟨15,74,0⟩⟩,⟨⟨229,-252,-72⟩,⟨-11,-10,0⟩⟩,
    ⟨⟨229,-72,-252⟩,⟨-11,-35,0⟩⟩,⟨⟨261,-228,32⟩,⟨77,88,-1⟩⟩,⟨⟨261,32,-228⟩,⟨13,-106,0⟩⟩,
    ⟨⟨315,0,-148⟩,⟨39,0,83⟩⟩,⟨⟨315,0,148⟩,⟨39,0,-83⟩⟩,⟨⟨317,-46,-46⟩,⟨9,62,0⟩⟩,
    ⟨⟨323,-14,-14⟩,⟨1,23,0⟩⟩,⟨⟨339,-72,-32⟩,⟨-77,-363,1⟩⟩,⟨⟨339,-32,-72⟩,⟨-5,-53,0⟩⟩,
    ⟨⟨448,-549,-354⟩,⟨-212,-173,0⟩⟩,⟨⟨448,-354,-549⟩,⟨17536,22194,-1⟩⟩,⟨⟨528,-414,421⟩,⟨2030,2590,1⟩⟩,
    ⟨⟨528,421,-414⟩,⟨181,-227,0⟩⟩,⟨⟨552,-146,549⟩,⟨8768,33154,1⟩⟩,⟨⟨552,389,414⟩,⟨-105,149,0⟩⟩,
    ⟨⟨552,414,389⟩,⟨-31,31,11⟩⟩,⟨⟨552,549,-146⟩,⟨49,-49,1⟩⟩,⟨⟨648,-174,421⟩,⟨770,2870,1⟩⟩,
    ⟨⟨648,421,-174⟩,⟨-102,157,0⟩⟩,⟨⟨708,-354,-29⟩,⟨0,-5,61⟩⟩,⟨⟨708,-29,-354⟩,⟨-12,-293,0⟩⟩]⟩

private def f53x2 := (refineRows f53x1 (play (extend b53 (single b53 t53) u53_2) (extend b53 (single b53 t53) u53_2) true) c53x1 id (children b53 (single b53 t53)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x2A : checkRows f53x2 c53x2 120 bound false (f53x2.pool false) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v53x2B : checkRows f53x2 c53x2 120 bound true (f53x2.pool true) := by decide +kernel

theorem v53x2 : valid f53x2 c53x2 120 bound := ⟨v53x2A,v53x2B⟩

theorem ban53 {m : ℕ} (h : Stuck m) (sp : Split 53 m) : False := by
  have e : Enough true b53.p m := enough_split sp
  have r1 := single_tracks h.g b53o l53
  have r2 := extend_tracks h.g b53o l53 e r1 j53_2
  have t0 := (plays b53o l53 r1 r1 e)
  have t1 := refined h.g t0 (plays b53o l53 r2 r1 e) longer (same _ _) v53x0 rfl
  have t2 := refined h.g t1 (plays b53o l53 r2 r2 e) (same _ _) longer v53x1 rfl
  exact exclude t2 h.g v53x2 (squarefree h.g) (by have := h.md;omega) h.lt

end Ten

namespace Ten

private def b71 := makeBook 71 4 14 0x18a949f2c413a66481fc548c618d12bc91178b60417c145b93509d47660ce9b0e39b3d5c3ca3032d0f44705c004504c5353821ba34a84aa204acc0658ee301 0x38761c28b1060d4a916ac0c1d3a652a17ae62c19b26ad1ebc0005bb672e1fbe122078e224234716289922a50b963260f9e428204136691a274ec1820a1152b
  [22589139,503501,7980747,40290005,21612245,48678603,4898515,37076685,15322866,58117870,
    18429683,47658733,74827469,59426515,36353743,31831761,69651181,55167731,56022735,19519185,
    30985931,9948885,70831829,23580363,5691089,28956367,45692653,38221555,16242381,39376595,
    26659571,71944941,65713873,10860239,9031406,13029106,62502642,11974382,67817167,68538065,
    20364013,72989427,73903827,6860493,3755763,52907757,32943823,57257681,29931211,61322965,
    66631381,41400011,27700945,17411791,35044083,14269165,24825553,46517967,43368147,2801357,
    54087405,34033395,49919726,64403186,52086477,50710227,44678859,60210901,25804501,63356619,
    1627853,42456787]

set_option maxHeartbeats 800000000 in
theorem b71o : Sound b71 := ⟨by decide +kernel, by decide +kernel⟩

private def t71 := 0x448cc19346c8904e9942938750210e1952b8b11ebc040c20518361431c3c0018104488142c9136ad23c664cd8315ab1fbe74edc392e59bb64894f1f2a517ae4688c9836688114c9d4a83a710a00c1d5aa8915e3d06082841a321c21e380808300409162899268d634766c98b058b5f3f76e9cb82c5db374a90f9e285572f707193d611490c8001f875e8a3822ea048e3c68a9874805424845a845aa9ba76c9962b6815290170dda12864f9b103cb298c0d7237c1a08126358c466f1c9d72759bc631098d8205f065c8e3032ca440f3e6ca1976845c34a41a0558adb266e9d6aa6a112111509d202a60f1a1238ba88e097a27e1e000243184564f5c1c5eb8a943c7d2256ed8b9670e5d3b7ef96ac60c59338f19ab4244c50b1222041000470f850c60d08141037af22c454ac3864084e1d50a53a62240d1b30651235cbca153e792a46cdcb1772e1dba7cfd62d62c19b28d1da35264858a10260c0020078e870868c0a1018278f624556a83074280e9c52a13272044d9a32611a2

set_option maxHeartbeats 800000000 in
theorem l71 : linked b71 t71 := by decide +kernel

private def c71 : Cert :=
  ⟨8,(fun a => if a then
    plain 0x1401301201101000f00e00000000000000000000000000000000000000d00000c00000000b00000000a000000000000000000000000000000009000000008000000000000000007000006000000005000000004000003002000000000000000000000000000000000001
     0x1401301201101000f00e00000000000000000000000000000000000000d00000c00000000b00000000a000000000000000000000000000000009000000008000000000000000007000006000000005000000004000003002000000000000000000000000000000000001
     [0x207050404054a04060402020204028802050a00,0x407050403030304060304894b0405030503000a,0x2030303047b0403050402020303036302000305,0x505020202020202025346816102090700020502,0x303030304080703088003640303030007630388,0x405490202020208710304050702000309030502,
      0x206068648030506040302020200020302030404,0x406040202020206040304060002070361034b02,0x6209020202020202020608000602056481028902,0x7a04020202020202020300080402040346020402,0x303030308476003040003060303038053040304,0x24c07040405076e000402020404710802050606,
      0x2058769030303006e0302020606080302030404,0x20503070605000307600202020502070204034a,0x2030303050005030547020202030208027b0305,0x270030900050603040802020248020402040304,0x26f070009030769040302020286020302030404,0x205000703030387070302020406490302030505,
      0x400056f700305054c0304090606050305030707,0x402020202020202037a620402040305020402] else
    plain 0x1c01b00000000000000000000000001a01900000000000000000000000001801701601500000000000001401301201100000001000f00e00d00000000c00b00a009000000000000008007006005000000000000000000000000004003000000000000000000000000002001
     0x1c01b00000000000000000000000001a01900000000000000000000000001801701601500000000000001401301201100000001000f00e00d00000000c00b00a009000000000000008007006005000000000000000000000000004003000000000000000000000000002001
     [0x2020303040403030202060502025159020202020304020205030300,0x2020303040403030202050602025652020202020403020203050003,0x20244060404746b02027f570202050602020202040402020b000503,0x202064504046a750202587e020206050202020204040202000b0305,0x40405054008060704040202040506075f7706030202060002020202,0x4040505084107060404020205040706765e03060202000602020202,
      0x202736d060604040202056802020404020202020900020204040304,0x2026c72060604040202670502020404020202020009020204040403,0x3030303050503034204020203850609030303000202060302020202,0x3030303050503030443020284030906030300030202030602020202,0x7047c5b0303046603030202070503030a00030302025e7702020202,0x4075c7d030365040303020205070303000a03030202765f02020202,
      0x3020303050403030283060406500400030306090404060705065259,0x203030304050303820204064f060004030309060404070606055651,0x4e5d0406070604040708020205000650070503850202040502020202,0x5a4d0604060704040807020200054f06050784030202050402020202,0x20203035479030302020b000202060402020202056802027e570605,0x2020303785503030202000b020204060202020267050202587f0506,
      0x3020203070203020200020207080283030343040202040402020202,0x2030302020702030002020208078202030304420202040402020202,0x20405050303080003020303040403030466030304040607756b0303,0x402050503030008020303030404030365040303040407066a740303,0x2030303070003030702557907060504030305050606410804040404,0x3020303000703030207785406070405030305050606084004040404,
      0x4020a000303050502030303040603037d5b0303726d050545060303,0x204000a0303050503020303060403035c7c03036c73050506440303,0x200040202030204030202024d5d0302070403030202040402020202,0x2020403020402020302025a4e0203040703030202040402020202]),
   [⟨⟨0,5,-3⟩,⟨0,-1,-2⟩⟩,⟨⟨0,5,3⟩,⟨0,-1,2⟩⟩,⟨⟨0,15,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨0,15,1⟩,⟨0,0,1⟩⟩,⟨⟨0,25,-7⟩,⟨0,2,7⟩⟩,⟨⟨0,25,7⟩,⟨0,2,-7⟩⟩,
    ⟨⟨2,-21,-11⟩,⟨-10,-1,0⟩⟩,⟨⟨2,-11,-21⟩,⟨-5,-1,0⟩⟩,⟨⟨2,-11,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨2,-1,-11⟩,⟨0,-1,0⟩⟩,⟨⟨3,-4,6⟩,⟨-1,-1,0⟩⟩,⟨⟨3,6,-4⟩,⟨-1,0,-1⟩⟩,
    ⟨⟨4,3,3⟩,⟨1,-1,0⟩⟩,⟨⟨5,-10,-272⟩,⟨-109,-109,2⟩⟩,⟨⟨5,-10,272⟩,⟨-109,-109,-2⟩⟩,
    ⟨⟨5,0,-6⟩,⟨-1,0,-1⟩⟩,⟨⟨5,0,6⟩,⟨-1,0,1⟩⟩,⟨⟨5,10,-272⟩,⟨109,0,2⟩⟩,
    ⟨⟨5,10,272⟩,⟨109,0,-2⟩⟩,⟨⟨8,-9,-9⟩,⟨-1,-1,0⟩⟩,⟨⟨10,-55,-19⟩,⟨-20,-4,1⟩⟩,
    ⟨⟨10,-55,19⟩,⟨-20,-4,-1⟩⟩,⟨⟨10,-5,-21⟩,⟨0,4,-1⟩⟩,⟨⟨10,-5,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨10,-5,1⟩,⟨0,0,1⟩⟩,⟨⟨10,-5,21⟩,⟨0,4,1⟩⟩,⟨⟨10,5,-21⟩,⟨0,-4,-1⟩⟩,
    ⟨⟨10,5,-1⟩,⟨0,0,-1⟩⟩,⟨⟨10,5,1⟩,⟨0,0,1⟩⟩,⟨⟨10,5,21⟩,⟨0,-4,1⟩⟩,
    ⟨⟨10,55,-19⟩,⟨-20,4,1⟩⟩,⟨⟨10,55,19⟩,⟨-20,4,-1⟩⟩,⟨⟨11,2,272⟩,⟨1,-5,0⟩⟩,
    ⟨⟨11,272,2⟩,⟨99,-4,0⟩⟩,⟨⟨12,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨12,9,-1⟩,⟨0,0,-1⟩⟩,
    ⟨⟨18,11,11⟩,⟨-3,5,0⟩⟩,⟨⟨20,-15,-7⟩,⟨3,3,2⟩⟩,⟨⟨20,-15,7⟩,⟨3,3,-2⟩⟩,
    ⟨⟨20,15,-7⟩,⟨3,-3,2⟩⟩,⟨⟨20,15,7⟩,⟨3,-3,-2⟩⟩,⟨⟨24,-7,-7⟩,⟨-2,-7,0⟩⟩,
    ⟨⟨25,-50,-292⟩,⟨35,35,-3⟩⟩,⟨⟨25,-50,292⟩,⟨35,35,3⟩⟩,⟨⟨25,50,-292⟩,⟨-35,0,-3⟩⟩,
    ⟨⟨25,50,292⟩,⟨-35,0,3⟩⟩,⟨⟨38,-19,41⟩,⟨0,-13,-6⟩⟩,⟨⟨38,41,-19⟩,⟨-14,13,0⟩⟩,
    ⟨⟨41,-38,292⟩,⟨13,14,0⟩⟩,⟨⟨41,292,-38⟩,⟨57,-8,0⟩⟩,⟨⟨50,-25,-19⟩,⟨0,3,-4⟩⟩,
    ⟨⟨50,-25,19⟩,⟨0,3,4⟩⟩,⟨⟨50,25,-19⟩,⟨0,-3,-4⟩⟩,⟨⟨50,25,19⟩,⟨0,-3,4⟩⟩,
    ⟨⟨55,-10,-292⟩,⟨-117,-702,2⟩⟩,⟨⟨55,-10,292⟩,⟨-117,-702,-2⟩⟩,⟨⟨55,10,-292⟩,⟨117,-585,2⟩⟩,
    ⟨⟨55,10,292⟩,⟨117,-585,-2⟩⟩,⟨⟨61,172,202⟩,⟨-31,11,0⟩⟩,⟨⟨61,202,172⟩,⟨53,-16,0⟩⟩,
    ⟨⟨95,-190,-208⟩,⟨81,81,-37⟩⟩,⟨⟨95,-190,208⟩,⟨81,81,37⟩⟩,⟨⟨95,190,-208⟩,⟨-81,0,-37⟩⟩,
    ⟨⟨95,190,208⟩,⟨-81,0,37⟩⟩,⟨⟨101,152,202⟩,⟨-3,2,0⟩⟩,⟨⟨101,202,152⟩,⟨-3,0,2⟩⟩,
    ⟨⟨125,-170,-172⟩,⟨1035,759,2⟩⟩,⟨⟨125,-170,172⟩,⟨1035,759,-2⟩⟩,⟨⟨125,170,-172⟩,⟨1035,-759,2⟩⟩,
    ⟨⟨125,170,172⟩,⟨1035,-759,-2⟩⟩,⟨⟨209,38,208⟩,⟨11,-55,-1⟩⟩,⟨⟨209,208,38⟩,⟨1,-1,0⟩⟩,
    ⟨⟨211,2,172⟩,⟨1,-105,0⟩⟩,⟨⟨211,172,2⟩,⟨75,-92,0⟩⟩]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000000 in
theorem v71 : valid (play (single b71 t71) (single b71 t71) true) c71 120 bound :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem ban71 {m : ℕ} (h : Stuck m) (sp : Split 71 m) : False := by
  have r1 := single_tracks h.g b71o l71
  exact blocked h sp b71o l71 r1 r1 v71

end Ten

open Ten

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ n
  suffices Ten.Rep (40*n+9) by
    unfold Ten.Rep at this
    push_cast at this
    exact this
  by_cases le : n≤1000000000
  · exact checked n le
  by_contra hn
  let m := 40*n+9
  have g : Ten.Gap m := ⟨by unfold m;omega,by unfold m;omega,hn⟩
  have f : Stuck m := ⟨g,Ten.three g,by unfold bound m;omega⟩
  apply hn
  have hu : ∀ p ∈ ([7,11,13,17,19,23,31,37,43,47,53,71] : List ℕ), ¬ ∃ r : ZMod p, r≠0 ∧ r^2= -(m:ZMod p) := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban7 f
    · exact ban11 f
    · exact ban13 f
    · exact ban17 f
    · exact ban19 f
    · exact ban23 f
    · exact ban31 f
    · exact ban37 f
    · exact ban43 f
    · exact ban47 f
    · exact ban53 f
    · exact ban71 f
  have sf := Ten.squarefree g
  have np := Ten.not_prime g
  have nr := Ten.from_root g
  by_cases ram : ∃ p ∈ ([7,11,13,17,19,23,31,37,43,47,53,71] : List ℕ), p ∣ m
  · exact h₂ m f.lt f.md sf np nr ram hu
  apply h₁ m f.lt f.md sf np nr
  rintro p hp ⟨r,hr⟩
  apply hu p hp
  refine ⟨r,?_,hr⟩
  intro hz
  rw [hz,zero_pow (by decide : 2≠0)] at hr
  exact ram ⟨p,hp,(ZMod.natCast_eq_zero_iff m p).mp (neg_eq_zero.mp hr.symm)⟩

end OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1_H1_R1
