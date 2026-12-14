import OMAReductions.R_oeis_a377224_R2
import Mathlib

-- Reduction oeis-a377224.R2.H3.R1
-- Credit: @jmillertasirio

/-!
# A377224, the squarefree tail

This refines @chenran818's reduction. I use three elementary arguments
in addition to the proof of Legendre's theorem credited below.

* Verify n ≤ 10^9 by shifting masks of sums of two polygonal terms.
* In a counterexample put m = 20n+2. Every integral representation
  of m by three squares can be normalized to (2,2,2) modulo 5 by
  independently changing signs. If -m is a nonzero square at an odd
  prime p, every such point admits two distinct rotations of
  denominator p, again normalized by signs. Transport one or two
  isotropic normal directions at each auxiliary prime along both
  rotations. A zero root suffices to supply one direction.
  To reduce the number of cases, apply a permutation of the three
  coordinates after each rotation. The directions at the first
  auxiliary prime determine the permutation, which acts on all the
  directions and the point itself.
* A finite table ranks states of the auxiliary directions. At minimum
  realized rank both moves must go to at least that rank. This forces
  an explicit axis for every realized state. Along each of the two
  moves the axes transform up to sign. For an actual point and the
  prescribed axis, their cross product is therefore divisible by
  every power of p. The two moves supply independent equations and
  the third comes from perpendicularity. Parallelism now contradicts
  squarefreeness and the size or congruence of m.

There are 231 finite tests. The Lean kernel checks the rotation tables,
all transitions, the rank or axis argument in every state, and coverage
of the required pairs and triples. This does not assume an effective
version of the eventual representation theorem in the literature.
-/

namespace OMA.R_oeis_a377224_R2_H3_R1

/-- The ramified case at 3. Thirteen nonzero-root tests and two
additional pairs are forbidden. -/
def H1 : Prop := ∀ n : ℕ,
    let m := 20*n+2
    let S := fun p : ℕ => ∃ x : ZMod p, x≠0 ∧ x^2 = -(m:ZMod p)
    1000000000 < n → Squarefree m →
    (∃ q ∈ m.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q m)) →
    (n%9=2 ∨ n%9=5) → n%7≠3 → n%7≠4 → n%7≠6 →
    (∀ p ∈ [11,13,17,19,23,29,37,41,47,61,73,109,127], ¬ S p) →
    (S 31 → ¬ S 59) → (S 43 → ¬ S 53) →
    (n%7=2 → ∀ p ∈ [11,17,23,29,31,37,43,53,73], ¬ S p) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

/-- The ramified case at 7 with 3 unramified. At most one of the
six primes in the second list can have a nonzero root. -/
def H2 : Prop := ∀ n : ℕ,
    let m := 20*n+2
    let S := fun p : ℕ => ∃ x : ZMod p, x≠0 ∧ x^2 = -(m:ZMod p)
    1000000000 < n → Squarefree m →
    (∃ q ∈ m.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q m)) →
    n%3=1 → n%7=2 →
    (∀ p ∈ [11,17,23,29,31,37,43,53,73], ¬ S p) →
    (∀ p ∈ [13,19,41,47,59,61], ∀ q ∈ [13,19,41,47,59,61], p<q → S p → ¬ S q) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

/-- The case prime to 21. At most two of the fourteen primes can have
nonzero roots, and 32 pairs are excluded even if there is no third. -/
def H3 : Prop := ∀ n : ℕ,
    let m := 20*n+2
    let S := fun p : ℕ => ∃ x : ZMod p, x≠0 ∧ x^2 = -(m:ZMod p)
    1000000000 < n → Squarefree m →
    (∃ q ∈ m.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q m)) →
    n%3=1 → (n%7=0 ∨ n%7=1 ∨ n%7=5) →
    (∀ p ∈ [11,13,17,19,23,29,31,37,41,43,47,53,59,61], ∀ q ∈ [11,13,17,19,23,29,31,37,41,43,47,53,59,61], p<q → S p → S q →
      (p,q) ∉ [(11,13),(11,17),(11,19),(11,23),(11,29),(11,31),(11,37),(11,41),(11,43),(11,47),(11,53),(11,59),(11,61),(13,23),(17,23),(17,47),(19,23),(23,29),(23,37),(23,41),(23,43),(23,47),(23,53),(23,59),(23,61),(29,47),(31,41),(31,47),(37,47),(41,47),(47,53),(47,59)] ∧
      ∀ r ∈ [11,13,17,19,23,29,31,37,41,43,47,53,59,61], q<r → ¬ S r) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166), namespace renamed; only the final wrapper (m = 2 mod 4 gives m mod 8 in {2, 6}) is new.

open MeasureTheory

namespace Quinary.Legendre

/-- `k` is a sum of three squares. -/
private def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- `n` is a sum of four squares, none of which is `7 ^ 2`. -/
private def Good (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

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

end Quinary.Legendre

/-! Enumerate the signed indices 0, -1, 1, -2, 2, ...
The successive differences of x(5x+1)/2 permit a sweep by shifts
of one bit mask for the other two variables. -/
namespace Quinary

private def w (i : ℕ) : ℕ :=
  let x := i/2
  if i%2=0 then x*(5*x+1)/2 else (x+1)*(5*x+4)/2

private def signIndex (i : ℕ) : ℤ := if i%2=0 then (i/2:ℕ) else -((i/2:ℕ):ℤ)-1

private def delta (i : ℕ) := if i%2=0 then 4*(i/2)+2 else i/2+1

theorem w_spec (i : ℕ) : 2*(w i:ℤ)=signIndex i*(5*signIndex i+1) := by
  have div (a : ℕ) (ha : Even a) : 2*((a/2:ℕ):ℤ)=(a:ℤ) := by
    obtain ⟨_,h⟩ := ha
    omega
  unfold signIndex w
  dsimp only
  split
  · rw [div _ (by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega)]
    push_cast
    rfl
  rw [div _ (by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega)]
  push_cast
  ring

theorem w_succ (i : ℕ) : w (i+1)=w i+delta i := by
  have e : (2:ℤ)*w (i+1)=2*(w i:ℤ)+2*(delta i:ℤ) := by
    rw [w_spec,w_spec]
    unfold signIndex delta
    by_cases h : i%2=0
    · rw [if_pos h,if_pos h,if_neg (show (i+1)%2≠0 by omega),
        show (i+1)/2=i/2 by omega]
      push_cast
      ring
    rw [if_neg h,if_neg h,if_pos (show (i+1)%2=0 by omega),
      show (i+1)/2=i/2+1 by omega]
    push_cast
    ring
  omega

theorem w_mono : Monotone w :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

theorem form {n t y z : ℕ} (e : n=2*w t+w y+w z) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 := by
  refine ⟨signIndex y-signIndex z,10*signIndex t+1,5*(signIndex y+signIndex z)+1,?_⟩
  rw [e]
  push_cast
  linear_combination -20*w_spec t -10*w_spec y -10*w_spec z

theorem band {b k i x j d : ℕ} :
    let tri := fun t : ℕ => 2*w t
    let pen := fun z : ℕ => w z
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
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 := by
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

end Quinary

/-! Every interval is checked by kernel reduction. -/

namespace Quinary

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem checked (n : ℕ) (hn : n≤1000000000) (hne : n≠1) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 := by
  have b0 : ∀ n : ℕ, 2≤n → n<1372332 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=0) (k:=1) (i:=1481) (x:=176) (j:=248) (d:=40085) (by decide +kernel)

  have b1 : ∀ n : ℕ, 1372332≤n → n<5482662 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=1456) (k:=25) (i:=1505) (x:=254) (j:=358) (d:=84020) (by decide +kernel)

  have b2 : ∀ n : ℕ, 5482662≤n → n<12330992 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=2926) (k:=35) (i:=1515) (x:=339) (j:=404) (d:=157349) (by decide +kernel)

  have b3 : ∀ n : ℕ, 12330992≤n → n<21917322 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=4409) (k:=32) (i:=1512) (x:=370) (j:=596) (d:=229044) (by decide +kernel)

  have b4 : ∀ n : ℕ, 21917322≤n → n<34241652 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=5890) (k:=31) (i:=1511) (x:=441) (j:=624) (d:=242192) (by decide +kernel)

  have b5 : ∀ n : ℕ, 34241652≤n → n<49303982 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=7363) (k:=38) (i:=1518) (x:=464) (j:=653) (d:=406949) (by decide +kernel)

  have b6 : ∀ n : ℕ, 49303982≤n → n<67104312 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=8848) (k:=33) (i:=1513) (x:=506) (j:=713) (d:=428108) (by decide +kernel)

  have b7 : ∀ n : ℕ, 67104312≤n → n<87642642 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=10328) (k:=33) (i:=1513) (x:=543) (j:=876) (d:=456110) (by decide +kernel)

  have b8 : ∀ n : ℕ, 87642642≤n → n<110918972 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=11803) (k:=38) (i:=1518) (x:=547) (j:=770) (d:=635768) (by decide +kernel)

  have b9 : ∀ n : ℕ, 110918972≤n → n<136933302 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=13284) (k:=37) (i:=1517) (x:=675) (j:=803) (d:=630359) (by decide +kernel)

  have b10 : ∀ n : ℕ, 136933302≤n → n<165685632 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=14758) (k:=43) (i:=1523) (x:=773) (j:=789) (d:=873194) (by decide +kernel)

  have b11 : ∀ n : ℕ, 165685632≤n → n<197175962 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=16244) (k:=37) (i:=1517) (x:=768) (j:=914) (d:=759897) (by decide +kernel)

  have b12 : ∀ n : ℕ, 197175962≤n → n<231404292 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=17726) (k:=35) (i:=1515) (x:=701) (j:=987) (d:=842247) (by decide +kernel)

  have b13 : ∀ n : ℕ, 231404292≤n → n<268370622 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=19203) (k:=38) (i:=1518) (x:=753) (j:=1060) (d:=954794) (by decide +kernel)

  have b14 : ∀ n : ℕ, 268370622≤n → n<308074952 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=20686) (k:=35) (i:=1515) (x:=862) (j:=1026) (d:=963839) (by decide +kernel)

  have b15 : ∀ n : ℕ, 308074952≤n → n<350517282 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=22161) (k:=40) (i:=1520) (x:=817) (j:=1151) (d:=1141347) (by decide +kernel)

  have b16 : ∀ n : ℕ, 350517282≤n → n<395697612 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=23640) (k:=41) (i:=1521) (x:=998) (j:=1018) (d:=1306860) (by decide +kernel)

  have b17 : ∀ n : ℕ, 395697612≤n → n<443615942 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=25122) (k:=39) (i:=1519) (x:=948) (j:=1128) (d:=1279590) (by decide +kernel)

  have b18 : ∀ n : ℕ, 443615942≤n → n<494272272 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=26598) (k:=43) (i:=1523) (x:=981) (j:=1001) (d:=1527440) (by decide +kernel)

  have b19 : ∀ n : ℕ, 494272272≤n → n<547666602 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=28077) (k:=44) (i:=1524) (x:=1108) (j:=1131) (d:=1566897) (by decide +kernel)

  have b20 : ∀ n : ℕ, 547666602≤n → n<603798932 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=29559) (k:=42) (i:=1522) (x:=784) (j:=1480) (d:=1611122) (by decide +kernel)

  have b21 : ∀ n : ℕ, 603798932≤n → n<632891847 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=31034) (k:=47) (i:=787) (x:=848) (j:=1367) (d:=1817934) (by decide +kernel)

  have b22 : ∀ n : ℕ, 632891847≤n → n<662669262 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=31780) (k:=41) (i:=781) (x:=1074) (j:=1279) (d:=1629783) (by decide +kernel)

  have b23 : ∀ n : ℕ, 662669262≤n → n<693131177 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=32515) (k:=46) (i:=786) (x:=1220) (j:=1245) (d:=1929091) (by decide +kernel)

  have b24 : ∀ n : ℕ, 693131177≤n → n<724277592 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=33254) (k:=47) (i:=787) (x:=845) (j:=1594) (d:=1989251) (by decide +kernel)

  have b25 : ∀ n : ℕ, 724277592≤n → n<756108507 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=33994) (k:=47) (i:=787) (x:=1138) (j:=1161) (d:=2052801) (by decide +kernel)

  have b26 : ∀ n : ℕ, 756108507≤n → n<788623922 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=34742) (k:=39) (i:=779) (x:=985) (j:=1387) (d:=1746959) (by decide +kernel)

  have b27 : ∀ n : ℕ, 788623922≤n → n<821823837 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=35488) (k:=33) (i:=773) (x:=973) (j:=1370) (d:=1518948) (by decide +kernel)

  have b28 : ∀ n : ℕ, 821823837≤n → n<855708252 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=36216) (k:=45) (i:=785) (x:=946) (j:=1526) (d:=2029902) (by decide +kernel)

  have b29 : ∀ n : ℕ, 855708252≤n → n<890277167 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=36962) (k:=39) (i:=779) (x:=1112) (j:=1324) (d:=1839839) (by decide +kernel)

  have b30 : ∀ n : ℕ, 890277167≤n → n<925530582 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=37703) (k:=38) (i:=778) (x:=1137) (j:=1353) (d:=1834779) (by decide +kernel)

  have b31 : ∀ n : ℕ, 925530582≤n → n<961468497 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=38438) (k:=43) (i:=783) (x:=941) (j:=1517) (d:=2112915) (by decide +kernel)

  have b32 : ∀ n : ℕ, 961468497≤n → n<979694142 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=39179) (k:=42) (i:=412) (x:=1180) (j:=1405) (d:=2132219) (by decide +kernel)

  have b33 : ∀ n : ℕ, 979694142≤n → n<998090912 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=39549) (k:=42) (i:=412) (x:=1120) (j:=1333) (d:=2159824) (by decide +kernel)

  have b34 : ∀ n : ℕ, 998090912≤n → n<1000010000 →
      ∃ k u v : ℤ, 25*k^2+u^2+v^2=20*(n:ℤ)+2 :=
    band (b:=39922) (k:=39) (i:=78) (x:=1023) (j:=1218) (d:=1982226) (by decide +kernel)
  by_cases hz : n=0
  · subst n; exact ⟨0,1,1,by norm_num⟩
  by_cases hi0 : n<1372332
  · exact b0 n (by omega) hi0
  by_cases hi1 : n<5482662
  · exact b1 n (by omega) hi1
  by_cases hi2 : n<12330992
  · exact b2 n (by omega) hi2
  by_cases hi3 : n<21917322
  · exact b3 n (by omega) hi3
  by_cases hi4 : n<34241652
  · exact b4 n (by omega) hi4
  by_cases hi5 : n<49303982
  · exact b5 n (by omega) hi5
  by_cases hi6 : n<67104312
  · exact b6 n (by omega) hi6
  by_cases hi7 : n<87642642
  · exact b7 n (by omega) hi7
  by_cases hi8 : n<110918972
  · exact b8 n (by omega) hi8
  by_cases hi9 : n<136933302
  · exact b9 n (by omega) hi9
  by_cases hi10 : n<165685632
  · exact b10 n (by omega) hi10
  by_cases hi11 : n<197175962
  · exact b11 n (by omega) hi11
  by_cases hi12 : n<231404292
  · exact b12 n (by omega) hi12
  by_cases hi13 : n<268370622
  · exact b13 n (by omega) hi13
  by_cases hi14 : n<308074952
  · exact b14 n (by omega) hi14
  by_cases hi15 : n<350517282
  · exact b15 n (by omega) hi15
  by_cases hi16 : n<395697612
  · exact b16 n (by omega) hi16
  by_cases hi17 : n<443615942
  · exact b17 n (by omega) hi17
  by_cases hi18 : n<494272272
  · exact b18 n (by omega) hi18
  by_cases hi19 : n<547666602
  · exact b19 n (by omega) hi19
  by_cases hi20 : n<603798932
  · exact b20 n (by omega) hi20
  by_cases hi21 : n<632891847
  · exact b21 n (by omega) hi21
  by_cases hi22 : n<662669262
  · exact b22 n (by omega) hi22
  by_cases hi23 : n<693131177
  · exact b23 n (by omega) hi23
  by_cases hi24 : n<724277592
  · exact b24 n (by omega) hi24
  by_cases hi25 : n<756108507
  · exact b25 n (by omega) hi25
  by_cases hi26 : n<788623922
  · exact b26 n (by omega) hi26
  by_cases hi27 : n<821823837
  · exact b27 n (by omega) hi27
  by_cases hi28 : n<855708252
  · exact b28 n (by omega) hi28
  by_cases hi29 : n<890277167
  · exact b29 n (by omega) hi29
  by_cases hi30 : n<925530582
  · exact b30 n (by omega) hi30
  by_cases hi31 : n<961468497
  · exact b31 n (by omega) hi31
  by_cases hi32 : n<979694142
  · exact b32 n (by omega) hi32
  by_cases hi33 : n<998090912
  · exact b33 n (by omega) hi33
  exact b34 n (by omega) (by omega)

end Quinary

/-! Integral triples and normal directions at a prime. -/

namespace Quinary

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

end Quinary

/-! Intersect an isotropic conic with a plane. The two intersection
parameters are distinct for a nonzero square root of the discriminant. -/
namespace Quinary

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

end Quinary

/-! If there is no solution, all three coordinates of a three-square
representation can be made congruent to two modulo five. -/

namespace Quinary

private def Gap (m : ℕ) : Prop := ¬ ∃ k u v : ℤ, 25*k^2+u^2+v^2=(m:ℤ)

private def base : V := ⟨2,2,2⟩

private structure Point (m : ℕ) (t : V) : Prop where
  norm : Q t=(m:ℤ)
  red : t.red 5=base

private def clear (w : V) : Bool := decide (w.x≠0) && decide (w.y≠0) && decide (w.z≠0)

theorem units {m : ℕ} (g : Gap m) {t : V} (h : Q t=(m:ℤ)) :
    clear (t.red 5) := by
  have unit {x y z : ℤ} (e : x*x+y*y+z*z=(m:ℤ)) : ¬5 ∣ x := by
    intro h
    obtain ⟨k,hk⟩ := (show 5 ∣ x by omega)
    rw [hk] at e
    exact g ⟨k,y,z,by linear_combination e⟩
  simp [clear,V.red]
  simp only [Q,pair,V.dot] at h
  exact ⟨⟨unit h,unit (x:=t.y) (y:=t.x) (z:=t.z) (by linarith only [h])⟩,
    unit (x:=t.z) (y:=t.y) (z:=t.x) (by linarith only [h])⟩

theorem initial {m : ℕ} (h4 : m%4=2) (h5 : m%5=2) (g : Gap m) :
    ∃ t, Point m t := by
  obtain ⟨a,b,c,he⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree m (by omega)
  have h := units g (t:=⟨a,b,c⟩) (by simp only [Q,pair,V.dot,←sq];exact_mod_cast he)
  simp [clear,V.red] at h
  have test : ∀ a b c : Fin 5, a.val≠0 → b.val≠0 → c.val≠0 →
      (a.val^2+b.val^2+c.val^2)%5=2 →
      (a.val=2 ∨ a.val=3) ∧ (b.val=2 ∨ b.val=3) ∧ (c.val=2 ∨ c.val=3) :=
    by decide +kernel
  have ht : ((a%5)^2+(b%5)^2+(c%5)^2)%5=2 := by
    have e (i : ℕ) : (i%5)^2 ≡ i^2 [MOD 5] := by
      rw [Nat.ModEq,←Nat.pow_mod]
    exact Eq.trans (((e a).add (e b)).add (e c)) (by omega)
  have hv := test ⟨a%5,by omega⟩ ⟨b%5,by omega⟩ ⟨c%5,by omega⟩
    (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) ht
  dsimp only at hv
  have orient (x : ℕ) (hx : x%5=2 ∨ x%5=3) :
      ∃ y : ℤ, y^2=(x:ℤ)^2 ∧ y%5=2 := by
    rcases hx with e|e
    · exact ⟨x,rfl,by omega⟩
    exact ⟨-x,neg_sq _,by omega⟩
  obtain ⟨x,ex,hx⟩ := orient a hv.1
  obtain ⟨y,ey,hy⟩ := orient b hv.2.1
  obtain ⟨z,ez,hz⟩ := orient c hv.2.2
  refine ⟨⟨x,y,z⟩,?_,by simp [base,V.red,hx,hy,hz]⟩
  simp only [Q,pair,V.dot,←sq,ex,ey,ez]
  exact_mod_cast he

theorem unscale5 {p : ℤ} (hp : p%5≠0) {t y : V}
    (h : (t.scale p).red 5=(y.scale p).red 5) : t.red 5=y.red 5 := by
  have e {a b : ℤ} (h : (a*p)%5=(b*p)%5) : a%5=b%5 := by
    have i : (5:ℤ) ∣ (a-b)*p := by rw [sub_mul];omega
    have := (Int.prime_iff_natAbs_prime.mpr (by decide : (5:ℤ).natAbs.Prime)).dvd_or_dvd i
    omega
  exact V.ext (e (congrArg V.x h)) (e (congrArg V.y h)) (e (congrArg V.z h))

end Quinary

/-! A book at p consists of p+1 rotations, one at each conic parameter.
The first count rotations preserve the normalization at 5. The rest
would give a solution immediately. -/
namespace Quinary

private structure Page where
  tag : ℕ
  A : M

private structure Book where
  p : ℕ
  count : ℕ
  u : ℤ
  v : ℤ
  keys : ℕ
  pages : List Page

private def Book.loc (P : Book) (i : ℕ) := (P.keys >>> (7*i))%128
private def Book.get (P : Book) (i : ℕ) := P.pages[i]?.getD ⟨0,ident⟩
private def Book.mat (P : Book) (i : ℕ) := (P.get i).A
private def Book.dir (P : Book) (i : ℕ) := param P.u P.v (P.get i).tag

private def Book.check (P : Book) (i : ℕ) : Bool :=
  let U := P.dir i
  let A := P.mat i
  let X := (A.ev base).red 5
  isometry P.p A && aligns P.p U A.u && aligns P.p U A.v && aligns P.p U A.w &&
    if i<P.count then decide (X=(base.scale P.p).red 5) else !clear X

private def Book.valid (P : Book) : Bool :=
  decide (2<P.p) && decide (P.p%5≠0) && decide (P.count≤P.p+1) &&
  decide ((P.u^2+P.v^2+1)%(P.p:ℤ)=0) &&
  (List.range (P.p+1)).all (fun i =>
    P.check i && decide (P.loc i≤P.p) && decide ((P.get (P.loc i)).tag=i))

private def On (P : Book) (t : V) (i : ℕ) : Prop :=
  i<P.count ∧ (P.p:ℤ) ∣ (P.dir i).dot t

private structure Sound (P : Book) : Prop where
  prime : P.p.Prime
  valid : P.valid

theorem Sound.info {P : Book} (h : Sound P) :
    2<P.p ∧ (P.p:ℤ)%5≠0 ∧ P.count≤P.p+1 ∧ (P.u^2+P.v^2+1)%(P.p:ℤ)=0 ∧
      ∀ i : ℕ, i≤P.p → P.check i ∧ P.loc i≤P.p ∧ (P.get (P.loc i)).tag=i := by
  have ht := h.valid
  simp only [Book.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ht
  exact ⟨a,by omega,c,d,fun i hi =>
    ⟨(e i (by omega)).1.1,(e i (by omega)).1.2,(e i (by omega)).2⟩⟩

theorem Sound.iso {P : Book} (h : Sound P) {i : ℕ} (hi : i<P.count) :
    isometry P.p (P.mat i) := by
  obtain ⟨_,_,hc,_,b⟩ := h.info
  have e := (b i (by omega)).1
  simp only [Book.check,Bool.and_eq_true] at e
  exact e.1.1.1.1

theorem Sound.move {m : ℕ} {P : Book} (h : Sound P) (g : Gap m) {t : V} (pt : Point m t)
    {i : ℕ} (hi : i≤P.p) (hd : (P.p:ℤ) ∣ (P.dir i).dot t) :
    i<P.count ∧ ∃ y : V, Point m y ∧ (P.mat i).ev t=y.scale P.p := by
  have hp := Nat.prime_iff_prime_int.mp h.prime
  obtain ⟨_,hn,_,_,b⟩ := h.info
  have ok := (b i hi).1
  simp only [Book.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨iso,hu⟩,hv⟩,hw⟩,red⟩ := ok
  obtain ⟨x,hx⟩ := transport hp hu hd
  obtain ⟨y,hy⟩ := transport hp hv hd
  obtain ⟨z,hz⟩ := transport hp hw hd
  let w : V := ⟨x,y,z⟩
  have e : (P.mat i).ev t=w.scale P.p :=
    V.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _)) (hz.trans (mul_comm _ _))
  have he := (preserve iso hp.ne_zero e).trans pt.norm
  have hr := red_ev (show t.red 5=base.red 5 from pt.red) (P.mat i)
  rw [e] at hr
  rw [←hr] at red
  split at red
  next hl =>
    exact ⟨hl,w,⟨he,unscale5 hn (of_decide_eq_true red)⟩,e⟩
  next hl =>
    have hnz := units g he
    simp [clear,V.red,V.scale] at hnz red
    rcases hnz with ⟨⟨a,b⟩,c⟩
    have z : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have bad (v : ℤ) (e : ¬5 ∣ v) : ¬ 5 ∣ v*(P.p:ℤ) :=
      fun hh => hn (Int.dvd_iff_emod_eq_zero.mp ((z.dvd_or_dvd hh).resolve_left e))
    rcases red with (f|f)|f
    · exact (bad _ a f).elim
    · exact (bad _ b f).elim
    exact (bad _ c f).elim

theorem Sound.pair {m : ℕ} {P : Book} (h : Sound P) (g : Gap m) {t : V}
    (pt : Point m t) (s : Split P.p m) :
    ∃ i j, On P t i ∧ On P t j ∧ i≠j := by
  obtain ⟨r,hr,hq⟩ := s
  have : Fact P.p.Prime := ⟨h.prime⟩
  obtain ⟨hp,_,_,hu,b⟩ := h.info
  have e : r^2= -(Q t : ZMod P.p) := by rw [pt.norm];push_cast;exact hq
  obtain ⟨i,j,hi,hj,hij,h₁,h₂⟩ := secant hp hu e
  have make (w) (hw : w≤P.p) (hd : (P.p:ℤ) ∣ (param P.u P.v w).dot t) :
      On P t (P.loc w) := by
    have h' : (P.p:ℤ) ∣ (P.dir (P.loc w)).dot t := by
      rwa [Book.dir,(b w hw).2.2]
    exact ⟨(h.move g pt (b w hw).2.1 h').1,h'⟩
  refine ⟨_,_,make i hi h₁,make j hj h₂,?_⟩
  intro same
  have f := (b i hi).2.2
  rw [same,(b j hj).2.2] at f
  exact hij hr f.symm

end Quinary

/-! Transport a normal at q by a rotation of denominator p.
The destination is an index in the book at q. -/

namespace Quinary

private def dest (R : Book) (T i j : ℕ) : ℕ := (T >>> (7*(i*R.count+j)))%128

/-- Bits following the transport table list the allowed moves at
each auxiliary direction. Every needed bit is checked below. -/
private def allowed (P R : Book) (T j : ℕ) : ℕ :=
  (T >>> (P.count*(7*R.count+j)))%(2^P.count)

private def linked (P R : Book) (T : ℕ) : Bool :=
  decide ((P.p:ℤ)%(R.p:ℤ)≠0) && (List.range P.count).all (fun i =>
    decide (((List.range R.count).map (dest R T i)).Nodup) &&
    (List.range R.count).all (fun j =>
      let k := dest R T i j
      decide (k≤R.p) && aligns R.p (R.dir j) ((R.dir k).row (P.mat i)) &&
        (decide (R.count≤k) || (allowed P R T j).testBit i)))

theorem linked_inj {P R : Book} {T i a b : ℕ} (h : linked P R T) (hi : i<P.count)
    (ha : a<R.count) (hb : b<R.count) (e : dest R T i a=dest R T i b) : a=b := by
  simp only [linked,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact List.inj_on_of_nodup_map (h.2 i hi).1 (List.mem_range.mpr ha) (List.mem_range.mpr hb) e

theorem linked_next {P R : Book} {T i j : ℕ} {m : ℕ} {x y : V}
    (h : linked P R T) (ok : Sound R) (g : Gap m) (py : Point m y)
    (e : (P.mat i).ev x=y.scale P.p) (hi : i<P.count) (hj : On R x j) :
    On R y (dest R T i j) := by
  simp only [linked,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hq := Nat.prime_iff_prime_int.mp ok.prime
  obtain ⟨⟨hl,hr⟩,_⟩ := (h.2 i hi).2 j hj.1
  have hd := transport hq hr hj.2
  rw [ev_row,e,dot_right] at hd
  have h' := (hq.dvd_or_dvd hd).resolve_left (fun hx => h.1 (Int.dvd_iff_emod_eq_zero.mp hx))
  exact ⟨(ok.move g py hl h').1,h'⟩

private structure Tag where
  a : ℕ
  b : ℕ

private def sortTag (a b : ℕ) : Tag := if a≤b then ⟨a,b⟩ else ⟨b,a⟩

private def tags (c : ℕ) (two : Bool) : List Tag :=
  if two then (List.range c).flatMap (fun b => (List.range b).map (fun a => ⟨a,b⟩))
  else (List.range c).map (fun a => ⟨a,a⟩)

private def Tag.key (s : Tag) : ℕ := if s.a=s.b then s.a else s.b*(s.b-1)/2+s.a

private def Tag.step (s : Tag) (Q : Book) (T i : ℕ) : Tag :=
  sortTag (dest Q T i s.a) (dest Q T i s.b)

private def Carries (P : Book) (two : Bool) (t : V) (s : Tag) : Prop :=
  On P t s.a ∧ On P t s.b ∧ (if two then s.a<s.b else s.a=s.b)

theorem make_tag {P : Book} {t : V} {a b : ℕ} {two : Bool}
    (ha : On P t a) (hb : On P t b) (e : if two then a≠b else a=b) :
    Carries P two t (sortTag a b) := by
  unfold Carries sortTag
  split
  · exact ⟨ha,hb,by cases two <;> simp_all only [Bool.false_eq_true,↓reduceIte]; omega⟩
  exact ⟨hb,ha,by cases two <;> simp_all only [Bool.false_eq_true,↓reduceIte]; omega⟩

theorem obtain_tag {P : Book} {m : ℕ} (h : Sound P) (g : Gap m) {x : V}
    (pt : Point m x) (hs : Split P.p m) (two : Bool) : ∃ s, Carries P two x s := by
  obtain ⟨i,j,hi,hj,e⟩ := h.pair g pt hs
  cases two
  · exact ⟨_,make_tag hi hi rfl⟩
  exact ⟨_,make_tag hi hj e⟩

theorem Carries.mem {P : Book} {c : Bool} {x : V} {s : Tag} (a : Carries P c x s) :
    s ∈ tags P.count c := by
  obtain ⟨u,v⟩ := s
  obtain ⟨hu,hv,h⟩ := a
  cases c
  · change u=v at h
    subst u
    exact List.mem_map.mpr ⟨v,List.mem_range.mpr hv.1,rfl⟩
  exact List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hv.1,
    List.mem_map.mpr ⟨u,List.mem_range.mpr h,rfl⟩⟩

theorem Carries.advance {P R : Book} {c : Bool} {x y : V} {T i m : ℕ} {s : Tag}
    (h : linked P R T) (ok : Sound R) (g : Gap m) (py : Point m y)
    (e : (P.mat i).ev x=y.scale P.p) (hi : i<P.count) (a : Carries R c x s) :
    Carries R c y (s.step R T i) := by
  refine make_tag (linked_next h ok g py e hi a.1) (linked_next h ok g py e hi a.2.1) ?_
  have h' := a.2.2
  cases c
  · change s.a=s.b at h'
    rw [h']
    rfl
  change s.a<s.b at h'
  intro eq
  exact h'.ne (linked_inj h hi a.1.1 a.2.1.1 eq)

private def mask (P R : Book) (T : ℕ) (s : Tag) :=
  allowed P R T s.a &&& allowed P R T s.b

theorem Carries.marked {P R : Book} {c : Bool} {x y : V} {T i m : ℕ} {s : Tag}
    (h : linked P R T) (ok : Sound R) (g : Gap m) (py : Point m y)
    (e : (P.mat i).ev x=y.scale P.p) (hi : i<P.count) (a : Carries R c x s) :
    (mask P R T s).testBit i=true := by
  have bit {j} (hj : On R x j) : (allowed P R T j).testBit i=true := by
    have u := (linked_next h ok g py e hi hj).1
    simp only [linked,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
    have b := ((h.2 i hi).2 j hj.1).2
    simp only [Bool.or_eq_true,decide_eq_true_eq] at b
    exact b.resolve_left u.not_ge
  rw [mask,Nat.testBit_and,bit a.1,bit a.2.1]
  rfl

end Quinary

/-! Two independent moves force parallelism to a prescribed axis.
Each transition gives one more power of p in a linear functional
of the cross product. An invertible three by three matrix recovers
the three components. -/

namespace Quinary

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

end Quinary

/-! At an auxiliary prime only one direction may be needed. This
allows a zero root, in particular at 3 or 7 dividing m. -/
namespace Quinary

private def Hit (p m : ℕ) := Split p m ∨ (p≤7 ∧ p ∣ m)

private def Enough (c : Bool) (p m : ℕ) := Split p m ∨ (c=false ∧ p ∣ m)

theorem Hit.split {p m : ℕ} (h : Hit p m) (hp : 7<p) : Split p m :=
  h.resolve_right (fun e => hp.not_ge e.1)

theorem Hit.enough {p m : ℕ} {c : Bool} (h : Hit p m) (hp : 7<p ∨ c=false) :
    Enough c p m := by
  rcases h with h|⟨u,v⟩
  · exact Or.inl h
  exact Or.inr ⟨hp.resolve_left u.not_gt,v⟩

theorem tag_more {P : Book} {m : ℕ} (h : Sound P) (g : Gap m) {x : V}
    (pt : Point m x) (c : Bool) (hs : Enough c P.p m) : ∃ s, Carries P c x s := by
  rcases hs with hs|⟨rfl,hd⟩
  · exact obtain_tag h g pt hs c
  have : Fact P.p.Prime := ⟨h.prime⟩
  obtain ⟨hp,_,_,hu,b⟩ := h.info
  have e : (0:ZMod P.p)^2= -(Q x : ZMod P.p) := by
    rw [pt.norm]
    have hh : (m:ZMod P.p)=0 := (ZMod.natCast_eq_zero_iff m P.p).mpr hd
    push_cast
    simp [hh]
  obtain ⟨i,_,hi,_,_,hi',_⟩ := secant hp hu e
  have he : (P.p:ℤ) ∣ (P.dir (P.loc i)).dot x := by
    rwa [Book.dir,(b i hi).2.2]
  have hz : On P x (P.loc i) := ⟨(h.move g pt (b i hi).2.1 he).1,he⟩
  exact ⟨⟨P.loc i,P.loc i⟩,hz,hz,rfl⟩

end Quinary

/-! Use one representative under coordinate permutations for the
first auxiliary tag. After each move, the tag on the left picks a
permutation. It acts on the point and on both tags, and the axis
argument undoes the same permutation. -/
namespace Quinary

private def perm (n : ℕ) (v : V) : V :=
  match n with
  | 0 => v
  | 1 => ⟨v.x,v.z,v.y⟩
  | 2 => ⟨v.y,v.x,v.z⟩
  | 3 => ⟨v.y,v.z,v.x⟩
  | 4 => ⟨v.z,v.x,v.y⟩
  | _ => ⟨v.z,v.y,v.x⟩

private def undo (n : ℕ) (v : V) : V :=
  match n with
  | 0 => v
  | 1 => ⟨v.x,v.z,v.y⟩
  | 2 => ⟨v.y,v.x,v.z⟩
  | 3 => ⟨v.z,v.x,v.y⟩
  | 4 => ⟨v.y,v.z,v.x⟩
  | _ => ⟨v.z,v.y,v.x⟩

theorem Point.permute {m : ℕ} {v : V} (h : Point m v) (n : ℕ) :
    Point m (perm n v) := by
  obtain ⟨hv,hr⟩ := h
  simp only [V.red,base,V.mk.injEq] at hr
  simp only [Q,pair,V.dot] at hv
  rcases n with _|_|_|_|_|n <;> constructor
  all_goals first
    | simp only [perm,Q,pair,V.dot];linear_combination hv
    | simp only [V.red,base,perm,hr.1,hr.2.1,hr.2.2]

theorem undo_dot (n : ℕ) (u t : V) : (undo n u).dot t = u.dot (perm n t) := by
  rcases n with _|_|_|_|_|n <;> simp only [undo,perm,V.dot] <;> ring

theorem undo_multiple {n : ℕ} {d : ℤ} {u t : V}
    (e : Multiple d (u.cross (perm n t))) : Multiple d ((undo n u).cross t) := by
  rcases n with _|_|_|_|_|n <;>
    simp only [undo,perm,Multiple,V.cross] at e ⊢ <;>
    obtain ⟨a,b,c⟩ := e <;> refine ⟨?_,?_,?_⟩ <;>
    first | assumption | rw [dvd_sub_comm];assumption

private structure Swaps where
  images : ℕ
  one : ℕ
  two : ℕ

private def Swaps.atIndex (S : Swaps) (B : Book) (n i : ℕ) : ℕ :=
  (S.images >>> (7*(n*B.count+i))) % 128

private def Swaps.move (S : Swaps) (B : Book) (n : ℕ) (a : Tag) : Tag :=
  sortTag (S.atIndex B n a.a) (S.atIndex B n a.b)

private def Swaps.turn (S : Swaps) (c : Bool) (a : Tag) : ℕ :=
  ((if c then S.two else S.one) >>> (3*a.key))%8

private def Swaps.test (S : Swaps) (B : Book) : Bool :=
  (List.range 6).all (fun n =>
    decide (((List.range B.count).map (S.atIndex B n)).Nodup) &&
    (List.range B.count).all (fun i =>
      let k := S.atIndex B n i
      decide (k < B.count) && aligns B.p (B.dir i) (undo n (B.dir k)))) &&
  [false,true].all (fun c => (tags B.count c).all (fun a =>
    let n := S.turn c a
    decide (n<6) && decide (S.turn c (S.move B n a)=0)))

theorem Swaps.action {S : Swaps} {B : Book} {c : Bool} {x : V} {a : Tag}
    (o : Sound B) (f : S.test B) {n : ℕ} (hn : n<6) (h : Carries B c x a) :
    Carries B c (perm n x) (S.move B n a) := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at f
  obtain ⟨inj,e⟩ := f.1 n hn
  have im {i : ℕ} (hi : On B x i) : On B (perm n x) (S.atIndex B n i) := by
    obtain ⟨lo,r⟩ := e i hi.1
    refine ⟨lo,?_⟩
    rw [←undo_dot]
    exact transport (Nat.prime_iff_prime_int.mp o.prime) r hi.2
  apply make_tag (im h.1) (im h.2.1)
  have p := h.2.2
  cases c
  · change a.a=a.b at p
    rw [p]
    rfl
  change a.a<a.b at p
  intro same
  exact p.ne (List.inj_on_of_nodup_map inj (List.mem_range.mpr h.1.1)
    (List.mem_range.mpr h.2.1.1) same)

theorem Swaps.rep {S : Swaps} {B : Book} {c : Bool} {x : V} {a : Tag}
    (f : S.test B) (h : Carries B c x a) :
    S.turn c a < 6 ∧ S.turn c (S.move B (S.turn c a) a)=0 := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at f
  exact f.2 c (by cases c <;> simp) a h.mem

end Quinary

/-! Check the same projective transport conditions in natural number
arithmetic. Verify that no target repeats by accumulating a bit set. -/
namespace Quinary

private structure N3 where
  x : ℕ
  y : ℕ
  z : ℕ

private def reduce3 (q : ℕ) (v : V) : N3 :=
  ⟨(v.x%(q:ℤ)).toNat,(v.y%(q:ℤ)).toNat,(v.z%(q:ℤ)).toNat⟩

private def N3.dot (v w : N3) := v.x*w.x + v.y*w.y + v.z*w.z

private def N3.row (r : N3) (A : M) (q : ℕ) : N3 :=
  ⟨r.dot (reduce3 q A.c₁),r.dot (reduce3 q A.c₂),r.dot (reduce3 q A.c₃)⟩

private def equivalent3 (q : ℕ) (u v : N3) : Bool :=
  decide ((u.x*v.y)%q=(u.y*v.x)%q) &&
  decide ((u.y*v.z)%q=(u.z*v.y)%q) &&
  decide ((u.z*v.x)%q=(u.x*v.z)%q) &&
  (decide (u.x≠0) || decide (u.y≠0) || decide (u.z≠0))

private def fresh3 : List ℕ → ℕ → Bool
  | [], _ => true
  | x::xs, w => !(w.testBit x) && fresh3 xs (w ||| (1 <<< x))

private def fastLinks (P R : Book) (T : ℕ) : Bool :=
  decide ((P.p:ℤ)%(R.p:ℤ)≠0) && (List.range P.count).all (fun i =>
    fresh3 ((List.range R.count).map (dest R T i)) 0 &&
    (List.range R.count).all (fun j =>
      let k := dest R T i j
      decide (k≤R.p) &&
      equivalent3 R.p (reduce3 R.p (R.dir j))
        ((reduce3 R.p (R.dir k)).row (P.mat i) R.p) &&
      (decide (R.count≤k) || (allowed P R T j).testBit i)))


theorem fresh3_correct {l : List ℕ} {w : ℕ} (h : fresh3 l w) :
    l.Nodup ∧ ∀ x ∈ l, w.testBit x = false := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    rw [fresh3,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨nd,d⟩ := ih h.2
    simp only [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_false_iff,decide_eq_false_iff_not] at d
    refine ⟨List.nodup_cons.mpr ⟨fun p => (d a p).2 rfl,nd⟩,?_⟩
    intro x e
    rcases List.mem_cons.mp e with rfl|t
    · exact h.1
    exact (d x t).1

theorem N3.match_coord {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ((n%(q:ℤ)).toNat:ℤ) ≡ n [ZMOD (q:ℤ)] := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

theorem N3.match_dot {q : ℕ} (hq : 0 < q) (a b : V) :
    (((reduce3 q a).dot (reduce3 q b)):ℤ) ≡ a.dot b [ZMOD (q:ℤ)] := by
  simp only [N3.dot,V.dot,reduce3,Nat.cast_add,Nat.cast_mul]
  exact (((N3.match_coord hq _).mul (N3.match_coord hq _)).add
    ((N3.match_coord hq _).mul (N3.match_coord hq _))).add
    ((N3.match_coord hq _).mul (N3.match_coord hq _))

theorem N3.minor {q a b c d : ℕ} {A B C D : ℤ}
    (u : (a:ℤ) ≡ A [ZMOD (q:ℤ)]) (v : (b:ℤ) ≡ B [ZMOD (q:ℤ)])
    (w : (c:ℤ) ≡ C [ZMOD (q:ℤ)]) (z : (d:ℤ) ≡ D [ZMOD (q:ℤ)])
    (e : (a*b)%q=(c*d)%q) : (A*B-C*D)%(q:ℤ)=0 := by
  have h : ((a:ℤ)*b) ≡ ((c:ℤ)*d) [ZMOD (q:ℤ)] := by
    rw [←Int.natCast_mul,←Int.natCast_mul]
    exact Int.natCast_modEq_iff.mpr e
  apply Int.dvd_iff_emod_eq_zero.mp
  exact Int.modEq_iff_dvd.mp (((u.mul v).symm.trans (h.trans (w.mul z))).symm)

theorem N3.match_row {q : ℕ} {a b : V} {A : M} (hq : 0 < q)
    (e : equivalent3 q (reduce3 q a) ((reduce3 q b).row A q)) :
    aligns q a (b.row A) := by
  simp only [equivalent3,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨⟨⟨i,j⟩,k⟩,n⟩ := e
  constructor
  · apply V.ext
    · exact N3.minor (N3.match_coord hq a.y) (N3.match_dot hq b A.c₃)
        (N3.match_coord hq a.z) (N3.match_dot hq b A.c₂) j
    · exact N3.minor (N3.match_coord hq a.z) (N3.match_dot hq b A.c₁)
        (N3.match_coord hq a.x) (N3.match_dot hq b A.c₃) k
    exact N3.minor (N3.match_coord hq a.x) (N3.match_dot hq b A.c₂)
      (N3.match_coord hq a.y) (N3.match_dot hq b A.c₁) i
  intro hz
  simp only [V.red,V.zero,V.mk.injEq] at hz
  simp [reduce3,hz.1,hz.2.1,hz.2.2] at n

theorem linked_of_fast {P R : Book} {T : ℕ} (ok : Sound R)
    (e : fastLinks P R T) : linked P R T := by
  simp only [fastLinks,linked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e ⊢
  refine ⟨e.1,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := e.2 i hi
  refine ⟨(fresh3_correct a).1,?_⟩
  intro j hj
  obtain ⟨⟨r,h⟩,s⟩ := b j hj
  exact ⟨⟨r,N3.match_row ok.prime.pos h⟩,s⟩

end Quinary

/-! A state records one or both directions at each auxiliary prime.
Realized states survive every integral move at the driving prime.
In the three-prime test we can also rule out incompatible pairs of
directions at the auxiliary primes. -/

namespace Quinary

private structure Node where
  left : Tag
  right : Tag

private structure Game where
  field : List Node
  inside : Node → Bool
  turn : Node → ℕ → ℕ
  step : Node → ℕ → Node
  key : Node → ℕ
  moves : Book → Node → ℕ

private structure Plays (G : Game) (P : Book) (m : ℕ) (I : V → Node → Prop) : Prop where
  start : ∀ {t}, Point m t → ∃ t' s, Point m t' ∧ I t' s
  reach : ∀ {s t}, Point m t → I t s → s ∈ G.field ∧ G.inside s
  next : ∀ {s t i y}, Point m y → (P.mat i).ev t=y.scale P.p → On P t i → I t s →
    I (perm (G.turn s i) y) (G.step s i) ∧ (G.moves P s).testBit i=true

private def single (R : Book) (c : Bool) (T : ℕ) (S : Swaps) : Game where
  field := ((tags R.count c).filter (fun a => decide (S.turn c a=0))).map (fun a => ⟨a,⟨0,0⟩⟩)
  inside := fun s => decide (s.left.b<R.count)
  turn := fun s i => S.turn c (s.left.step R T i)
  step := fun s i =>
    let a := s.left.step R T i
    ⟨S.move R (S.turn c a) a,⟨0,0⟩⟩
  key := fun s => s.left.key
  moves := fun P s => mask P R T s.left

theorem playsSingle {P R : Book} {m T : ℕ} {S : Swaps} (c : Bool)
    (ok : Sound R) (g : Gap m) (h : linked P R T) (f : S.test R) (hs : Enough c R.p m) :
    Plays (single R c T S) P m
      (fun x s => Carries R c x s.left ∧ S.turn c s.left=0 ∧ s.right=⟨0,0⟩) := by
  constructor
  · intro x pt
    obtain ⟨a,ha⟩ := tag_more ok g pt c hs
    obtain ⟨hn,hz⟩ := Swaps.rep f ha
    let n := S.turn c a
    exact ⟨_,⟨S.move R n a,⟨0,0⟩⟩,pt.permute n,Swaps.action ok f hn ha,hz,rfl⟩
  · rintro ⟨a,b⟩ x _ ⟨ha,hz,hb⟩
    change b=⟨0,0⟩ at hb
    subst b
    exact ⟨List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha.mem,decide_eq_true hz⟩,rfl⟩,
      decide_eq_true ha.2.1.1⟩
  intro s x i y py e hi a
  have step := a.1.advance h ok g py e hi.1
  obtain ⟨hn,hz⟩ := Swaps.rep f step
  exact ⟨⟨Swaps.action ok f hn step,hz,rfl⟩,a.1.marked h ok g py e hi.1⟩

private def choices (R : Book) (U : ℕ) (a : Tag) : List ℕ :=
  (List.range R.count).filter (fun j =>
    decide (dest R U a.a j<R.count) && decide (dest R U a.b j<R.count))

private def subtags (L : List ℕ) (two : Bool) : List Tag :=
  if two then L.flatMap (fun b => (L.filter (· < b)).map (fun a => ⟨a,b⟩))
  else L.map (fun a => ⟨a,a⟩)

theorem mem_subtags {s : Tag} {c : Bool} {L : List ℕ} (ha : s.a ∈ L) (hb : s.b ∈ L)
    (ht : if c then s.a<s.b else s.a=s.b) : s ∈ subtags L c := by
  obtain ⟨u,v⟩ := s
  cases c
  · change u=v at ht
    subst u
    exact List.mem_map.mpr ⟨v,hb,rfl⟩
  exact List.mem_flatMap.mpr ⟨v,hb,List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨ha,decide_eq_true (show u<v from ht)⟩,rfl⟩⟩

private def double (B R : Book) (c d : Bool) (T D U : ℕ) (S F : Swaps) : Game where
  field := ((tags B.count c).filter (fun a => decide (S.turn c a=0))).flatMap
    (fun a => (subtags (choices R U a) d).map (fun b => ⟨a,b⟩))
  inside := fun s => decide (s.left.b<B.count) && decide (s.right.b<R.count)
  turn := fun s i => S.turn c (s.left.step B T i)
  step := fun s i =>
    let a := s.left.step B T i
    let n := S.turn c a
    ⟨S.move B n a,F.move R n (s.right.step R D i)⟩
  key := fun s => s.left.key * (if d then R.count*(R.count-1)/2 else R.count) + s.right.key
  moves := fun P s => mask P B T s.left &&& mask P R D s.right

theorem playsDouble {P B R : Book} {m T D U : ℕ} {S F : Swaps} (c d : Bool)
    (hb : Sound B) (hr : Sound R) (g : Gap m)
    (ht : linked P B T) (hd : linked P R D) (hu : linked B R U)
    (fs : S.test B) (ff : F.test R) (sb : Enough c B.p m) (sr : Enough d R.p m) :
    Plays (double B R c d T D U S F) P m
      (fun x s => Carries B c x s.left ∧ Carries R d x s.right ∧ S.turn c s.left=0) := by
  constructor
  · intro x pt
    obtain ⟨a,ha⟩ := tag_more hb g pt c sb
    obtain ⟨b,hh⟩ := tag_more hr g pt d sr
    obtain ⟨hn,hz⟩ := Swaps.rep fs ha
    let n := S.turn c a
    exact ⟨_,⟨S.move B n a,F.move R n b⟩,pt.permute n,
      Swaps.action hb fs hn ha,Swaps.action hr ff hn hh,hz⟩
  · rintro ⟨a,b⟩ x px ⟨ha,hh,hz⟩
    refine ⟨List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ha.mem,decide_eq_true hz⟩,
      List.mem_map.mpr ⟨b,?_,rfl⟩⟩,
      by simp only [double,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨ha.2.1.1,hh.2.1.1⟩⟩
    have valid {i j} (ai : On B x i) (bj : On R x j) : dest R U i j<R.count := by
      have h := hb.info.2.2.1
      obtain ⟨y,py,e⟩ := (hb.move g px (show i≤B.p from by have := ai.1;omega) ai.2).2
      exact (linked_next hu hr g py e ai.1 bj).1
    have mem {j} (bj : On R x j) : j ∈ choices R U a := by
      simp only [choices,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨bj.1,valid ha.1 bj,valid ha.2.1 bj⟩
    exact mem_subtags (mem hh.1) (mem hh.2.1) hh.2.2
  intro s x i y py e hi a
  have step := a.1.advance ht hb g py e hi.1
  obtain ⟨hn,hz⟩ := Swaps.rep fs step
  refine ⟨⟨Swaps.action hb fs hn step,Swaps.action hr ff hn
    (a.2.1.advance hd hr g py e hi.1),hz⟩,?_⟩
  simp only [double,Nat.testBit_and,a.1.marked ht hb g py e hi.1,
    a.2.1.marked hd hr g py e hi.1,Bool.and_self]

end Quinary

/-! Check a finite certificate. Labels below 16 are deletion ranks, and the remaining labels point to primitive axes.
For each direction the linked table has a bit for each driving move.
Intersect the masks of all directions before computing any successors.
The implication in linked only needs to check that a legal move is marked.
Extra bits are harmless because each realized move is in the selected list.
Every realized state of minimum score needs two distinct outgoing edges
of at least that score. Hence only the axes can be realized. -/

namespace Quinary

private structure Axis where
  x : V
  b : V

private structure Cert where
  bits : ℕ
  data : List ℕ
  axes : List Axis
  stride : ℕ
  ranks : ℕ

private def readLabel (C : Cert) (i : ℕ) : ℕ :=
  let a := C.data[i / 256]?.getD 0
  (a >>> (C.bits * (i % 256))) % (2^C.bits)

-- In a sparse table the low sixteen bits of a row are its offset.
-- The other fields number the compatible directions, starting at one.
-- The choice of this indexing function does not affect soundness.
private def label (G : Game) (C : Cert) (s : Node) : ℕ :=
  if C.stride=0 then readLabel C (G.key s)
  else
    let r := C.ranks >>> (C.stride*s.left.key)
    let f := fun i => (r >>> (16+5*i))%32
    let a := f s.right.a
    let b := f s.right.b
    if a=0 ∨ b=0 then 0 else readLabel C (r%65536 + (Tag.mk (a-1) (b-1)).key)

private def score (G : Game) (C : Cert) (s : Node) : ℕ := min 16 (label G C s)

private def axis (G : Game) (C : Cert) (s : Node) : Axis :=
  let i := label G C s - 16
  let a := C.axes[i/6]?.getD ⟨V.zero,V.zero⟩
  ⟨perm (i%6) a.x,perm (i%6) a.b⟩

private def chunks (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ f u =>
    if u=0 then [] else u.log2 :: f (u%(2^u.log2))) n

private def selected (n u : ℕ) : List ℕ := chunks n (u%(2^n))


theorem mem_chunks {n u i : ℕ} (h : u<2^n) (e : u.testBit i=true) :
    i ∈ chunks n u := by
  induction n generalizing u with
  | zero =>
    have : u=0 := by simpa using h
    subst u
    simp at e
  | succ n ih =>
    have hn : u≠0 := by intro hu;rw [hu] at e;simp at e
    rw [show chunks (n+1) u=if u=0 then [] else u.log2 :: chunks n (u%(2^u.log2)) by rfl,
      if_neg hn,List.mem_cons]
    have hm := (Nat.log2_lt hn).mpr h
    have il : i≤u.log2 := by
      by_contra! bad
      have f := Nat.testBit_eq_false_of_lt ((Nat.log2_lt hn).mp bad)
      simp [e] at f
    rcases il.eq_or_lt with l|l
    · exact Or.inl l
    right
    apply ih
    · exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_mod_two_pow,l,e]

theorem mem_selected {n u i : ℕ} (hi : i<n) (e : u.testBit i=true) :
    i ∈ selected n u := by
  apply mem_chunks (Nat.mod_lt _ (by positivity))
  simp [Nat.testBit_mod_two_pow,hi,e]

private def remaining (G : Game) (P : Book) (C : Cert) (s : Node) : List ℕ :=
  (selected P.count (G.moves P s)).filter (fun i =>
    let y := G.step s i
    decide (score G C s ≤ score G C y))

private def advance (G : Game) (P : Book) (C : Cert) (s : Node) (i : ℕ) : Bool :=
  let w := (P.mat i).ev (axis G C s).x
  let z := undo (G.turn s i) (axis G C (G.step s i)).x
  decide (w=z.scale P.p) || decide (w=z.scale (-(P.p:ℤ)))

private def frame (P : Book) (x : V) (i j : ℕ) : M :=
  ⟨sample P.p (P.mat i),sample P.p (P.mat j),x⟩

private def checkAxis (G : Game) (P : Book) (C : Cert) (L : ℕ) (s : Node) (i j : ℕ) : Bool :=
  let a := axis G C s
  decide (a.b.dot a.x=1) && decide (Q a.x≤(L:ℤ) ∨ Q a.x%20≠2) &&
  decide ((frame P a.x i j).det%(P.p:ℤ)≠0) && advance G P C s i && advance G P C s j

private def checkNode (G : Game) (P : Book) (C : Cert) (L : ℕ) (s : Node) : Bool :=
  if score G C s<16 then decide ((remaining G P C s).length≤1)
  else match remaining G P C s with
    | [i,j] => checkAxis G P C L s i j
    | _ => false

private def valid (G : Game) (P : Book) (C : Cert) (L : ℕ) : Bool :=
  G.field.all (checkNode G P C L)

theorem two_mem {i j : ℕ} {l : List ℕ} (hi : i ∈ l) (hj : j ∈ l) (e : i≠j) :
    1<l.length := by
  cases l with
  | nil => simp at hi
  | cons a l =>
    cases l
    · simp at hi hj;exact (e (hi.trans hj.symm)).elim
    simp

theorem forced {G : Game} {P : Book} {C : Cert} {L m : ℕ} {I : V → Node → Prop}
    (ok : Sound P) (pl : Plays G P m I) (g : Gap m) (sp : Split P.p m)
    (cert : valid G P C L) {t : V} {s : Node} (pt : Point m t) (it : I t s) :
    ∃ i j, On P t i ∧ On P t j ∧ checkAxis G P C L s i j := by
  classical
  have checked {w : V} {z : Node} (pw : Point m w) (iz : I w z) : checkNode G P C L z :=
    List.all_eq_true.mp cert z (pl.reach pw iz).1
  let atScore := fun d => ∃ w z, Point m w ∧ I w z ∧ score G C z=d
  have ex : ∃ d, atScore d := ⟨_,t,s,pt,it,rfl⟩
  have mem {w z i} (pw : Point m w) (iz : I w z) (hi : On P w i)
      (le : score G C z≤Nat.find ex) : i ∈ remaining G P C z := by
    have hn := ok.info.2.2.1
    obtain ⟨y,py,e⟩ := (ok.move g pw (show i≤P.p from by have := hi.1;omega) hi.2).2
    obtain ⟨iy,bit⟩ := pl.next py e hi iz
    have h := le.trans (Nat.find_min' ex (m:=score G C (G.step z i)) ⟨_,_,py.permute (G.turn z i),iy,rfl⟩)
    simp only [remaining,List.mem_filter,decide_eq_true_eq]
    exact ⟨mem_selected hi.1 bit,h⟩
  have bound : 16≤Nat.find ex := by
    obtain ⟨w,z,pw,iz,hz⟩ := Nat.find_spec ex
    obtain ⟨i,j,hi,hj,e⟩ := ok.pair g pw sp
    have lt := two_mem (mem pw iz hi hz.le) (mem pw iz hj hz.le) e
    have h := checked pw iz
    by_contra! hl
    rw [checkNode,if_pos (hz.trans_lt hl)] at h
    exact lt.not_ge (of_decide_eq_true h)
  have hu : score G C s≤Nat.find ex := (min_le_left _ _).trans bound
  obtain ⟨i,j,hi,hj,e⟩ := ok.pair g pt sp
  have mi := mem pt it hi hu
  have mj := mem pt it hj hu
  have h := checked pt it
  have hg : 16 ≤ score G C s := bound.trans (Nat.find_min' ex ⟨t,s,pt,it,rfl⟩)
  rw [checkNode,if_neg hg.not_gt] at h
  split at h
  next a b f =>
    rw [f] at mi mj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
    rcases mi with rfl|rfl <;> rcases mj with rfl|rfl
    · contradiction
    · exact ⟨_,_,hi,hj,h⟩
    · exact ⟨_,_,hj,hi,h⟩
    contradiction
  contradiction

end Quinary

namespace Quinary

theorem exclude {G : Game} {P : Book} {C : Cert} {L m : ℕ} {I : V → Node → Prop}
    (ok : Sound P) (pl : Plays G P m I) (g : Gap m) (sp : Split P.p m)
    (cert : valid G P C L) (hs : Squarefree m) (h20 : m%20=2) (hl : L < m) {t : V} (pt : Point m t) :
    False := by
  have lift (k : ℕ) {w : V} {s : Node} (pw : Point m w) (it : I w s) :
      Multiple ((P.p:ℤ)^k) ((axis G C s).x.cross w) := by
    induction k generalizing w s with
    | zero => simp [Multiple]
    | succ k ih =>
      obtain ⟨i,j,hi,hj,h⟩ := forced ok pl g sp cert pw it
      simp only [checkAxis,Bool.and_eq_true,decide_eq_true_eq] at h
      have step {l : ℕ} (f : On P w l) (a : advance G P C s l) :
          (P.p:ℤ)^(k+1) ∣ (sample P.p (P.mat l)).dot ((axis G C s).x.cross w) := by
        have hn := ok.info.2.2.1
        obtain ⟨y,py,e⟩ := (ok.move g pw (show l≤P.p from by have := f.1;omega) f.2).2
        simp only [advance,Bool.or_eq_true,decide_eq_true_eq] at a
        exact next_power (ok.iso f.1) (Nat.prime_iff_prime_int.mp ok.prime).ne_zero a e
          (undo_multiple (ih (py.permute (G.turn s l)) (pl.next py e f it).1))
      apply unscale_det ok.prime h.1.1.2
      exact ⟨step hi h.1.2,step hj h.2,by simp only [frame,M.ev,perpendicular,dvd_zero]⟩
  obtain ⟨w,s,pw,it⟩ := pl.start pt
  have he := high_power ok.prime (fun k => lift k pw it)
  obtain ⟨i,j,_,_,h⟩ := forced ok pl g sp cert pw it
  simp only [checkAxis,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx := same_norm hs pw (parallel_mul h.1.1.1.1 he)
  have le := h.1.1.1.2
  omega

private def bound : ℕ := 20000000002

private structure Stuck (m : ℕ) : Prop where
  g : Gap m
  sf : Squarefree m
  md : m%20=2
  lt : bound < m
  has : ∃ t, Point m t

private abbrev Test := ℕ × ℕ × ℕ

private def Blocks (a : Test) : Prop :=
  ∀ {m : ℕ}, Stuck m → Hit a.1 m → Hit a.2.1 m → Hit a.2.2 m → False

theorem pair_test {P B : Book} {T : ℕ} {c : Bool} {C : Cert}
    {S : Swaps} (ok : Sound P) (hb : Sound B) (ht : linked P B T) (fs : S.test B)
    (num : 7<P.p ∧ (7<B.p ∨ c=false))
    (cert : valid (single B c T S) P C bound) : Blocks (P.p,B.p,B.p) := by
  intro m h sp sb _
  have sp' := Hit.split sp num.1
  have sb' := Hit.enough sb num.2
  obtain ⟨_,pt⟩ := h.has
  exact exclude ok (playsSingle c hb h.g ht fs sb') h.g sp' cert h.sf h.md h.lt pt

theorem triple_test {P B R : Book} {T D U : ℕ} {c d : Bool} {C : Cert}
    {S F : Swaps} (ok : Sound P) (hb : Sound B) (hr : Sound R)
    (ht : linked P B T) (hd : linked P R D) (hu : linked B R U) (fs : S.test B) (ff : F.test R)
    (num : 7<P.p ∧ (7<B.p ∨ c=false) ∧ (7<R.p ∨ d=false))
    (cert : valid (double B R c d T D U S F) P C bound) : Blocks (P.p,B.p,R.p) := by
  intro m h sp sb sr
  have sp' := Hit.split sp num.1
  have sb' := Hit.enough sb num.2.1
  have sr' := Hit.enough sr num.2.2
  obtain ⟨_,pt⟩ := h.has
  exact exclude ok (playsDouble c d hb hr h.g ht hd hu fs ff sb' sr') h.g sp' cert h.sf h.md h.lt pt

end Quinary

/-! The tables below supply integer witnesses. All claims about
the entries are proved by small computations in the kernel. -/
namespace Quinary

private def unpack (s i : ℕ) : ℤ := ((s >>> (5*i))%32:ℕ) - (16:ℤ)

private def orient (p : ℤ) (r : V) : V :=
  if (r.x+r.y+r.z-p)%5=0 then r else r.scale (-1)

private def page (p : ℤ) (s : ℕ) : Page :=
  let a := unpack s 0
  let x := unpack s 1
  let y := unpack s 2
  let z := unpack s 3
  ⟨s >>> 20,⟨orient p ⟨p-2*(y*y+z*z),2*(x*y-a*z),2*(x*z+a*y)⟩,
    orient p ⟨2*(x*y+a*z),p-2*(x*x+z*z),2*(y*z-a*x)⟩,
    orient p ⟨2*(x*z-a*y),2*(y*z+a*x),p-2*(x*x+y*y)⟩⟩⟩

private def makeBook (p c : ℕ) (u v : ℤ) (keys : ℕ) (pages : List ℕ) : Book :=
  ⟨p,c,u,v,keys,pages.map (page p)⟩

end Quinary

/-! Collect the tests, allowing their three prime indices to be reordered
or repeated. Repetition encodes a two-prime test. -/

namespace Quinary

private def Safe (l : List Test) := ∀ a ∈ l, Blocks a

theorem safe_nil : Safe [] := by simp [Safe]

theorem safe_add {a : Test} {l : List Test} (ha : Blocks a) (hl : Safe l) :
    Safe (a::l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h
  · exact ha
  exact hl _ h

theorem Safe.join {l r : List Test} (hl : Safe l) (hr : Safe r) :
    Safe (l++r) := by
  intro b hb
  rcases List.mem_append.mp hb with h|h
  · exact hl _ h
  exact hr _ h

private def detects (l : List Test) (a : Test) : Bool :=
  let inside := fun b => decide (b=a.1 ∨ b=a.2.1 ∨ b=a.2.2)
  l.any (fun z => inside z.1 && inside z.2.1 && inside z.2.2)

theorem detected {l : List Test} {a : Test} (h : Safe l) (e : detects l a) : Blocks a := by
  simp only [detects,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨z,hz,⟨i,j⟩,k⟩ := e
  intro m t x y w
  have hit {b : ℕ} (hb : b=a.1 ∨ b=a.2.1 ∨ b=a.2.2) : Hit b m := by
    rcases hb with rfl|rfl|rfl <;> assumption
  exact h z hz t (hit i) (hit j) (hit k)

theorem covers {l r : List Test} (h : Safe l) (e : r.all (detects l)) : Safe r :=
  fun a ha => detected h (List.all_eq_true.mp e a ha)

private def triples (L : List ℕ) : List Test :=
  L.flatMap (fun p => (L.filter (p < ·)).flatMap
    (fun q => (L.filter (q < ·)).map (fun r => (p,q,r))))

private def pairs (L : List ℕ) (a : ℕ) : List Test :=
  L.flatMap (fun p => (L.filter (p < ·)).map (fun q => (p,q,a)))

private def singles (L : List ℕ) (a : ℕ) : List Test := L.map (fun p => (p,a,a))

private def special (K : List (ℕ × ℕ)) : List Test := K.map (fun t => (t.1,t.2,t.2))

theorem Safe.three {L : List ℕ} {m p q r : ℕ} (h : Safe (triples L)) (s : Stuck m)
    (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L) (a : p<q) (b : q<r)
    (x : Split p m) (y : Split q m) (z : Split r m) : False := by
  exact h (p,q,r) (List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr
    ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true a⟩,
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true b⟩,rfl⟩⟩⟩)
      s (Or.inl x) (Or.inl y) (Or.inl z)

theorem Safe.two {L : List ℕ} {m p q a : ℕ} (h : Safe (pairs L a)) (s : Stuck m)
    (u : Hit a m) (hp : p ∈ L) (hq : q ∈ L) (v : p<q)
    (x : Split p m) (y : Split q m) : False := by
  exact h (p,q,a) (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true v⟩,rfl⟩⟩) s (Or.inl x) (Or.inl y) u

theorem Safe.one {L : List ℕ} {m p a : ℕ} (h : Safe (singles L a)) (s : Stuck m)
    (u : Hit a m) (hp : p ∈ L) (x : Split p m) : False := by
  exact h (p,a,a) (List.mem_map.mpr ⟨p,hp,rfl⟩) s (Or.inl x) u u

theorem Safe.special {K : List (ℕ × ℕ)} {m p q : ℕ} (h : Safe (special K)) (s : Stuck m)
    (hp : (p,q) ∈ K) (x : Split p m) (y : Split q m) : False := by
  exact h (p,q,q) (List.mem_map.mpr ⟨(p,q),hp,rfl⟩) s (Or.inl x) (Or.inl y) (Or.inl y)

end Quinary

namespace Quinary

private def b3 := makeBook 3 1 1 1 0xc101
  [3720752,509488,1590831,2639409]

set_option maxHeartbeats 5000000 in
theorem b3o : Sound b3 := ⟨by decide +kernel, by decide +kernel⟩

private def b7 := makeBook 7 2 2 3 0x61c1010814300
  [509521,4767311,5817935,7915089,3655247,2604625,1621585,6798927]

set_option maxHeartbeats 5000000 in
theorem b7o : Sound b7 := ⟨by decide +kernel, by decide +kernel⟩

private def b11 := makeBook 11 3 1 3 0x210380101410b0c24503
  [8897135,12074609,5817968,574065,11026031,6801008,3718768,9944688,7882351,2639473,
    1557105,4768367]

set_option maxHeartbeats 5000000 in
theorem b11o : Sound b11 := ⟨by decide +kernel, by decide +kernel⟩

private def b13 := makeBook 13 8 0 5 0x28a0830087120040d1618103
  [6832754,9978478,1655408,475760,12143185,14174832,2636400,8997455,5720655,7916110,
    13093458,3623505,11061842,4704846]

set_option maxHeartbeats 5000000 in
theorem b13o : Sound b13 := ⟨by decide +kernel, by decide +kernel⟩

private def b17 := makeBook 17 9 0 4 0x28c20047911c2c68612280040e20103
  [5784207,15221393,1557136,574096,4801138,18366096,8862320,3689070,2639504,7815790,
    6896240,11029106,17316466,9976430,12012144,14240368,16335470,13058674]

set_option maxHeartbeats 5000000 in
theorem b17o : Sound b17 := ⟨by decide +kernel, by decide +kernel⟩

private def b19 := makeBook 19 11 1 6 0x23c49110083841c1460a26341800c4090b
  [4705904,20365937,15255183,5752465,13158033,10995343,3718799,14139025,16301713,18333327,
    8930931,577136,9945709,6865523,12173935,19514992,2541168,17319533,1592945,7884399]

set_option maxHeartbeats 5000000 in
theorem b19o : Sound b19 := ⟨by decide +kernel, by decide +kernel⟩

private def b23 := makeBook 23 6 2 8 0x80458e0a001901820a92221c6931450b89043cb06
  [19316338,23547503,3721843,18269810,24596081,20433523,638574,11095665,15190637,4834926,
    7949935,22625907,16203373,10013293,21483122,2674286,17418863,11979377,13059693,8996467,
    6868594,14143086,1690225,5687919]

set_option maxHeartbeats 5000000 in
theorem b23o : Sound b23 := ⟨by decide +kernel, by decide +kernel⟩

private def b29 := makeBook 29 12 0 12 0x39d2270b98084c788280428c16640122c6849b20187151a28103
  [14172850,19415726,1655472,475824,24596112,18268818,6829710,30952112,21578381,10074768,
    2636464,16272019,17316493,3685011,5852816,22659726,7878290,28787347,13023888,23710352,
    20368016,4670093,12141203,26758802,25710222,15123086,11125394,8861328,27866768,29903501]

set_option maxHeartbeats 5000000 in
theorem b29o : Sound b29 := ⟨by decide +kernel, by decide +kernel⟩

private def b31 := makeBook 31 14 4 13 0x2820883381409a0824d97184098f1c1811f303458a0e549163a64f00
  [576175,26660462,14274162,29970029,24596083,27769521,15189678,7947953,32030386,23543471,
    9031278,9883250,20532851,10964589,16239281,17349295,19351217,31016623,5818030,18335410,
    33111727,6766257,4769458,21544622,12041906,2573999,25673390,22625969,28887729,3656367,
    1555119,13154993]

set_option maxHeartbeats 5000000 in
theorem b31o : Sound b31 := ⟨by decide +kernel, by decide +kernel⟩

private def b37 := makeBook 37 14 0 6 0x2a12810881105d19d2c7d29824647934034d8b3838a9e0e4049a008920a0c30103
  [7881423,34095825,1557200,574160,36227724,39337680,3750574,12046994,33177230,10045076,
    4672178,17189521,2639568,19387022,15159951,22631057,10996372,35014290,24790670,21445298,
    37173934,14236338,28889742,32033428,25676428,23477906,8800911,18500241,16205452,29840017,
    13193871,27871918,20400814,38357682,6965903,31014548,5717644,26792594]

set_option maxHeartbeats 5000000 in
theorem b37o : Sound b37 := ⟨by decide +kernel, by decide +kernel⟩

private def b41 := makeBook 41 15 0 9 0x3a8169929832500922a753a10c6841b1c114901278fa32e44e221a0122014149961e30103
  [11027124,35144364,1721008,410288,23515792,6831822,28788432,43537072,26821327,20467348,
    7912144,41304723,2634416,12077777,24625874,3789456,21480142,15254226,34093775,5782225,
    36191954,33113808,4869776,16141968,38324944,37210832,27705996,25805460,14107345,31933135,
    19481297,18370188,8895184,30032525,13188816,17252048,9979598,39339730,40389327,30982862,
    42488461,22565523]

set_option maxHeartbeats 5000000 in
theorem b41o : Sound b41 := ⟨by decide +kernel, by decide +kernel⟩

private def b43 := makeBook 43 20 1 16 0xc804073a44a2650093ab368cf981464ba112a470d2a3c98548a880b4a680223c1019c2c30901
  [9880237,639667,36325041,5688979,6731440,17413808,45627059,42481325,43569839,24626860,
    28884660,13127341,2641587,21476017,22466224,19517104,14268045,40255151,1491635,18465453,
    39470767,20334257,3557039,26857101,30002835,27709069,11063985,33018543,4769452,41404084,
    7852721,30983860,44613292,25673396,8958641,31961775,16236204,12104367,38188691,35239571,
    37140109,23740079,15089329,34225841]

set_option maxHeartbeats 5000000 in
theorem b43o : Sound b43 := ⟨by decide +kernel, by decide +kernel⟩

private def b47 := makeBook 47 12 2 18 0x2870003260841952782842a5cfa1488939d18b0c250e407a336597011c254205a2d52b3445306242978d
  [47697615,17219281,44676786,46779053,38387409,39302863,4769485,24727219,43566803,15126190,
    2538163,10958509,28921517,478899,16305873,22658767,23508654,6736563,3587791,45659857,
    49924787,37145261,19384019,36130477,26724045,42585778,7780018,20559534,48807629,29867731,
    40449709,35075763,13156051,34062029,32094893,21483217,33083087,25806543,5686993,31046323,
    14072493,41537198,9883314,8832719,27903697,12039889,18396879,1652403]

set_option maxHeartbeats 5000000 in
theorem b47o : Sound b47 := ⟨by decide +kernel, by decide +kernel⟩

private def b53 := makeBook 53 18 0 23 0x4261abceb4181881c1458c93406d829246953302958894e5d180081d7353e15628223d9241c516a12aacc1e442c103
  [25707250,33047278,1655536,475888,24657612,19285712,48906959,23638736,56118000,30001874,
    45634257,2636528,49724110,54087374,12012237,15284947,47694548,16201426,37310162,42421966,
    10994380,7914196,44580564,27936464,5720787,43600589,36061905,40450765,46611155,51884752,
    4798162,20395726,41536206,8833746,3590862,26759887,13120207,31994577,54966994,28949198,
    17414866,38227666,35181264,6804176,18434771,10109649,22430415,52902605,39206608,31080144,
    14173900,34096852,50905804,21575374]

set_option maxHeartbeats 5000000 in
theorem b53o : Sound b53 := ⟨by decide +kernel, by decide +kernel⟩

private def b59 := makeBook 59 24 1 23 0x1689a0e54154985cb4f0742acc944a01a8648ecd8360a1ba35808e13409c41724c8e91703420c3ee9336666849014bcab1723cb01
  [44488368,644784,31870643,38289133,18396912,57259692,42390195,50775792,26758837,9981611,
    8009389,62243507,17482413,19320500,59428528,2477744,8933105,21611247,24756917,29803179,
    46772909,5751539,1595059,25712301,55034605,47760115,11161261,39337715,30914288,22663859,
    51827373,16168628,28955309,49923824,61224627,33997551,41534193,45627121,14169839,27905708,
    36091564,56211124,58216175,48677617,33181363,52842157,53919472,6930160,37139117,4829875,
    23711412,11980460,60207795,43568880,13094640,35145453,20465395,3815091,15087277,40420077]

set_option maxHeartbeats 5000000 in
theorem b59o : Sound b59 := ⟨by decide +kernel, by decide +kernel⟩

private def b61 := makeBook 61 26 0 11 0x32124f07a52cddd2c02bd88e342152b2e9dab37051a0936e4f9344d8ebb2a80e1e1a314872298c3d608d200201458a5ab82286464103
  [13124309,54018763,1753808,377552,5781196,11154094,64509648,21580526,48712434,38357746,
    8866542,9849524,23739052,24560340,50746034,60248756,12137132,20468435,62279376,34190032,
    40518349,28916462,58145522,45693682,18299630,2633424,49821396,37106354,26886867,30819021,
    25840300,35011252,27902668,63361744,33149648,15356590,14242476,59191988,19419853,44709584,
    4601552,22695632,47723219,46674637,55136948,7819948,6763180,53031604,16134830,52048562,
    3584720,42386124,39437012,43666100,31869612,57031340,41564852,36061907,56251058,29774510,
    61361876,17321676]

set_option maxHeartbeats 5000000 in
theorem b61o : Sound b61 := ⟨by decide +kernel, by decide +kernel⟩

private def b73 := makeBook 73 23 0 27 0x599269519558988945c74f2f2f0dbbc14b463f6c85c310305eaa8f123491258d390814318209038060a1f2b40cc73510a4dc81b021323e9dd343849da28a3c103
  [29901581,49824531,1491728,639760,37280464,36160202,35017396,30984974,20528914,41368337,
    58342130,77084432,56054510,16239374,22628114,2641680,33114860,68766452,6765327,74920686,
    67847888,71971500,40254194,62380752,34128598,76172018,39209710,18502316,8016564,65426092,
    64473874,11879121,24855247,53039854,4674290,72829713,32066319,73875214,69679860,11090668,
    27867919,19348204,46742260,25574126,70865650,57229070,66535186,63421202,28883726,50907922,
    13059854,23540466,8991470,21646062,53889778,60246772,51989265,38226703,9915116,5719826,
    59328270,47790865,26817266,54871760,15186702,48806674,14037684,61485748,44446380,3816174,
    43534026,45631190,17324753,42490575]

set_option maxHeartbeats 5000000 in
theorem b73o : Sound b73 := ⟨by decide +kernel, by decide +kernel⟩

private def b109 := makeBook 109 38 0 33 0x4574a48a10bba715e3cd0398846e950cea9715cdb10ad9a7cd4f771c0c06c9cbdca7391b5121a2197b8f524b39060bb05980a52118da87532dbc0b254578376dfac0099d2305bcbd0c942f1e8b5859321fd58d8503872cd5baa23a6267c70103
  [36193107,81281869,1688400,443216,52802318,21319440,69683026,102317902,114839376,70802195,
    54931218,59258634,60119759,40590033,6871754,24632022,109759252,32921362,111887117,35113810,
    110844623,92625617,57203414,77060810,101265164,67720972,85635854,99138382,2635600,34032465,
    104442640,86588239,14301963,89799445,23548693,72831755,63294228,112640790,4637450,78234390,
    26917652,53852940,95073042,10040075,44512021,88683285,93795083,25906960,56182606,51792661,
    27937547,10898187,103435029,71778130,79121231,31017809,13228816,11983632,8993617,83311439,
    41442061,66727694,3684118,18402130,80202574,32166674,99996430,49884948,68628236,42424076,
    16340756,82295630,19446610,20302604,43669262,29704979,5980947,87376653,74067730,84291342,
    96844564,8043276,98093902,74919700,48715540,17150738,37206866,113790730,58216214,62281486,
    51009298,46672653,76032787,108612431,105294608,38222673,45565774,15288146,106314517,65420043,
    61423442,47660878,91961104,95762192,28922635,107565845,64344850,22729486,90884876,39437066]

set_option maxHeartbeats 5000000 in
theorem b109o : Sound b109 := ⟨by decide +kernel, by decide +kernel⟩

private def b127 := makeBook 127 50 2 54 0x98e4622d91d18774feeacb9d6179af2ec99cd44be37bce296006ba1cca0d86227c67d380a1aa15f0530bcf22838236eb7c1f375e469efb90fcaa4a0dad8df2aa1ac0dede80b2bca5f025af0c6129a89683e1676f111a1ff2bf620ef1c370aa89d5d26f29269beb821d1368f3b4b818b3
  [104322895,51959633,46878513,99206954,10008374,36097875,57327441,126205775,33111921,7842605,
    21478255,84592465,131450703,55103286,25610026,75063029,67688271,79157073,39299891,96193259,
    41508587,28886859,105367381,110675822,43637551,113821554,103495473,60344149,101173067,9091831,
    5816139,37207893,63487829,88588107,130534255,127352689,14200657,3649359,85278515,19323695,
    90881871,48611153,65492713,18532175,122013521,45725517,10829613,87535441,98086735,1365742,
    51100395,310005,70602543,89573174,61163315,16467757,80197418,132763469,125423443,4640589,
    44419817,108710647,47660911,124300083,91798385,86420273,119122735,30920490,26560301,106645299,
    32098102,128409323,82357037,64277237,15157103,115951473,133652213,73907057,35175279,93833074,
    81189681,111658862,17119023,92650217,20535017,58152695,76894001,117133103,56147822,114802546,
    6925105,78031663,121159538,123191150,49859441,11919090,2809582,42549103,96786162,109827822,
    71883571,100129581,112582382,83549938,38190902,13221674,40582957,72922922,129480502,62511921,
    22596463,34065265,23649069,94886707,59197297,107562863,102323959,119977811,54114131,68597581,
    24694570,117952310,53165875,69844790,75939626,27997999,66402097,30136050]

set_option maxHeartbeats 5000000 in
theorem b127o : Sound b127 := ⟨by decide +kernel, by decide +kernel⟩

private def s3 : Swaps := ⟨0x0,0x0,0x0⟩

set_option maxHeartbeats 20000000 in
theorem s3o : Swaps.test s3 b3 := by decide +kernel

private def s7 : Swaps := ⟨0x408002000010004080,0x8,0x0⟩

set_option maxHeartbeats 20000000 in
theorem s7o : Swaps.test s7 b7 := by decide +kernel

private def s11 : Swaps := ⟨0x10404002000808104001000208080,0xc8,0x110⟩

set_option maxHeartbeats 20000000 in
theorem s11o : Swaps.test s11 b11 := by decide +kernel

private def s13 : Swaps := ⟨0x800087040c2860e040040a181030e08184000430508143070200182080c1070c140010e182840608080,0x360688,0xb4244c8dc32b25b010400⟩

set_option maxHeartbeats 20000000 in
theorem s13o : Swaps.test s13 b13 := by decide +kernel

private def s17 : Swaps := ⟨0x708043020614401081c0060a2010304182030e000880a14307101008006081840c083880a000880e182840608080,0x52e0688,0x9626e131424d0dd62b252010400⟩

set_option maxHeartbeats 20000000 in
theorem s17o : Swaps.test s17 b17 := by decide +kernel

private def s19 : Swaps := ⟨0x40e20182121828114041090a18207062000a00201040c1c28312280810a10103122030714005070a24188041820002284880e182840608080,0xe3469008,0x11ab5bb1256196249964b51b115209420a00244000⟩

set_option maxHeartbeats 20000000 in
theorem s19o : Swaps.test s19 b19 := by decide +kernel

private def s23 : Swaps := ⟨0x2080040a0c1850800101080c2810008001040c205040008506102840608080,0x11b18,0xaa30a2c00e0⟩

set_option maxHeartbeats 20000000 in
theorem s23o : Swaps.test s23 b23 := by decide +kernel

private def s29 : Swaps := ⟨0xc00284022c488040c38a0a04309002020b0e28103080840606245850004507121c58514104060200182100c20b0414309141c00116284880e182840608080,0x74d8a0688,0x1c6cc6dc86c31b70d24bb49a82b5231d648092400900010400⟩

set_option maxHeartbeats 20000000 in
theorem s29o : Swaps.test s29 b29 := by decide +kernel

private def s31 : Swaps := ⟨0x62c6020e14480100468a081808d08280090a1c3031608608180418a10003050e2c2021a242030208307102400d182858516106820a18008123008a061c68c16284880e182840608080,0x23463355200,0x9596550ca922cb4cb29471a8d8469aa905131430a2d56ed721840add000004000000⟩

set_option maxHeartbeats 20000000 in
theorem s31o : Swaps.test s31 b31 := by decide +kernel

private def s37 : Swaps := ⟨0x8004060e2c48a02341030a304810e2840d081800b0a30103100820a1a24586061c001181438512185841a286080200182160c686081c40a0424605000468c16284880e182840608080,0x2d64a820688,0x15daa3aada9d2a48db86c51b6dc651152449308a490084929041240d802b240010400⟩

set_option maxHeartbeats 20000000 in
theorem s37o : Swaps.test s37 b37 := by decide +kernel

private def s41 : Swaps := ⟨0x505002c7040c0440d12081871818701081458a00344090e301031a1810910102831c285800230388141c48d16386050c10080060828806103091a0850e1630380023868c16284880e182840608080,0x6d31b880688,0x1249852509349aed56dae4ae249b8617145092dc124323b406eb6006eb005648492400012010400⟩

set_option maxHeartbeats 20000000 in
theorem s41o : Swaps.test s41 b41 := by decide +kernel

private def s43 : Swaps := ⟨0x1c14103004c50716344091818901204420f0a384100c30492024410a260038b063420f0e30510004810e08206910a3c9810624586244c4830c1c405080888d1c3c60b2028080181c6831e1489302245022400704202058626488901e3868c16284880e182840608080,0x96965a2a1643000,0xc30b71c8e471c76d36934ba6b34da958a57658aaa522a9a550524d352b91b75245120a30a29a91c8db4d2b451424942cc30a40b21b29012582004100101b018304000018000000⟩

set_option maxHeartbeats 20000000 in
theorem s43o : Swaps.test s43 b43 := by decide +kernel

private def s47 : Swaps := ⟨0xe081851600401122820606243811410305042c008041c5001214206160c401120c5840404008141c305142c10606200800e2428416284880e182840608080,0x74b551820,0x1c6a391c752aac5553492294948e348804ab1c443040004000⟩

set_option maxHeartbeats 20000000 in
theorem s47o : Swaps.test s47 b47 := by decide +kernel

private def s53 : Swaps := ⟨0x1e1c88d1c2400418048050c28103102c705182478d0240880081c506102c1031228691183c1051c0c304201c0011620686123088e101c78b14402050200182181070f12441861a0828a0e4058800048901e3868c16284880e182840608080,0x1950db448d0688,0x348a6cb6cb6db50d2693124894e24528924909159249248090492c926d145b6db6891d8dc229755a480000008ecac96237200d8012480010400⟩

set_option maxHeartbeats 20000000 in
theorem s53o : Swaps.test s53 b53 := by decide +kernel

private def s59 : Swaps := ⟨0x124820d02583831838a0f1608b802214315202898824243851c302152c04117005078b20345032218988183c80a025c187124c3121014b002a08a11083470b2c5c8861c3ca84244c509103460b06501100e140801e3018226248112e04296001890808286872a5070b2e58a9426488901e3868c16284880e182840608080,0xb0965d6623434d4000,0x35d36baeda69b4baec90c6e470c84c8e186996934d94da5c3598992894495124a3ae34ea69d8eab1025128930a84b7258e32ec71c75a555550492ac3618743adc04824c8208a14cb51c51009041248825a8e242974b0280000002e86000804900c0000480000000⟩

set_option maxHeartbeats 20000000 in
theorem s59o : Swaps.test s59 b59 := by decide +kernel

private def s61 : Swaps := ⟨0x24b171048694083c80c2638287305450116441030c640873028a93084468c163c9051c24b082e008140c64103045c3892a10a0d241470b22407961420c03184c001321830a121c40d221098e0a40a0b1860b952c64792020018206585181044913282c605083c8170e544821c34c860004c982e58a9426488901e3868c16284880e182840608080,0x2c68b8ab44cb48100688,0x46ab8ab44cb4c3296e14aa8ac564b0cb2d96449a4da2526596cb69a71469b8a361b4924aaa512ad20da522526d32956cb65b4d4929961965b2c91a6d28d86c2494944b44b68b6c24c51b2d96cb25286184a49116964b2c920020900124410402292816816d020a05b600400491006c0000000159200000010400⟩

set_option maxHeartbeats 20000000 in
theorem s61o : Swaps.test s61 b61 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem l3_53 : linked b3 b53 0x413c138442d4c29341cdb4141431048cd5b1 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l3_59 : linked b3 b59 0x8490354713a51065130482cdae1c85b9372d4c1e648c001 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_13 : linked b7 b13 0xe7690e0068418141880e28104022c486 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_19 : linked b7 b19 0x29d780707082c30c1e0c2931a4878c1218108062c890 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_41 : linked b7 b41 0x53b86c01220501820e1650f091a6109b3a2421510982a3522c88a2e4099f :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_47 : linked b7 b47 0x9655aa085ca0934616ac0a1838a4e00420020818b2030924 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_59 : linked b7 b59 0x1000810242058655b040d11b854a42b334e57286c513b53629d3148a4c065871da540d19375a09d1f42786af4c8999d :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l7_61 : linked b7 b61 0x69c01a197a496386411b2a99a2234d88053ae862d6a2008a4aa0b3d6424c30700cab352f4e0f46dd90b5e1800848d072a4c5c3a8 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l11_3 : linked b11 b3 0xc101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l11_7 : linked b11 b7 0x1030c14384 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l11_19 : linked b11 b19 0x6f3170b70c1c10911042068500040070824811103898f140438d1248110261450b :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_3 : linked b13 b3 0x90000c1000604101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_7 : linked b13 b7 0xd6b902000840e000800c00085020c100 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_11 : linked b13 b11 0x24410a082c3030214103082828910180021420487002c087 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_17 : linked b13 b17 0xf2bedbf8f59ddc97b3000440704182830814706100848422402871a2001022242060a0c10002103881814307140818b1a2c0911a101030e30307103c58a1c0008e200c5040c3c001 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_19 : linked b13 b19 0xff7a5dcdd6eaa7b937ffff124880a0c0400322084001220307023860d0a2848a22407850808180021c5001c1898d0604284020c0071814889242840726205041a1858200040891c4c286003c10a08008030e2c904100410a :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_23 : linked b13 b23 0x240a41240a41241cb17105039000506830418785242878916305101204990081c1161814b8e14049110820a8b0058603 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_29 : linked b13 b29 0x5e74abe9e1ad7657ac1e538b1a3c1010828c8e0a30e0b021c8041448288284c59d1c1c188141431d124860d001899522401872e2441412705801c18d99040cb081610b13361430a040ca9112405982e54104341400134604840c1c688323c001 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_31 : linked b13 b31 0x5e57e9d6793dc7e6ceabadb9763b2e3c40a3e4408d1824002286850b183449c0c1c09e3e3c2953a7000e1024f862408084062c305262820b3070c901c0838308541100600f110a3448b322038a3630b081a1431102501990818d01307428c0e349171400c0b184c0040e6cd08040cb09 :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_37 : linked b13 b37 0x3de2e6d6793bc7b978ce1dcc87334a2000a30681863a148891a409850e2452416946022010d9a12143161a00f8b186d223322008e242810c2c182230e64b8b105ca120a34e0412181032c7851c0834f210268c0b040c39d442c6084028218221d28f00041921e8c4090c1d1151a38001 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_41 : linked b13 b41 0xaac9e44d36275a71a5556a3c8ec31b06002a9325ce280e94fa11420d95021c29624106271620c981a9821a0e64186283049c1c29012269c92936094010c886211c5cf8d082d10d4a700151e6070206784122018289146918c16881033a70122289c48a089498f104470002585a41a743190a243a5209c001 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_43 : linked b13 b43 0xe976a590db57365e6faa55c9adbeab6f905a6ff51c907901a50b223800d06242462306855821c3d421244cb8100a41043668f084a2460b0c1c51e448c5a51a44ca6244c08028742842c1d110224c78536503244220d2a0600f8a16acc150ea53052620f0a1e0460248103142a1c09a2c2c4801c9c6a0241150652a088c3e112960218105142d3973a3861240347a11c8041d164ca9c1e6409108900074460485 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_47 : linked b13 b47 0x57abade2e91d33785e7687cc2214302087472b54345830e8170216ac604002138346141080850507582509a027912136245070021293300c3130824b871498a00023c10c4818e900024583020c902389c28e14205900e14317162451a2cb40a5 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_53 : linked b13 b53 0x4773694e2d2b717c66e4e3ec1f8f8e3c1bc33ead0195e7989a502858266042b448403001c3d817102450b0e454135ab9a106434396202440a182c7823eb0d062a5110058489a60e20e3368901b1561821a54a070f0c2918c3a9498d0a0410308cc6992814895482020a4c18709040cb3220451874a2551f187472c06102b100046900ab48840e6572b169878c2ec0001 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_59 : linked b13 b59 0xb2d8be572495dbdb9541e9d89076b290f5ad5ebef5ab0a902a28433641cb000a88b9022d0a0316316091e48f043e159875eb870d56448033628c982898b1d188dcba04689b62aedd316ee06a446103a1120cc0a0c5d9331a44b894e0858c06e50060e5821524e878010a58104c54b256cdc281507860d68ace1b3418882521081832a850f06116b4289cd9d5255c350c1c29226bdda522d811460b4b855c99daa422452058d48013e542233891403441868f201c8af4a858ac1c49c2028095b5 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l13_61 : linked b13 b61 0x78b2d89590575ee9abbebedbadf5f5d8b29095e2db76cc1d3387501098c2aad00a1264c172c043852020a0e049c5b44c3c31e16d5b1226512a63a0dd852e10d27506460a1c8d62d0c494bd78b919822045b2082479f18ddc1966358b0209480f1c34a872ef1c890019096064888816f4518641461c0a906ac42dc892262870f2ea8e1064bd9ba32c41037079db45c4d2942ce8f8c0e6821000896a01e6d40d040db8b5e3931d74248ac26143186cd111b28ad88f2011a9f000522a6015c923c503a97a2c6821c71da322b8b2f6c30001 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_3 : linked b17 b3 0x1040c0810408183 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_7 : linked b17 b7 0x30208082870a0c18606101070e18205 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_11 : linked b17 b11 0x858ba4a002020a2058708282800218483020850600040821600482 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_13 : linked b17 b13 0xffdd363ff7627b865b0e1430114242080428283081c0880218680062c38406143040e2c68c0c1c20518084800030404040c4870e10686040c50b0e2c48218100010a283841a20001 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_19 : linked b17 b19 0xcc394f476fff1735ffcc9c98a1880f2228103081498c0608692001028a123c30c10242810e400130c0c9070c2440d18047031e187020828887022018b0634213042c40a0c3080e0e44480064828c161878b080c090101c9061a2c3131e2410e0014883 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_23 : linked b17 b23 0x38ae192c6a9650a971240001140c20024081900a041070814908163820518580010e0c211283c5861000602283c98104281960a24697 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_29 : linked b17 b29 0x337d31265f88eb0b1a7e37ba6db341c214146c0892a5828f2024511063401c0e041050e04702165c79300205030c1cb03142c6181044c9a1808a190004a83082830738342183a00909040cb86142cd05184441d040cc100c48b9d262cd8238100012c50385124840f3638001 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_31 : linked b17 b31 0x63548e200db739d7795eb257000ca55cd08285400c240479120583090a44c98020c2161a1c41f12784070c70d8d182ce803044d04305c49b16541850c643922638f8012645922a0419c0a6830c1c70c12200c2840e1841e1e5829f345840928786932e74001121c71d1a00617363cf952220a100a78e930c1c580386cc84 :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_37 : linked b17 b37 0x7ae85ec00ecbebaa00b27683c6c0de0d0852e7421400906091e38b0700103a0102459f36312a344344a4084c685045040b381cb1a041441b222ca8e188128d3c74412028418d0854c07127858f2088f9c0804999222410310683920a44aa01a7858e040cc9b3e5c410262cca2380c2230004389423c61d1a5cc142090001 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_41 : linked b17 b41 0x3606ec50d0f09f07a8d0d92544d8e21c6648f870879306182010b28151232e74a1642483880255298201898c3e38c90346ca94068829826742910e81084323000e12952150c601154e00e1328a540f2034e8a0e288041a78d8e4c705820680c85449c48116908a91c8c1031460b8a104468418753a01298900028c19e129458638214241a4c001 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_43 : linked b17 b43 0x5352637ffb62ab1635796947c6ea568e2bd8ffd95aa1f4a3410f20989284e0cf1f0a1038614451a21a59184402899b0c3921a382ca10027c19e4820b0108a912106acd92045518f161c8251079282163158e1e245132e0cc980c40d9a567c60b3a69511208429c44a448308500014c38389064841554a480d22594001e70c840a60d80029ca825624503525099710307900e5c186482441900a870d264101c227540b4e3010d42748124c151a0300451f0044303 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_53 : linked b17 b53 0xbc700aee3d973264544ece122e0491611b8c2398c11064a860d108520b325931a6a44f9e5818f830430ba312782900ec870d38b80061e3940124109963a4180a40506111c5d5910094426602cd866864992523489516986991e104090ab438a54892af1290b9534210942230fb55810103449972c18c4e8f50280a0667cc2a040c4a768a468b1eb47132c6d72b0aa179900051930624a3338c472c0ea12a71e60001 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_59 : linked b17 b59 0xeb3e5ce16ec75b9b7a7cbc8d1d6d1e09f36cce86689ba3ba85aa1f20a96ae182c3974c951932414e0422cc5086079ab6083c49e0e3009d2c2d3921c08aa92694d9750288b424400b5105c616120c29158887935ac06b11c84aa038101ba6ad940b102412a206070f3cdd8162a352a61824f86080cd0e0e40c17748cb331e5191324e4001564d1392cb878422843245ea4007103529062711891090185420401f5c8d1075665797186ca392ad09111cec90a36553846e5d6000650cb83ac951016d4c0c322c02130dc3b2026d2382c9c1bb220901a1218795 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l17_61 : linked b17 b61 0xb4645c89a0073b6cbdbcf69eafa75bdbb274e0800b5a2ead5e981d5185c30536bd70920e819378b5b9c08e4a336864c0b22991215c4098d7218b814c604852c2c62a1e9cd141cf4f3b24b06a20aa5e0764a048f2028c8b18388a028ecb8308c4fae0c8069c3ad808c1cc05112e49a0f48edd194ebd52b26c96043a2d09c002810f2015a072c499ab18c47183e44f1328d958e346518b0e3531620809307a7c89c70941034ea4ea618f18851e017bd2685b1736111aa6ae4a0a040d41268b54133c38b234a1da940c11cb742a480d6431e1a00050124ae113774602ab1aa07a412c85ac4ecc8827a10001 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_3 : linked b19 b3 0x900c10302001820004101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_7 : linked b19 b7 0x6983e028700100050c040800e0410102000030808186 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_13 : linked b19 b13 0x9f7f8f1ff4ff5775f3bd9f0400205021c1861a003820c2818918005010e145820a0c60b02104060e0c4041a0028c001010a023028d063410910002060e2c0840c24502102408616141870c1c100021418402001030814386 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_17 : linked b19 b17 0x8f99f5f5bcabbd571749da4da1c40f220c20d1c285060814789042c08e1210407064008c183c3850c38100201c005100c10608044040e2c60a06240050824686063c0910a2010602101800e2030c1e1c1111a0080c0a1808d161071100088091618507 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_23 : linked b19 b23 0x31707b14a63b85154401002c20322482811a5420d0e1800e06449950430a1710142031c18200204ca851a283010404009163cb031c449820404b8508241140014783 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_29 : linked b19 b29 0xb0ef1a4be3397968f91e17573d51b29ba12745840a083882c18c90300c7873244486002c51c1008b8c1e0c4921a00207040429a10106171440a032a008972c50990301c1922254d8b021050f0e5c109384428b0074a010c289821e68c8d0438e0c0274d8a10140140670b06180438e122058a24143002a38d0406340842614308166c498 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_31 : linked b19 b31 0xca758e47cfbe1dc3479cf29e34af0df4f98ec3c20b18245011e0c10d0c1441002507960e28f8e24645863814c8d30743863c448032814b8a207c1882c5048200388921a640092428e19160c21b3c084183404f891e70108002c99b1c546132000c1d122011a08788972c7438a1804d1f22143022a347980854506266cd17381c605082438018385822e34086062800b182098a0450205021c18d :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_37 : linked b19 b37 0x71b88d7974fe58c787acfbc477c2c1d8382f05d28324080172014301182820916182031a08a980e9501142904203e000843494f07161881312546a3248028c1c2c508387d21f122911e101928d3450a98423439210584811400a9b285d18f065898d0808a08327c48a0858e0a161cd86263d092468061d30143891669094444c304322810c300cb00024440b0a182873a0471a180c6a30c00502 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_41 : linked b19 b41 0xd5066622f912aa4dd3308b07df035341a48750a14804c2c6153478e98020c2130a38728401d0a4166d3051a702142e8c6980c2819b3e844a050785a51c109083c44b8b52141233ea08264634c073a0cb110050d061c3c49f2e8d48c10983201454da7085c6a102282a4262cfa612894910230d10484d00a0478a881e5829b2224f041c20c86500149d4884894205900704241930218404307438a00301101a8d20f2824a8b :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_43 : linked b19 b43 0xd3259edb34cf6fd479aec6fb7ad7cb3b3277ede5757f1f0e9f77fb71c60028084c30512045952e3460f4c945111e70f82182c30010284833a4ca22560429148101890e186a3266c5880028f11383ca0e0c8001b2668e0f1c2848b3e34096104010c3e2d4104a04e840a9ca97368151306783a9541889f24a4821340558f081400d1408609165822a04006a512188081e38d92228d08708ad0102a8d31c2494ca9027858c066071d2a3c88d10ac201480c02a444830746085054e1c21710990050c7800f242c61132041091c1cea7044c219101948b242940d303c001 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_47 : linked b19 b47 0x91b94863fb0ac3e91cab36a5486d5b1b50e0ce86162088f1484f23262d789461400130184295aa530004202010a9540a14ac40140083191e5420534085a706446aa2e5080c32487060210f8b12b800538012063a541853e1c208124061e4e5cd140e2911b08581af502000642b03814a0c11656a970114242220e3811b167000d2625305 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_53 : linked b19 b53 0x4c5bd00f055c5062489bf1b814459ebae3ede7013c26d03a09a8256c40a15aa00042e4d508464068902113a80c698895c608004014a1e1430caf6658d840a1c58f202870852d1025481c9a94a00b01148890d084159b221830d241d11c6430226528479858756932008a3406b138630cc785087038e5c4908710153171219884148858c38a9a9a5e6c2a02028cb53cc07114e24a9f508d5110e095b55e78f9706283051a41221067c11b52cc2964855600169488f3a19a2e3020d0b180538e0650ca60ec8530 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_59 : linked b19 b59 0xb7af5decbc6a69ee8be97eeece48dd2bf0ddd53f2ec8dd92f1b2fd85dcae55295914bddb710113b20c70fb6305c393123d412706571b4638a865a5d61a1220c14700820124cc38d06586321844b950028310264879b3c08b36509468466d0f8e2408a8c621cea04a582014ea478e0a50d89062843b74203115c80a8200a97a92e0c58c1aec2072098c9226614ba163088a2ca0290028c32f0e50b9f1e0c4b92a24a351e38b101a002974c490b074450045a28d1316cc8ab3800a0368dc38812e16160855b05144120f0a3d8862ed488c067561226400a20e246b404845ab7035112545158f202cb031c693235eb923918b5ba12254b3148acba676655056a701253c746366024001 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l19_61 : linked b19 b61 0xa78cfbd61f51f16bf9dde7ee7236b08c7daf4ab297f05ecd31cebd2437a7eba2ad734b9483a088d81222509991edc50c063521b6af12971680eaa761c0a27ab069b2ec59331cbc0142c181090849a95202828130119111a1c5a30c71a935424e833258f3b147caad48a488904298043c05b0d26a1d800cd0c0834158872e2d7ab4e08ab15c4062628102b42664088406141e2e8db872e343803240484287492c6209d1606a152e4c90718702039766180b818b8a343e949a2220c526243cc9610c0c1e14181b92a3c59f7649eb25844e21782003a1a39b161294a823228e113e3d694520cc2e7a689802e6db9212316164e50db8486088926d918608045af24b528e0a359a218e4d2d6c45c120e50b10003823a5ec1bb526a410d421558f :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l23_3 : linked b23 b3 0x1030204103 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l23_7 : linked b23 b7 0xe18302041c2050a0c184 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l23_11 : linked b23 b11 0x9094810b0a1050012043020c245850028084 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l23_59 : linked b23 b59 0x89100090c00030901188089100000000048c24e91b80070d2630d8fb226ac7a23ca1b99528122c482511c567951b52ddd1766d92815e75c2050c45b24485db63831d322c20d373c910346aa55b15cb5c0e369d9ac165d59d12a8cb4407d7306e994394aed7931864e315cb13b460ed33502ccb3a5aa8ea170bc439663cfad4c8cc245401d924e69c8e58bda3660b8ca9 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l23_61 : linked b23 b61 0x63264d009489480000900013980b060240e8c0570018a73479ba256756a51ac1a3a0e8c32158114892cc84830cd912f269c8b84c6cebb74610373c70d2e72905332cb80173a51892347db284089aab4abc1aa488de8a60f11214605d39529563d36786b854ec133121db845a9d4186829c9f6ccc9bb22914b574bd70132a9b9764f0c1d406d5af2c652944249b2362ccf9c5a0962978d582a0e98d17 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_3 : linked b29 b3 0x208082060c182020c082 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_7 : linked b29 b7 0x61430404183820e0c3070a102030c101050e0c105 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_11 : linked b29 b11 0x60110a000c140071420209001408616203821628104122808b0e0c2090e0c1880a20303 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_13 : linked b29 b13 0x3c9db27e8c36b4dc7ca373d3181050602081881218280161c68c0a34389022c180060028a0e30486041828c1424404002810b06144071a181011814209100068216100860234208060850b14304050608389161c5031a200800c2c48d0830080 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_17 : linked b29 b17 0x6b26afd8fdc84df25dd2c8573a31c3410120443051e200040a1c50618341801c34888184038d1614311140078210101050c3c70b0e2458e020c20a0a40388143880c002c1031a28481104420b1c10386020c111123c305141c18208403860834190120400b101c6060844080 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_19 : linked b29 b19 0xbf453ec67ec94061eb39d089e96f71b7a02401001e2c90d102839206082051e4088a0e3408b261080d0e3000a040008f2644205163848a04306811c18389104c8081a282920e3878c0004288124458a183890002001111e30801262420a1c085861a105082644484000c60722149092640708024820716401910a487090a4c006043c40d :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_23 : linked b29 b23 0x461a8411a06ae011942a0478a08482131a3800820043940838b0c0044b831214a8622041121414688042c9852c30486001c8030c2c20026347032a508820c442812e341931e38115 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_31 : linked b29 b31 0xe20914158bf9b9a5791f6e6af15b80261f76072ae50814c06004888a1834b822024399244c78428280173024d960840b8a0460a850c34009220cd0b18282020a583891e2099c2044b06044c68e3620d142a1471f1028c8b0c1ce9402001820c38a07360050d3e64082062098b1814409026850f380839e2c4c0050e0890c207ce9734389061e38e94125c51c3c20c0b3878c9006545081e6ca000a5cf9d221c8062678095123c702 :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_37 : linked b29 b37 0x729681c5a0892da9c59a6406c8463501e18c04b423363c425462c2a00e84c8e304440c046929444282872248e091834d1408552163c24917207439d3c54f821a4889844207233830b0600342230a8110b2e60a19107c08b4a8cb2220444a40e5c9981e486a11c00e9a3810b25066821c404c809166cc970a38386103c9964a481820890d0f4860a89162868106091903e582251a6060a3a7841b02004874218d834648f0b3464080 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_41 : linked b29 b41 0x2a1988e94b7c622b73d04ec1059056ff039c13ec6316b4e20087441068b3a8c4964a31012203110e2a34397420d4a8083c525121070c380d210161d31a448040f124c58d4e65282001118314206143a94c873e6c0841ea149c3c4409908540050c24916161c518382470b4c3d1120090082085090208441a73c1430b1230c9a522108c5060a170a70c83045859f442c01b4e34b130c40182425caa9364c707507d38624684810028b9a38941211214c1d3e6c080 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_43 : linked b29 b43 0x17a17a0f2f76210b94265e6100ce28558915e61840b94003bf9b824801203ca158a2c0d205524118604206201c1d32a428140e3874d022c140aa065cc982a8c8ab3294d871a287852a38f96209061d040cb9c1c21085444cda950a81924c8c81d1200f022a500a04c40e284e6cca252a85240e3049f201c61356801912a6831f2424c271aa8f141a1c811365c9835200a232468e99187128a1c0c788224d5a730702902a7c4a024892a11040a253e9d3241a2c72a3a6d0170a8d1184c78f9250245a5149d59334701a13a58ca3063438c46a4e154c6d09730acb083c10d274a5cfa9548891028915842264f02266141b :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_47 : linked b29 b47 0x11de8206740151c00a401084e880e300a0845e0d69146810a8149ce0f4c0d60014b420c04a8da0480cc952898b2214b962b0e54b981678b231e48e9f401ce1a3c35605140d208386810e3e98da34024cad205812e3095492502550f0eb132e16bd21318a4e0d0eb8d921211518169001406603a2164160622592011a241125a15398462c41e04885011eb43112424ba0 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_53 : linked b29 b53 0x309343008101402407a2872820da8358361e30bc085dd4c2572b3304130458710830a08a2d1238508464d7a83069a25168148866d402a2c1183150542204e1402e326c086183ce9f0e2d78f207c39b0c8cc821a2cb046a2142d34a5aaa44d05b14e20e2c4a099332e1542a6a7c5063234f320e3180202101a71421321444c0110c40e890a5d615522c38e244161360294a6229403202601855c5d21b4e70a216640092684c18256759882e854a42a64f345cad7a706083aa30798a0288430356b8d963e692230201aa424ad89b3450b2d4c2cc221494080 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_59 : linked b29 b59 0xc996c620324048f8ab80c58070e48f8200bd2ae300547d0b04c8101404a001303048f4d5248572b385c42f66ec31e52c1291363591972d13b8182d9a420a8e8402017b66ac4b1752b4c8e3e84913363c58a56e9ba42ca8f352a5182c64ed03842e512f52e4f3a5c8db0812c93b576147906e885183899c3310258a80005d133810e972ce13253464d90589078e3624e053c8d2a24ed97a068a4b2600c0a2456c8c8764b1327723182330dc11208892ab54cdb0b5c357ba1885a9e4c8951930c16176ce1a207609ca700192031cbd435223039a2c25b8026c520f02b5b3352a85a15c3d02a16ac9b4105cc1202dc72322ecd1d5a7c38c704c1a8185d6ba1254e9924b800e5894e1f029841b24dc72b2c2da317621713308c7815070d202a7c189 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l29_61 : linked b29 b61 0x591072e20261bf9151b08d10a224357091c5074c1a2ca158b80f769144e48a62e0a0e0eca0b5133c9c61f0a7088326b96ab3a5d22a0e044af2ae093a10c4c9b0abd73c7009d9512e528b42b560e461951c4ea0d047488b1706cc8b5268443b686c4bc163cf1f6004aac08bc9ae3a84012325133514216b83e3c38e128dcaa58d9d9532c18a5208d7346a811084eac6241eedd062e0149278f4f8a623830252a0da4585823c1061c8b345568d6e512bb4a14b1720c19220c550380879abb6609591303570862dc40a40a46124850d07606c0154e6161920798bd46b9b0d42d9c300ac432d409c81d4c1c40e747cf3256dc1821acd1376a6d8a47a7dd0f72280a978ed18b184caa10609a204c4179f3cc9cb632cd0bc5854b376a3d6ab1cc0a1d02008ae4a2c6035ead4181014da734d9c2c48a901e38e4080 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_3 : linked b31 b3 0x1f94082040000000000010600180 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_7 : linked b31 b7 0x10104040e143030e140800c1c10606142030a101040c0c0800410382 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_11 : linked b31 b11 0x8a9841864018b001008810044830e2000908143011210106001408a16281800414388061c1070c2c10a :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_17 : linked b31 b17 0x4d0e3bae744ae869ac1f88c8f38123c4700062c7890c1c80612146801c4420c183c406022880b082c5101e3448e2230185221808e001c786100c48b080029112042871420804041c808020c30c1a085001a041080c3c20a020868c0c444871c20487041078d203088b143880f1234385183c18a082c8831c085801810287 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_29 : linked b31 b29 0xd9d616499f5fb41a44dcf973dfa63d010a50b18529162048c344439d2e3491c0658b881e70d843a18714223cb082a086041660a1b046458410145010c3470910340870a40a06045820c221498a380c4861638c011a5c78b1010381360c490062028c261050e0c5001a041c28b3a70c802a18889165848a0a48a0f3a5ce1338440983418297203090412140072a0c308202c21334647942218280186049b104801514084971e2cc84 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_37 : linked b31 b37 0xa82fd31a2a8c1c644f31861cb40682ff0d8eb51e8b9d6996e120c3912c28c0410300970a949034a4050d041cd0b120070c1000209068c30e206860724088802828e903e192153c141a2047d0212e2cf163488205066c70044802014848e1330501873688418387ce94040c08d24807a32294a1c0054989029040c2a2429a1e6c69f04410963c309044a20685165c0861858191008c30d2c24c19021ce85160899b1c290212e18119027078c146409d108c20b0468c000a343803c4c619428c5a41e14aa5 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_43 : linked b31 b43 0x7e735cea333406b717ea6b40f477eb2507c5c488b6357c7b6b8f537a3073609a6cd66d4404403082848c0c611a934ac2aa421c9a02621003383958b0e442992894b0f3434f812650524083811618a8b9216744a3207801b2200d100a3c6065258921141c420063929310a0a99424512a1e607245204906344d30b1829126167c927307439922110002c5079a041472416254150084d135610c272ea432232343a20274b131e4901a1250e06509cb844678b14481d2825014b8c4c046804e8478b0268d943e88e8c3838691042c28f209c9151a486223c854240c20a9f0ea820e202558100249901c08a0d2a1d1050c3079d0690f1242493035210991369410a0e2d2052c700234a6d318025c288005121e1c585194230304 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_47 : linked b31 b47 0x6002010002800060000000000000804000a00000002a291a45a38da706a149d16996280e315a25e7c71216bcfa50eb0ca1243d51750991ad2c3ce2e52bcc2c3c994953a887ac564502f3aa07242c60f1c1a6d49f266d2a61a7d4ad2a3c92a3e8552044b0ca838948965c44f0d26bcc1542651a45c294142a7d2ad069098d4064491524cc153808d215c7caa33249024383cb2652604ab2c7881d320902f54ad1a85eb969b4438c92 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_53 : linked b31 b53 0x414d343214f188a8a11984e0a323a8889c823c4ae8ce041f801e6143c884ab0369570322d0c8400a11240e7d48f18780064820b091e5daa050703b1327c6a166985a5026139a18382903cb96134445317344d9ab445161b506529f6a709274c1162a00bc70716b4a860a811a210317103c08988061d60f5e8c3046444e303e7540b28004a224045060a4103260341101088ca52ab540c1414e041638eaf3848b99067d68a027838564407a322086ab046908158bca260aa898a1c49a892e8148f042ce2c5624b10662889b4c4d8a65090c9f42b1a2f5c589aa3c614a0061872762a86041061a19284978d507c084064d0262428b150e783301a0049d :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_59 : linked b31 b59 0x4e18dc8aa896620a87225254f1c811e4161265614784a25a23ac109141cca4dd305398a8a433c0f00a4254904997011c8f666d6110e08c1e76c86ab10dd69c22953066a0dc166e7ce2e48a9a1512cc6804e79b225240419766cb9e48c42aa5c9c3b94c5103824dcc044a34e92706102d0cadba14c5c12f3e706297491b3b0a74b8a105571f66b532252e42324225a1626348012044c2c3ec878c5a1c3141c15a203abd381325801e2a1093806a11817268120685031348a4b8962880306209b8c50e8b17222d91072d93ac1c3451a368020152c0985101d41c1a45d1a1c481a718795b51e198b3327193942e863b20bc2a360a4a831691712562942a6a557ba34b9b000e94e2022a9b994451817182932714d5a2a76518ac46bcb0570b8db6663cca8342532b08b0b063a645af42ad1036408e371e917306cd11903cb16b02a28725062c78744ccf932408a2a12eceba :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l31_61 : linked b31 b61 0xf0932284648a32dc1d809a44384082482461244e4040a908514a1059a620cfca10c41f849021ab85148e9159d0c025d82208ec98822c9ab3489ceb914787b12ce833806bc00e0ef09946c4982034b44095458eae708ce1f3c6520304a558a5850a9262a9098469141b1834bad34d403b6c641a65094ab746d4db202656bd04d9d086840e2f0a0030c703d09722c9a2b442560248a1ba33ee99b15a2061d78790aa1cdc92610758345eed39b02b03b672b851c3c90d1076c4b206ef16b42ab8c1c640d2222011b2b74cd48e3e6d6253c7579b5454e00605d3367a1559312d58a14e7c5b31e29d0c46a5cbd50959382a783a7345172a0cd56bb58816203014f9b26bc89d0e997337825692540dc1502e8cb54a1d9b5765569e6ec1a391a88b902c453825210d813e187375e70ab048e92866899b0050c9e8846041b8322c7826090589289563810294a21af4d9a42c4c005611b8604b913c52ec6887ae1035328cd163e617a5161532862e582e :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_3 : linked b37 b3 0x1100183060010104001010604101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_7 : linked b37 b7 0x1100440041c1050a0c0800c08386081408004141840e0c3830c10304 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_11 : linked b37 b11 0x508162450608241830e20305061c2090e2c508061c58612144061614209161420a0a28304 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_13 : linked b37 b13 0x7359eb4ed867698df2c9e764e3cb16300820c00407021430a183438b0a0c08d14002090e0c4041a0028c140c0860e3068212343810c20282000c48816102820e2c0840c245021a14303082048a061050c0c0028b1828580040c6840c1c48b040c6080420689141c0011030205122c001 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_19 : linked b37 b19 0x59fff209c728dc3341af0274e7409e0dd6fd3bc706041061316140120e2808e183400b26484852408803101008c1e2470400046861c4c18a0e1428814307871a1031322400861c2c7850e2420d2648580120c38f1044102224808600281901024280164c90a224078112206090a085031644690143008020487111e2038820280931e2c70d0e00213223070f1434001040860b20446812428200 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_23 : linked b37 b23 0x9260d8138c1b4089521c20844b8c001450d260860f24082001e54080042c7891c5028106404031a105020014b0b26044142e0c28428581910c1c18702181090a5c9161a4ca901c2408a22186101600384105490e :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_29 : linked b37 b29 0x2683871c8421845e90b028244a18b8381fc2b2f5132a08088384828e163c687301c0191458d941834909162098d2e18d800e50115386c719143460f0468e811a704980a08984006450c1638b0a0618c901e04604065cc88004029d2628491201cb943044a93240c016041cd981430a9a3a2ca133404495203838428188832044e1a2a48e81040c21b3458c071034892040c71c2e647121e0cb1d0c600013614b0f3474513205c001 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_31 : linked b37 b31 0xe5e93ddfa35446843930320f009b62857bab4dc469ab9f224024c2111840e15327c312161468c142cc0020482051e78f8818641963e7848f085c69c104491e1a28a172c74a811808d8f201039f1c18e9c300cd1b183418d22683813064b0516787133824095247cb83002ca181a685832c28f1b204c7153a082120038e1d2a5c2910e1018104340011e74d111620a0c0864c1b042459518583073410c8d203c88c0e0c01c164cf14146c0891a68b841024d831c2831202649821658a013e14318063041d :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_41 : linked b37 b41 0xe139157428a29014f69801aaf0284b9bc292c4010d6030017088c4204c2cd89381918c5268a99200828738a0b2118186934e38e9e0648d2140251983e3421e1451110264920640388951a793224e8d226262cc9f025852108552911a4429c2e084a826792841c8c80f4e5c28b4c247200e914123a58a080a793184674c8a2844e244094fa90e683270030505304089c10a40181618d9e4e888843a3c42410a529d143c7052e1c902069898e0250a864a8520a36681031a4840d0c3d4101c8861b3280c00027c2a3440ca082a5c6961464001 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_43 : linked b37 b43 0x8400090e34d446a69c810bc2c880f5459f49eb0ade0c0329d88007f411a7731bb29b3a088441a18644a624547a85244317360452538745904280aab221911948295293400b02507852b2600104123d28b4855398289838d2e94c9036805a91498098507d38806108aa4a64f2140582184e5c10a00485913e187081e99396146001a104459d02a500c543540e282c3231274c8f4c046915014b93448011e3c9809056653981a2d4042a8ce82065c49c52a8d22045941c3a002202a50f89063d20a2e1821c3a054950a20c004e0910d4824c873685294488c09f44580064020e9e069c6893e953101070a1e421030f462510a2c7501a288c0101a547a94a60f01365959a42904113cac7a4226c31a04a4ba15435294062caa2 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_53 : linked b37 b53 0x1a403d58b00d10a50035044a2ae2b201032fa22d15e5607b2423020d808c80752583b12061a0908881911e652b314b57a36a4903110d0a8b066029b0e7522536b1585209d70c08d070d165199e46188292a151b0408452e1e34c0c2cbcf2a0c442984210d0c48507285c20e906249a0d521c30a0aa90b23e0070938915970c342a76acd78114687974c2439554c4e910ec8304282569c36d47272494ba2389d6b34478401522cd1d42115aa148c802361cd0a604da844a4478c485902b5661021647029b24c03b316b41035c69110688d3af62c0f176a01229040d68660c4f20486d90a38110a72a20a340004c02248979d2ca4d336419aab2a40001 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_59 : linked b37 b59 0x88449846441d8c110cb080cc0294284844c2d361a0c044e17c2401a4a20a273d2ca9018a231e85180a0a18e95b94ec9037448d7140660b26102438504418ac469008b60c572266c8f3428a811a4ab42b73024abb6008a116430cac2cb423440493ab1a6ce084c792956cc0d1304e17287219a2b6a053a362b072a32cc69b0a79221505c30b12e47a276410346c5582914a9a913c3c0153628a385268392669d904386528d745982f6625a0c309dd8272891976cdc3070ac822e160cea93c99ba928c8f9c5e140a23081da54839d2d3a4c5213261ba872e80ae3a78e053ec100646206276a088ab24c03243eb000a1a85139200c7ba6644baf54d4f3852e8d92445181c4a0c6aa70c569d3291ca31c0138234350943cb0e0e6e40b1b4c21a0a6489725327dca866b0f190ed50980c9cea86228e2f263c02a48c9105147d52708b8db552c05a01a5d0b64818d1372dd92d :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l37_61 : linked b37 b61 0xe8a1860017240c9d024cf59f167c758d0854826025933d01a04a9620140ccd0030daa22099d63e07211d0e8c19702994941034f215c7db800ec9aa45a70db478c0310508031364a95a3302820c06e4f1040494bd78657911e91d3b0445a9c4c7d3ac089142036957226055c0b022403d78c8f39784ca8d24603ab58ecba03e10a0842a939152b98b318a96b5109091778e419b3ced19370c9a007ac53a604a1a3550c042e70c4c1c5abdca10c6c23d66ad6114c64283386d8246859dad3e0939e28e133234546836cadeb932391121aaca892c4c22e7884a1e7281388227d88a5874d3b0c10d27507c9131481d0b4ae47114c8511902617ae0a6d0a42475420144daba62d1d9956e1e955a7182c1e0590618749926834b9674f05b628647a840e513556b0103628db212835397244d7055600b2378cd4b2387c837040d80e70f5caa40357b112dd0a72814333227020b181d6250004f1d34d130776d82021c3c4a74aac6bc28dd0915a40001 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_3 : linked b41 b3 0x4103040c181040c1010604101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_7 : linked b41 b7 0x1e61a9402000a001060200082020008706141800218080080c3820c1c284 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_11 : linked b41 b11 0x4a8190820b00900040820a18589122020104103860a0030214243001408580022c5030a2c4840a2c5040c1028a :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_13 : linked b41 b13 0xe08ce6cab6c05a9d23a79b238baae3023018b0a2438a0c1c5890020503001828b101048a160848c001868318202051a0410b123000814041051004483083430c10182821834587042c00a121c6851a084001418604140418d0a2030b1a2438106086080a28589060820d061060a122c08018206860e28080 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_17 : linked b41 b17 0x33e8070a81452f1480bb272717371356962c48304383051444811182c0011c0c208120c28a1c3c38b06305911a2000a04287902208084063480a1e0470b0014100022450d16403881004485161850d180028b0e3c70d222030a10086100a347032240089103428e143840f180c110081880c1c0018212446051a2c791080400d1e443821240080 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_19 : linked b41 b19 0xb07724d171168b02a4d0d4572460c92ea00f79f42830e384910a3450b204888f081c9131000690061c913160068c1c0478312284072630011163c20d241080018209821c1860f002c7010848105103449016041111c14313184078a224c900160831126307100410085064830710245121e3488e261c48c143428f200410b123c88e2440001181858c1440981163c68e061018d003c50c1c4c885161858c224008d1448788 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_23 : linked b41 b23 0x1440040421001010800285101630a151e40606145ca832c046101c5078b26205871a589141244b941e5470f2c5c907245820c043850918209902444496101c40b1a18b89061c91114049060a3000a081c99014083852c00690 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_29 : linked b41 b29 0x7724564af4c2b1de1302bce70b9a7c509a64b0313c2c33a6c29c003849332546871038c8b063ca9b0e6880d0c2800f0e447093a2c994064820530084091618e9a2a0429920604911c4c5160c6c0853a2c4002458484100890b3034b902628a9904282100e2c88f1a30909204c60d1c10d060064e8328407161a1098624041150c2020a0a2c3893668c162e58205104c6010608e0e3254b872230409060821b0c14e14340c40d2e40080383ca85322c5140c60080 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_31 : linked b41 b31 0x60c111122840a99232020b0121d090501813810909a16c204180ca010c74c10262ca911c3c61a025cd153e70b0e06402941a4c49b305c51d1e109112018b1a2e4c7883428e1d04587053c48b80084c79b3e70a0b2048c8c363ce803c7c1192a40a071c28c0f06380942e44c931678492305cd891a38f023218b10225460d265871108748073e5c79910707103c34c0f340c21b285c812262451b2c08c172a18a1134702882c30c1b04749131e40e88343cf8a3c5059338149153c547142c4419b2e64f870028a1f2a0099d047091e0e38c81 :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_37 : linked b41 b37 0x9541c39211a052012a29860da060402bc2b04a2d6644ee28694ac30b1884c114a34d9502081944a00d202018f882a08e040230a0c243cca106682a23a786a50e60c90084468e3a24a932e589a132111802c5010a06151080e3841d202c699245c8a5427cb24241c2a1145449702801800230823307101e0a543961c3ce8c284c31a02241183e1438f060050b404871f0a8c69e2630ea0104420b1c5ca094664d104a649961e30fa23674182242cb88006d0154860d2306091112690f1c3e38b252014c090200da3284811a2290221385c080 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_43 : linked b41 b43 0x15aa68d51e79a1646006c69bc38e96128143eee17fc8d95353001d0cc220153247f920800702ca559846a111e3a245071010a063e84aa7489c29902544203a70d0d425c89e36507ab564530c2c0841c3a1c98a30641973e350a02015313500d4880c5438c122c9231c9cf9830591234c504094a8460d4004aa950a831f180c70708442933660b9d206468f24815a73a9012b16347211e50f9a326d2a94e45018127c92b509c1104c20b8d14915290a38a1514741265094b17004d2234470d1e5444a8b5208b1c5468da24a245243c653002e490040428f054c1d40338492991c5c82a184c0013e5c11c444141b48309111a744182625027062440e4c8c38a34601053894c9e36454214cac992522048d4e4451906691965414a9822405233ca86284a2468e365c1220e9cc94 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_47 : linked b41 b47 0xc00090140001158020a208924401510400440b0408a25e389a60830e873e950163294324562480e42a51961ea492f206432d4e54025446c30d5424f2f0044f8302ad7933eb87ad3a84597021489944a451b1a785aa1ca4c823ab079c2620d253050b245014e993e5d7812614ea642ac52750551924a5471450b8c1c00ad0835434f0208894073620895328d7a92e5420e34b4412188138150b0a853e710a932317934810c1f5c4140828a4d004cacf865855028 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_53 : linked b41 b53 0x19040b8e441003564100156a50d4982610c7118c9186c521b181e037258c02d7d00cf94146d696003c9ac38c558308a538b6a695260ac8da550080121ad0988421d09928c079316088882028e174a90e870ab832c3ebd9a02464b8f22895b4269021e58c149900092a154d0d113628f8b2624f2208a131620c4e145e34fab4868ab33e5c9a1508038212b80a430202b5121c69f36c85865c200262c8118a54ad60c3a6571030cd3864820ba202d41a6282cc06509882b469d88e5e5809906a4e1e32290076239333184952568b0d2850a8e9618d57061c6978808b01820ac0a924c2528d5a7cc06282808506098971c2c629585da224650825501423202015074e4568f20b8c9526782036658080 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_59 : linked b41 b59 0x20f803ce4d010d10400ce0a9a02628b9102000981cc071001223118682000aa242d1105ac42c0683038008001044a819d60e463314e9a91483d4b75e6971f2a9562b4e81d99520ce845ccd0b270b42b7688c49024a1c9c28d138676547b2148892446ad4a83e593376c6d8b030e823766b18b9042d50a1c31ab03ea5a15443d032688989874dd5840eb14025c6dcaf1e91690403192a668ceac101481152e84a53c706934eb89323481a39389c49f663439a647892c5c94a9922c5aba70dd4bb40189174e3512e22addac5a3cc984c510b934d8e9e085161668783a6749d8b048a8cb62260f975a6d01c0c401a344cd4966080e244c74f19505d0b62a69a2a28198175284f2d36b1d344ecd02206592280e640010ca979870cd39704b55ba443019f32984a864298252080eaf64dce305869a8a720829b3c5dc2b123d33138511365015c2d74bc48734ed9a7728c6964830f3568115163ea58bb5ce428242946b218e091e60bdb1d :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l41_61 : linked b41 b61 0x633055fae93fcc9200d0400220044040414628263d18a8200131d816e0fbc79a0225bd35492605a8081c86086d8d06099d2252c5d18d58e91064c28a275a380b15440fa068e44b314a5d0b6eed59d0880da86cb0b190e784aa06442b07898c8710284ae68a938f38590bc02c18a52018735187dc376ce818256e57a764916ac4ab941f6ef18b038d0b966a8d1062c5cfb7244d0bd02e570762697b618612334ec87ad5a79b2c4e8d31c74c5a1b40f5daf028403760f1c25121c710068960d54e58983c64a30788c3a5126d92f2e74e2032b560e46ade38381c805760d3962a5cc066889ab6167908a66097a7244d2bb12d4d0068607ae6ca159f5259c0c7a282b776a519e08e10ae78701183ae802b2e45a8b341c5065c8d02842d95b23e99eb86a65db94a60f375e6dd241e5cd896e84ebd3e010054898615161ddae309c1824ab520530e05265a81ca132f548b1278b3a10bc7310609610762062e2c6cf3c663c502562d90948d8b8572a11b00201d1f0e5579a40b182820ad917183c5186a6c3396238080 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_3 : linked b43 b3 0x1885b0204180000c182000410204001800004000 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_7 : linked b43 b7 0x1000810008080c307081c0800a1c3820a181060410286081c1820a10202061438502001820c0c186 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_11 : linked b43 b11 0x6a19486f402162712044020c1c1070010586042820802101010e2c180080448302004010008088041c28b021418a00082861414482060050b0024300 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_13 : linked b43 b13 0xb85e9cdb17e2cf35f24d89df667ad34fc76acbb30e001890a286061804104121430d06303081a104810e20484143460b0c0450300302821a005841004106122c386140c0081008604021818a100c20a0a04382002830d042020c1614481180c5070a1040c042c6810e2010a001458302341850c001090e2400b02341851a1c08b08003030e30584122068a14146820e2400b18080090c1c284040c0801618405 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_17 : linked b43 b17 0x7a4fc96c5a5899e9df4c31a3b7e3999972fb6bc97346f141448716301011c18488162818d1e00411142410618140040600085101c30208443081a1c189184008d0a3c18c0e443051c24683180410920302821c10500201c0880a445001c0c08b0a406021e1048b2014008041c7891a2038e060008f103819118188011e14390083848f0c0440f222400b04342050618888043480b0608084101c0050c2050302446041e00682003820b062808c142c784041c006 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_19 : linked b43 b19 0xafe739ff477ebd5a9f6f5581a6a5ffaefd9908ba7b67769bf7cedd7000c8041a303891e4450e1e086050c34808000448d0e04585003810824342051e1858c061c713140c1062010093001440010247041e1890b26283801044909083c08e0a0410c0c1c98b222450d10284840a480021a04382124c38f02286842020209001c890042c505264428814300042638109243018b2610288220008910280120c1c683021009216147071e0818a2028980201c0851220202222c7820c20483184090d14044100a486020e102821c282072220089001c0830a445061c24100 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_23 : linked b43 b23 0x5308015024d4200e0088014a8841282e1c002280c10f061450b182c5042418080042c7891e30a171248584003048300386122c20281123c2101c2c894261880a1e4c1871a400872e5848c2058a850420b05025c808163cb142404a0808006911e4cb951050b830a10502225039212386862a20b89141c40b :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_29 : linked b43 b29 0x155ec116821f4acd432d2402ef32c8f3489fc328c0e0816920f00140319836689842a041880a383111a64c012c14303083c410306c915101c481284458f102c38320004862610295303809a1834a802644a1c0e701041658c882a247121a7001a181011b242cb881218592262800e30346052e60a91243071c1618d1d101019618405120c68b913a14d8b300cc8a124460f04509802e60b063814e8900245152e1431a2074c8b0650d992008b13185c68f12345820840e872820d933274e10365c7942c48484143828b1210082106468602502870c74d0e383c2161820a0f0a4c88d346cb18204470a1e743923864b95 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_31 : linked b43 b31 0x7f826d5e15ae9aadf2ed84a75ca2d2ec94269c9105573817fae0cbdfd5e9573d20b8a72c2c60706205182608484343c50632348820e3071b02201941874199206850d1c700093c5820b2a2891e1c4099d2c0819b08506012c243052438783202038b180410f1a4c29c3c2451f0244205282c9181e6ca9f0e0820a2430b9a201808d3000282082811a104c2871e5809c3c24d813260e9320286090820a9f3e14e860808c97360cf1a183cb121070895024c50b300068e3e74106281070a382008b060078e2e300090c6c38d262c1950844005125cc9014341032a2cd8b3a7c400281c30d046450e3c6c60a2e3ce952c34082245030d241c1172878e161644d03144861120002970c08a98062498b203401d3c143940210b88 :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_37 : linked b43 b37 0xaaa6630c452fd0312a1e023f78ae956975230d1a0861d64d550234b187503a1032a84c108499c3c34a9f2890c0f3a450a01e4cf9b0888a871c5c91e10242112e8800c48151981a28e833e288112a19114480029e106c3903a141171264f04141879908809953878b8b48590941260383040478e464021c0c2ca230e84e20169111b3e4c71912106023000b03241d09434347080a4120906085073c35296046c885103021716703863448f1a0074699160490314244224444f8f1024f142084aa0369400b1c44690086520c0c28788127111b1a910153450e90267d298240428d1600402461caa04270c8a2680706025c60f3608086360060d3a6420b2c94787067c20c1068085268c4a5165888a02741892e3830b1a703a2 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_41 : linked b43 b41 0x7d02a12256724d5be803342ff0b82e804a358ca0c0540615d54af247acf330437684e27283664a0234252860e4000f167c2222c14592005ca9d18090841e24c814c88b0710143142a086040674a0406a40172460f87442c4a74a14d94442470f329c81f2c98f0f30241a918054124e1059a104c80d0e60502000c7a2327870c165139602084a20868f87202859b268108b289072814453194e7cb8e382c8184e6800c0a0c523040471a0c301a52480a8528100800e08681002899d18947920e2488806a1487260478b386420e3024b084a3c5862a88b9c24750114269280082ce032a690961824b9d1a20aa946984983e786a0426c91c36a0c822a04804424c60b38944962608e273a204860e040031a912054478311469481d08a4ba83670ca32648c2748286842ca0d29 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_47 : linked b43 b47 0xc5080c10a0c40a0a226a850a037c015455479302c5020450a0003bd8ac8c0e0040916b86950674d8a08281284a3418b0a2519b3e9d6812800b0544bc81e488529526044004048c9f36a86121cb4a814a517850e4c49e16081910a194962ea0a841a14d111848e01080d0a60e0950b141912f5cb13ab2c212a33448e053cb0ba718100a35264d884845480325d506289c28f506882230983082a6c00c1600122027c7aa1c2438a34746864e640183c4d228560c4090244c9c140839e28311ae3098021403c21d3ab168530bd4a85638304207d52e5e3421440684064899686204cb01385c70f42415a9222161f2e88220 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_53 : linked b43 b53 0x56c1542050aac2a3fa0280d9d203fa10e4109006513562801d004628890004a01200910064b1a150380070a94830587940ccd21e46a978d346c921387c8113ac53ae4a884ab245d0b4404cf1b46b4409523591b4c28b9d480511f229c42e4a00b941a581b2269952c3a307ad32ac10848b0d8c3434a9164c4c0908408926a1553258a521e4ac471c4ebca3312006823eb4f304e98d18548ca865231a182c3969b40245354888e14345d32f1648007205c6355c4d782066182d322473118b01a112c981b1651aad0a7541c6a8cc913a3c39616c109506ac6985e4c9a7305478032d08926408ea56a396904acd5b01a1092a52a1a9e4031731308958d68a130b22b40211c919b00a1938f2abc3a134314ab2e707a75c80ca26858300285840a3e8810e52793814c3d9152c640ae160981f5444b94509449546380ae646c628422070f60ccaa95880223546c2814a0ce88088c5a138808a81ab019d26cc0b10e68f8a688c78918d4729 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_59 : linked b43 b59 0xdaae6ed55a56e64a520fc96d1962f7a959cdb3146dd8bec865bc1949bab550b7a46ec865d79bb81a37287706a34b13ce2d68247ab93d600f1e314c9f2c5cd941a20811443098e3aa18125665a8272117b72c5c224129d085162969e1e389b164188157695c2e5c5cd9066e08aa0a00ab7389890e0e314941ab1aa406d87b13045a0956844041469c052c01433582d2942c15cb7268c492182c80d34992884eac8b23c6401d640050156257a21c3c6b9505492a0660e250e74a161a642a05225210388598f5459d8104ac18430445ae6004f070a8881118d908f32dc409287c9a63008b1a2c8012658cda1d0839c151624913527d88a505dd016c5caa01670535188d9996e1ca245c417860649a132cdca8900090865ee9b0f264572a141149c06b12994828cbb36a811018b0bab02e891c46d0a840a1c43700e5c23244c6b518ec88f382992d06058a70ea8317045c63b10259393039b35161051f60b920f4454031027821a4c258364e0970b186c924460c2950c38b9f685d01a264028d74a460f1cbc8885ad8b3158759814c1d00036ec93a2a8cfaf042c80d527440c2eb5a862c986843024894542018632e922e0ed07a56ee100e0e0cf8f4024d3a18d16ac1ca14930c49db328ac08036858031018f27282d50f5a709282e1d7a22ce0080 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l43_61 : linked b43 b61 0x6f98830d0730f5002b4e30d1afe65235b758657f2beb9a02e95d1447d201e8bce881ad574410261f2aa1c12a1e3a512963f08a4e85bd87fa0a66543dc574a91ea53cc5eb85049714521579d02196275ad9e0c20c80391a0c5bc609db833499db31c3c23132b143d6a7dd0d28041200448c211824525260d38808a5bb32ce46b2368000f7abdd0c2088a82327989b2c2572d1468e880a45a8124d928d04ed7b1545d23514b04092654f362274a220e4832936c012436991920c51a2516056291eacf9c724d71d4e6473b029cd135649b970e951307884c96083cc0c2a343286cd00ad42ed7a2227c99e042d4361cd103270ad500583cc84024c80f0ab0bae28714392c9d6b31a2d12648497a57a199111aa881656509b35e81d351025cbc2e8c00a38047064c7439440488b930552012ed8d04142d580788d43a041458724282a72c51b2d108c20656f14a1220d5096e70cbd2284f2068c4e33320dda30814d1b4895900183482e781953726359913010d972cc449f10b9d225800ab848b4c9a4271cb54cf4882263111f5441bb056e97030078312621591d28a86071a104a036d18b0784470f0a0debb5065d2326a598f2aed6030c5dc24006180b1c2152f0e7d19408dd29740253af22610b90474395704ca0e4499d0d2065a036c30d122044f8a3ce10b526c930b5238237566001c04d1a843e954b01a58a155c216981448f1a46e1d873a05983 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_3 : linked b47 b3 0x60c103020c0820404101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_7 : linked b47 b7 0x90f6f000081810a0400308041010e0430100180070014004 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_11 : linked b47 b11 0x2048804080c042850c00109081818916045051620207140c4861210002142c5040e2028b :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_13 : linked b47 b13 0x78399d7b487c6d9a4fd2eee21218607141418008301080628086082428c0208686080010a163418c081810d022058018345870214506102c10712301861a00107022440a1600487061408d1400287100818b08205091a14186080040b0214609 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_17 : linked b47 b17 0x8860531622c413162830cc09c900a28690182c78010404911e3810b060488e16207820a2860f201c50616147110044608162468e0240304042c78e1a2850e08403811a4448b0c446071a4050818404911a041801414790042868312380040e4450e16306910834586202418e :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_23 : linked b47 b23 0x3244198c2246528891143c18d280098412580970a3c302281c19422301081654188240090b0a04a89081c78b00184832c4c78216106080244290120871710382002e406852e50501 :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_37 : linked b47 b37 0x1201400420000420110110000121201400210120212e711213094ca41e7cf14405879b207109d247c9a34888d15207891b384c8954458a251e8048c327cf1b4238e0b06591a5406118f226cb143e7509c4878e8c084469f3c84d1b0690918108d1102844e204a1cc023c00aa21e74809164c2a434580a5307ca933268f2248391a136712932e80d0e2878924363caa21e8c39510907170a4cc12026d1164050e0d0864d171e08900 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_43 : linked b47 b43 0xf89e3c150070011aec141cdc041061112032e8712078e022103023110042261d5294638f052c853941888ba0487cd9c1c4d4a1546118c566521c247c29d3c691161c48c1634150a62aace250e6c6243a511aa1c8c5154084829349c6a8482c62b2258026266519a36391072880b26248461c2aacf1f3c8418d3a4c4850c44ca254a121b4a98a01441ca024e4d31a480cc0a2a2cf8f523551e361c4090858c853e901032854ea24060017241cb25564d50c5288e9b4e7029f28a0d245049220284cb85547cd9a0e8c72144552ab289541e3270d16465c81124a460f10250811c6939d088012b0c2109724611161440e25 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_59 : linked b47 b59 0xd2c699065056204a4e0a303aec288041389d4041687a40889501c2831541312321408a001880c9a6c397351259c084cb19a10c6c8a43eed38f24214385ea509c2cc882c2e600b55481d8a6e7462b6825ba12e3121926994ba36bc5b6347d5a52855112246dd294265b1f70799274a547b9281ce8a0c1152f40397263ccc2b1004969770d878c481d29c30e9da376c85076a5d42f1290d186c11b9e0c0d38268cdca318701306e946853c9da263654b2b76a08ac62111a2423d30360bd98d486c89264e513528b081a0cc4e38163cdb4725d68d58e11814a114965cbd8aa38ac4bb26d01031e01baa74c131212a0b2f46d999d32d559872ad68732306852c9482e607d1a6400dd382889918542452d44c02a96ab88977681b213a788025654c27 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l47_61 : linked b47 b61 0x44002711a232000a8dd8cec869c20e618cc0ea48852a40e155000094100ad08e0e9000a0210005728ddba48506124ad160d16457b760a812e263851e3a6cba34ae8eb7263c8b6284829e7ac433536b0210567d82a76d96804431190165089c1ae89a55c6d7a062119a4307d9a70ead5251ca4e354ce122242bc51f32f0931127963070d5b9e345029218b99041c4c6836cb5d294abdd87589c3b96c857264415ba7524dd9c482419d2eb16b53480d9e6a1de0a62756af3ef5833186ca0072692ae40a1d9856893ba3018f1b68b083508e11ab54f0b22427591a62b4b9f62b0ca4703c98e22109376ca0fa546cd7891a156a24278d016ebd81016e879246ec69422e1b293ed530462f1716625c08966b9b38544583c646da206eed596343d21f52e5d82408d48b3cf581d72a198d48593ac30e16ba42a970a :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_7 : linked b53 b7 0x40c1060e103050c14103061c3820e102060a101850c1c2030a082060a08187 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_11 : linked b53 b11 0x18a122c488081838a0e145830c20584141c4050e1048510205871010286141c186142418b080c3830e241851020186 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_17 : linked b53 b17 0xce41172ecf514e6941abec2131c25838e82330a2c38d0a042081e2c5080c1c511203460b222c30d02240050e30006024069108081881c1820a16146030e0879108007100a2c6080244804123c5841c18802143470714401880c241051e2840308248111a1050c0e2c711002c3070a4078a22388041c28391120468b1a1088606388091a0048b200818c0e1c40e183c1031a2c509043888f0c0008f1a1430c1c28001 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_23 : linked b53 b23 0x4000004000008000100020000402a2c3901a182881e1ca0d2a588941a304922644a8a1a1890a2e3838e26448082c48a8b0e404842838b172c18793183890a2e3880c1630a8f022030f14504802e2c18822488131208b8b101c80a22303120e307962c4c39214246142c2880d :=
  linked_of_fast b23o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_29 : linked b53 b29 0x51cf00924263cda9d40244434dec3d8744ab00631000e0300c004b30687151a5c308324899c1638a0424301082214b1718445843274a8e344c81212609911c34b081840d99204cd842c14c9c1a5ca9d1a4059a36147933054a0e381c281145048e34644110260e1128143042c645971254a191e403121c74b0d101cb8b144018c0a3cb152e3018436187881270d15187448020143143470788121058f285c28a224869812305880c1c89c266c79d00609942010e06040c60b101888b2e28c8f040c69d1a38117361060628240011e7029508444872648001 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_37 : linked b53 b37 0x29b8809a819b8642d0e52517870e1a61b4200344b5170022b1004d0144d00472c3910b0c4c4111e34a92365cd13408838612211803e08a840874a99166c5084460d134841016121d1863c74a0d323cb9c0878517381d2893a7d21142607a03438587283528a228881e2214a8f3c0d0981840419488c59f1a903180a243932c840940c7048442484101c90d99467ca851e490992e786013668210183450b0e7c49b26481a04a5459a1a10a024670f8a42209800c3019e4a1108d2a205944048aa12c1c084143c28828604a0401c7232e7c6223a6c103307111e406c0103a94b1f040cb890a3889c3a90a1a1a4c92200047250458a133890799222c001 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_41 : linked b53 b41 0x2306421a50bf06806083055221000e9b8d8444529484a15200266e145f3809b560cc8a04234497520ce9836a118c3840da34094326002409d2c88287084110540a4a80364509e3e08ba4309949f4250da31638c81501d40b026d30a3c7c9902e1d3a948550973e4d4234025208523090314583a81c6120c2200d2344502842628a0c3c641a846383914e68a2604a0e860894f173e00d91428c407266948d1808f162a19225241c091305420d48a441c2c30f2044082974c75203164030c349508b2434898043ca9c48004260600f0f262451f329ca23400410e024501a48547990a18b8206388261060787423451a40741034e447a32450f1606982863620e80022860d3e387a02698b103878001 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_43 : linked b53 b43 0x2810302003444a4a063151e4020f00144600ba186a888168a032450c0411a8d2420333142c426270235a2a293a4a2cc84401c12806211963a68c13560108a3c19098549c21f4c512a82a48d8d347549618a07aa1a744a52044a1f30905a2025c71e2a5c50b22047930a686984ca501646701a10878d9f44a5227240140a1c54c901634a024c8041b3a5d39548a8106022490c08888142a50c0652a91a4142c01d4c413a84268f89545d399186d48f4068f242a84e982c0411f32150812c9d58434983115220f0338243a54280014065d498328939b3874b021e115914c712a42880b294e04c1d4614315508852b1e94f222680ca310a4a0b30715974e84ea43ca91263400aa8125c5963e6cea54280c8e389421446ad2293c54d200088c912e9940742a15243c64ba5381809434291a600804832e7cf0f20883243664b043a34c0834ad3a03250080048909b2e54e265094f2a2c3c890569922210a45a71a7d28f340cb230ca0c15 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_47 : linked b53 b47 0x8508210c01824050092094288020a810500659001822008c2281010624f2c1c149af5c3d2814c9caa0324511a040d60f4298b1d121092b1a0cf885c7438044854060471693548c5192c74320164c00e041d1814c907054a4559544bce294a1430d4238a10067ca98185069e1658e241e6d5a114a4225382c4184cac89b269cb9f3274001502452a1e99692526939b501ce0c1480b2c28bd111047c82e326cbaa462c92d2eb839e126122352bc6902a352813a6461a1c5842226b909752a820556793a83a4d40c1e10886369579a56847005450a90467cf08 :=
  linked_of_fast b47o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_59 : linked b53 b59 0xd6830f143128941f29411426b22244574106ae46100e00695ec607011c1c12d2ca3500b083828c996c942c38492862a28ce012c104c024915af3a14c022ce5d036e7d8a31270219643d4260acdb9d00c9d8a4221d364040c8e58a8ba568e4f933e18e2c3ab8bb020895925430b386a54caf14c5421222432d343110f507db8a6a0ce3b6c593215c81824323d1aa645dda404c4d1d30cc3ae72e090518416b6185539734b4a1b127c3aa56b86a56ea1a124cd8f192aecb926850da9046833160d99330835d07563d2233ca998c00ad09c687539402b4c3a0aa43ac4cb85932868b114e115386ec44975eec79c1aa4e9e4a9169b564508a3e14b030c813397450e9e763c92c20ccc9838c0dac6281d29760142366883016c25baa040c40e740959c166d735720022426cd33440c590d5258d0e7094a155a299b45c20ca2024960e48c0faf30805a96abdd1e16dc3381aa07a926913814645a20326842c28b5317749d99806a9a384a1412908bc5071e24ea214788a95068a8c4cdc490365c6b940095b86a196345019d38381db0344cc10558817b5245862320358a760348855cd8aaf3eb4b0a64302214ab0a0968ed4a0 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l53_61 : linked b53 b61 0x26c8ba0a3e0166a09434bca000240024000108002778151db88b28080385c14bb12c30a94c1409dfac4180d38542e43000402b508cc0115d05433ec1517586910b76f16942010e960ed8c2b389d1b562e982e48e42b86ac50a75809a0b18bd01a6ea8a9c0039b036e28b1a46147aa729159166494096ab8b9f527983678c4db30e5cfab3a3073226896396a6053a48bca1a4ab9da0421cb0a6e3973c5435a2752cc92d44c449e603162f4ae1d0a306d7b120a59aa1a990b84074b1e129088b5ce51bb0c54b1730e8ea17a6d98854a012c5a391994adcf0b6cd52af628c62d7ae530f20ecf1502ade22600102452e05863c5dc09767501f0a4cd1b1ef42180e954b642893ac5adc331609482250d999546917807a2038a1264eab6ee0f8c04853ad547d91b50b9c85600c43a582d2a31c8061934d513a72d949c56d1c0010f1a8b18ecd8f40b58ac6e041101ee11a720c98285c54c8578acfa16e74f031c6c33a48cc0ab6c7d9a7769168f202131e42d528e781433d3674caf5828f080ad13aa46199374a698187459c102a7410348bd2b72aecb9a5ec94b402a9cba106c38b12b5ab6040c7ae1c297b50e8d2b378d841938b54983e3cab14c88dba00058242c5c62034ddd2270714955ed84095c8c1a60aec001 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_11 : linked b59 b11 0x1b019421487822248b120c2030c14500020420a040c40b141c00b04041091628403021c30902203051404306120848708085890014105042c2801604106080008008284070010280 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_13 : linked b59 b13 0xe7bbdd5374a8a826dcf79fb96330763c84f8b3063617e0cc06203861a2c2090a105810e305080a2c38308041091608500101c185182420a101c58d0a2840116106070210406003038306045000e24304062c68612104071a1c60910285840c0410c082840300105020e3448c0c20480182c68a1200185160438d0034382182420a043058514344880008205161850704340080218584141c603001430904341810a1c20c0c1c0021a10405022420d0a30106102460b082838d0228683122060b :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_17 : linked b59 b17 0x8f1db0eede96eff32a61eb1cddd2db4ba3d1b611abb55c19628acf0c1420b0e341801e282080e1810c1c04501000880d0a1c3101c3c604120c00d0a0c3111008690161430420006030e44002062c8860e384061a20205024018a2210388041880f0240381101488a00385900c204821e307050c0c4871c1000a0a1c8041c247860214391142478d00304810e203021634204221840d0e0c48c000c510041c20d103c60d221010e120428c0c3c59006284840a38388022c191222c0820038286083038f10285892204682003820b062808c142c784041c006 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_19 : linked b59 b19 0x8c87d074d7beffe631f473de738fb98fbaeeeff455a739dddb9eea55f808e212270e2c104221800902344100600505161c7080410887002420e0c0c78c1048383141088e1814113142c48f221c30d064098910005100e1810c0a387910630302002028e082c6041a143080604112120818f0e1000d021488d040c310161470c0248890001858210249851a4c50f0c48085102410416408930e1070812046090e109051a005831c4038a1214201184c19210284110a1068e044858f12285860e089830a407871c4448f04184012648683084c381203c291101c184141878812405931a1c9090c04582061460e143448c0c2011220108831e10906184c40e003c80226146871248600 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_29 : linked b59 b29 0x862140c9c313708c00018720cd58135002a104381480104d8ed9824ada836ccb0aac530b0c086160254689145cd87280c213002cd19302839c1c500122a34e161e4c089326820c302c917284469d1a20b150048d9d160418a0c44913023c419007450204648171868e93062c88d1e287071058c192044a8c3a0c2051e546910e0011234089980a48c9d021c4830c60d0c204c417383ce921c6881c06604091404a023a6408e046039500281932c382053670a0d2474b911c048052c2cb9b1800383060090a2a6481b02341072440c19380c68c0c08b930c6ca9d2c70a09264860f22507852e2c7183464d96201489b0e5451a325070f365ce931c50a8138342002270790186c4093068b153400b180440d8e0e1850426046960608d00201c70a :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_31 : linked b59 b31 0x251c289501b0622249508620bc025fc37c16e9273253d0e33cce8c02a39441885c843044b214810ef1e82220d9a142c19e3a64b860e50d101024e8c02089980e64b1e0e7429302606971654911123cb8b322401a220830f284819d1e6c8150e5020e0074f9e3230485284420f245859e381cf8a2454318201088b1c20f1400044062c38a0d063079e0e68a9c3a7ce08365470d04180182604f1c347478d262018e2c48b85204461d32003123834707262831a307cb8a2a10d8f24140031058f173618a91004c28e1e6420f2820a890a68117307819f1c542801a481101824c9c2258a001c3cc121258d073640e852c00d90325ca040218e9f0a3071318545183214f100218d09082c78022581073e70b9b2820e88246418c084cf87123cd8e127801c1a4c81a066c2972c2cf90265840a366038d021471c3050a96021848b204499b245ca970c5039c3e20e92204c49e :=
  linked_of_fast b31o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_41 : linked b59 b41 0x22940805023896a04020dc140190940f2320262280748440d20090e10048d000cb81862480164c4430345032a0265821e2e7490f00043860a54a19363c81a22602030430a150a182a6202cc230e2140e26453a924754874064fa20808b8c226cc054674e272c249a61e812923c6cf8f0620c2700086905280e9312686131c910090c7442930a0c9e38845172a3449d448c1910a4c9260070502024c78e507530b2c40c18348059038913a61e88ba132453a11a44a800640e1b50a5009021ca90063121f30691142c2c50e203c88b30893194868e212e9d001287411f3c705174ea45835099087268ca0118752962a3441a12809924a3c49d3c591a73898f9b226d126004032310502273e5452524110a84c4061b001c9863c5cf8c425c901528cc254820a0012405251634a1f360521e32803180a0921d2e80f252a382141a710a832901873684fa2268c10b1c54b115064f1234a4a15088d2a44468f292444c965054a0448891a5 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_43 : linked b59 b43 0xdf7114e9ce7052e3d8a539c5cbf12274e68ba515b65b93a6a0df156a865dbd1cc843aa3e8eb4cbec4e16a45a7e4f3b21528f39b770a1d489cb1cd2cb2648d8108947980c9c515182072840441a626481151a1500732251863c2d38f02608173615106322c1291c2451a2c4091f4a34e2a24845273040f00347c0a62c54a230e24885204cd251e60a0342446a6182cb842aa1201249940432384202e7831f182c283524400a188c11e06911135620d0a08a0e871e4551c1810b0f2080413465010d547d0925224da62e4c79d081558c2024c8d0ea0aa61694002240c4200814ba616651214e188143c24b01065840c241519448813841ea51024c34fa824a4e8b226440c06a85170e6070f4a01381544d28530acb171650111321870f24740284840c173a1859a142069b184d0960a555993a4c11e4e393070c0148d50242900870c0124705131ea04870ca4f243e9d30418840193494100361c48154846a41c60fab4044610284c08e4090ba13644125069c02230ac48c343d5280e581103864e914498708261109e161451d5670414264520d2a0c91b0c851973c884154e1cb2b3e245111c8c09c00502830c894922e684871a2ce0a48381aa32a0a255064c29080c107445938a202c71a3a90080309d1072e14aa30c20d201898d8f1c34080 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_53 : linked b59 b53 0x8590a4894521429648e5144044823cd2a210b4a0d41818a3b4328057846800434f486815344d020aa9429086bca336444530ec7236301c00908423461b02b0eb34e787866888db1064460b508cf0e420891834bc4906ac8f85686c4b1168581e1ca16005a08d2e5e5ce010e2020236587b01c8918b561daa12cc4e8428a091040158134ea4127522479c0ed400c34bc1b224c46a634484215210db2263d9b05830a8050088116a0942464753813255a2030384131288120003c7346a2949860048993cccb865ccd21b58794a30a2821c30d591f24a589e5c2802d10c8b914a0500d064019b182d118482089c40b5aab263c20d448d0153aad286686d9100e157925258a0d161cf1260599822ad41aa0218e115e546a7022101c1cac5a148a42913e2518634917ad42c0e2a207420a6a5d11e029189b4e64189149979f5a8c59d22a50170a0da16008510a16519093a2062f0c0112b048090c4a25723549c095082d62d30ac30006994b04634e1a167d38c304c3a60684ca266047ab3a546b5108c01d54708241e5179e1c08c250a201ad30bda254ea8d8634848220e28cad4c55887644999e38118200a28aad5c60a27 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l59_61 : linked b59 b61 0x311582a1008a21509022c018a539c5989d8adf48210bba07e8c1557d0225c4255a82d075446bca20d7e01e3a0c42009a0b0218528f392f0080022a5ad1ac8224573342415c2544a1b908a00aa01d5615eac263c8b510c450354cdc2748c13221ae9a23207553c36c96a22abc98128b02b53a3d4116284c381ccce25084010c22d50242a61cab7458d265eb80a776656170ee08a04cbd9950cddd0e34f58a206a508d3cd07a870b062a5ccce9a6e201992a51ab050908aa18947a736c8fa1083579c68e022516ccd920cc042e127d5a420a148d443101a78c9d0376bc406728570a70a438e004c592406cb356224c190aa092b0455b0944f181f4e8c8310290bad404c3bb7a7908e365521418b4d04465ddb43849aba3275ca9542de2216151bd10980ad4834a9336759b652edc062450f2b34812bd26e8f8838a8633029883b4288e8e04dd71b64102a81880a126c214aa485969100c1db86468f0e3a9dba6367d3b91a086035ad19201c84bba624db842c9141c22e082e56cd50368d8f1d008978e64e519150a45954c49da452b57266ac0d106e1cfa208089bd1635c8f3655b3266f092f58d8890606c5b90e700095679e14409130126d5eb430641371a04da570b101d2a1d085687861f149d81728ace1a567ca2c5ef4ca80a4040154e591d744d4b61689ab13ed18bc5298aae462ce064a3ceb754493b034019851aa0da51c0d62d6ec0027125d0bc3c187847a295082cb9c913c3ce0b3e21abc48ccc3106acb060051b0a728c6a15a256b644f02234a0841952319330a7161a4e79a3b28f4e8f26395295e00e1568c092d04d5c1044e8d11082103172b192b46b8938323c30a4e61aa87a852847699e056035694 :=
  linked_of_fast b61o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_3 : linked b61 b3 0x800400082060400304041830208102060c10002040810408183 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_7 : linked b61 b7 0x68327266117260804003001010102001860a1c28708082010008007061818100183010e0408000140070a0420200182810604002 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_11 : linked b61 b11 0x5a0c015d00002a6080406141c2841418187141830416180891410004022828b00040081008080041c1090c0c002000c084101448b061448a16204890e2c087040828b061028b121c2830818508 :=
  linked_of_fast b11o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_13 : linked b61 b13 0x79fffa69c5c78c1ee94bf9dfb6a3f90b059b89d46f09cc5678a714182810e2c60d0c242031634388041c68008286090c34583101c4840e20484143460b16004011a082061418402021018c0a0038c0624506002c28d022418702302020e1418d0624105021038b001c4830228206062c1080e14500040038610146840a10100141c586021c605082c40a0428200123038d0e30584122068a0220505181c584061828d12282080c00601082018712101061a1408c001068c060858a16206060608487122838210340800a245881810080 :=
  linked_of_fast b13o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_17 : linked b61 b17 0xc6c29e1ddfa62a4ffae28ef44253f72d657688c27250f45970d341aa8dc4100214607163c7060a4460220285841c04187163c2101a2c28d1c083090e4061116287101e2468606206100e0410d04045040a40407122c10e0600287181020b060040612442820a18484003c3911404307082440f062438800103100430785021c8801c1818c0e181801c1040f021c30f041460d083c8080e00504222c30106345111c3020b144078d123888c1a3840a001888712201910a3c60d0c28307062c20c02242811a005021e104060824010160c10a1e2478d22201821c18882121050b18040101c304851a1c080 :=
  linked_of_fast b17o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_19 : linked b61 b19 0xa7ef0618a2ff7f7a5728f566d719bbd27fe960dda8bbebb911b6f558e751e7a7217f82d420e0230688121838b22344071c485050c104901014100201c686084499124282831208708261c80c1620309040c7922200882024818f0a2038a022048b220018420282801e042820e4c68610280800c344040a3858a122060f002c6920a1898a003450f040c58c2444392204c1891e305800804106181048e0e4c5000204586223050e083c48d0a0488c102c18f1c2880502244030808991203470220201890e34004244c287181878b061068e2414384224c086123810b0814103222880f1038706164c790021c6000410112064060a0e24001043029206004910e3478f0834113102c30a24148000a0870f1218987184c20b020c410241c609 :=
  linked_of_fast b19o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_29 : linked b61 b29 0x2b84eaa8591413aa2c6a3cc78188129d1706d5478c85d33535810a270380161ec40864ae71c00330288820e34e862a58785365cb0e1a18184247041a00184983a6429a1c50796266c492282829d1e54c0b143828b12100821064686184c68434008883a50c06125c5833464794105881b142ce043a5c8081e60919125859138300951c6029a182471d2a4000a1e0c9881a10500325ca9804507052064a02161c90e1a148812658a0f1a14302361090c021cd15383478312403132c5c1911404c93083458e344cc0138188040a58e9716481080858d95226880c102c3832000486261029516306883048e8736248991e28d920e100132220c9a0e549990c6c11c202000c2e4838e121431c3a5489b0e3429a3a58a8c0608317363071716044920608c1010485192650b1a08700802024c0b2874e033638080 :=
  linked_of_fast b29o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_37 : linked b61 b37 0x9c180330f9458c0805e07e27108b21108220a17044870dbe2190c3931c88c110db72e030dd602d048ebcc13e297123039302948240a845a2305c8890a9109c44305251e50c9f405d21e1e40d02280c50d2a6c1221c0c90f487099f081909d0e4878a082ce06426d0232c4c50e3e3491004011a2021c1862210f091458a8304303052e48d8a1c301a03410106121529042003011e14b8b10948981430d03327491018507111e01009321c7210044d173e48624200829d30808174638099282cf020068c0226703073a6408a06348833a412961c7ce0110842973a88b131c0cb9902946110854e062a146162e6c5a2204cf204680f003604a0f22650a40c1d1151028f241a18c094a7ca1a367cc223a4c0013878a8e1028c8c066c695167c296244449c464c1113a608151a5cc800a6d1800220e8a48143142c6458c103421c3e5c9141e00182208c6253a84d0d407870b060920430789a010082220e44c9a0200a1d463c7090a54b073620080 :=
  linked_of_fast b37o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_41 : linked b61 b41 0x345990a420eb8f8523a0c0000c7324308000283e458a2241d7c25325815820cb5c001103414f2c6826ab5a1d4c33027c9cd04187d191021cc25143939d3c80d012210c802a1828d0e381921c7800614985a21e1ce10183418e020840a446828b46900183830b1a069cd9250907a144800073c210184294b0e526c99c4c5d422488548f0c6481114714123650f922870b8644a4f8a22590a43640e853c48f8f46a138d52550992e08c0742750010c94b17147c0102a58c17068490c0e408a81c2008320153133e0061a446c11d1a84422506931f1c4cc174ea52a03650e17480948f0a30c282a0c00d1e003284e8ca9b261d482145008208509163c981860a28099182048d4a80885100860f4e2809d0ea4ba33258e1a027c7a518453022c34325063840048251a70e089834830f0442583a226348111070c810e7cd1b284ce8c3c381a910a02a14a54d994e7869a2e74fa34e002862a905a54068d83049899d1e50419524520b18981822434494448c1053818b262e80c010078923503c7102a1c4a03228080 :=
  linked_of_fast b41o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_43 : linked b61 b43 0x54c1ae10e81eeed8a31b8c9d984bcae21cc8469583fe20ac817fa88c45b60cb736d9d0fecb0d280cc1e4dda86203c41b4be07c499cdc994cb71d5d096690f5c154a344240a104860eacb1320993a81c5d12346940012e74f28041120a36510965434189347840b489d129061810156355093e550a84cad4a3309032a20842112a29022162441a2a605903898b9904113813aacf0906a06a31c40212144c6982a3c4a43404b9128ac325429830e4041185105048b4e446004408f041c655163a4c0245228d0850101860a0410d2e5089a1260205002879b065460d0e8528b24946264e6101e52a07a4044071b0c50a88504cb061214c112a78d00400cea94e1ce263c4c30f0628b0746842954e6129d2e6500d061c8a10288b26127c58824093a0261879e1a74b9914811263e5149218a071e00192905220e8032149874a3d31a2a08bab5084f033c6cb1c428c11448200255298c8a022c8114a8852b107c09c228069a3058e90083ca194e80c103ea40a522642262ea940a062c41b3e5c58404804953444e8f2c9ce0336506a210792072e0c9183298691163078e2c7cd1b246511820540293a3922718444a01e95517501d10c16646901e04e0024a4b1d4808508000c5051c641152c88d9822a822642309282e043a2303d082284541c52ac80524353932001194382538b2e1410a501d02418689990298c933e7550318207140c9c5213424c12 :=
  linked_of_fast b43o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_53 : linked b61 b53 0x111da0020582d6615200c6862074422418882b0f81251021984350cb8022117c180164b001990788701a201c16258415b0a08b8ec83160ce0132b4e711145a745ac262029e06298310858d121cd0789105889552617ab06940b1487870922345a266d0d2154a51832e006b1663c624166c72e38513a004c9580282d69764744024a199ab0268203001ca2f1ab079e2c750353eb4c234aa122a3cc86175e3cfa14c50e954064b345c6c72c5444fa228c8e3324d58154c58c2544b4c8924597231c4cdb04c70a212e69196584c630362870654080840aad42e3e519093234b8a5a992880611a060aa470018c8e9f20954210e5c28358502241254e125ca1493225d1a23a9d5a554b04901a551a6660960a1619716547d3873a414191eb438822c40062e50c0a4a4c4a71a3da1a5ad460b2e7922206cc0aa1a6d891563cd3418217926a94b023a05824548d71620c4a8b0021a0304282811cb862b2224a2062210b3386120200c0a923e8cc2e161178850803810a5d9334c2ca91263ccaa60583ae0a0423534409a940bc60d62792ae60a16b24ea8c976018b1e50a4ea246ac5990ebc18228412805a98e320e48daa0a409a00609a155898eb564492082e8d7904429706020100642c15194a10a8a3c08e1f34b4080 :=
  linked_of_fast b53o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l61_59 : linked b61 b59 0x4eb00880ba528f8c425a19092207c2a0c29a8941313f27ad02a61594484ca701c092a186b458100f0a58a109134014ed4232b118ec0d29822f0480254458c2c759542bd24274809c5291c02f41153a7858158b5403326120d4e2559108c5c1f64a832022e4b2c5ec500330a4f2570d8e2a08e909d02b83993490898408568f4e54c8354cd2b6088958e74a5dae368c71c6cb8aac2011a9e6ed16a434bdc8718819bb22e0b28421198f6c9458328c558a1220d2c6800c0510c149328ddcab068978c142cc1702ed9281e6c39f2e45b00202cb1342157a424893ad748c7303498f146aa8eab22c898c1ee4090049403144c1b345e2c6892a58b98046d31e10113a250e0c8f3e01b0e664d8064228b862c04f086880d9f568c23748ec6a87249c032a4cea54c0972262cc2a95e591904e51b09008492a1a6d82b6880b2d025cc105c84d3b645078b32297873c2d92b4e1d62d5c184232ce048d24390bb02e419a5acc5b5569581c06257934808a1124306b2348d4b674a0f09181c4396aec2862ae07193e94c2a1e296266455a33588cbb13ae132a38c1aaf02a5b87206c1a4327d4272288a9336d1d354c9039c668d61220ed5b75e55d0b6a98ba9206cebb1a2038640b4012187d18230848b820109836e99028329582e12a9a293ec9d2b60c569d469041a50a463b2a645227204e0720bca341c45b86747588c0ad8b98080963800d4da7449879c389471e64498a07255a803a0420570ec4094e9850c6e153a44098a9f3429db958b589050495070038db23ee08b64a18e88440972d743953008dcb1e626998304b888f1a7d1036cd141d08ad929006499a5a710b95e698ae0a9cab028d499c3cdd4333a98f8b205dd07 :=
  linked_of_fast b59o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l73_3 : linked b73 b3 0x4000800c0020604082040c08206041020600181020c082 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l73_7 : linked b73 b7 0x4000808001001860200104080838208081860c082030a102870a0c287061430704180800e1430306101070e18205 :=
  linked_of_fast b7o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l109_3 : linked b109 b3 0x4080000830404082020c1010604103060418002041010404002040c101040c1830408183 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxHeartbeats 20000000 in
theorem l127_3 : linked b127 b3 0x80000000008018202080010204103020808306081030204103060808104081830204181040c183040c08104080030608101 :=
  linked_of_fast b3o (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v11_3 : Blocks (11,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b11o b3o l11_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_3 : Blocks (13,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b13o b3o l13_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_3 : Blocks (17,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b17o b3o l17_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_3 : Blocks (19,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b19o b3o l19_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v23_3 : Blocks (23,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b23o b3o l23_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_3 : Blocks (29,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b29o b3o l29_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_3 : Blocks (37,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b37o b3o l37_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_3 : Blocks (41,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b41o b3o l41_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_3 : Blocks (47,3,3) :=
  pair_test (c:=false) (C:=⟨1,
   [0x1],
   [], 0, 0x0⟩)
    b47o b3o l47_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_3 : Blocks (61,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b61o b3o l61_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v73_3 : Blocks (73,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b73o b3o l73_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v109_3 : Blocks (109,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b109o b3o l109_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v127_3 : Blocks (127,3,3) :=
  pair_test (c:=false) (C:=⟨5,
   [0x10],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b127o b3o l127_3 s3o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v11_7 : Blocks (11,7,7) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3],
   [], 0, 0x0⟩)
    b11o b7o l11_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_7 : Blocks (17,7,7) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3],
   [], 0, 0x0⟩)
    b17o b7o l17_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v23_7 : Blocks (23,7,7) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3],
   [], 0, 0x0⟩)
    b23o b7o l23_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_7 : Blocks (29,7,7) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3],
   [], 0, 0x0⟩)
    b29o b7o l29_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_7 : Blocks (31,7,7) :=
  pair_test (c:=false) (C:=⟨5,
   [0x210],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b31o b7o l31_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_7 : Blocks (37,7,7) :=
  pair_test (c:=false) (C:=⟨5,
   [0x210],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b37o b7o l37_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_7 : Blocks (43,7,7) :=
  pair_test (c:=false) (C:=⟨5,
   [0x210],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b43o b7o l43_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_7 : Blocks (53,7,7) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3],
   [], 0, 0x0⟩)
    b53o b7o l53_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v73_7 : Blocks (73,7,7) :=
  pair_test (c:=false) (C:=⟨5,
   [0x210],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b73o b7o l73_7 s7o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_11 : Blocks (13,11,11) :=
  pair_test (c:=true) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b13o b11o l13_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_11 : Blocks (17,11,11) :=
  pair_test (c:=true) (C:=⟨5,
   [0x4234],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b17o b11o l17_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v11_19 : Blocks (11,19,19) :=
  pair_test (c:=false) (C:=⟨5,
   [0x5a90a06300c719],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,⟨⟨-1,3,3⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b11o b19o l11_19 s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v23_11 : Blocks (23,11,11) :=
  pair_test (c:=true) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b23o b11o l23_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_11 : Blocks (29,11,11) :=
  pair_test (c:=true) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b29o b11o l29_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_11 : Blocks (31,11,11) :=
  pair_test (c:=true) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b31o b11o l31_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_11 : Blocks (37,11,11) :=
  pair_test (c:=false) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b37o b11o l37_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_11 : Blocks (41,11,11) :=
  pair_test (c:=true) (C:=⟨5,
   [0x4234],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b41o b11o l41_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_11 : Blocks (43,11,11) :=
  pair_test (c:=true) (C:=⟨5,
   [0x4234],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b43o b11o l43_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_11 : Blocks (47,11,11) :=
  pair_test (c:=true) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b47o b11o l47_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_11 : Blocks (53,11,11) :=
  pair_test (c:=false) (C:=⟨1,
   [0x7],
   [], 0, 0x0⟩)
    b53o b11o l53_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_11 : Blocks (59,11,11) :=
  pair_test (c:=true) (C:=⟨5,
   [0x4234],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b59o b11o l59_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_11 : Blocks (61,11,11) :=
  pair_test (c:=true) (C:=⟨5,
   [0x4e50],
   [⟨⟨-1,3,3⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b61o b11o l61_11 s11o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_23 : Blocks (13,23,23) :=
  pair_test (c:=false) (C:=⟨5,
   [0x21394272],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b13o b23o l13_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_23 : Blocks (17,23,23) :=
  pair_test (c:=true) (C:=⟨5,
   [0x6b21886c10d2010e377],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-1,2,4⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b17o b23o l17_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_17 : Blocks (47,17,17) :=
  pair_test (c:=true) (C:=⟨5,
   [0x86010843eb074108421b84210843c084210863f08434],
   [⟨⟨-17,-17,83⟩,⟨0,39,8⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨43,53,53⟩,⟨-16,13,0⟩⟩], 0, 0x0⟩)
    b47o b17o l47_17 s17o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_23 : Blocks (19,23,23) :=
  pair_test (c:=true) (C:=⟨6,
   [0x207d644170165440161e85d],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,2,4⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b19o b23o l19_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_23 : Blocks (29,23,23) :=
  pair_test (c:=true) (C:=⟨5,
   [0x43688421cd201c0421],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b29o b23o l29_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_23 : Blocks (37,23,23) :=
  pair_test (c:=true) (C:=⟨6,
   [0x125415dc45d05a5a00544d0],
   [⟨⟨-31,9,39⟩,⟨2,7,0⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨21,21,41⟩,⟨0,2,-1⟩⟩], 0, 0x0⟩)
    b37o b23o l37_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_23 : Blocks (41,23,23) :=
  pair_test (c:=false) (C:=⟨5,
   [0x211a4690],
   [⟨⟨-1,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b41o b23o l41_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_23 : Blocks (43,23,23) :=
  pair_test (c:=true) (C:=⟨6,
   [0x15456741481660701610513],
   [⟨⟨-109,-49,311⟩,⟨-9,20,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨101,101,301⟩,⟨0,-149,50⟩⟩], 0, 0x0⟩)
    b43o b23o l43_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_23 : Blocks (47,23,23) :=
  pair_test (c:=true) (C:=⟨5,
   [0x43688421cd201c0421],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b47o b23o l47_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_23 : Blocks (53,23,23) :=
  pair_test (c:=false) (C:=⟨1,
   [0x3f],
   [], 0, 0x0⟩)
    b53o b23o l53_23 s23o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v23_59 : Blocks (23,59,59) :=
  pair_test (c:=false) (C:=⟨6,
   [0x5da04151604159105a7415e004104104141c],
   [⟨⟨-7,-7,43⟩,⟨0,6,1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨17,17,37⟩,⟨0,-13,6⟩⟩], 0, 0x0⟩)
    b23o b59o l23_59 s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v23_61 : Blocks (23,61,61) :=
  pair_test (c:=true) (C:=⟨5,
   [0x84211044108421084210882108421804210842108421084210842108438084210842108421084210843908421084410842108421084210842108421084210842108421088210842108421084210842108421084210842108421084210842108421084210842108421104410d82108421084210842108421084210842108421084340842114c2208421084210842108441904210842108421084210842108421,
    0x1a842108421084210842108421084210842110441084210884108421086211044110421084211042108421],
   [⟨⟨-17,3,33⟩,⟨1,6,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b23o b61o l23_61 s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_47 : Blocks (29,47,47) :=
  pair_test (c:=true) (C:=⟨5,
   [0x390f82108421084210843fc0421084210f021086210842108436084210843008421084210d02108421],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-3,7,7⟩,⟨2,1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b29o b47o l29_47 s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_31 : Blocks (41,31,31) :=
  pair_test (c:=true) (C:=⟨5,
   [0x421084210884108441084210882108421084210842208851ac82118441088210cc21084410d02108421104410844108422084210842208601],
   [⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b41o b31o l41_31 s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_47 : Blocks (31,47,47) :=
  pair_test (c:=false) (C:=⟨5,
   [0x94e01904219c021],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b31o b47o l31_47 s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_37 : Blocks (47,37,37) :=
  pair_test (c:=false) (C:=⟨5,
   [0x23a80614a06f1d5af6],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨1,1,6⟩,⟨0,1,0⟩⟩], 0, 0x0⟩)
    b47o b37o l47_37 s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_47 : Blocks (41,47,47) :=
  pair_test (c:=true) (C:=⟨5,
   [0x210842108433084210c821084210d42108421084390d021086210842108421c0421b04210842180421],
   [⟨⟨-6,4,9⟩,⟨-4,-8,1⟩⟩,⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b41o b47o l41_47 s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_47 : Blocks (53,47,47) :=
  pair_test (c:=true) (C:=⟨5,
   [0x341084210842108421084210842108421b8421084330842108421b04210842190421804210842108421],
   [⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩,⟨⟨3,3,13⟩,⟨0,-4,1⟩⟩], 0, 0x0⟩)
    b53o b47o l53_47 s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_59 : Blocks (47,59,59) :=
  pair_test (c:=true) (C:=⟨7,
   [0x534081020608256440837c040926804082040a95002b808204040810208097500408146740ca0204083029c101054c0810204c5802065810206701020408102040cf02040810204081020413a0204981ae0808204040a90205ca00404d2a020410102c23810298081020630202c40810204d810404081995410102540ac06041020205b81a2040810204081020408102080810204081b8cd101020408180d4101060408102040b80204081020408102080a40406401b2040810358082040c0810204081020408192c811c02040814a580810204082020409902057810204081,
    0x4080812804144020483606ec0820351681],
   [⟨⟨-39,-32,51⟩,⟨9,-11,0⟩⟩,⟨⟨-35,23,42⟩,⟨-2,-3,0⟩⟩,⟨⟨-26,-26,29⟩,⟨0,10,9⟩⟩,
    ⟨⟨-25,-9,69⟩,⟨-4,11,0⟩⟩,⟨⟨-16,-1,44⟩,⟨0,-1,0⟩⟩,⟨⟨-15,39,61⟩,⟨-100,-40,1⟩⟩,
    ⟨⟨-9,21,68⟩,⟨46,23,-1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨3,3,13⟩,⟨0,-4,1⟩⟩,
    ⟨⟨10,13,57⟩,⟨4,-3,0⟩⟩,⟨⟨12,39,59⟩,⟨-60,20,-1⟩⟩,⟨⟨14,29,34⟩,⟨-2,1,0⟩⟩,
    ⟨⟨16,16,41⟩,⟨0,18,-7⟩⟩], 0, 0x0⟩)
    b47o b59o l47_59 s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_3_59 : Blocks (31,3,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8000004800b801a0000000276],
   [⟨⟨-7,8,8⟩,⟨1,1,0⟩⟩,⟨⟨-2,-2,13⟩,⟨0,6,1⟩⟩], 0, 0x0⟩)
    b31o b3o b59o l31_3 l31_59 l3_59 s3o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_3_53 : Blocks (43,3,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x104f0],
   [], 0, 0x0⟩)
    b43o b3o b53o l43_3 l43_53 l3_53 s3o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_7_19 : Blocks (13,7,19) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x14802c005a6000000ada32b0000],
   [⟨⟨-6,4,9⟩,⟨-4,-8,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b13o b7o b19o l13_7 l13_19 l7_19 s7o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_7_41 : Blocks (13,7,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x4273a0010a0000046a0a82400481100000],
   [⟨⟨-6,4,9⟩,⟨-4,-8,1⟩⟩], 0, 0x0⟩)
    b13o b7o b41o l13_7 l13_41 l7_41 s7o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_7_13 : Blocks (47,7,13) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x5c16d885051e7537c181c691496655],
   [⟨⟨-6,4,9⟩,⟨-4,-8,1⟩⟩,⟨⟨-4,2,7⟩,⟨0,-3,1⟩⟩,⟨⟨-2,-1,8⟩,⟨0,-1,0⟩⟩], 56, 0x2900300820000a28083100010000⟩)
    b47o b7o b13o l47_7 l47_13 l7_13 s7o s13o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_7_59 : Blocks (13,7,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x2044100420],
   [], 0, 0x0⟩)
    b13o b7o b59o l13_7 l13_59 l7_59 s7o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_7_61 : Blocks (13,7,61) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x417110410410410417d504104104208288104104208249906c0820686810a006b58104104104104104106a0410416c104105d0410500410820418820410948420815c14c2098b4105e041041041081069041],
   [⟨⟨-23,-18,27⟩,⟨7,-9,0⟩⟩,⟨⟨-22,3,33⟩,⟨-1,-7,0⟩⟩,⟨⟨-1,17,19⟩,⟨-1,0,0⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,11,23⟩,⟨1,0,0⟩⟩], 146, 0x2d404800000107000c0014830004000400dd60029200000800007018a400060008200000⟩)
    b13o b7o b61o l13_7 l13_61 l7_61 s7o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_7_41 : Blocks (19,7,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x7986a50],
   [], 0, 0x0⟩)
    b19o b7o b41o l19_7 l19_41 l7_41 s7o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_7_47 : Blocks (19,7,47) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x90f6f0],
   [], 0, 0x0⟩)
    b19o b7o b47o l19_7 l19_47 l7_47 s7o s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_7_59 : Blocks (19,7,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x2044100420],
   [], 0, 0x0⟩)
    b19o b7o b59o l19_7 l19_59 l7_59 s7o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_7_19 : Blocks (61,7,19) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x49b71561f4625e075351a7a1890656],
   [⟨⟨-11,-1,19⟩,⟨0,-1,0⟩⟩,⟨⟨-6,5,6⟩,⟨-1,-1,0⟩⟩,⟨⟨-4,0,9⟩,⟨2,0,1⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 71, 0x5200600082000005000029062080000000⟩)
    b61o b7o b19o l61_7 l61_19 l7_19 s7o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_7_59 : Blocks (41,7,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x2044100420],
   [], 0, 0x0⟩)
    b41o b7o b59o l41_7 l41_59 l7_59 s7o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_7_41 : Blocks (61,7,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x4e14980148000005640882a00441200000],
   [⟨⟨1,11,16⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b61o b7o b41o l61_7 l61_41 l7_41 s7o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v47_7_61 : Blocks (47,7,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x4a20080000002100020006b1002a004a8004c200000100001042810002004260],
   [⟨⟨3,13,33⟩,⟨-4,1,0⟩⟩], 0, 0x0⟩)
    b47o b7o b61o l47_7 l47_61 l7_61 s7o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_7_59 : Blocks (61,7,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x220000000540004800000130000000000050000020000000],
   [⟨⟨-6,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b61o b7o b59o l61_7 l61_59 l7_59 s7o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_13_19 : Blocks (17,13,19) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1041000021a8100006a04000100005001b0410400000400000410410405400000160410410400400000410400649000000010410400279c000004104004100000002f06c04000000072c0410650000010250010720000000010010410410000010400410410000000018a204106804000001f001a1900101200000104104100044000004168102b000000801ac104004100000000104104000004000006e040981000026001041000023023001041040041000040041041000000001001041,
    0x400297810000290580000000414c0041e00000080002035d01000040040500057b40001740b40],
   [⟨⟨-809,1253,1741⟩,⟨460,297,0⟩⟩,⟨⟨-727,-239,2161⟩,⟨-24,73,0⟩⟩,⟨⟨-529,553,2161⟩,⟨-23,-22,0⟩⟩,
    ⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨211,211,2273⟩,⟨0,237,-22⟩⟩,
    ⟨⟨529,529,2167⟩,⟨0,-340,83⟩⟩], 0, 0x0⟩)
    b17o b13o b19o l17_13 l17_19 l13_19 s13o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_13_29 : Blocks (17,13,29) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1601c0017000400000006db000000050000400880022000000000000041000000041000000040000000041000040000001a40001000a4000100000004000000000004100100004000002c000001040b000000009000009000000000000410410000000000400000000000010000530000004d80180005000000005c10145c000000000000100004004000000100075d000040040000000028028000041001000000001040000000041001000000000025025000000000040000001000820,
    0x104000000000000064165200048000000000000000000000000045a001000680011000000001000040000000040000000000001000055556000],
   [⟨⟨-19,-9,21⟩,⟨-1,2,0⟩⟩,⟨⟨-4,11,16⟩,⟨-3,-1,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨1,21,21⟩,⟨1,0,0⟩⟩,⟨⟨4,4,19⟩,⟨0,5,-1⟩⟩], 0, 0x0⟩)
    b17o b13o b29o l17_13 l17_29 l13_29 s13o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_17_31 : Blocks (13,17,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x70000000100000000001c05400000104000000001400004000054101500000100048004001204004000000000000004104004000000000088000088000000000000004004000000000000004000004104000000000000000002104084000000000004000060000060101f0007c0000000000001000580000001040000016000000001000040000000000000025940000000000000000000041041000000040000041000000000001000000000000040000001000000000040000000001,
    0x6000000000080001b00000101b0000000010000000400010000000000010004000010000004010000000010010000000000000000410000000000410010000410000000000010000000000240000000240400000010400010000000000006400400406400000000000400000400400400000000010404414400004c00000530000400000405c00000415c000000000000000000004079e00000000074000074100000000000104000000100000000100000001a04101a],
   [⟨⟨-19,-9,21⟩,⟨-1,2,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,21,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b17o b31o l13_17 l13_31 l17_31 s17o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_13_37 : Blocks (17,13,37) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x10000004810004800010010000010410005400150000000000000400400000000000400008020010400000204c000005300104000000004004000000000000000000104000100000000000140000040100100000000170000008100170004000004000100000000004000000000100100000000000108000005f0010007c00010400000000000015d700000000000100000100000004000051400100004000000044100004001100004004000000004000004004000000000104000000069a,
    0x174100004000201d00000104000000100000000000000100000100000000000000000000100100100000004100008002100184001e081000780001000040000000000041000000040016040040000580000000000001040000040000000000000040000041],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b13o b37o l17_13 l17_37 l13_37 s13o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_17_41 : Blocks (13,17,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x100800180421004000000000021080000040100400000000802000020800010402108000080200040000000004010840108001000318800100021080000823108001080210800008014a0020080210040008294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b13o b17o b41o l13_17 l13_41 l17_41 s17o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_13_17 : Blocks (43,13,17) :=
  triple_test (c:=true) (d:=true) (C:=⟨6,
   [0x104105d04104104104104104104105659659659659659659659659659659659659659659659659659658104104104104104104106104104104104104105e0410410410410410410410410410410410410410410525418010410410410414c104105004104104170104104104104104104104104104104104104104105f041041041041511041041041],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 61, 0x280831002000056948018800004028d28398a4188200fe0290601040000750140020c410003594830000010401840028083008200ae300041000000054280831002000025000310001000011c00000400800008c20040000000004500040080000002214801880000400e802004000000007201000100000003818800000000801a80000080000400d00520c020800005402800418820002029060000020800b00050106010400300300002080000120104000000000080004000400000038040000000800018000006200400006000c00000410000⟩)
    b43o b13o b17o l43_13 l43_17 l13_17 s13o s17o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_13_53 : Blocks (17,13,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x2179d02178001d55504100059249605d00000001d0204004c15810564130000200000200000007dc0000007c00207000000414d401c0000130545d77000400110400124a10014615d700055501100100004078044178069a0414000547c00004007d400069a],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b13o b53o l17_13 l17_53 l13_53 s13o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_17_59 : Blocks (13,17,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x8000080200000010c000040008001d8000000200ec02000010801200400000030000090000100210801906402004010000000001080010040000000080000006014000800210000000020000000000108000000010000000002000000000000002000010040000040080000002010c0000001080430040000001000000000010001000200002000000000000800008022000200000000000080000000008001,
    0x80000602005c2000001086e000021000001000008c0008c011080200020000000802000400082821828000021000000000008040004200001600001002c0080200802000801004010000000000080000042000020080000004000000080200080000001084000002000001080000040000002080600002100002000000004000000000000000100000100000002000001004001000000001080000044000000,
    0x80210000000002080010000008000004400000100001100600000008000004020000108c00000020000000000000400000008000100000000010820084200840300060000000004000c400000008400080200001304c001840010800184010004008001000200040008020100000002008001000000802000420000020000008000000200822000c00004010c400000020000000420000400800008300,
    0xd000008420000010e800100010000018000084550000100001002a000000000000000100000080010000100000100000840100001000000800100000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b17o b59o l13_17 l13_59 l17_59 s17o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_13_17 : Blocks (61,13,17) :=
  triple_test (c:=true) (d:=true) (C:=⟨6,
   [0x104104204108204104104106b0548c104104104105605a0410410570410410410410410410410410410419c106c04140104108104204104204104108104204204190106804105306e760041051041b41066082f820b50810820410410410b80bb082041042041081081041062041a81055a65481041041041041081042042041721bf4082082e9e7f2],
   [⟨⟨-32,8,43⟩,⟨0,-16,3⟩⟩,⟨⟨-28,-28,37⟩,⟨0,-4,-3⟩⟩,⟨⟨-13,-8,52⟩,⟨3,-5,0⟩⟩,
    ⟨⟨-8,-3,12⟩,⟨1,-3,0⟩⟩,⟨⟨-4,11,16⟩,⟨-3,-1,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨4,4,19⟩,⟨0,5,-1⟩⟩,⟨⟨8,8,53⟩,⟨0,20,-3⟩⟩], 61, 0x280831002000056948018800004028d28398a4188200fe0290601040000750140020c410003594830000010401840028083008200ae300041000000054280831002000025000310001000011c00000400800008c20040000000004500040080000002214801880000400e802004000000007201000100000003818800000000801a80000080000400d00520c020800005402800418820002029060000020800b00050106010400300300002080000120104000000000080004000400000038040000000800018000006200400006000c00000410000⟩)
    b61o b13o b17o l61_13 l61_17 l13_17 s13o s17o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_19_29 : Blocks (13,19,29) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x7c30414420826020430424017810810410410420990410410418810410520410416410410418d104104104104104104105a0410410410630410410410584c10410410410410410508810410410410410416c104104105406604104105704104104104104104104105604154104104104106604104104104159f0430820410410820540830420810427016d20410410425410824c10420420de5c1703081081681081],
   [⟨⟨-17,-7,33⟩,⟨2,-5,0⟩⟩,⟨⟨-3,7,37⟩,⟨2,1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨13,13,33⟩,⟨0,-5,2⟩⟩], 76, 0x400e6290620040000bc01c06000a41882000a7398000148000c410092398a020c0010001007d00c000000000820007a0000731480180410065000e628004188010050000001800010001004d398a02000300820003841cc50106200001001c400e601483100200000⟩)
    b13o b19o b29o l13_19 l13_29 l19_29 s19o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_19_31 : Blocks (13,19,31) :=
  triple_test (c:=true) (d:=true) (C:=⟨8,
   [0x2903037103010101a10101010101b3bc02010122017faf1e03050201028d0201010151863701890202010101344d859a01140102c00166010202016a010101010401a601c8016e010202011301c7aa0169010101010401c3010201037b2d7503030101010101010101522e010102bb01010101b401a2011d020501b08001032501010101010101015601320202018884014c01350101026f1201020101010101ab0201046801c601c20101c115670102010101010102c901046b010201a70101010101013357010101051c010281010301b124021a9448010501580101403f5e020102010101025995054901010101030101010104010241023e038e04010101,
    0x6d0102bf01100101010104010201020121020501ac7c0103260101b80201010101b7a50101c5a8646c01010101010104be020102020111010102b90101b6010101a4015b02030104910501020197014705160102013a010202456101010101014301044a01010101013c5d0302990101020244013b01600102900301040502015c0104015a02030501010101019801463d01010101014b02961742010173790303032b01014f8b01390201830102010303702803762301010102ae031f057e010101a00201b201bd010101360201878c0150010201032c037a7403a3010101ba01b50102010101012f010153010101010101018238024e028a2a037803037277,
    0x13001015401010101010127010103057d02ad20013101010101015501016501a9c401],
   [⟨⟨-79,31,101⟩,⟨-11,-28,0⟩⟩,⟨⟨-77,-77,83⟩,⟨0,14,13⟩⟩,⟨⟨-77,-47,103⟩,⟨-11,18,0⟩⟩,
    ⟨⟨-59,61,101⟩,⟨-30,-29,0⟩⟩,⟨⟨-57,-12,58⟩,⟨-19,95,1⟩⟩,⟨⟨-53,67,107⟩,⟨24,19,0⟩⟩,
    ⟨⟨-49,-19,121⟩,⟨-7,18,0⟩⟩,⟨⟨-49,-11,115⟩,⟨2,-9,0⟩⟩,⟨⟨-42,-32,63⟩,⟨-93,124,1⟩⟩,
    ⟨⟨-41,-36,54⟩,⟨7,-8,0⟩⟩,⟨⟨-41,71,95⟩,⟨-26,-15,0⟩⟩,⟨⟨-33,22,72⟩,⟨-13,-26,2⟩⟩,
    ⟨⟨-31,-1,37⟩,⟨0,-1,0⟩⟩,⟨⟨-29,91,91⟩,⟨-22,-7,0⟩⟩,⟨⟨-25,31,119⟩,⟨-5,-4,0⟩⟩,
    ⟨⟨-24,31,66⟩,⟨9,7,0⟩⟩,⟨⟨-19,-17,41⟩,⟨8,-9,0⟩⟩,⟨⟨-19,35,119⟩,⟨11,6,0⟩⟩,
    ⟨⟨-11,29,37⟩,⟨-8,-3,0⟩⟩,⟨⟨-9,6,76⟩,⟨-25,-50,1⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,11,125⟩,⟨-1,0,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,23,41⟩,⟨-2,1,0⟩⟩,⟨⟨24,49,54⟩,⟨-2,1,0⟩⟩,
    ⟨⟨29,41,115⟩,⟨17,-12,0⟩⟩,⟨⟨29,49,119⟩,⟨22,-13,0⟩⟩,⟨⟨33,48,58⟩,⟨-57,38,1⟩⟩,
    ⟨⟨53,73,103⟩,⟨-11,8,0⟩⟩], 86, 0xa000083000001040002190140020c0000801000083c002900000c4000020020539805000041800208007c0050100000c410000001e6280040000310020000077000398a4000031040001c7000a020c000000208006f54941cc001404188200190525070180029062080058c00000830000000801015d000000000000000000057440000000000000400015c000000000000000000057040000000000008000015b000002900000062004054400000830000000801014b2800020000000620040504a0000040000018801013700000000000000000004dc02000000000000400013600800000000040000004d4000000000000000000135000002900000c0200404ac000008300000008010125014002000000c02004046c050000400003008010111000050008310000080041c00010001882000000010100004000620800000003ec0010400000000000000fa00040000000000008003e40029000188000002000ef000a4000601000008003940501000188200000000db28004000620800000003440000800000000040000d0000000000000002080033ce60140020c000082000ba398050008018002080029400010001882000000009f000020000000400000027800000000000000000009e014040006200400000025005010001804100000008a000020000000020000022400000000000000000008928004000620002000001fca00100018040080000075000a020c000000200401ac00398a000004188010056000e60140001062004010400280800000000c410037000a0010000000310400b54941c003000520c410000⟩)
    b13o b19o b31o l13_19 l13_31 l19_31 s19o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_13_37 : Blocks (19,13,37) :=
  triple_test (c:=true) (d:=true) (C:=⟨6,
   [0x4205d081041d4104204107a042a0207d0410410410420818410790810b604204105e0410810410be04104304104207c05a041c8106404104144104105204104104106704104104104107806004208206504104104105004106f5c1062041041041041501041d0104105c0410420820bb04207f0410417c1041041dc10820810410410c10410419810410530418c104154104158104106e041041043],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-11,-1,29⟩,⟨0,-1,0⟩⟩,
    ⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,31⟩,⟨0,1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 86, 0x18a4000600080100003040310000004000000000be00002000010000000002f4000000000c020040000ba000c50008000c0208002ac06290001800200020009c0000000062000000800264041804000020000000093000031000008000000024000000800006200400008a000a4000600080100002000520c001000100000007600000100200000000001d4c0000a400c400000100662800020c0208000000017040080000000000000005b0106000800000000040154a0000830080000001004b30000290031002000000f060008000000008000003900003008000000000400d8c0000a400c00100010027200000000000c4100000840000002000010000000202800020c0200020000005800290001800200020000c2000000060000400800018000000418000000410000⟩)
    b19o b13o b37o l19_13 l19_37 l13_37 s13o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_13_19 : Blocks (41,13,19) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x164100001a0410006810400010004510010410400000400000410530404c0000001041ca3c808800008a3040701080000001041800002040000041b40b68000000001a0104000000060160104100001d00200104100000002b02aaea92400002f980bc198100000001e0810415c10400000170010410140140000010410410004000004010410010000006c105b04004100000000106ca40000b00000a4104006100000200104100000200101f041940ba5000b809e7041000000001001041,
    0x580001581000001041000000541540041040000040001001041000480040480041040001640040],
   [⟨⟨-37,18,53⟩,⟨-1,-2,0⟩⟩,⟨⟨-22,-7,63⟩,⟨-1,3,0⟩⟩,⟨⟨-6,4,9⟩,⟨-4,-8,1⟩⟩,
    ⟨⟨-3,2,67⟩,⟨1,2,0⟩⟩,⟨⟨-2,23,63⟩,⟨11,1,0⟩⟩,⟨⟨37,37,42⟩,⟨0,-17,15⟩⟩], 0, 0x0⟩)
    b41o b13o b19o l41_13 l41_19 l13_19 s13o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_19_43 : Blocks (13,19,43) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x30008104040820404101020408102040810c080810204081020808102040810204082020408306180810404081034018102040820204183020408102040810204081020408102040820604081020420102040810205101040c0820a04101040408504080810208182020c301080c0830204081020408102040820204081a204083040408302041010204081020408102040820604081020408104040810418081020408102040820204102020408102040810204081020410104057040608082020408202040820404081035808202040810408181041008202080810208081,
    0x2040830204081020808102040810204081020408102040810604101020408102040810204081020408202ac0810204101020408102d8081020408102040810204081020408102040810204081020408102040810204081020408102040810204081060408106080810204083020c0810330081020408102041820204081020830102041040204081020408302040810204081040408102042820204081020408102040810204081020414820041020204081026008202081010204081040410104080a802041010204081020408102040810204381020408102040810204081,
    0x2040810204081020408102040810204081020408206040830204081020410102040810204081020408102040810204081020408102040ac020808202040813804081040c0810204081020408102040810204081020408102041030204081020408102080810204097020408102040c70204081021408204040810208102040410102040810204102024c08202040810404081020408204040860204082020408102040810204081020408102081010204081049c08102040a3020408102040ba02040810204081020408102054820414182020810104040850404102020c082,
    0x404081020408102040810204081020408102040810205b810204081020408102040810204081020408102040810204081020408102040a602040810204081020408102040810204081020408102040810204182020408206040810204081020408204040820404081020408102040810204081020408104082820404081040888192040810204101020409902040810218181020410106080810204181020408302041830204201020668102040810204081020408102041010204081020410102900810204081020408102040810204081020418202040810208081020c081,
    0x204081020408102040810208e81020c08202041010204181020408102040a5020408102040810204081020808102041010204081020c18102040810204081020408102040810204081020408102041010218101020808102041020204081020408102040820204081020408102040810414101020408103180810208081020810202040810204b010204902020408104040810204081020810202040810204081020408184040870204081020408102040810205502020408102080810204081020408102040810204081060408206040810204081020412002040810204081,
    0x2040810204081020408502041010204081020810202042010408101020808204c41030208082a40408102040810804082020c0810204230020c101040410202041020204102060408104100810208082020408102040820204082a6040810204081020408102040810204081020408102040810204081020408106040810608081020408202d00810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408104b408104040818604081020408102040810204081020408102040810e0408102040810204081,
    0x604081020408102040819c0408102040810204081020408202080820208086020408102040810204082040408102101810604186020410102040810604081020408104040810204081040c0810204081033c181020408102080810204085020810106080810404081020808102041010208081020408102041020404081020408602040810208101020808102080820404a01020414b040409b0204101020408102140810204082020408104040810204081020408104141810408082020408102040810208081040809a020810102080819408115020408102081010204081,
    0x408106080810604082041008102040810618081060408202040810204081020c081],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-17,-7,23⟩,⟨2,-5,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,
    ⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-5,1,5⟩,⟨0,1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨-1,5,5⟩,⟨-1,0,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,5,5⟩,⟨1,0,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩,⟨⟨13,13,23⟩,⟨0,-7,4⟩⟩], 116, 0x58000525073148000c000004106f00012041cc02808000c020000106cc5814048008398a0010600004106950000001404180000000200020068b00120400e00180001483000410667581404a0e03148000c0200001063028000000002000000062000200626001605012801cc0014830004105ef0014048008380c0014830004105c2500004a0e031400010030004105950000a4a0e0300a400c00008010568580005000941cc50100000c4105310000501003100000000000020052700000400e0018050100000c41050b500004a0e031483008000000104de200030000010000000000002004d80000a48107018a00100000c4104ab0000048008380c50100000c4104875800052500398050100000c4104500010038000300a400c000080104340140400c00100000000100000042a02920400e000006290030080103fd0016052500380c520c020000103c6000040000018000100010000003c002928380c0000a00100300801039302d4048000400e62900300801035c02c005250038006290030080103250000000004180000000010020031f001404800002007018a020c4102f25012040000398a400c001000102c5280000000020000000601002002bb001404800801cc00148000c41028e0016050009400e60148000c4102574800040000398050100000c4102330100000000000000000310020022d000000100018000000020800002270000500000200000000310020021d0140400003000000000200020021301400000041800000002000200209014000100018000000020002001ff001404810001c06290031000101d2000000000000000280831002001c802d404810001c00018a400c41019102d404800000008398a400c41015a02c0050120020073140400c4101232800000000200001800208000011900100380c00148000c020000100fd0012040000380c520c020000100d958000525003980520c020000100a20000400000000000006200020009c000000000028000200620002000922800000000200001800200020008802d4048008000e0018a400c41005102400400e0018000140400c41002d0280048000400073140400c410000⟩)
    b13o b19o b43o l13_19 l13_43 l19_43 s19o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_13_47 : Blocks (19,13,47) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x5b0650410578a6041058041781041041401041041041663b0104105b041041041041726a5004104104105a9010410419c10415998c10410417c104104188104160105106c04168104104105c0419c1a110410410410419010410417c106904104159404104105e041041041065041057041041a14],
   [⟨⟨-26,-26,29⟩,⟨0,10,9⟩⟩,⟨⟨-16,-1,44⟩,⟨0,-1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨14,29,34⟩,⟨-2,1,0⟩⟩,⟨⟨16,16,41⟩,⟨0,18,-7⟩⟩], 76, 0x18a41800000041008d380062800418801007801cc520062004000063300000148310400005401cc02900310001003f380c00140020c41002a3980500080188200015398a020c40000200000⟩)
    b19o b13o b47o l19_13 l19_47 l13_47 s13o s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_19_53 : Blocks (13,19,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x800000000420000000000010000000000000410400410000800000000000000210408410000000000000010009000009000000000800000000000800010000000010c3000000000b00b0100000000050000050000000010000000000000200004101d7400000000000005800000000005810010000000000c000000000000100000000000000000300000004000000000000008000000000000170005c000000015000000000100000540000000000000040000000000040000,
    0x400000000000010000000186000000400000000010000000010000020400000000010000000010000000420000000000000020000000010020000000010000000000000010410000000000000000000000230400000230000000130040000000000004c06db0000000010000000400000000010170000010000005c00000000000000000000000000000000000010020000000000000800000000c0000000000000000040000000000003000001000000000000000001000000001000080040,
    0x10000000000000000e80000c00010000680000000000010000000010000400010000000000006400000000590010000000020000000000000410010000004800000000000000040000000120000000000220000400000008800000000030290c000106900000000000000000208000004000000000000000000100004104000000000000000004100104004100000000000001a00000004101a000000000000000000000041081000000000000000940000001940000000000000002820001,
    0x1f0000800000000000010007c100000000000045100000400000000100000000008000001e00005e0010000000000c00000000000000040004000000000000000100000010000000000270000270000000000000c0000000000001000000026000000000000000001026000000000000000000000000001001000000000000001000000000040000000000002000041001000000001000000001000001001000041082000000],
   [⟨⟨-17,-7,33⟩,⟨2,-5,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,7,37⟩,⟨2,1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨13,13,33⟩,⟨0,-5,2⟩⟩], 0, 0x0⟩)
    b13o b19o b53o l13_19 l13_53 l19_53 s19o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_19_59 : Blocks (13,19,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨7,
   [0x30000210000008800108880020008000040a500001010000000009400100040010404000040162c040000100080000008000000000000040000004001aa06a8100000000000000000000070040800001c00000000100000000000000000400102000000000d820000001020000036e80007400000000000000700020000103380000000000000200000060010000000800000020000000000000000008020000400100000397200001020000000000000200000a8040000000080000000100000800002a000000080000800000000000000002000000000000000000000,
    0x14808000000000000b3f020000002000802c01f8004000000005d80000011a020000000ec000000001a0000001000008000000810000000040000202000010200002000400100012010200000029008002001000200000008400200000010600000420000000000000400000000c080000010000000000000e800000100000001d06000000204081020008100000000004000000800002000000004081000008102000004c0800002980009a00000020008102000010202680020408002000800000000000400102000b402000000000000680000002000000001800,
    0x2001000005f170001f0000000000000017000000102040020200081060000000040800000080000000000c4043010c031024080000000000000000000000002d5a80000008000000000000080000008000000010004cbc000000000000000000081780000232000000200000000400000001030000080020400002040800204080000c0000004081000000000080010004000020110000040000001101000000102040010208000020405800000000000001000008093600009200080010401500bc0000056081000000000000005e000000348080000000000000010000080,
    0x2000000004081020118146000000000000000400002000020000100500010050081000006400000400002040010164000000004801640000000c00000400000000010000001040003d30f4000000400100000000200001000818002000800200080000405300040000204053000000000000000200000000570000000000000040000170000020000050a0002094820008000000810000000800000029000000000040a700000810200000000808000000a70000001020000002063460202e0000000800002e000000000020408003300819804080000400000000010000001,
    0x10000000020000000dc0000000000000008102040370000000000000000000003c00000000819e020000200000000200000020400002000000002b0003580000000000660000024040008a000000048000011403300000003e00000000c0000000000000001f040800100000008800000260000064000000110080644c0000000000000000000080000400000000000000000000000000040000000000000000000000010000000000000000000c0810004000020400000040800000101000000001400810004000000405000000810200001020408000040820000000,
    0x400002000000005b016c0000100000000200000035c0000200000015c080],
   [⟨⟨-61,-33,69⟩,⟨-13,24,0⟩⟩,⟨⟨-57,51,61⟩,⟨-160,-180,1⟩⟩,⟨⟨-51,27,79⟩,⟨-26,-52,1⟩⟩,
    ⟨⟨-29,-9,93⟩,⟨4,-13,0⟩⟩,⟨⟨-26,-26,29⟩,⟨0,10,9⟩⟩,⟨⟨-16,-1,44⟩,⟨0,-1,0⟩⟩,
    ⟨⟨-9,6,11⟩,⟨4,8,-1⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,
    ⟨⟨7,69,69⟩,⟨10,-1,0⟩⟩,⟨⟨9,9,97⟩,⟨0,-43,4⟩⟩,⟨⟨14,29,34⟩,⟨-2,1,0⟩⟩,
    ⟨⟨16,16,41⟩,⟨0,18,-7⟩⟩], 0, 0x0⟩)
    b13o b19o b59o l13_19 l13_59 l19_59 s19o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_13_19 : Blocks (61,13,19) :=
  triple_test (c:=true) (d:=true) (C:=⟨6,
   [0x410810414410420c10420410c1081043481041042081042901041041081041041041801042041041043041081043081050041081042081041041882042042bc15c10c2041041043081042501082081043041041043041702041041041041041041081043042041d4104104104104104304104108107908104104104104104104205f0420410410410420410650810410410830410810410810530c10420425420810410410c10430410810ae0810410410560830410420c2041041042041081,
    0x109d0410410410410410410810410c10b404104104104104106804104107704104104204204104104304104104104184104204104104104104108104105e0410410430410410420b8041041081041081041076041041042081041041043043043082041041041682081041082c83],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-11,-1,29⟩,⟨0,-1,0⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,31⟩,⟨0,1,0⟩⟩,
    ⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 71, 0x3000520c00008203086000002906010405d4a00008000c02080b598002808018041015c30005200600082029a60000520c0010404f8c00140020c020809794800006000041012531480180000082022c731480180001040404c029060000020807918a0010600004100e32808300000008201b2628000000831040328c50000400c020805d94000000400c4100b1398000148018820138600000014831040234c52000000c020803f18050100000c41006f3140020000188200c0601400000831040144a020c00000020802394800006000041003d300a4000030082005c60000501003104007ce031400200620800514000000400c410000⟩)
    b61o b13o b19o l61_13 l61_19 l13_19 s13o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_13_31 : Blocks (29,13,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x1040100022080000802100400104200004006300080200000000000000210000000421000400880000421004000000100400b02c0000000001e004000f800080410000208401080000840000001006620041300000000200d00100000000001500100021000000040108000004000802000320000000003900001000200840000441008220040008440000200040007fe00002000001000000800100001,
    0x21000210800000000900000480208400000010000000001000001000000221884000000100021080200000000400084210000000020002a00544100000080200040000020104018000000000800200838000380],
   [⟨⟨-19,-9,21⟩,⟨-1,2,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨1,21,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b29o b13o b31o l29_13 l29_31 l13_31 s13o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_29_37 : Blocks (13,29,37) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x50001d50074000000079640000000159000001e46000044000002000000054000001570000001c00001600149270058001c0000007c04920000000007c07800000004c001300001e0004008400000108400004407c14400000005d77c000000001d4c17535d700000050084050100084069a56000101500002000069a],
   [⟨⟨-16,-11,24⟩,⟨2,-3,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨4,19,24⟩,⟨5,-1,0⟩⟩], 0, 0x0⟩)
    b13o b29o b37o l13_29 l13_37 l29_37 s29o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_29_41 : Blocks (13,29,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8210044100020004000400200a0000400080400844100400084000004008022000010840110a0000010000210000000020080221040008440004410000008021080010802000841084000080100000100118802000420008001023100000000410000200034a0800000200880000294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b13o b29o b41o l13_29 l13_41 l29_41 s29o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_29_43 : Blocks (13,29,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x1004130040208a600840000001000010044008000000400000110453004000826008400904010480000021000200880200040004000000000020084400c021000210004080800080000c0210002100800800000800290441148000002100020080000840000000108200000008000000010044010001000200000008421000000000000002008000000000021000020800208000],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b13o b29o b43o l13_29 l13_43 l29_43 s29o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_13_53 : Blocks (29,13,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x100000004040100100000100001000000000004000104100100000100000100000100004004000000000000150004150000004000000000000000000000100000004000104000000000000100000058001600001900000000000000004000064000100000004000000004000004000000104002300000106375d0000000010010000000000410400400000400530000000000410004c0040015000000040000041540000040000040000000000041000000041000001000000980981000820,
    0x10410000000010000000000000175c100000000000000000000000000000000000000000000000000001b0016c000000000000000000100100104000000000000000000004000104000100000000000000004001800001802204000070105c06200000000000100000069a000000000000000000041000001000001000000000040001000001451001000000000481001000000040040000000012041040000040000040000000001001000000041000000000],
   [⟨⟨-17,-7,33⟩,⟨2,-5,0⟩⟩,⟨⟨-3,7,37⟩,⟨2,1,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨13,13,33⟩,⟨0,-5,2⟩⟩], 0, 0x0⟩)
    b29o b13o b53o l29_13 l29_53 l13_53 s13o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_29_59 : Blocks (13,29,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0xc313708c00018720cd58135002a104381480104d8ed9824ada836ccb0aac530b,
    0x862140c9],
   [], 0, 0x0⟩)
    b13o b29o b59o l13_29 l13_59 l29_59 s29o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_13_29 : Blocks (61,13,29) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1001c0017000400000005550000000410000400400010000000000000410000000410000000400000000410000400000188c00180008c000100000004000000000004100100004000002600001658098000000004000004000000000004104100000000004000000000000100004100000005201200004000000044100144000000000000100004004000000100075d000640640000000022022000041001000000001040000000041001000000000001001000000000040000001000820,
    0x10400000000000004c14c1000040000000000000000000000000054001000500001000000001000040000000040000000000001000041050000],
   [⟨⟨-4,11,16⟩,⟨-3,-1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨4,4,19⟩,⟨0,5,-1⟩⟩], 0, 0x0⟩)
    b61o b13o b29o l61_13 l61_29 l13_29 s13o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_13_31 : Blocks (37,13,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x410010000814800004800550010000550800000400010400400400000000000000000a00000000018020000404c10000014c100200000000100100004004000000000000100100004100040004200000104101070000008200000000101c04100100100000000004004100100000000000004101f0007c2000000001002040000001000040040000040000000000041000001000040094000014041001441001000442040000040001000001040000040000001000000040001000001,
    0x7410007420800000000000400000010010410000000160000000000160000000400000000410410000000010000a108084000000000100008279e000000000040000040001041000000040040001000000040041001040000000000040040040040000040],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b13o b31o l37_13 l37_31 l13_31 s13o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_13_31 : Blocks (43,13,31) :=
  triple_test (c:=true) (d:=true) (C:=⟨6,
   [0x4104106a041041041041041041041041041041041041041b820410810410810416410c104108104104104148158304104105504108104104104104278104104104204106c0410410410410420414c1043042041601041041041041702041c0108104104140104308108104104105b041041068041042041041041041041041041041041041041ac104104104104204104104105f0410410410415c304108105404104104104108105104104104204104109a041041043081c41042041041041,
    0x1a41041081041041041041041041062041041041041041041081041041b41081041],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,2,3⟩,⟨1,2,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨2,3,3⟩,⟨-1,1,0⟩⟩], 86, 0xa40006208000000048c002800001003104000119000020000000001000046000280000008310400010e0000500083100200000410000140020c410000000fa000a00008000c4100003c00020060008000002000ea29003100000000008003808018040000200000000da3980500083100000800314e60140020c400002000b001060100200000000002a800000a40000000c4100a0000e03140001062004022c000000400c00100200085000000000400c0010401fc00380c50000418801006a2800020c00000020040180a400c020000000020005629003000000000010401300500083000000080100422000000c001002000000f0800000000062000010036000e031400010620040084e60140020c4000020000c0100000c40000200000018040000018002000010000⟩)
    b43o b13o b31o l43_13 l43_31 l13_31 s13o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_31_53 : Blocks (13,31,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0xc000100000100000000100860000000000000000000000000000000000129000000000000000000000400080000802000000004000000000c200000000000000000000000000080200000000000000000002010000000000800018000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000002108000004000000000800,
    0x20008000000000000008210040000000000000000008401000020000000800000400040000c00004010000200401000000000000000000000000000000000000800000000000000000000000000200800000000000000000008401100000802000000000200044000000000000001b0081b08000000000000000000000000004108000000000000000c0008420000000002000021000000000000000c0002,
    0x40000000000000800108001000000840000000000000000000001000009800000013000000000000000000000000000000008000006110000000000000100000004000002000040000010042000400084000000100000000010000100400000000000100000004000000000014000000001400000000010080000c000040000000000000000000000000000680000022000000001a000010000000400,
    0x8000000200000000000002000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000104000002000000000000002000001080000040100000,
    0x80200000100000000000000000001004000000000000000000000000000000000000008c0000020000000000000041000000000000040000600000000000000000000000000000400002000400000030000000000004000000000000000000000115c0000017000400000000c220000000000000200002008400000020002000000000600000000400000200000100c00000000000000000000000000000000,
    0x8800000000000000000000000004000000008001100000000018000000000000000000000000000108000000000000000000000000000000000000000000000003080000000100000000000580000040006c0000000000000000000000000000000000000000000000008000032000000c8000080010040110000000200000000002004600000008000002b50000000000000000000000000000000000000000,
    0x400000000006000020000000800008000000000000000000000000000000000000000800108000080001000000800008000002000c00000110000000000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b31o b53o l13_31 l13_53 l31_53 s31o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_13_31 : Blocks (59,13,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x10401000219000090035004000d42000040004200802000000000000003a00000007410004098400006610040000001004000802000000000010040008400800210000208410b00000840000001058420040100000000200880100000000001041900321000000040108000004000802000020000000002100001000200d000050410062200400884200002000400004200002000001000000800100001,
    0x2e1002e1080000000010000004020840000001000000000100000100000002110400000010003b083600000000400087180000000020000200084100000080200040000020104010800000000100200802000020],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b59o b13o b31o l59_13 l59_31 l13_31 s13o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_31_61 : Blocks (13,31,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4000000101600000000000000140000000004004004000000000064004000004000001300004000000004004001b0000410000000150000000000000010180010000010010400000004804410010000000000000400400010005c0000000000041000c40c4004000000100102c001040780001000001000000000b8004104100102e02102b940000d0000003c00003f000034001ec0066881000041040000041000b8000000006002e001a80000000041000000680001001000054000000000,
    0xa41000040c41c4000000000004004004070004004104007003000000004100100000000002d01f740001030070000001000000041040000a00001040000d00000000fba000f40034027000901063001001],
   [⟨⟨-319,61,581⟩,⟨13,68,0⟩⟩,⟨⟨-179,271,581⟩,⟨109,72,0⟩⟩,⟨⟨-71,-61,659⟩,⟨6,-7,0⟩⟩,
    ⟨⟨-61,209,629⟩,⟨-24,-7,0⟩⟩,⟨⟨-49,61,661⟩,⟨-5,-4,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨29,89,659⟩,⟨43,-14,0⟩⟩], 0, 0x0⟩)
    b13o b31o b61o l13_31 l13_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_37_41 : Blocks (13,37,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x84002a01401a01a00000001b06200000088104001b0006c0000014000020ac06c000000001c01f000800000000000011000640740ac0000640780016a000000105800000005d10287c05c000000002178000000001d000000000000880040662041000000640600a9c00000001000060004000004005a01a0238c00016000010000010008e36000415c00000405c00000269800400160010000405809a6],
   [⟨⟨-14,-14,31⟩,⟨0,11,5⟩⟩,⟨⟨-2,3,18⟩,⟨1,1,0⟩⟩,⟨⟨-1,14,34⟩,⟨-1,0,0⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,26,26⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b37o b41o l13_37 l13_41 l37_41 s37o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_37_43 : Blocks (13,37,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4aa00002a00001202e000b80a5d5de7570290000000007ae000022000540480440000011892540000000000b00000c1a82c72001a7307c0000cc05c07d7ac080002003302b021580c8001e02a5b202a0210007800005220000005100130000108804c0000000a00000010c00000010068030021b4001d00077101a03102101a02d000000000bc0000ad302f0000404eb000001a40000031469031011000000000b41c8054000003200000000056d000500cc0b0050000002c000073000,
    0x7c0580a00bc07c058002f700028700000b81],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b37o b43o l13_37 l13_43 l37_43 s37o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_13_53 : Blocks (37,13,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x2c00000084064102100001900000100000000050000150100100000100000100000100004004000000000001d58005d040000580000000000000000000028000000040001a00000000000001000000040001000001000000000000000040000040001000000ac0000000ac0000040000001040001000030c018e300000001001000000000004104004000004079a00000000079a0000407000170000000400005dc04000004000004000000000004100000006e00000100000004006e0009a6,
    0x106900000002900000000000000104100000000000000000000000000000000000000000000000000000100104000000000000000002d00102d040000000000000000000a80001a800010000000000000000400010000010010400008b1062c410000000000010000000410000000000000000000410000010000010000000000400200000186010200000000006db0010000007c07c000000000144144000004000004000000000102c000000041000000000],
   [⟨⟨-14,-14,31⟩,⟨0,11,5⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,14,34⟩,⟨-1,0,0⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,26,26⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b13o b53o l37_13 l37_53 l13_53 s13o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_37_59 : Blocks (13,37,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x400004000002000020d00000068108280068000400080001004390668000281000010001304c0000412000150000100301902a00e00000000080000042000000004000042000000000200001600001006c0004200822000035d80000c42006ea00000000019064000042000000000000840105c0100001006e00040100000000000000008000d8000004000ec2000001d000008000000200e8000040100000,
    0x80000000000016080200c2d384c0000021000000000008300000200602005e3200400082e00440090001000010000108000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b37o b59o l13_37 l13_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_13_61 : Blocks (37,13,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40001701000001000000040001000000035035040001040001040000040001001000001000001040001041000000e4000007900004000000100100000001f00104000004004001f0400000000000400010400400000000000008e30000000000000400410410000000000000400000000000000000130400014c00000000000400010000000000150400010400000000000000150000010000010160000000005aeb800000400000010010000000010000400010000000000000400009a6,
    0x100107600000004100000004004000069a000032000001000000c800400000000000114400000000010400000000010400000000000014800000010000000000010520000000000000010010000010010400000000400000000410000000000010400018000400000010008000400000000104010400400000000000000000000000000000000010400410400000000010000000010000000005efbc0000000040001017000040000000000001500000501040000000000000040700040,
    0x4000000100000101d041000001040740000034000000001d01040041040040001000000000001041a00000001041001041068040040000000000dc000003704104104000100000004004000000000100000002104004104000004000004002100100000000004104100000004001e780000001000001000001040001e01040000e00040000001880000000001000000001040000022001000000040040001d80],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-11,-1,29⟩,⟨0,-1,0⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,31⟩,⟨0,1,0⟩⟩,
    ⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b13o b61o l37_13 l37_61 l13_61 s13o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_41_43 : Blocks (13,41,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨3,
   [0x880890080402410428125082000000090090c00182518910002142000086486000000402080090414002802080006400000430400000480030434810410802082a400804005121024028900900a00004001104a048200040448010049008200,
    0x492c3000008608001008018041],
   [], 0, 0x0⟩)
    b13o b41o b43o l13_41 l13_43 l41_43 s41o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_41_53 : Blocks (13,41,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0xbc0001000000780000001cc078000103300000004089a062cda00000003344044000000000002aa8000000070000000007100000001c0310010280005000005000000280000000000000000007c17c0c80001c800570400008b10225c000003100001d00001d00003003000004004002e020000b8000002000004004000001001002b000ac000000000000000004001a04001ac808e3c800000010010000300305968e30000570400000000005c002fbc09a602e001001b800000005960009a6,
    0x84000006100000002f],
   [⟨⟨-14,-14,31⟩,⟨0,11,5⟩⟩,⟨⟨-2,-2,23⟩,⟨0,11,1⟩⟩,⟨⟨-1,14,34⟩,⟨-1,0,0⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,26,26⟩,⟨1,0,0⟩⟩,⟨⟨2,7,22⟩,⟨-3,1,0⟩⟩], 0, 0x0⟩)
    b13o b41o b53o l13_41 l13_53 l41_53 s41o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_41_59 : Blocks (13,41,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x41004210005504050400041804048000151040101000510800008100580100001080510000005045400140140410400001141050101005000510110005044400,
    0x804411000800012000406404114440010000400515001100002],
   [], 0, 0x0⟩)
    b13o b41o b59o l13_41 l13_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_41_61 : Blocks (13,41,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x400400000000418010400010000010200400000400400000400005800010000000017d10110010410560000007c000100100004100004001e00104000000000101e00104000000004000000070100004004101c0010410000000000000000000010000010000000008010010000000140200005010410000405d700000104004000000040001e0400400404005d701e00104004000001d05101100100005d00000069a00004100000000040000170104100040001c69a,
    0x4100100001d00104000104001d0000000400400010000000400000000410400408418400005810410400000140010005000000568408400000000410000000000000000000000000000410000010410000410007c00010000000410000007c0000000],
   [⟨⟨-2,-2,23⟩,⟨0,11,1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨2,7,22⟩,⟨-3,1,0⟩⟩], 0, 0x0⟩)
    b13o b41o b61o l13_41 l13_61 l41_61 s41o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_13_47 : Blocks (43,13,47) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0xc000001004001200100004000000000308200000000004002404002504000000000064100104000100000005600078000078000000000000000000004100100000104060000100000000070000000001c0000010220009c000100001b0400400400000000000000010010400000800000030000810000800000000c004200004000000104000000000004001100004001301f0000000007c00000015c0041000000000680000000000041040040040023000000980041000000540000500,
    0x1040000000001002043080000000000000000000000000000001080080000000003000040000000000041001001000000000040002080040000],
   [⟨⟨-13,0,18⟩,⟨-7,0,-5⟩⟩,⟨⟨-5,12,18⟩,⟨-5,-2,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨5,12,18⟩,⟨5,-2,0⟩⟩], 0, 0x0⟩)
    b43o b13o b47o l43_13 l43_47 l13_47 s13o s47o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_13_53 : Blocks (43,13,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x260000000c065e0010000190000010000000000c00010c100100000100002d000001000040a000000000000015808430400005800000000000000000000220000000400018800000000000010000000800010000020000000000000000400000400010000009400000009400000400000114c00020000010420410000000030030000000000410400400007400da00000000005a0000400c00170000008000005c1040000040000040000000000a6c000000541000014000000080081000041,
    0x106300000002300000000000000108100000000000000000000000000000000000000000000000000000200104000000000000000002700102704000000000000000000090000190000100000000000000004000200000100240000004148104200000000000100000004200000000000000000004100002a00002b0000000007c00030000186010010000000006db01c0000000c00400000000010c10c0000040000040000000001026000000041000000000],
   [⟨⟨-13,0,18⟩,⟨-7,0,-5⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-5,12,18⟩,⟨-5,-2,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨5,12,18⟩,⟨5,-2,0⟩⟩], 0, 0x0⟩)
    b43o b13o b53o l43_13 l43_53 l13_53 s13o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_43_59 : Blocks (13,43,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨7,
   [0x400100000800078000020008000040000000080000000002000810000080000000100000000005a81000099300000000001a800000001000800000080000000000020000100000000000001000000002040000000001000008000000000000001000000100000800000000000000000000800000001000400100000000200000020000100000000200001000000100000000400000000010000000000200001020000100040000000000000000002000000000001000000100040000004001000000002000000000001000000200040000200000000000002080000200081,
    0x2040000200081020008000040000004000020008000000010004080000400002040000000000020008000000000000000000800000000000000000020410000000010000000020008000040000004000000000000000000000000020400000040000000000020000000000000000080000000002b00000004000000160000000000000080000000000040000000001020008000001800000000000000000000000000000020008000000810200000020010000040000004001000000000001800000000020000000040000000000020000000b80005c0008000000000078000,
    0x4000000008002000000200080000008102000000000000000008100000800000000000008000000000008000000000002000000200000000000004000800000000000000002000000000080000000002000800200000020400000000000004000000000000000800200000000400000000010000000000400004000800000000020590000019010000000000000000000010000000000008002000000004000000000002000010200000000408000000810000000020000000000010200000000400002000000000000040400002000810000000020400002000010000000,
    0x2040000000000000000002000800004000000000102000000004000020000000000000208002000000102000000000000000000000000010000000000000002040000000000020000002000960004001000000100000002c000000000000020003900500000000000020000002500007200000000003d02f40000000001000000002080000200000000000000001000200100000000000000000200080000400000000000000000020008000000010004080000000000000000000000020008000000820204080004800000000b40001a00020008000009000000000,
    0x17025c0000000000020008002000000004000000400004000010004080020000000000000009e00000000100f0000000010000000000000000000130000080024c0400000040000200100000000000001000000000000000100040000000080020000000040800000001020000100020000002000000000000000000000000000000100040000000000020000000000000004000020000100000000200000020000000000800004000020000100000000000041000000002000000000000820000002000000204000000000100040000204000020000002000800204000,
    0x200000020008000000010004000020000000000000200001000c000000000000000010200080000000000040000208080000000100080000200100000000000040010200080000000100040000000000000000000000020200101000000000000010000000000000002000000204081000000100000010200100000000000040020000000000000000000010400000000000004000000200001000000000000010000000000000002040010000080000000000000010000080020000000000000004000000400002000000004000000008002000000000080,
    0x200000000008000000800004080000000002000800200001000000002000000000080000400002000000000000000008000000000004080000000000000000000001000008000000800004080000400002001010000001000008100000800000000000400100000800200000000008100000800000000000000200001020000023000000046000800000000000403000000000200000000000160000000000080000001c020000038000010000080020000000000800001c00000000002000000054a80000000100e0001020008000000000000001020400000000000000000,
    0x40000000000807c000800004000000000000f8000000000100080800200080000400000000010000000000008100040800000000000400100000010000001000008000000000000000000000000000000004001000008100000000200080000401a000000100000000200d00000000004000000004000000000000000010400000000008000000000004000000000100000000200000000008000000000000000020000100000810000000000c00000040000200100020000000000800000000000c00000000020200001000000100000000400000000000000040000000081,
    0x40000004000000018000000800000000000000100040010000000020000000040800000000020000100000810004000000408000000000400000000000100040010004000020000000000000200000040008100000010004000020400000000800200000020008100000000000002000000100000010200080000408020000800000000000000100d8001000003600400000000080000000000000000004000000000100040000200c8000040010000001006400002000000000000000000000000010000000000000000000810004080020000000040000000001000c000,
    0x20000000000010000000000008000000000200000520402900000000000000000008000001000004000000000000080000200000000008000040010000000020000000000800400000000008000017800000000020400000bc080000000000000010004080000000002000000004080000000002000010001381009c0000000000000800004000000400000000400000000000200180000008000000000400080000000000040000200080000400002000000200081000408000040000004000007cf8000000000000080000008000040000004000000008000000000200080,
    0x80000008002000000000000020400100000010000000000000000040000200080020000000000000000000000000002000000200001000000100000000000000000000000ec00000000810201d800000000000010000000800200000020008002010a100000000000000000008050a00000200000000400000000000000000000008002000000000000000400100000000000080000008000040000200081000010100000010000100000000000080000000080040000000000010000080000000002000000000081000413a00000000001d00000000002040000000000,
    0x200000000400000000810000000020400000000010400080000800000000000200000000000000040000200080000400000000010200000000400000040000000000000400100000810200001000000000000010000000000000000000000200001000000000000010200080000400100000810000000020000000000010200000000400000000000200001020400000000010000000000800000000020000000020400000000010004000000000002040800000000000000000000800200000000000100000010000001000008000000800004000020008102000010000001,
    0x408000000000200000000000000040110000000220000000000016edc0000200000000000200000007e04000000008002fc0000200000040000000000010000082000000100000000000000000008000040000000080000000002000000000001020008000040010000001000000102000000004000000000000000010000001000000102000000004000020008000000000000001020000100000000004001000008000000000000000000000000040000004001020008000040010000001020000002040000000000000000000000010000080020000000000000004000,
    0x8800044000000000040010000080020000000000810200000000000000000000000000040400000000810000002000000000040000000080020000000000800060001300000000000010000000000000000000000204000020000000040000000d800200d80000008000000010200000000000000012804a0010000000000404000040000000040000000000000400000000800000001000000000000000000000000400000000800008001040000000040000000080000008000000810000000000000000040010000080020000000000810000001020000000000010000080,
    0x204080020000000040000204080000000100000000200080000000000040000200080000408100000000004000020003300000000200080000198000000000004000000000002000000204080000008100000000200080000000200040000000000000010000000000204000000000002000000200000000c00000000000000000020000002040000000080000400000000000000000000000000000800000001020400000000000004000000008002040800000001000000000000000004001000000002040800000080020000002000000000000000000000000000000001,
    0x2040000000080000c0020000000020008000000010000000020000000040000000000028000002000010204000000000000010000000000000410000000000204000000408000000000000000480010000000240000000000400000001020000000000400002000020200000000008000000800000000020008000000000204000020408000000020000000000408002000000200000000408000040010000000020010002000010000000020400000040000000000000400000000010200000020008000000810000000020000002000000200000000400000040000000000,
    0x200080000200003020400200000010000000000000000000000088000000010200000800000000000002200080000200000020410000000810000000000000000000003a040000204000000400000000000000001007400002000000004000000400100000000000002000400000040000204082000008100000010000000000000000040010000080000000000000010000001000000002000010004081000408100000000000000000000002040030004000000000000000010000000000000000000010204000000400100000000000000000000000040000000000,
    0x204000020000100040000000000000000100000000004001000010000040800000001000000100000000200000000400100000810000001000000000040000204000020008100040810000001000000000000000004001000400000040800000000000000000000000200000000400100000010000001000000100040000004001020008100000010000001000000000040000200000000000000040010000001000003100c40000004000020008000000000000000],
   [⟨⟨-24,36,41⟩,⟨-17,-17,5⟩⟩,⟨⟨-21,14,54⟩,⟨-23,-46,3⟩⟩,⟨⟨-18,16,27⟩,⟨13,13,1⟩⟩,
    ⟨⟨-12,3,34⟩,⟨0,-11,1⟩⟩,⟨⟨-6,-6,59⟩,⟨0,-10,-1⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨-3,2,36⟩,⟨1,2,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨24,24,49⟩,⟨0,-2,1⟩⟩], 0, 0x0⟩)
    b13o b43o b59o l13_43 l13_59 l43_59 s43o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_13_61 : Blocks (43,13,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x4000104100000100000004000100000002f02f0400010400017c0000040001001000001000001040001801000000cc00000730000400000010010000000010010400000400400020400000000000400010400400000000000000410000000000009409410410000000000000400000000000000000130400014c0000000000040001000000000015040001040000000000000015000001000001016000000000581040000040000001001000000001000040001000000000000040000041,
    0x1c00107000000004100000004004000069a0000010000010000000400400000000000114400000000010400000000010400000000000014800000010000000000010520000000000000240240000010010400000000400000000410000000000010400010400400000010000800400000000104010400400000000000000000000000000000000010408810400000000220000000010000000005c1040000000040001017000040000000000001500000501040000000000000040080040,
    0x4000000100000100104100000104008000002e000000001b9e040041040040001000000000001041a00000001041001041068040040000000000c40000031041041040001000000740040000000001000000001040041040000040000040002001000000000041041000000040002040000001000001000001040001ca1040000c80040000001040000000001000000001040000001001000000040040001c00],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-5,-1,11⟩,⟨0,-1,0⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b43o b13o b61o l43_13 l43_61 l13_61 s13o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_47_61 : Blocks (13,47,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨7,
   [0x9004c884d8006801480000000000d0000020000090000003200000000000000010800201e800200000000000000d93b6a00002a86419810000000000000100000800000000006000000f0000012408040000000000000007004a000000000000002e01d810000000000000100000003e040000000d807e0000000023000000000000008000000800145ba66ec8880000000000000015708000000000100000459a012a80001a31240000000000340000001012c09d000000000e80000000000000000100580000000001000001a0000000000003e00780008e000000000001,
    0xda0b6000001544b000000000805d38080000008000000006f01b805abe78000000800000a2300000000000001],
   [⟨⟨-117,-13,124⟩,⟨0,19,2⟩⟩,⟨⟨-84,97,113⟩,⟨15,13,0⟩⟩,⟨⟨-83,-12,149⟩,⟨1,-7,0⟩⟩,
    ⟨⟨-72,97,121⟩,⟨-31,-23,0⟩⟩,⟨⟨-71,-28,153⟩,⟨13,-33,0⟩⟩,⟨⟨-33,113,124⟩,⟨-24,-7,0⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨33,71,152⟩,⟨28,-13,0⟩⟩,⟨⟨43,72,149⟩,⟨-5,3,0⟩⟩,
    ⟨⟨57,103,124⟩,⟨47,-26,0⟩⟩,⟨⟨67,84,133⟩,⟨-5,4,0⟩⟩], 0, 0x0⟩)
    b13o b47o b61o l13_47 l13_61 l47_61 s47o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_53_59 : Blocks (13,53,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x1608000902c0000210803200400000210002090000000000040100422d80000040006c201000000000000000040000301040008602105c0008000006e0080000001304c010023906400004000c40100000000200000008280d82800800106c000002008001000000800000700100220e000d0040000410002106820004000040000400004020003600000086c01040005c4100040002e1004200002100000,
    0x8000004150800100000082a000400d0000080150040006801002a00000100400000200800100420040008000008620004010000104400004000000000400004000800000020000330cc000840100280082800002000001000000803906400080200000010402004000001208000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b13o b53o b59o l13_53 l13_59 l53_59 s53o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v13_53_61 : Blocks (13,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4100004004104000000000000058000004000000100001e00104105600000001e04000000000000001101104000100084084100000000000000001404001e50000100000000105e80000004000000142000000000000140004000004000000000001d40100000000101d40000004000100104000001d00000000100101d0405d70000000400400000007c00000400410400005d77c080100004000000006000000100104000000069a00004104000000000000100004100084084069a,
    0x100000100000104100104004000000000000000004000000001101170000000004005c00100104000104000000100100100004000000000000004100000104004000000104000004000000000104100100000100000004000004000100000000104000004000004000000004004004100000058104104000000000100070000101600001c0000000000400000147c00015000000010000007c1001001],
   [⟨⟨-2,-2,23⟩,⟨0,11,1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨2,7,22⟩,⟨-3,1,0⟩⟩], 0, 0x0⟩)
    b13o b53o b61o l13_53 l13_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_13_61 : Blocks (59,13,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x4000104100000200000004000300000001f0010400010400184c0000a800010010000290000010400175010000008000000410000400000020010000000010010400000800400010c000000000004002ecc00400000000000000410000000000000400410410000000000000400000000000000000010400270400000000000c00010000000000010400250c0000000000000001000001000002001000000000041040000080000003003000000001000040030000000000000c40000041,
    0x1000105c0000006c10000000c00800000410000010000020000000400c00000000000010400000000220c00000000010400000000000010400000030000000000019810000000000000010010000010010400000000400000000c20000000000010400010400800000010000400400000000010438c00400000000000000000000000000000000010400410400000000010000000020000000000410400000000800030010000c0000000000001040000043900000000000000040040080,
    0x8000000100000100104200000304004000001e000000001052640041040ac00010000000000020820800000030c30030c20820800c000000000074000000104105a04002c0000004400400000000020000000010400410400000800000c0001002000000000041041000000080001040000003000028000001040001055580000840040000001040000000001000000032bc0000001001000000040b40001040],
   [⟨⟨-57,-27,89⟩,⟨-30,60,-1⟩⟩,⟨⟨-22,-11,23⟩,⟨0,2,1⟩⟩,⟨⟨-21,53,93⟩,⟨5,2,0⟩⟩,
    ⟨⟨-19,17,22⟩,⟨8,9,0⟩⟩,⟨⟨-17,-2,29⟩,⟨-1,8,0⟩⟩,⟨⟨-13,17,26⟩,⟨-4,-3,0⟩⟩], 0, 0x0⟩)
    b59o b13o b61o l59_13 l59_61 l13_61 s13o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_17_29 : Blocks (19,17,29) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40105301304000004000001700004000004105700000000000004100148100100000048100004000000000001f7c100000178000000005e001000741000740000000000001000040000041001000000040000040000001000000000000001040000000000000000014001054001001000000000041000000000001011001051000000040000000041000000000000041000000000001001001001000040000000000001040000000000001000000001000040000000000000000000000041,
    0x104054054000004000100004000000004000100004000000000002000004000100080000004000000100000000100000004000000000000000000100004000004004004000004000100004000058158100100004000004000000100068000005a04100004000000084102101c00000004005c000000000000000001041000400040040],
   [⟨⟨-7,13,18⟩,⟨-2,-1,0⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-3,7,22⟩,⟨2,1,0⟩⟩], 0, 0x0⟩)
    b19o b17o b29o l19_17 l19_29 l17_29 s17o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_17_31 : Blocks (19,17,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x70000000100000000001c05800000160000000000100004000004101900001900068068000104004000000000000004104004000000000004000004000000000000004004000000000000004000004104000000000000000002104084000000000004000048000048101f0007c0000000000001000400000001040000010000000001000040000000000000001040000000000000000000041041000000040000041000000000001000000000000040000001000000000040000000001,
    0x600000000008000150000010150000000010000000400010000000000010000400170000005c10000000010010000000000000000410000000000410010000410000000000010000000000010000000010400000010400010000000000004c00400404c00000000000400000400400400000000160400415800006c00000410006c000004044000004144000000000000000000004079e000000000740000741000000000001040000001000000001000000014041014],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,2,4⟩,⟨1,1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b19o b17o b31o l19_17 l19_31 l17_31 s17o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_17_37 : Blocks (19,17,37) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x10007000400000807000010000000400020000010000000400000400800000000000400800010000000000000000000020000000010000800800000000400010000000c000300000000000008100000000000000000000000008100002104084004048000048000004000000008001f0000017c00404000004000400000000400000000000000000410000000000020000020400400000000800000000000400000800000000000400000c00000000c0000000000000000000000000000041,
    0x10008000400020000200000000405400550000000010000000000400000000000000800400010000000000000c00000030000000000000000800400000000000000000000020000010010000800800000000010405805810400010000004c104001300000000000004004005a68000100000000000004100000200000008004000004000000000000044000100001100000109e00004078000000000104074000200004001d0005c0040041040017000000000000514000001],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b19o b17o b37o l19_17 l19_37 l17_37 s17o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_17_41 : Blocks (19,17,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x1080110c421004000000000021080000040100400000000802000280080010043408000080200040000000004010c0018000100021080140002108000a00210801008201080000800108020080310440008021],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b19o b17o b41o l19_17 l19_41 l17_41 s17o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_19_43 : Blocks (17,19,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x4008000200000204101704100104004000000000104104100104100100004004001e00105e001001041040000000000080000040001080000000040040040001040001001000001000040040000040081041001000002040000041040041001041001000001000002000000000000000401000400000000000000040000040041000040040000000000040000040001000040001040040001000040001041001041001000040040002000002001001041001000040000040001041001001041,
    0x4104100100004000104000000000004000000004008008000004004000100104000104000104100004074000104005d0010400010410400000800000410010010000020410150000000000000000000150800400000000110004400000000010800000000020000000800000000020800800010020000010000000000010000800010000000010400000000010000400010000010000400000000010000400000400400400010010410010400010000000000000000000400420800400015c0,
    0x100000104100000008000104004200100000104104000070104004100100100001c0410000400400000400410010000010010010020010000400000000020000000010400400400000010410010010010000800415800400960410010000020000020000000400005000140000000010410400400000400010010010010010400400000407c104100100101f001000041040040001041001001001000000000012040000000000080480000040040000001001001040041041040040040000,
    0x4000004004008000100000204100004104084004104004104000100100002104000000000004000000004100004000004004080100104002004100004100004004000104004000104100004104000004104004100000100100004100000104104004004100100000100104000008000105a6820010000020410000020010010800000000000000400000000400400010010010000010410400000410400410410010000000014c00020000004c0000000000000040000001040041001040,
    0x40000041041041040001000000041000080041040040040001001000002040040040001041040001040000041000000001001040000000001],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b19o b43o l17_19 l17_43 l19_43 s19o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_19_53 : Blocks (17,19,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x1a000200003b0001b0682108800980160003300400b040000014c88210873400000004000041290017088000deb50440004a400022000000ad400080010030208301000010c4000841b1023b00000002009d00000213050000001a8040000000804410e800080200032000017c802105c00004010d801c0000c02c0],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b19o b53o l17_19 l17_53 l19_53 s19o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_17_19 : Blocks (59,17,19) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x4041028a04099020408102040923a092814804101020410202041010208081020668103180ac020408152040c30205501560408103280810204082024c09c0205082020408122040c102040827c05b0202bc08105500810604133020c10174d4101a6040818e040a8020568102040c402080820548081640dd810205a013c0410102540810204a1f0204101020408140400810404081020410103400810204082020808202040a24e080810606b8172c010102080810209ec20204101040aabf0205b81020570302040c0300660102040810404082020410202080a60205196,
    0x41b803580bc02040b1],
   [⟨⟨-44,11,46⟩,⟨0,21,-5⟩⟩,⟨⟨-44,51,51⟩,⟨22,19,0⟩⟩,⟨⟨-39,-24,71⟩,⟨72,-120,-1⟩⟩,
    ⟨⟨-29,-14,56⟩,⟨-1,2,0⟩⟩,⟨⟨-26,4,59⟩,⟨-29,-203,1⟩⟩,⟨⟨-24,1,81⟩,⟨0,1,0⟩⟩,
    ⟨⟨-21,44,69⟩,⟨-21,-10,0⟩⟩,⟨⟨-19,26,56⟩,⟨-11,-8,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 71, 0x3000029062080001f80000031002000003e40000040004000007c1400010031040000ee2800020062080001c80000031002000003840000060104000006f0000010601040000d80140020c020002019c01800200020000032ca00008018820000609400010031040000b70140020c020002015a0000030082000002a806000a400c400804d80c520c0010020008c000a41800200400104000c020002000001fc06014830080008038000520c001002000660140020c02000200b800148300040080014800180400040000027808018800080000049000a4180020040007e0180020002000000f0c028080188200001680001880008000002a000c520062004000360000030004100000600000040004000000b800400c0208000001100000180020800001c00006200020000002c05000830080008000800000800080000000⟩)
    b59o b17o b19o l59_17 l59_19 l17_19 s17o s19o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_17_61 : Blocks (19,17,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x108100100004000094000002500000000000004200004000100100000004200100100002700008000100100100000004000100002700100000000204004000004000000004200100100000000100100000000000000000000004100000000100100000100104000000004000000000000000000000104000004004000000000000100000000000104000000000100000000000100000100000000001a00008000000000000009701701a000000000000000000040000000000001000041,
    0x70106101c0410000400610000000400000020000810010400400000400000400000000400010000000400010230000000428c00000000000010000150010410000005400010000000000000000000400400405005000000410000000000000000410404010010100000000000000000400000000010400010400000000000000000000000400000410000400010010000000000000000000000006c00000025820000000160000006c0000000000001040040040000000000000000040000001,
    0x100100000000100000000004000000004004000004100000000004001d00000174180104004000080000000000004000008100004108100000000100000004000100100079f01f041001780000000040000000000013001001001013040040000000000000000000440001041000040011000000000040000000000001001080001001081000000001000000040026000000002000040040040040000040000980880880000000040041081001000000000000000000000000000,
    0x1000002040001000000040900024040000000040000002000081000000040040000041040000040000000040040000000000000001000000000012000000040041000000040000000481000000600000018000642000000080000000000640000000000001040000000000000000000041040000000000001040001000],
   [⟨⟨-44,11,46⟩,⟨0,21,-5⟩⟩,⟨⟨-29,-14,56⟩,⟨-1,2,0⟩⟩,⟨⟨-26,4,59⟩,⟨-29,-203,1⟩⟩,
    ⟨⟨-19,26,56⟩,⟨-11,-8,0⟩⟩], 0, 0x0⟩)
    b19o b17o b61o l19_17 l19_61 l17_61 s17o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_29_31 : Blocks (17,29,31) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0xd001b0001b04010526000013004400040008001080188862106001086c1a82d50040000001082a0054000080090419cc800084219800104c38000210e00108619c8020006000024110412000000001400000100200041400000800220000180000004020022088001],
   [⟨⟨-19,-9,21⟩,⟨-1,2,0⟩⟩,⟨⟨1,21,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b29o b31o l17_29 l17_31 l29_31 s29o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_17_37 : Blocks (29,17,37) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1000040040000480480001000000040001000001000000040000040040000000000040040001000000000000000000001000000001000a00a0000000004000100000078001e0000000000000410000000000000000000000005010000010405000400400000400000400000004400010000014400400400000400400000000400000000000000008e300000000002b00002b0400400000000400000000000400000400000000000400007c00000007c00000000000000000000000000009a6,
    0x100004004001500001500000004004004100000002200000000088000000000000004004000100000000000070000001c000000000000000040040000000000000000000001000001001000a80a8000000000104058058104000100000004104000100000000000004004005a6800010000000000000410000010000000400400000400000000000000400010000010000014100000400400000000010400400130000400130005c0040041040017000000000000041000001],
   [⟨⟨-18,-3,22⟩,⟨0,7,1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-1,4,4⟩,⟨-1,0,0⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨13,18,18⟩,⟨7,-5,0⟩⟩], 0, 0x0⟩)
    b29o b17o b37o l29_17 l29_37 l17_37 s17o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_29_41 : Blocks (17,29,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x44104821002400080005801006c000400080200c021008008080000020982610000110402086c000016000210000000020900410c8000882004c33000000804208002800200043008800004010000008017b80200042000400082f70000000021000010003ad040000020084000035a],
   [⟨⟨-1,4,4⟩,⟨-1,0,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b17o b29o b41o l17_29 l17_41 l29_41 s29o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_29_43 : Blocks (17,29,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨7,
   [0x5c011000100f80363c60080a0c00000000052000004600a0a8044000000002f00000004d2c71a0100b80008200080b2ec000027c05100040000001fb10002280badc0190000980009000000000000002400a8ab000840594e0001e200001c000268000b4000004205edb00019c300e400002000009e0001b0301ad82e0400000017ba0000e8098000008e8c0000000000be514800000000a60000000000550124900c20002b000128000000004d296560000000000000000000620044000000000000016a700000109600063ae00000],
   [⟨⟨-111215,-31073,122183⟩,⟨-6677,23898,0⟩⟩,⟨⟨-101665,67493,115637⟩,⟨-24031,-36198,0⟩⟩,⟨⟨-93833,58415,126673⟩,⟨21403,34380,0⟩⟩,
    ⟨⟨-70855,-803,152453⟩,⟨206,-18177,0⟩⟩,⟨⟨-68053,19745,152453⟩,⟨-8632,-29751,0⟩⟩,⟨⟨-62897,42947,149875⟩,⟨-18873,-27640,0⟩⟩,
    ⟨⟨-47945,40633,155927⟩,⟨2095,2472,0⟩⟩,⟨⟨-31073,40633,160145⟩,⟨16929,12946,0⟩⟩,⟨⟨23183,58415,155927⟩,⟨-6448,2559,0⟩⟩,
    ⟨⟨32635,62897,152453⟩,⟨-5036,2613,0⟩⟩,⟨⟨35287,67493,149875⟩,⟨13779,-7204,0⟩⟩,⟨⟨49447,50755,152453⟩,⟨-13232,12891,0⟩⟩,
    ⟨⟨57943,107395,115637⟩,⟨-18618,10045,0⟩⟩,⟨⟨61763,109907,111215⟩,⟨34871,-19596,0⟩⟩], 0, 0x0⟩)
    b17o b29o b43o l17_29 l17_43 l29_43 s29o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_29_53 : Blocks (17,29,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x401000010840008421000000000080010000200040000020004200002108400084010802008001084010040000000002000400000400004000002100400084010842008400000210840108000004210040000400080200802100000000000042000231000010000000000000008c42000000000210000000000a500000000000000040008294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b17o b29o b53o l17_29 l17_53 l29_53 s29o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_29_59 : Blocks (17,29,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x10000000000000000000400000000000000010000000000000000000000000000000000330000000000000000330000000000000000000000000000000400006400000000000000010000000000006400010000000408808810270400009c0000000040000000074000d010000400010000000000404c0000a9300000100200002a000000000040015000040000568000a0008000000000004000000080000001d01d000800000000000041000900064000001000000941000000940040,
    0xa6900000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000004000000000001b0000000000000000000406c0000000001001000000000000000000040000000000000000000000000000000000c40000000000031000000000000000001000000000000001000000000001000000001040000000000000000000000000000000001040000000000000000000000030000000000c00000000000000000000000001000,
    0xb8000000002e00000000000000000000000004000000004000000000000000000000000004000000004100000000000000000000000000000000004100000000000000100000000000000000000000000000000100000000100000001a04000000001a00000004000000000000000100000000000000000108000005000002d010b4000000000000004003800004000000103804000000000000004101c000861000001000040000000000000700500000042000001014000000,
    0x40000000000000000000000000000000000000000000000000000000000000000040000040000000000000000001000000000040000040000000000000000001600000000600000040000000000000000000040000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000040000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8e60000400230010000000000000260000410010000000000000000000400000000000010000000000000000000000000000010000000400000000000000000000000000000000017800000400007df000000001000000000780011000040000081000000440000000000b2c002000ac00004810000004ab000000000040d40000040000001000000d41000000000041000000000000040000001000000000000000032000000000000000c80000000000000000001001000000,
    0x10000000000000400000010000000000000000000000000000000000000000000000000000000000000000000000010000000400000000000000000000400000000000000000000000010000000000400000165800000000000010000000000000000000000400000000000000000000000000000000010000000000000010000000000000400000010000000000000010000000000000010000000000400000000000000000000000000000000170400000005c1,
    0xbc000000000000000000002f000000000000000000000000000000000000000000000000],
   [⟨⟨-169,2,172⟩,⟨1,85,0⟩⟩,⟨⟨-128,31,202⟩,⟨-8,-33,0⟩⟩,⟨⟨-118,121,172⟩,⟨-40,-39,0⟩⟩,
    ⟨⟨-58,31,232⟩,⟨8,15,0⟩⟩,⟨⟨-31,118,208⟩,⟨19,5,0⟩⟩,⟨⟨-8,2,241⟩,⟨0,-120,1⟩⟩,
    ⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩], 0, 0x0⟩)
    b17o b29o b59o l17_29 l17_59 l29_59 s29o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_17_61 : Blocks (29,17,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x59100000104004100000004004001644104000001104100104101c81c0604c04c000144000004004054000100005c51c0557540400407410400005800400000410405010410140000160000000400010100000410528100207410004807410010010400100010010410100400400000400005d70000005400010410000400150010000000415d700100000100104001200104100000048100100069a0010000000010400400404c04c000004100169a],
   [⟨⟨-4,11,16⟩,⟨-3,-1,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨4,4,19⟩,⟨0,5,-1⟩⟩], 0, 0x0⟩)
    b29o b17o b61o l29_17 l29_61 l17_61 s17o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_17_37 : Blocks (31,17,37) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x400b002000020b000100000080010000100000080000802000000000200800100000000000000000400000010002008000000200040000020004000000000021000000000000000000000840006c20d802090000900000800000020064000072008200002000800000020000000000000021000000000100001080200000008000000000800008000000000800008000000200000000000000000000000021,
    0x400d0020004000680000020a8035000000040000000080000000000020080010000000000080000040000000000000802000000000000000000400004010002008000000010802008420004000026108013000000000008020084200040000000000210000100000080200002000000000008800100011000010e000083000000000420b80010002005c00080200842000400000000029400001],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b31o b17o b37o l31_17 l31_37 l17_37 s17o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_17_43 : Blocks (31,17,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x4000100104100000004100004000100100004004102a0000400000000010000010010000010000410000009c100000000004000000104002700000100001800004000004004060100004100000004094000000004002500004100000100000000058004058100000104000000004100000004000100004100104000004104000004000100104100004000000000000004000104000100000000004100000004000100000100000100100000004004106b000041000040000000001000040001,
    0x400000000200400400000010010400000000000014400000400130000000010000000000400400400010170405c00000010000400000000010000400240000240000400400000018c000004002300000004100000000100000074000000000104004000100104000000000168001a040000000001880000000001000000062040000014000000040001040000040000001001000000000000000000541040000001000001040040000000480000000001041000000041000000040000040001,
    0x100098000100002600104000001b00104000000000004001b041000000001040000001000001000041000000050000000000000000041040000001041a00040000000040001040000000001040000001000000040041000000041000040000000041000040000001041000040001000001040041000000001000000040000000001040700640001001000641000001000040000000001000000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b31o b17o b43o l31_17 l31_43 l17_43 s17o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_17_53 : Blocks (31,17,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40000000000001000000000000000000000000000000000000000000001040a8000000000000002a000001000000000000000000001040000000000067000027000000000040000018600000000000000000040040940000000940000000000580000000040580000000000000000001000040000000041000000000000000000000000000000000000000000040000000040000000040000000000000000000040000040000000040000000ac0ac0000041000000000000000000041,
    0x101c01c0000000010000000000000016400000000190000000000000008000008000400400000000000000110000400000004410000000000010004c00000000530000000170400000000005c000000000000100000004090000090000004000100000000002300000002374074000000100000000100000004000001a00000000001a000000000040001022000000000000880000054000000000000000000501000541000000000000000000055040000480040012000000,
    0x260000410000000000000260006db000001000000000000000000040000040040001000000000000400000040400001000000000000040000001000028000000028000000000001000000000000001000000000040040000000000000000000000000000000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b31o b17o b53o l31_17 l31_53 l17_53 s17o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_17_59 : Blocks (31,17,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x400000400400000000410000010000400019c0000000040067001000001040018001000000001000000600000040041040025025001001001000000000001040001001000000000040000000040056000580041000000000040000000000001040000000001000000000001000000000000000001000001001000000040040000000040041000000001040041001000000001000000000000040001000040000040000000000000ac0000ac0041000040000000000000040000000000040001,
    0x400000240400230400000010418c000004100000004000004100004100174101d000040000000040040001000040681040680000041000000000000040040001040000022000001000880040040040040014014001001000000000000040000001040000540040000000540000000040040012000000001041000000040000001480000001000000001040040000041000001000000000040000000000000000001000000040000000a8000000100100004000000002a040000001040000000,
    0x40a2800000000000104000100000004000000104000000100000104004000000004000000100100000104100000000100000000000000004000000004000004000000000071c0400410400410010000400000000000400010400000000410000400400000190190000410000600000410010008000400010000400010000400404400000000400400110000000404c00010400000130000000400000000400405c0001000001001057000000001000000001040000040040000040900,
    0x98000004104000000106600004000100000004000004105b0000010000010006c0000000000000000001000000040001000001000000400000041001000001000000400001000000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b31o b17o b59o l31_17 l31_59 l17_59 s17o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_31_61 : Blocks (17,31,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x40110000140044400048040108004410500100001110118004610000441040005044401111441010004551111404010101145505405040051140050041205000,
    0x504540004444454510051000114115010054041404005041105512],
   [], 0, 0x0⟩)
    b17o b31o b61o l17_31 l17_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_37_41 : Blocks (17,37,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x2004c1300401000000043600000b0820004000800004800006400800000001004000800000000040000802080000080200064000012080000003304c20080000000108000000010000000000b00200d8220000008020804000001000020080001002100417b80020800100001002f70802208000080200001ad002000402000200835a],
   [⟨⟨-1,4,4⟩,⟨-1,0,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b17o b37o b41o l17_37 l17_41 l37_41 s37o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_37_43 : Blocks (17,37,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨7,
   [0x8800000000408000000010000000000000002000000000000000000000000010000000020000000000000000000020400000000000000000000000100040000000014000000000000000004001000400200000000001c800000000000000200000000000039000008000000004a000000064000000400000000000000000000008100040000000000000000000000800000001000000000000c000000000000080000000000040000200000000000102000000000001000000000000000000000020000000000000004000000000000000800200080000000000000000000000,
    0x4001000403300000000000000000000000000810004000000238000000000400000000408100040010000000000008002000000000001000000000001000000080020000000000000040000000000000000000000000000400000000010200000000008000000000204001000000100000000000000000000000000010000000020008000000010000000000400100000010000000000008100000000000001000000000000800000080000000002000000000000020000000000000000000000400000000480004001000000000000000000080000000002000010000000,
    0x404900000000000000000008000000010000000000121800000000001c00000000000e00000008000000000002000000004080000000100000000000000000000002040000000001000000000000000400000000408000000010004001000000000000003804000000001e0004001000000000001000001b8000000000000037000000036000000004080000002700000000000000020008000000000000000000001100000000200080040000000000000004000000008000000000004001000000100000800000000340000000040800000026000000000cc0800000000,
    0x20008000000000000000000008000000010204000000000000000000200000000000100040000000000000008000000800000000020008000000010000000000008000000010000000000000100000800000000000000000000800000000000008002000000000000020400000000000000080000008064000320004001000000000000000000081000401f0000e80000000000000000000001000000100000800000000000000000000800000002000400100000000000000000000100ec02c000403a00000000000080000008100040000000082000000000000000000081,
    0x7c0008052040000000000000003c000008002000300004001000000000018000000080000000002040010000000000008000000002600000000400000000000000001000008000bc0005e04001000000000000010000000000008000000010000000000111600000006a0000000080350000000000000000000800200080000000100000000000082000008002000809600000000000000000000000000000008000000800000001000408000000000000080020008000000010004000000000000000000000080000000100000800000001000000002000000000001,
    0x2000000000000000400000000000000000000000000540000004001000000000000008c04000000000000040010000100000000000d800000d80000000000000008100000000204000000000000000000000000000000000040000000000000400100000800000000020400000080000004001000000000000000000000000400000000010000001000000000040000004000000000000000810000000000000000000000000001000008000000000200000010400000040000000000000008002000000000000000008000000000000080000000100000000000081,
    0x42000000000000000100000000000000080020008000000000004080000000000000800000080000570000057006200000020008062000800000000000400000000807e00000000008000f4000000140000000800000000020000000000000000080000000068000000000100000000000d00000000080000000002000000004000000400000000000000080000008000040000000100000000024000000000080000400000000000000080020008000000000000000000250000000800200080020000000080000004000000008000000000404000000000000000010000001,
    0x8000000004600000005c000000400000000800200080],
   [⟨⟨-80657,-16551,81883⟩,⟨-71,346,0⟩⟩,⟨⟨-69623,-42103,82851⟩,⟨-1458,2411,0⟩⟩,⟨⟨-69623,-1839,92917⟩,⟨-71,2688,0⟩⟩,
    ⟨⟨-68957,-41437,83739⟩,⟨18871,-31404,0⟩⟩,⟨⟨-63197,-63197,74139⟩,⟨0,-22136,-18869⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨35677,63197,90651⟩,⟨-25598,14451,0⟩⟩,⟨⟨41437,41437,100251⟩,⟨0,16696,-6901⟩⟩,
    ⟨⟨53137,64461,80657⟩,⟨7588,-6255,0⟩⟩], 0, 0x0⟩)
    b17o b37o b43o l17_37 l17_43 l37_43 s37o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_17_37 : Blocks (53,17,37) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x100070004000004070000100000004000100000100000004000004004000000000004004000100000000000000000000100000000100004004000000004000100000004000100000000000004100000000000000000000000004100002104084004048000048000004000000004001f0000017c00404000004000400000000400000000000000005d700000000000100000104004000000004000000000004000004000000000004000004000000004000000000000000000000000000069a,
    0x10008000400010000200000000405400550000000160000000005800000000000000400400010000000000000400000010000000000000000400400000000000000000000010000010010000400400000000010400800810400010000004c104001300000000000004004004208000100000000000004100000100000004004000004000000000000044000100001100000105e00004078000000000104074000100004001d000080040041040002000000000000514000001],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b53o b17o b37o l53_17 l53_37 l17_37 s17o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_37_59 : Blocks (17,37,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1000000000000000000000000000000000000000000000000000000001000000001000000000000000000000000000840000001000021040000000040000000000000000041000001000000000000001000000001040000000000000000000000000000000000000000000000000000001000000000000000040000000000000000000000000000000000000001000000000000000000000000000000040001000000000000000000000040000000000001000001000000000,
    0x1000001040000000000000000000000000001000000000000000000000001040000000000000001000000000000000001040000000000000000000000000040000000000000000001000000000000000040000000040000000001000000000000000000040000000000000001040000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000000001040000000000000000000,
    0x1f01f000000040000000000000001000001001000000000040000001000000000000000000000000000000000000000000000000000000000000000040000000000001000000000000000000000000000000000000001000000000000000000001000001000040001000000000000015000000000040000540000000000001000000000000000000000000041000001001000001000000000001000000000000000000000000000000000000040040000000000000000000000000000000,
    0x4000000000100000000000000000004000000000000000100000000004000000004104000000100000100000000000000000100000004000000000000004000100000000000100004000100000000000000000000000000004000000100000100000000180000000000000004002000000100000000001a00100000000001a000001000000001000000000000000000040000000000000001000000000000040000001000001000000001000000040000040000000000000000000000000,
    0x1000000000000000000000040000000000000040000001000000000000000000040000000000000000000000000000040000040000000000000000000001000000040000000000001000000001000000000000000000000000001000000001000001000000000000000000000040000000000001000000040000000000000040000000000001000000000000000000000001500000500000000000000000000000000000001000000000000000000040000000000000000,
    0x104100100000004000000000000100000000101200000000000000000048000000000000000000000000004000000000000000000000000000000000000000000000000000000000044000000004000001100000000000000000000100100000004000000000000000000101d001000000000740001000000000000000000000000000040000001000040000000001000000000000000040001000000001000000000000000000000000001000000000000000000001000000000000000000,
    0x100000000100000000000000078000004001e000000000000000000000000000000000001040000000000000000000000000000040001040000040000000000000040040000040000000000001000000000000000000000000001000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000000000001000000000000001000000000000000000000016000580040001000000000000001,
    0x4004004100000000000000000000000000000100000100000000000000000001c0000000017000010005c00000000000000000405c0001040000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000041040000000040000000000000000040000001001000000000041000000000000000000000000000000000001000000000000000000000040000040000000000000000000000000000000000000000041000000,
    0x40040000040001000000000000000000000000000040001000000000000000000000000000000000040000000040000000000000000000000010000400000000000000000000001000000000013013000000000000000000001000040],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b37o b59o l17_37 l17_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_37_61 : Blocks (17,37,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8022000200000200001000000800000020000400000008040000010042100000008000040008000004410000008401080210842000020000010800100000804000002110001000220001008400080001000010400000010000100000084010802200422000200842000000002310000010402084010042000000000208c401000000040008000084200804108800a5000000010002108440000400800100694,
    0x80020840000001100000000000021002020000010421080010040004001080000880000000080000000000401088200000000421084200002000421000010000008000],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b17o b37o b61o l17_37 l17_61 l37_61 s37o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_41_43 : Blocks (17,41,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x104000192400004001500005800100100104004104168004000000000000071200049c00100000004058104104105700000004004104000000074005144004000000000001d0004c08800008810130010400000410004c074000000005300000000001d00101500000000002080000000101500104100101b001001000640040041041000040001000025054500040065000041881000892000481000000001000000041011441025040040000025000041400000040001924000400040000,
    0x2081450100100000000040004070000001c000400000040015001],
   [⟨⟨-21,-11,24⟩,⟨1,-2,0⟩⟩,⟨⟨-3,3,5⟩,⟨0,2,-1⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,
    ⟨⟨16,21,21⟩,⟨4,-3,0⟩⟩], 0, 0x0⟩)
    b17o b41o b43o l17_41 l17_43 l41_43 s41o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_41_53 : Blocks (17,41,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x800100000080000042008001004000002080430084000000108020000000000108000000200000008400000010040100400080000800000400000000000000021080200042008420002010402000001000010000100001004000802000401000200000100020080000040100400080000000000000080010800108231080000040100001004218c40008420000000002000420a500100401080000002100294,
    0x80000840000001],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b17o b41o b53o l17_41 l17_53 l41_53 s41o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_41_59 : Blocks (17,41,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x80010000008010004000000008421000200002100020000000002000620000200002088000000000042100400080000040000400000000840100220000000000088001000000868000001000000000000400a0000084010000000000000000840008021080000000108000004200002000400080000000000001004200040008400004000040000021000000002100400004010000000021000200802000000,
    0x28000020080010040000000a00000000000410000000002000030080000800100420080200000000400000000002000000084010840000001004000000000010],
   [⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b17o b41o b59o l17_41 l17_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_17_61 : Blocks (41,17,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x59200000104004100000004004001648104000002404100104101d74104104090000104000004004088000100004106004106204004080104000058004000004104040104101000001600000004000102500004104104101c7010009400410010010400130010010410130400400000400005d70000004400010410000400110010000000415d700100000100104001500104100000054100100069a00100000000104004004050050000004100169a],
   [⟨⟨-12,3,68⟩,⟨0,23,-1⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨12,12,67⟩,⟨0,28,-5⟩⟩,
    ⟨⟨13,48,48⟩,⟨-11,3,0⟩⟩], 0, 0x0⟩)
    b41o b17o b61o l41_17 l41_61 l17_61 s17o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_53_43 : Blocks (17,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4168181a440880000010000000041ac003000000002b000000a0001800000000000002860001e013000018000041001026001600000b40b8000000000000000148102d00000000000002a00002a580000580640000a400006400290000000000000000000170005c0ac000000000002b000b4000000000000068001a00002d00000000000002a04002a000440071000013b80b0000000102c001000000000054a00000000000000000028071000000a40040040029030000540000,
    0x1b0100210408c100000001b00100101b000000b0000000002c01b0000007000400400408c100000058054058000005405705d5c00400000000008806400000000006410017c0026481001000040],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,3,5⟩,⟨0,2,-1⟩⟩,
    ⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b17o b53o b43o l17_53 l17_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_43_59 : Blocks (17,43,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x10010000400010000800c00020000000800000000400c1000040000001000000001041000041000000000040000001012000012000000000040001000000000001000000041000000001000080000000000001000001000080000000000000000040000001003001000000080000040001000000080001000001000000040000000800000000800001080001002000000000000000040000000001000001001000001001000000080000000001000001001000040000000000081000080041,
    0x410000400430400400010000010000c004000000100104000100004200000000004004000000000000001c00000000000000004104000001c0000000400400010000010000000000000000000000420000010000000000400000000000000400000000410000010000000400000000000400000000010000000010400400000400000000000000000000000000400400000410800000400400010000010010000000000400000000c0000001000000000040000016000580040000000001000,
    0x1000000040040000040080000042040000000000000041000040000000000040000000001000000000040000040000000000040040000000000000040000000040000000040040040000041000000000001000000000000040040000001000000001000000001000040040000000043680000681000000000000000001000000000080040000001000000000040001040000001040000041000000040000000001040000001000040000000000041000040041000000041000040001000000,
    0x4100000000000000004004000100000000104000000100004000000000004100100000104000000000000000000000100000000000004100000000008000004004100100100000100000004000000000004000100100000000004000004100004000000002b06b000000002000000041000080000000000000040040040000000000000040040001000000000000000040040000002001040000000000000000000040040000041041040001000000041000040040040000040000000,
    0x1041000000000040040040000001000001000040001002080040000000000001a8000000102a000000040000000000000000040001001041000001000040040000000000040000000000001001000000040080000001040000001080001000040000040000000000000000000000001002000000000080000000000001000040001000000040000040000000040001000080001000000000001000000040000000000040000040000041000000001001000041000040000040080041000,
    0x800000400800000010010000400000000000400010010000000000000010400800000000010000410400000020010000400400000000010010400400000010010000000000000000000130404c10000000000010000000000000c0000041081000002000001040040000000001001000000000000000001400000000000400000040001000000000001000000000000041002000040000000000001000980040000000000001000001000980000001000000040040000000040,
    0x400000000400000400010400000000400400400010000000400000000400010000400000000000000400000000010400000000000000000010000400000400010800010000400410000010000410000400000000010010000400400000000c10000400000000000010000410000010000000400400000000030180000000400000000016000000000400000010400000400010000400800000000c0000040000000040000001040000001001001080040000000000002041000000000000000,
    0x40000000040b0004000200000000002c000000002001040040040001000000001000000000041001040000000002001000002000001000040000000000000000000000000001001000042000000040040001001000001000000040040000000040000001000000000000001040000000040000000001000000001000000040000000040000000000000040001000041000000001000001000040040040000000040000000001000000001040001000001000000040000000000001000000041,
    0x1000001000000040000040000000000001003001000000040000001040000000040001000041001000001040000000040000000001001001001000040000000000040000040041000001001000041000000040040000040043000000000001000001000001040040001040040040000000000001001001000001001000000040000000000000001000000001001000040040001001000001001000040000000000000000000022000000000000000062001040040000001000000001001000,
    0x400000000010000000000400000000400000410010000000000000000400000400010000000000010000400000000400010010000000400000000400400000000400005c00000000c1000017040000000000001001040000000040000001040000000040001000041001000000000001000040000040000001000000000040040000040000000040040000000001000040040001000040000040042001080001000003000001040000000000040000040001000001000000040000000040040,
    0x40000040040000000000081001000001000000000000001000040040040000000000000000000000040000040001000001000000000000000000029000000042080a400000000000400000400400000c00800400410000000000000000400410000400000010000000000000000000400400000000000010010000000000400000400010000400820000410000010000400000000010000007c07c0000000001000040000000080000000081001068000000000a00000000081000000000,
    0xc00000010000000410000000410000000010408400210000000000400000000000010000400400010000000030400000010000010000000000030020000420400010000000000010000000000000000000400010000000000010400400020010000410000000800000000010c000000200000000004000108100000000100000000100000001d000000741000000001001000000000041040000000000000000040040000000002000001000001000040000040001000040041040001000003,
    0x10400000008c0000000000001001000000040000000001041000040000000001000000b410000000800ad00004000078000000001e000041000001000000000000000080001000000040000000040000000001040040001002000002000001040000001000000000000001000001000001080000001000080080000000000003040001000000001001000080000000000000000000001000001001080080001001000001040000041000000000000000000002000040040000000000001000,
    0x400010000000010010000400400000000410400000000000000000000000410000000410000010000000010000000400400000000400010010400000000010000000000000000000410000400000010000000400400400000400000010400000000000000400400400000000410000400000010000000000010000000400000010000000000000000000010000000400010010400000020000000400000400000810000000000000020010000800400000000410000010400000000010008c0,
    0x410400400000010000c104000000100000004004000000000100008004000104100000000100004001b0000000400c00006c00000000010000000000c0000041040000041000000040040000001001000000000000040000000041000000000040000040000001000000000000000040000041000000040001000000000000000000000000040000001081000000000001000000080041040000001000000000000001001000000041040000040040000040000000000000000000000000001,
    0x410000000400010010000000400400000020000000400000010000000000410000c0002041000000000000040000000001040000000041000001040000000000000040040000001000000001000000041000000001000040001040000000040000040000000040040000000041000041040000001000000001040040000040000001040001001000000040040040001000000041000001000000000001000000001040000040040000041000000040000080000040000001000001000000000,
    0x1001000040001041001000001000000000000000000001000000041000040000000000001001000040000041040000041000000000000000000041000041000003000000000000002001000040000001000001001000000000001001000001000041041000041000001000000000000001001000040000000000001000002000000040001001041001041000000000000000000041001001000000000000001000000000000000001041000001001000000000000000000001000000000,
    0x41000040001001000000000000001000000001001000040001040000001000001000000040000003001000041000001000000001000041000040041001041000003000000000000001001001000002040000000000000000000040000001001000001000001000001001000001001040041000001000002000000001000040000000000001003000001000019019000001000040040000000000000],
   [⟨⟨-16,19,19⟩,⟨-6,-5,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-4,1,31⟩,⟨0,1,0⟩⟩,
    ⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b17o b43o b59o l17_43 l17_59 l43_59 s43o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_43_61 : Blocks (17,43,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨2,
   [0x41800190010000500019001000510002180000005400100010010100929001001420042100040001503200010110100411014010050011001112001000200100,
    0x100002013040004040105044000000011100400000400051004000000005400001010000250100042000060010000510001000000040000650100001100,
    0x40041041005001000100000010400140000005010014410000400001000800090500040000000050001810000004000140000050100010100051000014000415,
    0x50004010400415000101100042100040004510200001800000500110005050440010040005001001000044500000900081410050000041105045000100114100,
    0x1000414001004181001000100111105100010410410014005001110504004001004000050400100105141040010040004500001002041440015100002009042,
    0x4240408050000110400405010122400040101001004400000101041040010000514410000041040000400000501081100040040400014000008110451400104,
    0x40800001110000000000104000441040021118404000001010504404050001554400400010040004040001010a040040000000004400000001084440009000,
    0x14005001004004400000101000040040021500044100000064004040000104400040000010100040404000040004400000022000440000001040004000000240,
    0x504500011040015100041010000051004000800001540021100040140000014000014400011400155000420240019040001010001501400111000114140000,
    0x100000190404010040005000001010001500000101040010000000180005040000010001100000000400050104000104000400400100420040005010000114,
    0xc000000045080140001000400414000004110001004011000402000400405040001440040000000000011000400018001402000100440090400010044000000,
    0x40400045000010040004040401000010400004500001041404000040000450081004000805000540001004400040000004010004400010400088000400040508,
    0x118108140c0401000000400000104204640000190000040000010000100404001018120500000142402004010c00101401005000000040104000445,
    0x50004004040200451000001000100700081400018050402000001000041614000040504002021848000010101286000040410104140100110021844040009200,
    0x40404000014504000040100414514040000544400400400040006040000400414104000000000450000006004544000440104040504040020100400404005020,
    0x108000004000014000004400019000100040001440000010400110245801000804040104140440404014010000010401040004404040044100000205444,
    0x14401000080014040000504001144000004000100001000040011400100140000048000044000104800000400018000100444000040000000000050001000,
    0x40400011010014410011000001000000110900040800010050000410011004000044000110100000140200140000500020050400180402005400014040100504,
    0x10010005000440001100000200800110000024400000000000005000000400000100110000004090010108001005000100600100400001050014410011108001,
    0x100040000440010104000040001000000204],
   [], 0, 0x0⟩)
    b17o b43o b61o l17_43 l17_61 l43_61 s43o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v17_53_59 : Blocks (17,53,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x220400006008800000410404d8020000000053000800600000000000012001001a289c00000010000270404800000000000000000010000009010160005a40410230000400000018c00400000000190190010005e50250000010000570010000000000400000000406809c0680040001027000000040040001000000440000001900ac0051ae40009804c0000a28000053026040001000001000001000014014000062000000ac1880ac1000023a810005400008c100154000006a000000,
    0x40000000101b74001d0000004006c000100098000004001b0010000260010006c000000100100000054074001d00154001600058000071c5c001401400000101700000100000000001200002000004000000080000005949900071c001000680440680000040000011000000400aa502500004004000000040102a001000000018040000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b17o b53o b59o l17_53 l17_59 l53_59 s53o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_17_61 : Blocks (53,17,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x2010000108021000000802004021080000042100421004360e72008001b0000080200800100038c0439c84200802108000800200002108021084010001000000080010040008438c580108400082c1004010800100401084010802000020002310000008001084000800100400000218c401000010042000401084000002100400a5001000000042008020080200002100694],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,2,2⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b53o b17o b61o l53_17 l53_61 l17_61 s17o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_17_61 : Blocks (59,17,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨7,
   [0x202a400100000800002780000004f000000000000000204000020000100980000000c38000400100000510000080000402c0004000000008000080000144023000000000d40802c00000020000000000810004001000000000040010000000000000000000000000081000000000040010000001000408000000000200000000000000000000000015040000002000800000000000000100000000000001040000000000010000000000001300000010000000000004400000800000000000000003040410110000000000000000000000080000000000000010000081,
    0x8cf1f4b01180810000080032c000000008000000010001b010004080340000048000000200000000008000080000001580000404d000000002066800000000000001d0000033000408100000006600001000000000000000000000380008002019006400000020400000000000000000027c0805c0400100b80000000000000000002000000000001220000104000000000000000000000000000200000020400002000010004000000000000000000000000000228000000018004000000004000000008a000000000000000808002009000000000000000000000800000001,
    0x1000400000000010000000000008000000000200080000008100000000000080011c000000638194fde800200000940000000000004e0000002040000265c810000000000400000000800004001000244901240ba000640000000007600000000000000c4001000400100c500002000000000000000000000017800004f01000008000bc000000000002000000000000008800168000010004097000000000040000000080014000000000010000080040008002000005a00000a0026009800000000010002040aa00040000000000000000000000000000000,
    0x40000004100000400000014009c0004e020000000000800000037000009b00000000201280000008102000000200000000008002000000000000000000100000000000030000000002000810000000020000000018210000000840000001080008604000000008000000000002180000000000000100200000000000000000000000082020000000000000008a000004000],
   [⟨⟨-15343,-3891,21129⟩,⟨1655,-6526,0⟩⟩,⟨⟨-9909,-3539,24213⟩,⟨5,-14,0⟩⟩,⟨⟨-7801,13587,21249⟩,⟨-2623,-1506,0⟩⟩,
    ⟨⟨-6271,13299,21927⟩,⟨2969,1400,0⟩⟩,⟨⟨-1897,1281,26301⟩,⟨-586144,-867944,-3⟩⟩,⟨⟨-44,11,46⟩,⟨0,21,-5⟩⟩,
    ⟨⟨-39,-21,50⟩,⟨17,-34,-1⟩⟩,⟨⟨-30,-9,59⟩,⟨-20,60,-1⟩⟩,⟨⟨-29,-14,56⟩,⟨-1,2,0⟩⟩,
    ⟨⟨-26,4,59⟩,⟨-29,-203,1⟩⟩,⟨⟨-19,26,56⟩,⟨-11,-8,0⟩⟩], 0, 0x0⟩)
    b59o b17o b61o l59_17 l59_61 l17_61 s17o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_29_31 : Blocks (19,29,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40000001001000000000c410000010400000170010000000400030000020260400000260400000010030010000000000000000000400000020050000000000c10000160400000010010000000400300000410730000000000000010000000400c001a000000000040040000004040000001001000040000000000000000000000000000000000040001000000000000002001000000000000000000000040000002000000000000000040000001000000000000000000000,
    0x400400010000040400400010000000000630018c000000200000000201150000000200002aa841431400c0004000000058043000000000000001000000040b800010000000000400c00000010000000020010001400000000000020001400000000010000010000400000000010000010c00400000000000000020400000000000000000000000400000000010000000400400000000000000020000000000000010000040050c5000a04a0300006000104000001d040000044001001000,
    0x3204000100000000000100004000100000000000000000000000000000000100300000100004000000100100000400000000000500004000200000000000100100000000000000000000004000200000000000000100000200000000000100004000000000002404000090100200000001b0c000000100000100002700002700004200104001c0000010000610010000024800004c00020000000020400050000000000000000000000c0001001000000040001000001000000004000,
    0x40000000003040019000ac00040c000316b00400500101f04000004101e000000001bc0000001000001000002000010000002015040002000001000022022001002940000040025000000001040001000000000001000000000040004001000000140001000002000000001000000040000003040],
   [⟨⟨-66,-56,79⟩,⟨-429,507,1⟩⟩,⟨⟨-54,71,76⟩,⟨-25,-19,0⟩⟩,⟨⟨-49,46,96⟩,⟨15,16,0⟩⟩,
    ⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,54,104⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b19o b29o b31o l19_29 l19_31 l29_31 s29o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_19_29 : Blocks (37,19,29) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x802108421004000040100021806000c40000420004310c420084000801100400000000042000001084208020100021a00010d00100000080000800108420a000105020084210042100001080210042108020],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩], 0, 0x0⟩)
    b37o b19o b29o l37_19 l37_29 l19_29 s19o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_19_29 : Blocks (41,19,29) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x8000000000000000020000000000000400000000000000000004000000000420004000000000000000000000000020000010800008001000000800008001000000800000020000010044000001000110442008020000000800008001000200800100400000210000200001000210000208000000000800000000000000000000001000000000008000084400000100000080400000100020100220042100000,
    0x420000010002008020000010000108400000000000008000004000000100420004020002100000000010029408020084000040000001004000000000420000000042000021000000000000401000000000000001084000000000420804000060000001080000082000020004000000000000000000840008001000200800008001000000800008001084200800000000086a005400000011002000400,
    0x2000210040008000008200040010020084000000000000000000040000001084400000000252080010040000000080000000098020080130040008021008220000008041004410000000400000200042000400000000800000400],
   [⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b41o b19o b29o l41_19 l41_29 l19_29 s19o s29o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_29_43 : Blocks (19,29,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40000000000000000000041041000000000000000000000000000000000041000000040000040000041000000000000040000000040000000001001000000001000040000000041041000000000000000000000000000000000000000001000000040000000000000000900000000000000000041000000000000000000000000000000000000000000000000000040000000001000000000000000000000000000000000040000001000000000000000000000000000000000022000000,
    0x4004000000000000000000000000000004000000000000100000000000004000000000004000000000000000000000100000000000000000000000000004000005c04100004100000070000004000004104100000000004000000004000004100000000000004000000004000000000100004000000000000000000004104100000000000000000000000000000000004100000004000004000004104100000000000000000004000004100000000001a000000000040000000001,
    0x4000000000000100000000000000000000100000000000004100000004000004000000000000100000000000004004100004100100000000004000000004000004100100000000000000000004001078100101e000000041000040040000041000000000000040000000040000000001001000000001000040000000041001000000000000000000017000000000000000000001000000040000000040000000000000000000040000000040000000000000000000040000000640001000,
    0x1000001001000040000000000000001000000000040000000000000000000000000001040000000000000000001000000000000000000000000000001000000000000000000000000000000000001000000040000000000000001001000000000000040041000000000001000000000000040041000000001000041000000040000040000000001000041001000040000040000000001501000000000000040040000000000000000001000000000040000000001001600000000,
    0x10010000000010000400410000000000010000000000000400410000000010000010000000510000400000000010000010010000400000400000000010010000000010000400400000000000000000010000000000400000000010010000000010000400000000000010000000000000000000010000000000000010000160400000400000000010000010010000400000000000000010000000000400000000000000000000000000000000000000009400000010000010006c0040000,
    0x100000100100004000000000000000100101f0010000407c0041000],
   [⟨⟨-11,-11,39⟩,⟨0,7,2⟩⟩,⟨⟨-9,1,41⟩,⟨0,1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨9,29,29⟩,⟨13,-4,0⟩⟩], 0, 0x0⟩)
    b19o b29o b43o l19_29 l19_43 l29_43 s29o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_29_53 : Blocks (19,29,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x101500001d45100059d5560000000000000400010005800160000005000135000008018180004d801c5004005000175dc00101000000000000004000100001800001800000041301d00005b01d6d04c049c00000069a45101c0400000124990150000010008008005406520000000000000175c000004100001900000000000000000004164000000000069a00000000000004100000000000000001b0006c0041],
   [⟨⟨-17,-7,33⟩,⟨2,-5,0⟩⟩,⟨⟨-3,7,37⟩,⟨2,1,0⟩⟩,⟨⟨13,13,33⟩,⟨0,-5,2⟩⟩], 0, 0x0⟩)
    b19o b29o b53o l19_29 l19_53 l29_53 s29o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_29_59 : Blocks (19,29,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x100000000000000000004000000000000000100000000000000000000000000000000000100000000000000000100000000000000000000000000000004000004000000000000000100000000000004000100000004004004200104000004000000004000000005000040100004000100000000004004000004100000101c00001c000000000040001000040000041000780780000000000040000000880000022001000040000000000042000040081000001000000041000000040040,
    0x5f00000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000004000000000000100000000000000000004004000000000100100000000000000000004000000000000000000000000000000000004000000000000100000000000000001a00000000000001a000000000001000000001040000000000000000000000000000000001040000000000000000000000001000000000040000000000000000000000001000,
    0x400000000010000000000000000000000000400000000400000000000000000000000000400000000410000000000000000000000000000000000410000000000000010000000000000000000000000000000010000000010000000010400000000010000000400000000000000010000000000000000018000000410000010018000000000000000400140000400000010140400000000000000410010008c10000010000800000000000008c004000005f000001001000000,
    0x400000000000000000000000000000000000000000000000000000000000000000400000400000000000000000010000000000400000400000000000000000010400000000400000400000000000000000000400000000000000000000000000000000000000000010000000000000000000000000000000000000000000005c00005c0000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4100004000100100000000000000100008100100000000000000000004000000000000100000000000000000000000000000100000004000000000000000000000000000000000104000004000006600000000200000000098000100004000084100000004000000000006101d00004000004100000005d00000000004044000004000000100000044100000000004100000000000060000001800000000000000000100000000000000004000000000000000001b01b000000,
    0x1000000000000040000001000000000000000000000000000000000000000000000000000000000000000000000016000000580000000000000000000640000000000000000000000019000000000040000001040000000000001000000000000000000000040000000000000000000000000000000001000000000000001000000000000040000001000000000000001000000000000001000000000040000000000000000000000000000000001040000000041,
    0x40000000000000000000001000000000000000000000000000000000000000000000000],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨-3,3,7⟩,⟨0,-2,1⟩⟩,
    ⟨⟨3,3,7⟩,⟨0,-2,1⟩⟩], 0, 0x0⟩)
    b19o b29o b59o l19_29 l19_59 l29_59 s29o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_19_61 : Blocks (29,19,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x20180000808309442084052088208c0108c20200010040510800100a00006128c01010010800210025004021100000420004200842008421004000800110c22284610802001001100000008201441008a00802000020088201908328040084200842000400004000042008401080a210401004010106000065080011100200c0000e639800481020180040c0002000000c121c86120600000001809001004,
    0x80180129ca640806120c00000032000000440],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b29o b19o b61o l29_19 l29_61 l19_61 s19o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_19_31 : Blocks (37,19,31) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1c000000000000000000001040041001000041000001040041001000040040001040000001000041040000000000001000000001000000000000000000000000000001001000041001000000015001000040924000000000001000000000040000000000000000000000000040001000041000b00000040001000040040040000000580041000000001016000041040000001041001000041001000001041001000040040000000001041000040001000000001b41041041000040001081081,
    0x4c102200000000000000000000000100000000000000100000100000000000100000000000000000000000000000000005a00001a0010010000000410000000010010250009400000140010010010000010000010010010000010000416000006000000010000410400000000000010000410400000000000410000000000000000000400000000000000400008c10008c1000000480000ac100004004000004001b00100005b0400000005c00010005c104000000000001c000000000,
    0x410000000410000290000410000010010000000410000010400000400410010000010400010400010010000010680000004400010000270409c0000000041041000001041000000400066000000001980081041040001002041040042081001000041041040000000041000000001001000000000000000000000040000000000000001000000000000000000000000040000000000000040000000000641000000641001000000041000000001001a80000040000000041001880000001,
    0x40],
   [⟨⟨-11,4,24⟩,⟨1,3,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,6,26⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b19o b31o l37_19 l37_31 l19_31 s19o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_19_31 : Blocks (43,19,31) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x2058010204081be040810390081020408134040810204081031408102040810206081020408102040d802040813e0408102e80810204081020408146040817c0408102900810204081020409c0204081a4040815e040810205b0102ab781d004081020408103800810204b01020408102040810205c815a075810206001020408102040810205f810204081020408102052813a0409e0204081020408102ed1010204081020408102040b8d4b0081020409702040810204081032c0810204081020408122040810204081940408102040810204081040408120040cc0404081,
    0x2040a0020408102040810205e810204099020408102073810204081020718102980810204081020408142f0081020408102040e60204081038808126040829e04081032008102040810204081020408102040810204101020408102040812b180810248081020408103380810404a01020410102040810204081031c0810204081020408192040810206a32020408102061810204081020408102040b1ae04d81020408102040810206f010207281020408102040c4020408102b8081a6040e1020408102074810204081dc040ab0205b810204081020408184040d502cc0d6,
    0x768102a008102d008102600810204081020760102d408152040810205381],
   [⟨⟨-143,-23,167⟩,⟨9,-56,0⟩⟩,⟨⟨-137,13,173⟩,⟨-2,-21,0⟩⟩,⟨⟨-107,13,193⟩,⟨4,33,0⟩⟩,
    ⟨⟨-66,39,109⟩,⟨108,180,1⟩⟩,⟨⟨-54,81,91⟩,⟨27,27,-8⟩⟩,⟨⟨-39,-19,126⟩,⟨-1,2,0⟩⟩,
    ⟨⟨-23,-13,37⟩,⟨-4,7,0⟩⟩,⟨⟨-7,13,43⟩,⟨-2,-1,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨-6,89,99⟩,⟨-15,-1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,69,114⟩,⟨-1,0,0⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨43,143,163⟩,⟨10,-3,0⟩⟩,
    ⟨⟨67,97,187⟩,⟨42,-29,0⟩⟩], 86, 0xa000083000001040002190140020c0000801000083c002900000c4000020020539805000041800208007c0050100000c410000001e6280040000310020000077000398a4000031040001c7000a020c000000208006f54941cc001404188200190525070180029062080058c00000830000000801015d000000000000000000057440000000000000400015c000000000000000000057040000000000008000015b000002900000062004054400000830000000801014b2800020000000620040504a0000040000018801013700000000000000000004dc02000000000000400013600800000000040000004d4000000000000000000135000002900000c0200404ac000008300000008010125014002000000c02004046c050000400003008010111000050008310000080041c00010001882000000010100004000620800000003ec0010400000000000000fa00040000000000008003e40029000188000002000ef000a4000601000008003940501000188200000000db28004000620800000003440000800000000040000d0000000000000002080033ce60140020c000082000ba398050008018002080029400010001882000000009f000020000000400000027800000000000000000009e014040006200400000025005010001804100000008a000020000000020000022400000000000000000008928004000620002000001fca00100018040080000075000a020c000000200401ac00398a000004188010056000e60140001062004010400280800000000c410037000a0010000000310400b54941c003000520c410000⟩)
    b43o b19o b31o l43_19 l43_31 l19_31 s19o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_31_53 : Blocks (19,31,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x11080160800088001b02b500401c800000320000200020008000086170000005c0000000000000000000000004009832108013c80000841a004140840100034068000001100420004378840005eb5080000001b0841b0840000000080129030100700084200801400000c0014c0001000019840006c1306c2000000000000000000000000000e82000032900000001a00021800000580080020086c0],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b19o b31o b53o l19_31 l19_53 l31_53 s31o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_31_59 : Blocks (19,31,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x41000000000040000040000000000000000040000000000000001001000000000000000000040000000000000001000000000000040000000000000040000000000000000000040040040000001040000000000000000000000000000000000001000001000000000000000000000000000000000000000000000000000040000000000001000040000080000000000000001000000000000000000000000016000000582000000001000000000000000000040000001000000040000000000,
    0x4000000000000100000008100000000004000000000000000000004004000000000004000000000000100000000184000000000002100000000000000000000000000100000000100000000000000100004000000100000004000000000100000000004004100100000004104000000000000000000004000000078004000001e000000000000000080000040000000000041000000000001000000000000000000000001000000052000000000000001000480000000000000000041000,
    0x100000000100000004000000000100100008000000000000005a00000000000001a000800000000040000001020000000000000000000000000040001042000000000000000000002000000001000000000000000040000040000040040000000000001080000000000000000000000000000040000081000001000000001000000001000000000000000001000000040000000000000040000000000000000000040040000000000000001000000000000000000000040000000040000001,
    0x1000000041000041041000000000000040000000041000000000000000000000000040000001001000000000000000000000000000001013053000640000002000000000000000019000001000080041000000000000000000000000000001000000042000000000000000001000040000041000000001000040001000000001000040001000000041001001000000000000000040000000000000001000041000000000001000000000000500000500000000000001001000,
    0x20000000000000000015c00005c000000001b01b000000080000000000000040000000000001000000600000018080000000000000000000000000040000000080000000000000001000000000080000000000000000000000000000000000000000000000000000000000000001000000000000001000000000000000000000000000040000000000000040000000080000000000000000000000000001001040040040040000000000000040000001000040000001000000,
    0x100000004000004000000000000000000001d040000000000740000040000000000000002000000040000000000000001000000001000040000000000000000040000000040000000000000040000040000040000000000000001000000000000000000000001000040000000000000000000040000000001000000000000040000040000000000000000000000001000000000040000040000000010000400000000001000000000000000040000000000000001000000000000000001000,
    0x1000000040000000001000000000001000041000000000001000015000000000000040540000000000001001000000000000000040000000000000000000000000000000001040001000000000000000001000000000000000001000000040000002000000000000000000000000000040001000000000000000000040000000000000000002000000000000001040040000000002000000000000000000040000000000000000040000000000000000040001000040001,
    0x4000000000000000000100000100000000004000000000004000100000000004100000000004000000000000000000000000000000000000000000000000000100000004000000000004000000000000100000000200000000000000000000004000000000000100100000000000000000000000100000001c00000000070004000000000000000000000000000000000000000000000100000000000000000000004000000004001f01f000000000000000000001000000040000000001,
    0x1001000000000000000040000000000040000000000000000000000000040000000000000000000000001000000040000000000040001000000000000000000000040000000000000001000002041000000000000000000440000001000000011000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b19o b31o b59o l19_31 l19_59 l31_59 s31o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_31_61 : Blocks (19,31,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x100401004000000000000000000000000001004000802000021000000800000000000010040008000000000000008000004000040000000000000000000000000000040100001004000000000000002000000000410004000000000400000000000100001000000000000020000010000000000004000042000000080000000000400000010000000000000200000000000000000840000000,
    0x10040000000080000000000000000000040100000000000000000000004000000000400000000800000000000010000000000080000002000000000000000000001000200000000000004000000000000000010000000000004000000000000080200040000000000200000000000000000000100020000000000100000000000800000000000000000000000000000000000000000000000000000,
    0x200000000000000000000000000000000000000000000000040000000000000000000000000000000100000000000002000000080200000000400000000000000000000000000000021000000040000000000000000000400004000000100000080000002000000000000000000400000000000000020004000000000000000000000000000000000000100000000000000000000,
    0x4000000000020000010000000000000000800000001080000040000000000000040000000000200000000000000000000000000000200000000000000000800000000000000000000000000000000000000000000000000000000000002000000080000000008000080000000000000000000000000000000000000000020080000000000400000200000000000000000002000001000200800000000,
    0x200800000000000000000008001004000040108000e0000000000000007001000210840000020000000000000000004000042000000080000002000000000010000000000000200000000000000000000000000000000000000000000000000000000000000000000001004000000000000000000040100000000000000000000000000000000400000000000000000000010800000400000000000000000,
    0x100000000000002100000000010800000000000000000000400000200040006400000000000000000c8000000000000000400000000000000020000000000000020000000040000000000000800000000080000000000020000000000000400000000000008000000010000000400000000000000001000000040000000080200000000000000000800100000000000000000000000200000000401,
    0x20000000000100000000000040100020080000000008000000000000100000000210000000001004000000000000080000000000001000000040000020004000040000000004000000000000080000000000020000000000008000000000040000000000000000000021000000000000000000010000100000004200000000020004000000000000000010000000000000010002000000000000040000020,
    0x80000000008000048120000000000000000000000420000200000000000000000000000401004000800000000000000000000000000000802000000000000000000000000010002000000000000040000000000010000000000004000000000400000000000008400000000000008000000000000000000b0000000000000005800000000000000400004000000008001000000000100420,
    0x802000400080000000000000000000002000000000200800000000000200002000000000000000008000000000800000000000000000000400000000000008000000200840000000000000000000000080000000000000982600000000000000000802006000000000000000000c000000000000200002000000000000000000020080200000008000080000000000020000000800000020,
    0x21000200040000000000000000000000080000002100000000000802000020000200002000000],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b19o b31o b61o l19_31 l19_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_19_41 : Blocks (37,19,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x11400545810828408a40804a201240011104148018880486820405001410412a2100001545505544011],
   [], 0, 0x0⟩)
    b37o b19o b41o l37_19 l37_41 l19_41 s19o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_19_37 : Blocks (43,19,37) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x204082060408102040810204081045c081040408102040810404081020811f0208129020588102040810204101020408102040a202040817448101020810204780ac02040810205902020408102040917a04101820408102c0081020408102040810404081040408150040bb260410102040a30204081020408102cc08102bc08102d0081020408102041010204081030008102040bc02080812004082040811c029c081020408102040c4020408102b80810204081020408102040818a0530102040810204081020409a020410302040810204081020408202040820204081,
    0x1020408184940810204081020408102040c3020408102040810204081480408128fc08202040812a040be04040810204082060408102040810204081040408104040960204081],
   [⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-23,-23,47⟩,⟨0,2,1⟩⟩,⟨⟨-23,37,37⟩,⟨8,5,0⟩⟩,
    ⟨⟨-17,13,53⟩,⟨3,4,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩], 86, 0x400c400002000000014b000052000000c41000050400000000100310400013b00003000020040000004e0050008000c4100000012e000000000400c0010404a00000c4000400000000125000041800000000104047c0801c00018a020c410103020070000628083104039c8000c41000000000000e110020000000000000003800010400000000000000df01060100000800000003640010001000000000000d820003104000000000003488000c41000000000000cc01483008000800000003088300800000200000000bc200000000000c4100002d80000800000010000000b500000100000040000002d00000002000010000000b320003104000000000002b48000c41000000000000a70000400c000004100002848000c000000010400009b000800006200400000025400200001880100000008f0008000062004000000224400000000400000000088100000002000000000021c002000000c0010400008128000000830004100001dc00200001880100000007100080000620040000001ac00008000040000000006a00002000200000000001a4001880000400000000066000030004100000000018c00200001880100000005d000001000100000000017000000400800000000005b010600000208000000015404000001882000000004f0000000801000000000138000000418000000410048000a0010030000010400f8000000020c0000041003820003104000000000000c80000c020040000000002f18002000010000000000b000010030000000041002628004000600000010400700801c00018a020c410000⟩)
    b43o b19o b37o l43_19 l43_37 l19_37 s19o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_19_53 : Blocks (37,19,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x80000002100000000010000000000084200840008000000000000108021000000000000400c0000c0000000200000000020004000000208400000000802200000000200002000000080000000000400084010800000000002000000000202004000000008000000000040000000000000040000020000000000008000000000042008400000010000000020000200000000000080000000008000,
    0x8000000000080000012900000800000001000000040000420000000040000001000000840000000000010000000401000000040000000000010840000000000000000005c200001700000004010000000000082b5000000040000040000000041100002000008800000000000000000000000000000040100000000000800000020000000000000020000000000100001000000000000001000000040008020,
    0x40000000000000840008002000410000000001000000040008001000000000098000000330080000001000000000008401000000800000000000010000000400000000580008000002c0000000040108002104000000000000004200002000000000000000100021080000000000000084010802100000000000500000041050000000000000000000842100000000000032000001c8000000000000108401,
    0x100020000000000100021000000000008400004000000100000000200000100021004000000008000000000000100020000000000000400004000000006c0006c0000000000200000000001000000680000000000000041a0000000000000000000000401000000000000400000000800000000004000840100000004000000100001004000842100000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b19o b53o l37_19 l37_53 l19_53 s19o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_37_59 : Blocks (19,37,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1000000000000000000000000000000000000000000000000000000001000000001000000000000000000000000000840000001000021040000000040000000000000000041000001000000000000001000000001040000000000000000000000000000000000000000000000000000001000000000000000040000000000000000000000000000000000000001000000000000000000000000000000040001000000000000000000000040000000000001000001000000000,
    0x1000001040000000000000000000000000001000000000000000000000001040000000000000001000000000000000001040000000000000000000000000040000000000000000001000000000000000040000000040000000001000000000000000000040000000000000001040000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000000001040000000000000000000,
    0x1f01f000000040000000000000001000001001000000000040000001000000000000000000000000000000000000000000000000000000000000000040000000000001000000000000000000000000000000000000001000000000000000000001000001000040001000000000000015000000000040000540000000000001000000000000000000000000041000001001000001000000000001000000000000000000000000000000000000040040000000000000000000000000000000,
    0x4000000000100000000000000000004000000000000000100000000004000000004104000000100000100000000000000000100000004000000000000004000100000000000100004000100000000000000000000000000004000000100000100000000180000000000000004002000000100000000001a00100000000001a000001000000001000000000000000000040000000000000001000000000000040000001000001000000001000000040000040000000000000000000000000,
    0x1000000000000000000000040000000000000040000001000000000000000000040000000000000000000000000000040000040000000000000000000001000000040000000000001000000001000000000000000000000000001000000001000001000000000000000000000040000000000001000000040000000000000040000000000001000000000000000000000001500000500000000000000000000000000000001000000000000000000040000000000000000,
    0x104100100000004000000000000100000000101200000000000000000048000000000000000000000000004000000000000000000000000000000000000000000000000000000000044000000004000001100000000000000000000100100000004000000000000000000101d001000000000740001000000000000000000000000000040000001000040000000001000000000000000040001000000001000000000000000000000000001000000000000000000001000000000000000000,
    0x100000000100000000000000078000004001e000000000000000000000000000000000001040000000000000000000000000000040001040000040000000000000040040000040000000000001000000000000000000000000001000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000000000001000000000000001000000000000000000000016000580040001000000000000001,
    0x4004004100000000000000000000000000000100000100000000000000000001c0000000017000010005c00000000000000000405c0001040000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000041040000000040000000000000000040000001001000000000041000000000000000000000000000000000001000000000000000000000040000040000000000000000000000000000000000000000041000000,
    0x40040000040001000000000000000000000000000040001000000000000000000000000000000000040000000040000000000000000000000010000400000000000000000000001000000000013013000000000000000000001000040],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b19o b37o b59o l19_37 l19_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_19_37 : Blocks (61,19,37) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x2040d3020808102040810208f8102a40e002040810404081200408102040b702040c1020408102040810204a012c0c16902080ba03280810290081020408102d80c402040810204093020408102040a30204081b2040ae02040810204081020408122040812a0408180040814a04082025c0bb052c181d004081020408102040810330081020408102049010204081036008102057810204081440408102040b404fe4020204d8107900dc020580102040810204081020408102c4081ba05f02052408302680e5020812c02040810209081028008102040d6020410102040de,
    0x320204081b4f4081060a302026730166040db020408102073c7026010378080814c0408102040814e0408102040e1020408102040813c0809c04040810204082a4040a80474082],
   [⟨⟨-138,-93,152⟩,⟨102,-153,-1⟩⟩,⟨⟨-108,-18,197⟩,⟨0,-11,-1⟩⟩,⟨⟨-107,-12,198⟩,⟨1,-9,0⟩⟩,
    ⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,⟨⟨-23,-23,47⟩,⟨0,2,1⟩⟩,⟨⟨-23,7,47⟩,⟨3,10,0⟩⟩,
    ⟨⟨-23,37,37⟩,⟨8,5,0⟩⟩,⟨⟨-17,13,53⟩,⟨3,4,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,
    ⟨⟨-11,-1,29⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,31⟩,⟨0,1,0⟩⟩,
    ⟨⟨1,31,41⟩,⟨1,0,0⟩⟩,⟨⟨7,37,37⟩,⟨16,-3,0⟩⟩,⟨⟨12,37,222⟩,⟨-3,1,0⟩⟩], 86, 0x400c400002000000014b000052000000c41000050400000000100310400013b00003000020040000004e0050008000c4100000012e000000000400c0010404a00000c4000400000000125000041800000000104047c0801c00018a020c410103020070000628083104039c8000c41000000000000e110020000000000000003800010400000000000000df01060100000800000003640010001000000000000d820003104000000000003488000c41000000000000cc01483008000800000003088300800000200000000bc200000000000c4100002d80000800000010000000b500000100000040000002d00000002000010000000b320003104000000000002b48000c41000000000000a70000400c000004100002848000c000000010400009b000800006200400000025400200001880100000008f0008000062004000000224400000000400000000088100000002000000000021c002000000c0010400008128000000830004100001dc00200001880100000007100080000620040000001ac00008000040000000006a00002000200000000001a4001880000400000000066000030004100000000018c00200001880100000005d000001000100000000017000000400800000000005b010600000208000000015404000001882000000004f0000000801000000000138000000418000000410048000a0010030000010400f8000000020c0000041003820003104000000000000c80000c020040000000002f18002000010000000000b000010030000000041002628004000600000010400700801c00018a020c410000⟩)
    b61o b19o b37o l61_19 l61_37 l19_37 s19o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_41_43 : Blocks (19,41,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x260000204100004000100004100100100290008209104004000000000000070100005c0030000000c00410815020810000000400a20400000007400c10400c000000000001d0000400400000410010160800000420000407400000000c100000000001d0030010000000000208000000030010030820010010010020000400400429500006400010000010810400800410000420410000410000420000000170000000810010420016c004000000100008104000008001a041000040040000,
    0x208010430030000000000400c070000001c0000400000c0001001],
   [⟨⟨-11,-11,39⟩,⟨0,7,2⟩⟩,⟨⟨-9,1,41⟩,⟨0,1,0⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,
    ⟨⟨9,29,29⟩,⟨13,-4,0⟩⟩], 0, 0x0⟩)
    b19o b41o b43o l19_41 l19_43 l41_43 s41o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_41_53 : Blocks (19,41,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x9086942fc1a01820c154884003a6e3611114a521285480099b8517ce026d5833,
    0x8c1],
   [], 0, 0x0⟩)
    b19o b41o b53o l19_41 l19_53 l41_53 s41o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_41_59 : Blocks (19,41,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8001000000801600400000000c0420020000221002200000000020006e00002000020b80000000005435004000800000400004000000008401002e00000000000b8001000000874000001000000000000400d00009d41500000000000000014c001002108000000019000004820000200040008000000000001400420004000d000004000400000201000000002100400004010000000021002200822000000,
    0x34000020080010040000000d00000000000416000000002000036080009800100420080200000004c00000000004000000904140c80000002050000000000016],
   [⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b19o b41o b59o l19_41 l19_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_41_61 : Blocks (19,41,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x8800a58201180cc0804100151155004320a0413400213400800708612a0000002020005100110550450144004144445114401511050050500041550415,
    0xf2011818100881008006cc64055401104054400a000000000a02f0a04100600400],
   [], 0, 0x0⟩)
    b19o b41o b61o l19_41 l19_61 l41_61 s41o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_47_43 : Blocks (19,47,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1c00000000000000000000000000000000000000100001400100000000000000002b00000000002b00001f00000000100000000000000000000100000002f000000000000000000000000000000000aaa000000000000000000e0000000000000000000000000100000100100000000004000000000000000000000000000004000000004000000000000000000000000000000000000000000000004004000000000000000000000000004000000000000000000000000000004000069a000,
    0x4000000100100000000004000000000000000100100000004004000000000000000000000000004004000000004000000000000000078000000000000001700100001700000000000000000061800000100000000000000000000000003300100000000000000000000000000100100000000000000000000000000000000000000000000003400000000004044100000000000000000101b00000000001b000000000000001000001000000000000000000000001000,
    0x880040000000000000000000000000040740000000b80000000000000000040000000000040000000000000000000c80000000000a00000a00000000000000000000000000000000000000035000000000000040000000000040000000000400040000000000000000000040000000000000000000000000000040000000000000000000000580000040580000040000000640000000000000640000000000001001000000000000000000000000001000000000000000000000000000000001,
    0x1000000000000000000000000000001000000001000000000000000000041000000025000000000940000000001000000001000000040040000000000000000000000000c40040000000040000000000000000040000000000040000000000000000000040000000040000001000000000040040000000000000001000000000000000000000001000001000000000000000000000001000000000000000000000000000041000001000000000000040000000022000001000000000,
    0x40000000000000000000000000000900000024001000000040000000000000000001020000000000000000000030000001000000000000000000000001000000001000000000000000000041000001001000000000000000000001000001001000000040000000000000000000000000000040000000000040000000000000000040000000000041000000000000000040040000000840000000000000000000040000000040000000001000000040040000000000000000001000000000000,
    0x41000000001000000040000000000041000001000000000040000000000],
   [⟨⟨-26,-26,29⟩,⟨0,10,9⟩⟩,⟨⟨-19,-9,51⟩,⟨-1,2,0⟩⟩,⟨⟨-16,-1,44⟩,⟨0,-1,0⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,39,39⟩,⟨-1,0,0⟩⟩,⟨⟨14,29,34⟩,⟨-2,1,0⟩⟩,
    ⟨⟨16,16,41⟩,⟨0,18,-7⟩⟩], 0, 0x0⟩)
    b19o b47o b43o l19_47 l19_43 l47_43 s47o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_53_43 : Blocks (19,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x676a705a0400400000010000004d37c000100000001f00000070001800000000000001c60000100100001800088102200100160000084004000000000000001505502100000000000001e00001e58000058064000074000064001d0000000000000000000170005c07c000000000001f00084000000000000068001a00002100000000000001e48001e00004048100000104080000001402001400000000040170000000000000000001c40100000074044044001d001000040000,
    0x1b00100104004100000001b02602601b00000080000000002001b0000000409009000400410000005800405800000419579415c0040000000000040640000000000663001040001041023000040],
   [⟨⟨-14,6,21⟩,⟨10,20,1⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,
    ⟨⟨4,9,24⟩,⟨-2,1,0⟩⟩], 0, 0x0⟩)
    b19o b53o b43o l19_53 l19_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_19_43 : Blocks (59,19,43) :=
  triple_test (c:=true) (d:=true) (C:=⟨8,
   [0x750174030101030201020301461b020102060101010101010101010201020105010101010101010101010102010104010101039901010101010101010101010101015d0101010201010401010202010201020201010102010114010101010101017f5e01010101010101010104010101010101010104010101010101010115010101030101010101015c020101010101019801020101010101040101020204020101010101010101010202010101020202010101020101034706021a0101010302030101010201010101010101050101010101010101010101010101010101010201010101010101010101010101010101010101010101010101010101010101,
    0x1010101020201011e010101029a010201010101010101010101010101010103010143016e0302020101010101018d020101010139010101010501013d01030101010101670101017705010101010101010101010101026501010101010102013b0101010101010305050101010101010101010101010101010102010101010102010204010102020101020101040102010101010101010101010101010110015a0296010301030101010101010101010201010101020201010101010129020101010184010101010101012501010101020101010101010701010101010289010101010135010101012f01010202010101010101012e02020101010201010201,
    0x10101010201039d0101010101020102030301029e026d010101010101010101010101010101010101020101010202400101010101012101010101368a010101010101020101010103010101040201010106010101010101014c010157010101010101010101040201010101010155010103010101260101010101010101018301010101010101010101010103010101010101010101020207020101010101010101010101012d02020101020202010101010103060101010502020201010317010101030101014a010101010163017d0101015f7e01010101010101018e0192018f010188340101010101020101010401010101010101010101010401010101,
    0x4010101010101016401010201010101010105010101010301010105013a0566760101010102010101010101010101010101050101033c0101010101017c016201029b02010203036f0101010101010101011f0101014201010101020201010101020101010101010101010101010101010201010101010201010201012801010101020301020101010101010101010101010101850101072401010101010101010101010401010101010101020101010102010102020101110101010101010201010101020101010102020101035b0101010101019701010401018101600101010102010103440101020101016a010101010101021d01010101010101010102,
    0x101010101060101010101540104030101020104010103010101020101010101010101618001010101010201410120010101020101010101010101010101010101036c02039f01010101010102010201010101010201010101010301060102010102010201010101010101010305160101024b01010102030201010101010103010101010101010101820101010102010101010101270101010101072c0201010102020101010201010101010101010101020130010101730102010101020201027101013202010101010101018c0102010101380101015301015001010101010101010101010101025201030201010101010101010104030101010101010106,
    0x2b02010101010101010101010103010102010101010101010101010101010101010101010101010101010101010101010101010101010101010101010102010101010101010101010101010101010101010101010101010101010101010201010101010101010101010101010245011c010101016b01010101010101030302019c01020102010201010101020101010101010101010101013f0103010101050101013e01010101010101010101010101010305050102010101017a6801010101010169050101010101010101020101010101018b020101370101010101027201010101310201330201020101010201017001020101014d010101010156010101,
    0x1580102029401020103010201010101010101020148010101010101010101020102020101050319010102020101030103010601010101130101010101010101020201010204020101010101010101010101010101010201010102010101010101030159020195010104020101010101010401010101010301020105180101010101010101010101024903020102030101010601010201010201010102010101010101010101010101010187010101010101010101010101030101072202020101012a02010101010101020101010101040101010101010101010101020223010101070201010101010101010101010186010101010101010101010101010101,
    0x10101010101010101010101010101010101010201010101040101010401020202010101010112],
   [⟨⟨-2735,1931,3594⟩,⟨-550,-779,0⟩⟩,⟨⟨-331,24,339⟩,⟨5,69,0⟩⟩,⟨⟨-291,219,304⟩,⟨-303,-404,1⟩⟩,
    ⟨⟨-264,101,381⟩,⟨-44,-115,0⟩⟩,⟨⟨-241,249,324⟩,⟨-31,-30,0⟩⟩,⟨⟨-79,156,441⟩,⟨77,39,0⟩⟩,
    ⟨⟨-35,-3,45⟩,⟨1,-12,0⟩⟩,⟨⟨-35,3,45⟩,⟨1,12,0⟩⟩,⟨⟨-19,-10,44⟩,⟨1,-2,0⟩⟩,
    ⟨⟨-16,-5,46⟩,⟨-1,3,0⟩⟩,⟨⟨-15,-15,53⟩,⟨0,7,2⟩⟩,⟨⟨-15,15,53⟩,⟨0,-7,2⟩⟩,
    ⟨⟨-11,26,40⟩,⟨7,3,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-4,34,35⟩,⟨-136,-17,1⟩⟩,
    ⟨⟨-3,0,5⟩,⟨-2,0,-1⟩⟩,⟨⟨-3,35,45⟩,⟨-12,-1,0⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,
    ⟨⟨0,3,5⟩,⟨0,2,-1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨3,35,45⟩,⟨12,-1,0⟩⟩,
    ⟨⟨15,15,53⟩,⟨0,-7,2⟩⟩,⟨⟨84,159,439⟩,⟨2482,-1314,1⟩⟩,⟨⟨794,1055,4731⟩,⟨384,-289,0⟩⟩], 116, 0x58000525073148000c000004106f00012041cc02808000c020000106cc5814048008398a0010600004106950000001404180000000200020068b00120400e00180001483000410667581404a0e03148000c0200001063028000000002000000062000200626001605012801cc0014830004105ef0014048008380c0014830004105c2500004a0e031400010030004105950000a4a0e0300a400c00008010568580005000941cc50100000c4105310000501003100000000000020052700000400e0018050100000c41050b500004a0e031483008000000104de200030000010000000000002004d80000a48107018a00100000c4104ab0000048008380c50100000c4104875800052500398050100000c4104500010038000300a400c000080104340140400c00100000000100000042a02920400e000006290030080103fd0016052500380c520c020000103c6000040000018000100010000003c002928380c0000a00100300801039302d4048000400e62900300801035c02c005250038006290030080103250000000004180000000010020031f001404800002007018a020c4102f25012040000398a400c001000102c5280000000020000000601002002bb001404800801cc00148000c41028e0016050009400e60148000c4102574800040000398050100000c4102330100000000000000000310020022d000000100018000000020800002270000500000200000000310020021d0140400003000000000200020021301400000041800000002000200209014000100018000000020002001ff001404810001c06290031000101d2000000000000000280831002001c802d404810001c00018a400c41019102d404800000008398a400c41015a02c0050120020073140400c4101232800000000200001800208000011900100380c00148000c020000100fd0012040000380c520c020000100d958000525003980520c020000100a20000400000000000006200020009c000000000028000200620002000922800000000200001800200020008802d4048008000e0018a400c41005102400400e0018000140400c41002d0280048000400073140400c410000⟩)
    b59o b19o b43o l59_19 l59_43 l19_43 s19o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_43_61 : Blocks (19,43,61) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x29808102040810204081020408102040810208081020408102041010204081020408202040810204081020c081020408102040810204081020408102040810204082020408102040810204081020418302040820204081020408102040810204081020408102040810468101040408102040810204081020408102041010204081020408102040810204081020408102040810208081020408102040810204081020408102040810204081020408102059010204081020408102041010204081020420102081820204082020408102040810204081020410102040810204301,
    0x404101020410108041820204081020408102040810204081020408102040820604081020408302040810204081020408102040810204081020408104040810204081020408102040b8020408102040810204081a00408102040810204082280408102040813e04081040408102081010204081020408102040810204081020408102040810204081020408102040810404081040408102040810204081040408102040810204081020408102040810204081020408102040810204101046c082020408102040810204081020408102041010204081020408202040960404101,
    0x204081020558204081010408082040810202040810204081020408102080af02040810204081020408102080820208081020c0810204201020408102040810404081540808204041020404102040810102040810204081020820302040820404081040408102040810204081020408102080810204081020408104049010204e81020408102080810204081040408102040810204081020408102040810204081020408104040810204081020408102041010204085020410102040810608081020c08102040810204082020640102041010208081020408102040810404081,
    0x5c04081020408102040810204081020408102cc08102040810204081020408104040810204081020408102040810c0408102040810204081020408102040810204081020408102040810204101020408102040950208081020408102040813c04081020808202040810204081020408102040810204081040409704041010204082020408102040810204081020408102040820404081020408102042810204081020408292080810404081020408102040810404081020408102041012604081020408102040810208e02020408102040810204081020408102080810204081,
    0x204082020408102040b1020408102040810204081020408102040810208081020408102040810204081020408102040810204085020808102040810204081020408202040810404081220408102041210204081020808102040810204081020408102080810204081020408102040810204081020408102040820204082020408102040810204081020408102040810204081020408102040bd020408102040810204081020408102040810204101020c0810204081020408102040810204081020408106080810204081020418102040810204081020408102041010204081,
    0x460408102040810404081020408102040810204081020408102040810204081040408102040810204081020408202040810204081020408202040810204081020c0810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810208083020c0cd02040810204081020408102040816a0408102040810204082020808102040810204281020408102040810204081020410102040810204082020408102040810204081020638202041020204081020408102040810204081,
    0x204081020408102040810204081020410102040810204081800408102040810204081020408102040810404081020408102040810204082020408102040810204081020408102040810204081020408102040820204081020c081020408102041010408084020408102040810204081020408102041010404c82020408102040810404081020408102040820204081020408202065020204101020408102040810204081060408102040810288081020408102040810c040810204081020408102040810204081020408102040820404101032c081040410104600810204081,
    0x2040810204082020408102040810204081020408102040810208081020408102040810204081020408102040830404181020a3010404101020408102040810204081020408102040810204081020408102040820204101020408102040820204081020408102040810204081020408102040810204081040808102040810204081020408102041010204081020408102040810204081020408102040810204081020410102040810204081020408104040810204081020408102040810204081020408102040810404081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810404081020408102040810404081020408102041810204081021010104080810204081020408102081020408081040810104a01020204081040408102040810208081020408104048010204081020408102040a0040410102080810214081020408102040810204081020408102040810205a019804081020408102040810204081020408102040850208081020408102040820404081020408102041010204081020408104040810204081020408160040810204081020408102040810404081,
    0x204083020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408104040820204081020408102040810204081020408102040810204081020408102040810404081020408102040810404081020408202040810204081020408102040810204081020c08102040810204081020408102040810204081020408102040820204081020408102040810204081020408102040810204081020408102040810204081020408102040810204101020408174040810204081020408102040810204081020408102080810204081,
    0x408102040810204081020408102040810204081020408102f008102040820204081020408102040820204081020408102040810204081020408202040810204081020410102040810204081020408102040810204081],
   [⟨⟨-683,-293,1757⟩,⟨-145,338,0⟩⟩,⟨⟨-647,-77,1793⟩,⟨-5,42,0⟩⟩,⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,
    ⟨⟨-23,-23,47⟩,⟨0,2,1⟩⟩,⟨⟨-23,37,37⟩,⟨8,5,0⟩⟩,⟨⟨-17,13,53⟩,⟨3,4,0⟩⟩,
    ⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨1,31,41⟩,⟨1,0,0⟩⟩,⟨⟨37,37,1907⟩,⟨0,-670,13⟩⟩], 146, 0x1000000001800000000000400802974000000400003000400000000000080000a570000001000000000000000003000400042944000000500000000830000000040080000a470000001003000000000000002000000802904000000501000000000000000c40080000a3700000000000000000000000000000010428d8000000000000000400000000000000010a3500000014040000000000000001800010428ac000000600005000800000000c00000410a1c00000000050000020c0000002000000802848000000000007000c500000010601000109fd0000001c060140020000000031000008027a0000000001c060000500000010601000109d30000000c020000000000000010000000027400000000018050008300000000400002009c100000000050000020c00000000004000426dc0000005010000006000000000001002009ad000000000400c00008000000000000004269cc000005000000106000000000001040009980000001800000a40006000000008200002624e000006000002906000000000020800009743800001800000a4000600000000002080257ca000004000000000018000000020800009553800000000000c5000800000000c02080250060000000000000040000000000100000093d000000140000000000800000000c0208024cc00000040000000c40000000000000020092d280000000000080180000000000800080248c80000000000000060000000000208000091d000000140000080180400000000000080244c000000000000000000000000000104000912000000080000000000000000000001000244480000000000000060000000000000820090b0000000000000a0200000000000c4100024040000005000000008000000000031002008f700000000000000400060000000080100023c408380c52000000c0000000100000800008d54000001c003000520000180400002000022e4a000004180000080000000000000040008af3000001400200000000018040000200002280a0000002006000800000000000000400089641cc0280801800010000080000000000021e807300a4000600000000000100000040008650010001cc0290031000008000000000002124e62808018000000400000008000000000834280000000020c0010000000000002000020a800280041800200020000000000000000082000000000a020c00000000000000041000205800400e6280800000000060100000040007fa3800030000290001800010000000010001f940600000280000008000060000001040007d60180029000000001800000040000200001f1c0600000280830080000000000000040007b80000001800000a40000000060008200001ea400000062800020c00100000040000000079a0000001c0000000000c001483008200001e1400000003000029000180000000200001077601cc028080000000000000c00008000041d8408380c500000000002000018002000010745000e0018a0000040000000c02000000041cc008380c028000200000000018801000000714000000000000000000000000400c400041c380030005200001800010000004000000006ff0000000080000000000000003000400041be400380c5200000000000003104000000006e40000010000000000000000400000000001b8c0700000300002800000004000031000106ce01c0031400000000000001060008200001ae40600000280000100018000000020000106aa2000000c00000410000000000000000001a910000007000c000000000a02006208000068828000000002006200000000000040000019f8a0000000008000060000400000100000067400000014002000000000000601040000019a800000050008000c4000020000000000006603000000000000a020c0000040004000001944e000000000c0000a4000000006208000063c00000010000006010000000000800000018d800000000008000003000000004008000063000000010001800000000100200000000018a8c000000000a000083000400002000000061b0000000000000c0290001800000820000183000000050000000080000001800208000060200000000002000300800000000040000017f0a00000400c000000010000004000000005f238000000c0000a400060000000000208017744000000080000000000000000000000005dc000000140400000000600000000002080174800000052000000c0000000008000002005c830000000a40006000000000020000008016e44000000000000000000000004000000005b80000001cc500080000600000200000080168c000000020c0000000000000080000400059d000000148300000000000000200001000164c800000000c0000000000000000000820058d000000008300040000000000000001000161c00000030080000000000000000000020058400000000a40000300040000000000100015e88000000000600000010000000010000005743000500000200000000018800004000001594000000801cc000000290001804100000054900007018002800000004188010000000014d0c00140001000000000000018801000000525300000000028000000000000418820000145800018050100000000180000082000000050700000000052000000000000031002000013f4000000801cc00000001483104000000004e140007000062800000004188000800000013140001c00018000000001483000020800004b00000801c0600000000050106000820000125000000000148000000188000000100000048a28000000801800000000000000080000412000000000000c000000280000000400c41047100000000a020003000000000000000104119ca0000002000018000000000000200020045d200000000018000000000000000800004115c000000020000180001000000000000200451000000008018000000000000000002004112c000000018040000000000000000004000448200000000018000000000000000002080110800000002800020000000000000300801043800000000000000000000000000080008010dc0000000380c0014002000000003008010422018a02000018000000000000000800004104c0041c00300a00008000062000000000103f741cc520060000001000000000004000000f6ca000000000800006000000000020000103d10008300040000000800000000000000000f2c0000000180400000000000000000000103c8000c028080180000000010400000000000ee4e0018a0000800006000041000000000003a402007000c0000002800020c00008000040e200601480000000006000002000010000003790140000080180000000000000008000040dbc0030005000800000000c000000000041036001cc028004000000000000060008000800d2c000000000080000000000000062000010345000c001404000000006000000100000800cd800000000148000000000000006000801032c0010039805200000000300040000010000c4000000e0018a00000001000000600082002fb018000000500000000040000000c020040bb008000e6014000000001000180020002002d0020000000730000000a40000000c020040ad00031400200000006000000008000002002a50000000000290001800000002000000040a6c0041c062800400060000000080000020027f00000000a020c0000000000020000000409d40040007300a000000010620040000000025900008000003980028004188000000008008f40001c0030000000a0010620000000001022800006014000000020003008000000008008640000000300a400c00008000000000001020a28000000000000020c00000020040000008000041c00314002006000000008000002001e4000000008300000008000000100000000077800300a020c000000000000104000000001cf38006280040000018800000000000008006e80801c003140020062000000000100000019e0200730005000002000000060008000800608050000020c0000002000000000100000017800000000000100018000000020800000005c80000000000e600005000000106010001015d0000000000100000000000001000000000570c000000000a400062000000002000000014d000000000000000290000000000c40004050c00000000000000060000000000208000014000000000002900000c00000000080000404d800000002900300000000000082000000012c000a0010620000000000000010000000004880001800014040006000000000400002001130000500083000400800000000000000000424000140400c000004000000000000002000ff00000000830080000020000000000000003e40000000290600000000000008000040000ef00000000062900000c00000001000100003800000000314000000400000000001880100d100000000020000000000000000002000003400000000398a40000300000000000080100bb0000038006280000000418800000010000298000000031400000000106200000004000097000003140400000000030082000000000022000000002906000000008000000000400007e00008000070000031404188000000100001880001cc0014000008000c020000000020004d00000000062900000c02000000000100000f80801c0001800000a0010030000208000002202000000e600000014040000000c020040018040000000c00000000080000001000000000⟩)
    b19o b43o b61o l19_43 l19_61 l43_61 s43o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_47_61 : Blocks (19,47,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x80200000000000000000000000000000200000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000042008400000000000000800000000800000001000000000000401000000000000400000000000000000000000000100000000010000000000000010000000400004000000000400000000000000401000000000000000000000000000000,
    0x800000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000400000000000004000000000000000000000000000000000000000000000000000000000000010000000000000200800000000000000080200000000000000000000000000000100000000000000000400000000000000020,
    0x800000000000000000100001000010000000000000000000000000000200840000000004000000000000080000000000000000000000000002084400000000000000000000000000004200800008420000000000000000000000000000000000000000000000000000040000000004010000000000000000000000000000000040000000000000000000000,
    0x4000000000001000210020008000000100000000001000000040000000000000040000000000010000000000000000000000000000000002000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000010000000000000000040000000000000020000200000000000000000800000000000000800000000000000000000000000200000000000,
    0x98660080000000000021000000000000040080001000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000040108000100200000000000000000000000400000000000000000000000000100000000000802000000000000000000400000200800000000000000002000000004010842000000,
    0x11040000000000000002100000000000082000000084000000000400000000000000000000000000000001000000000000400000000040000020000000000000000004400802000000000010000000000000200000000000080000800000000000000882000420000000000000000080000000100001000000800000000000000000000000000200000000000000000000000000080200000008000,
    0x21000010800000000084000000000001008000002000000000020000000000000200000000000000200802000000000120c8000042100000000000000000000000010000100000000200000000000000000000000020000000000000000000000000000000000000000000000],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b19o b47o b61o l19_47 l19_61 l47_61 s47o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_19_53 : Blocks (59,19,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x8c00000008c100000000000100000000000004104004100068000000000000000104005a000000000000001000780000780000000900000000000040024000000001041000000000040041000000000040000040000000040000000000019000641001040000000000000400000000000401001000000000040000000000001000000000000000001000000040000000000000600000000000001040601000000001000000000040000040000000000000040000000000040000,
    0x4000000000000100000001248000004000000000100000000100000104000000000100000000100000004100000000000002700000002700100000000100000000000000104100000000000000000000001d04000001d000000001001000000000000040555000000001000000040000000001011000001000000440000000000000000000000000000000000025025000000000000040000000040000000000000000040000000000001000001000000000000000001000000001000040040,
    0x260000000000000000410000400010000410000000000010000000010000400010000000000004c000000005300100000000100000000000004100100000004000000000000000100000000100000000001c0000400000007000000000010010400010410000000000000000018800008800000000000000000010000410400000000000000000410010400410000000000000140000000410140000000000000000000000410410000000000000007c00000017c000000000000001b04101b,
    0x10005c0000000000001000057000000000000041000001000000001000000000580000001000581001000000000040000000000000001000040000000000000001000001000000000021000021000000000000040000000000001000000020000000000000000001020000000000000000000000000001001000000000000001000000000040000000000001000041001000000001000000001000001001000041981000000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-3,4,14⟩,⟨1,1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,
    ⟨⟨6,8,11⟩,⟨5,-5,1⟩⟩], 0, 0x0⟩)
    b59o b19o b53o l59_19 l59_53 l19_53 s19o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v19_53_61 : Blocks (19,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x840008037b8000000000002000020000010000100421084000000198000000000000100420004000803300000000000000108001080010000005281080000800000421000000001208240002000000000001084000000100420002000040108000004000000100401080210000008020000000800008021080000842008400080000002100001004200000008400084200000000001000210002008021,
    0x18000010000108401c0020000000000000020000000040108000000208841106b400042000001004010002000000000000ec00004200800006c200002000000006c1004000040000020002c0004000001908000080000800000020c8021000000842108000000010002000401000010000000020000010800108000054000003500401],
   [⟨⟨-6,5,6⟩,⟨-1,-1,0⟩⟩,⟨⟨-4,0,9⟩,⟨2,0,1⟩⟩], 0, 0x0⟩)
    b19o b53o b61o l19_53 l19_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_19_61 : Blocks (59,19,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x8004000000000000000004062f0000400810010000000000000400000400400010800000010000000400400000400c00400010410000400000010004c0040000040000000040041000000082080001000001000000000002ac000102b0000010000018400000000010000000000c100084000000000104000300000000000004005d01d000001000001012000001040000040000001000000000001001001003001040000000040001001001000000001041040001040000000000041000000,
    0x40000040042a8002a000080000000000040000000000000000001000000000000000019000001000019b800000420000000400010000000000010400017000c004001c000000000000001000020040043040000000000000000020041001d800400c00000000010400000000400000415c0081cc00000000170000000000000010000810410010010000000000000400000000410020010000140410400000010000400000000000000000010230410408c0000000000000000001001058000,
    0x2200000000100000004000000100104154004000000000004000000000000002d08000100000104000208000200000002d000041d41003000000000001040000000001001000001e400000000000c00010400410010000400000400b000001b0000000000006c0001001040000041001001001001040000040040001001001000000001001000027040000040001027000040000001001001001003040000000040001001001000002080001040040000029080000000a40002000002080000,
    0x2080041002b000010400000000000000400000780400030010010010000000400400000400400400010c1000040000000000040040000980000000040981001001000041001001000000000001000042000000080000001000032040580000016002001000040000041041001041040040001001000000000040000041001000040040000000001000041000080080a02a00001040000000001000002080000000080041041003001000000000000037040000040000001000001041880000,
    0x104000078004001e0400010000030000000000010000000400400010250250000400000000000010400000000000010410400000410400000000010000000000000010410410400400000000000010000000010400000c0040000000001034041000000040000040000000000000040001040042001002041000000000000c4000004068168200100000000100104000004004000000000104000000000200200100000004004000004004104004104100004002c080000040000000000000,
    0x400000400400004400410000000010000000400400010410400400030010000000000400000000400010010010000400010000000100000000000000000017c00c00400410000000007c00000400400010410400c0001001000000000040000040000000900040000040901000000],
   [⟨⟨-354,1061,2241⟩,⟨-3,-1,0⟩⟩,⟨⟨-44,11,46⟩,⟨0,21,-5⟩⟩,⟨⟨-29,-14,56⟩,⟨-1,2,0⟩⟩,
    ⟨⟨-26,4,59⟩,⟨-29,-203,1⟩⟩,⟨⟨-19,26,56⟩,⟨-11,-8,0⟩⟩,⟨⟨6,1761,1781⟩,⟨-174042,594,-1⟩⟩,
    ⟨⟨846,1421,1881⟩,⟨-603,359,0⟩⟩], 0, 0x0⟩)
    b59o b19o b61o l59_19 l59_61 l19_61 s19o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_29_37 : Blocks (31,29,37) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x28007380a000000037a00000068100017f44008800007800002a00001ce0000054000440188420d001a00000f83f20000000240f0000002600780004c00f83e00001080000a802108000002d5b00000000108750868000002008261002c0b4c37004120000100257],
   [⟨⟨-17,-7,28⟩,⟨2,-5,0⟩⟩,⟨⟨7,7,32⟩,⟨0,-9,2⟩⟩,⟨⟨8,23,23⟩,⟨3,-1,0⟩⟩], 0, 0x0⟩)
    b31o b29o b37o l31_29 l31_37 l29_37 s29o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_29_43 : Blocks (31,29,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x400000000000000000000420a2000000000000000000000000000000000b41000000b40000040000a41000000000000a40000000040000000026002000000002000040000000041077000000000000000000000000000000000000000001000000040000000000000000040000000000000000041000000000000000000000000000000000000000000000000000040000000001000000000000000000000000000000000040000001000000000000000000000000000000000001000000,
    0x4004000000000000000000000000000004000000000000100000000000004000000000004000000000000000000000100000000000000000000000000004000006e097000081000000b800005800000410610000000000400000007c0000041000000000000040000000e4000000000100004000000000000000000006cb010000000000000000000000000000000000810000000800008c0000081042000000000000000000040000041000000000001000000000040000000001,
    0x40000000000001000000000000000000001000000000000041000000040000d80000000000001000000000000040d41000042001000000000040000000080000410001000000000000000000040001c0101803000000008200004068000008100000000000008000000090000000000102b00000002b000040000000041001000000000000000000001000000000000000000001000000040000000040000000000000000000040000000040000000000000000000040000000040001000,
    0x380000010010000400000000000000010000000000400000000000000000000000000010400000000000000000010000000000000000000000000000010000000000000000000000000000000000010000000400000000000000010020000000000000400810000000000010000000000000809c200000000100004200000004000008000000001e000041001000040000800000000001054000000000000500040000000000000000001000000000040000000001001040000000,
    0x1d001000000001000040701000000000001000000000000a8006a000000001000011000000441000040000000002000001001000080000040000000002001000000001000080040000000000000000001000000000040000000034001000000001000040000000000001000000000000000000001000000000000001000001040000040000000001000028028000040000000000000001000000000040000000000000000000000000000000000000000040000001000001000040040000,
    0x2500000200200004000000000000001b001031002000040c40642000],
   [⟨⟨-27,-27,43⟩,⟨0,-8,-5⟩⟩,⟨⟨-19,101,391⟩,⟨-16,-3,0⟩⟩,⟨⟨-11,1,30⟩,⟨0,1,0⟩⟩,
    ⟨⟨-6,-5,31⟩,⟨-1,1,0⟩⟩,⟨⟨-3,7,57⟩,⟨2,1,0⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,
    ⟨⟨31,41,401⟩,⟨4,-3,0⟩⟩], 0, 0x0⟩)
    b31o b29o b43o l31_29 l31_43 l29_43 s29o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_31_53 : Blocks (29,31,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x1424081461140080404405a00100000000020464140511161091001141960154001a150004146245441008241015012240000000000640640010640104854],
   [], 0, 0x0⟩)
    b29o b31o b53o l29_31 l29_53 l31_53 s31o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_31_59 : Blocks (29,31,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x9000004a2000220000009802108400000000002004c01084210840000021004340840000001050200842008001000200062100221000200541500021084010000008420000210002108400904000c82008000084000000000020080200002108001004000040000001080000800000401084009800004000002140000004c0005000080210002000001004000800000001000000c02008601000010842008000,
    0x2000401000010840000020080000800100401000000000108021000000042000020000200002000400080010541500000],
   [⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b29o b31o b59o l29_31 l29_59 l31_59 s31o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_31_61 : Blocks (29,31,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x100401004000000000000000000000000001004000802000021000000800000000000010040008000000000000008000004000040000000000000000000000000000040100001004000000000000002000000000410004000000000c00000000000100001000000000000040000010000000000004000082000000080000000000400000020000000000000200000000000000000840000000,
    0x1004000000008000000000000000000004010000000000000000000000c000000000800000000800000000000010000000000080000002000000000000000000001000200000000000004000000000000000010000000000004000000000000080200040000000000200000000000000000000200060000000000100000000000800000000000000000000000000000000000000000000000000000,
    0x200000000000000000000000000000000000000000000000040000000000000000000000000000000100000000000002000000080200000000400000000000000000000000000000021000000040000000000000000000c00008000000100000080000006000000000000000000400000000000000020004000000000000000000000000000000000000100000000000000000000,
    0x4000000000020000010000000000000001000000001080000040000000000000040000000000200000000000000000000000000000200000000000000000800000000000000000000000000000000000000000000000000000000000002000000080000000008000080000000000000000000000000000000000000000020080000000000400000200000000000000000002000002000200800000000,
    0x40080000000000000000000800200800004010800010000000000000000801000210840000020000000000000000004000042000000100000006000000000010000000000000200000000000000000000000000000000000000000000000000000000000000000000001004000000000000000000040100000000000000000000000000000000400000000000000000000030800000400000000000000000,
    0x100000000000002100000000010800000000000000000000400000200040000400000000000000000080000000000000004000000000000000200000000000000400000000c0000000000000800000000100000000000060000000000000400000000000008000000010000000800000000000000001000000040000000100400000000000000000800100000000000000000000000200000000801,
    0x40000000000100000000000040100020080000000008000000000000100000000210000000001004000000000000080000000000001000000080000020008000040000000004000000000000080000000000060000000000008000000000040000000000000000000021000000000000000000010000100000004200000000020004000000000000000010000000000000010002000000000000040000020,
    0x8000000000800004812000000000000000000000042000020000000000000000000000040100400080000000000000000000000000000080200000000000000000000000001000200000000000004000000000001000000000000400000000040000000000000840000000000001800000000000000000008000000000000000400000000000000400004000000008001000000000100440,
    0x802000400080000000000000000000002000000000200800000000000200002000000000000000008000000000800000000000000000000c000000000000080000002008400000000000000000000000800000000000009826000000000000000008020004000000000000000000800000000000200004000000000000000000020080400000008000080000000000020000000800000020,
    0x21000200040000000000000000000000080000002100000000000802000020000200002000000],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b29o b31o b61o l29_31 l29_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_29_37 : Blocks (41,29,37) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x24004820080000003608000006c100001084008000004000002600000198000004000580108420b000100000900320000000020980000026000400004000820000010080000802108000002f7080000000108421bdc00000200802100020d682100401000010035a],
   [⟨⟨-1,4,4⟩,⟨-1,0,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b41o b29o b37o l41_29 l41_37 l29_37 s29o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_29_37 : Blocks (43,29,37) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x2683871c8421845e90b028244a18b8381fc2b2f513],
   [], 0, 0x0⟩)
    b43o b29o b37o l43_29 l43_37 l29_37 s29o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_29_53 : Blocks (37,29,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x401000010840008421000000000080010000200040000020004200002108400084010802008001084010040000000002000400000400004000002100400084010842008400000210840108000004210040000400080200802100000000000042000231000010000000000000008c42000000000210000000000a500000000000000040008294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b37o b29o b53o l37_29 l37_53 l29_53 s29o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_37_59 : Blocks (29,37,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x400004000002000020080000402180020004000040008001050210042000034000010000100400050010000100014000210802008400000000800000420000000040000420000000002000001000010042000420880200002108000086200042000000000010040000420000000000008401004010000100420004010000000000000000800008000004000842000001080000800000020084000040100000,
    0x8800000000000010822008421084000002100000000000802000020004200042104000800200040008001000010000108000],
   [⟨⟨-3,-3,7⟩,⟨0,2,1⟩⟩], 0, 0x0⟩)
    b29o b37o b59o l29_37 l29_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_29_37 : Blocks (61,29,37) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x400082008000000300800000601000010840010000008000004000001100000040004001084208000100000100220000000020100000004000400004000804000002080000802108000002310800000001084218c400000200802100020a5021004010000100294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b61o b29o b37o l61_29 l61_37 l29_37 s29o s37o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_29_41 : Blocks (43,29,41) :=
  triple_test (c:=true) (d:=true) (C:=⟨7,
   [0x2040ab020408102041020204081660408102c0081020408202040be28040815a0408102040812405e01020808103340810205881020408102040812c9c0ae020408102040810274f81034c0810404081040408102ec09102040820204101020408164040820204082020408103022b50208101900408102040a4026408102a808102fca81020409002e80d00205c01040614304063520204f0102700810204101020548102040a302040810268081020408102057937a0408102040a20204d81020408102a0081580408102980812e040810204081040408102066010204081,
    0x204098020408102941019305a0102080c402040814006b014204081],
   [⟨⟨-129,-69,146⟩,⟨392,-735,-1⟩⟩,⟨⟨-39,141,146⟩,⟨882,245,-1⟩⟩,⟨⟨-34,111,171⟩,⟨-49,-15,0⟩⟩,
    ⟨⟨-31,-21,49⟩,⟨2,-3,0⟩⟩,⟨⟨-23,-13,47⟩,⟨-4,7,0⟩⟩,⟨⟨-9,1,61⟩,⟨0,1,0⟩⟩,
    ⟨⟨-7,-7,53⟩,⟨0,15,2⟩⟩,⟨⟨-7,3,63⟩,⟨-1,-2,0⟩⟩,⟨⟨6,141,151⟩,⟨1150,-50,1⟩⟩,
    ⟨⟨21,41,41⟩,⟨2,-1,0⟩⟩,⟨⟨23,23,43⟩,⟨0,15,-8⟩⟩,⟨⟨33,33,43⟩,⟨0,-13,10⟩⟩], 91, 0x2800020c00100010008b0005200601000100000010c0140400c400002000000204020c00000400040000003f0000140400c001000100079000020060000020002000ec000830080000020000001cc010020000000000000003940018800080000000000071000000040000000002000e10000000c0200000004001bc00100300040004000000360000000010000080000006b800300000100010000000d4000000000300040004001a2000003000000080008003380010000000000800000066800000000000000000000cd000400002000000000001980000020000000000080032c0000000008000000100065000020060000020800000c428080000030004100000174000080180400040000002d0a001062000000800000055000520060000020800000a00000200000000010000013e000c4000000000200000270000004100000000000004d8c00000400800000000009800c0000000000410000012a0000801800000800004023c00014040000018040080428000280800000310400007b014040000000003100200e200008000c000004100001ac000000300000000400803400000004000000000010067000000000200020000000cc20000000000004000000194001800000000104000003100400000000000080000061000400000000001000000c000000000000000000000180400000000400000000002f8000280800000300041005500005010001882000000096000060000020000000401200000800000010000000023800000080000600004100410000001404180000082006e000080180000080100000c40000c000000000040080170000100000000000400002d0000029000000001882004640000018000000001040074000100000060008200000b8005200000006010400000d0000000c000080008000014000000100010000000000240000c0000000008200000300000000000000008010005000000000010000000200080000000000010001000000c000000000000000000000180000006000000000410000⟩)
    b43o b29o b41o l43_29 l43_41 l29_41 s29o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_29_41 : Blocks (53,29,41) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x68210074100020004000400200a0000400082e0086e10040008400003400803a000010840110a000001000021000000002008036b0400086e0006e10000008021080010802005ac1084000080100000100118802000420008001023100000000410000200034a0800000200880000294],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨2,2,7⟩,⟨0,-3,1⟩⟩], 0, 0x0⟩)
    b53o b29o b41o l53_29 l53_41 l29_41 s29o s41o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_41_59 : Blocks (29,41,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8001000000800100400000000c021002000022100220000000002000420000200002008000000000543500400080000040000400000000840100020000000000008001000000842000001000000000000400080009d4150000000000000000cc000802108000000019000004820000200040008000000000001400420004000d000004000400000201000000002100400004010000000021002200822000000,
    0x2000020080010040000000080000000000401000000002000021080009800100420080200000004c00000000002000000904140c80000001050000000000001],
   [⟨⟨-3,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b29o b41o b59o l29_41 l29_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_29_61 : Blocks (41,29,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8020080200004010400004200802000021084001040000b41d000000001800000800000001000201001010401000160082100000008200d801004010040000af70800008400080000040110401000360002100402000210580110000000010000008020000200082200000002310800000000000010082000001104208c400008000000008000004400040008020a5020008210000208400000000000000294,
    0x40080210800000800d07400802008200100000040110001000010400000001002f7],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨2,2,7⟩,⟨0,-3,1⟩⟩], 0, 0x0⟩)
    b41o b29o b61o l41_29 l41_61 l29_61 s29o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_53_43 : Blocks (29,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x3fa10e4109006513562801d004628890004a01200910064b1a150380070a948,
    0x56c1542050aac2a3fa0280d9d2],
   [], 0, 0x0⟩)
    b29o b53o b43o l29_53 l29_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_29_59 : Blocks (43,29,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x5005010526008060000000018029080050511140010522000008480100200a400120800002002061405451414004104451444005145050450044445011050045,
    0x8024080120005041],
   [], 0, 0x0⟩)
    b43o b29o b59o l43_29 l43_59 l29_59 s29o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_29_61 : Blocks (43,29,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x780dc0dc0b40000040059000002c800800800007760b600006a00000105a04000000002e0400009c0000000011000040040001042002000001001842000000001d00a410160310340020000010415c00000a8000d00000020002074030000cc10006360360010000ac00101f0400000000020000009000800000400015410000000000410800000000000000010010800000260424000410000010000000000800000130400220000400800410800018c2000001481000000000000000000041,
    0x406c0dc2dc000000100005c040ac0080bc0040040000002014040001000025001000000002000041],
   [⟨⟨-882,493,1103⟩,⟨128,229,0⟩⟩,⟨⟨-753,707,1082⟩,⟨292,311,0⟩⟩,⟨⟨-658,417,1277⟩,⟨-154,-243,0⟩⟩,
    ⟨⟨-493,122,1407⟩,⟨-49,-198,0⟩⟩,⟨⟨-423,862,1147⟩,⟨-377,-185,0⟩⟩,⟨⟨-282,133,1463⟩,⟨-25,-53,0⟩⟩,
    ⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩], 0, 0x0⟩)
    b43o b29o b61o l43_29 l43_61 l29_61 s29o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_29_53 : Blocks (59,29,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x110160560000410410041805506144425120000410101005105198500951402510104489000014050100000054000500005000001045],
   [], 0, 0x0⟩)
    b59o b29o b53o l59_29 l59_53 l29_53 s29o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_53_61 : Blocks (29,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4100004004104000000000000088000048000002e000001002b02b2200000000104000000000000000100184001900004004100000000000000000178000104001a00000000104104000060000002004100000000000104004000004000000000000105d000000016001040000040028002440000001000000028002001c408e3000000080080000000040000bc0b13b000008e3040068000080000000cc10000280140800000009a6000a695400000000000320000820000400409a6,
    0x10000010000010410010400400000000000000005c0000000001001040000000700041001001040001040000001001001000040000000000000041000001040040000001040000040000000001041001000001000000040000040001000000001040000040000040000000040040041000000882a690800000000300000400100220000010000000006c000000104001f040000001000000041001001],
   [⟨⟨-124,96,211⟩,⟨-371,-477,-1⟩⟩,⟨⟨-104,51,236⟩,⟨25,51,0⟩⟩,⟨⟨-76,124,219⟩,⟨715,440,-1⟩⟩,
    ⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨2,2,7⟩,⟨0,-3,1⟩⟩,⟨⟨16,156,211⟩,⟨530,-53,-1⟩⟩], 0, 0x0⟩)
    b29o b53o b61o l29_53 l29_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v29_59_61 : Blocks (29,59,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x14ed4232b118ec0d29822f0480254458c2c759542bd24274809c5291c02f4115,
    0xc2a0c29a8941313f27ad02a61594484ca701c092a186b458100f0a58a1091340,
    0x4eb00880ba528f8c425a19092207],
   [], 0, 0x0⟩)
    b29o b59o b61o l29_59 l29_61 l59_61 s59o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_37_31 : Blocks (43,37,31) :=
  triple_test (c:=false) (d:=true) (C:=⟨6,
   [0x410410410410410410410410419010604410418c104104104148104104104158104104104104104141498174104104104194105c0414d404105504104104104104191274104104104158104104104106204104104104104104104104104104104144104105505c0410419c1041041041041941041041041041041041041041041041041041041063041041041041041041041041041041041041041041041041041041041041067041041041041041041041041041041066041041041041041,
    0x801041881041413041041041041041041],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,11⟩,⟨0,1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 86, 0x300a02000000060104041d0731404000620000100eb300a0000801804008003700029000000031040000d2018a00100000c00104030cc500083000020800000b4018a000004188000800294a400c000000000820009b40000000e03148310401fcc50000020c0208000007041cc02808300801000015008398a020000180410038400073140400c400800070083800601480188200000⟩)
    b43o b37o b31o l43_37 l43_31 l37_31 s37o s31o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_37_53 : Blocks (31,37,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨5,
   [0x2000000000000000000000000000000000000000000000100400004000800000000000000000000020000000000000000080000000100000000000040000000000000000006c0006c000000100000000000040000000000000000000000000210000000000000000000000000000000000000000000010000000000000000000000001004000000000001000010040000000000000000000021,
    0x40000000004200000100000000000000000000004000000100000ad40000000000000040000000000000000010000080000080000000000000002000000000000040000001000000040000000000000000000000000000040000000000000040000400000000800000000000000000000020000000040000000000000000000000000000040000000000000040000000000000000000000000000000100002,
    0x4000000000000000000000100000004000002100001000000000100000000000000000040000010000200000000000000000400000000000100000004000001a00000000000000006800004000000000000004000000100021000000002000000000000002000000008000000100401000000044200000000000032000000c8000000010000000000004000000000000000000000000400000010000000000,
    0x8000000000001000000000000002000000042000000000000800100000000010000000001004000002000000000200800100000000000000000000000000000000000000000000100000080010000000001004000000000000000000800000000000000000000001000000000000000000000000100000000000000000001000000000100014000000001400000088200000100040004000000108001,
    0x1000400000000000000200002008020000000000000000000000800000000000000040000000000000000000000000000000000001000000802100000000000000000400080000000000001080000000108000000000000004a4008000000000000008001000000800000000000000040000000000000001100000000018800000000000000000008020000000000000000000170000005c00,
    0x802000400000200000000000000160000000000b00000000000000004200000000000000000002008000000000000000000004000000000000000020000000000080000000000000008000002000000000000002008000000000000000000080000000000000000000002000000000000000008000000400000000000000000030000300000000000000000000200000000000000200040000000,
    0x8020000000000008002080220800000000000000002008400000000020000001002000000000000002600000004c2000000000200000108020],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b31o b37o b53o l31_37 l31_53 l37_53 s37o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_37_59 : Blocks (31,37,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x100000100000004000004080000000150104050002000001000040000100105f01f50000050100000100001301300000101200001500000100078148054005e00000000004000000104000000000100000104000000000004000001c00000100170001a04004044000005584000005104002154000000000001f01f00000158000000000000004100101d01b000001001740001001000000000000000000040000840000018000061040000001800000040000000040060000019001000000,
    0x4000000000000001c0400400507134130000000410000000000000407800005c001e04001d452001000040740011000480001000001000001040000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,0,6⟩,⟨-1,0,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b31o b37o b59o l31_37 l31_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_37_61 : Blocks (31,37,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x1002200020000020001700000b8000000400004000000080400000105836000000080000400080000085700000b84010820108420000200001008001000001040000021100010002200002084000800010000104000000100002000000d8160802200422000200842000000000420000010402084010042000000000201080100000004000800008420080410880010800000010002108440000400800100442,
    0xd0002104000000110000000000034100042000001042108001004000080108000d08000000008000000000080108b400000000601084200002000430000010000008000],
   [⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,11⟩,⟨0,1,0⟩⟩], 0, 0x0⟩)
    b31o b37o b61o l31_37 l31_61 l37_61 s37o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_53_43 : Blocks (31,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4168105a44070000001000000004194002a0000000250000008800180000000000000226000010130000180000410010200016000009c0a000000000000000014810270000000000000240000245800005806400008c00006400230000000000000000000170005c09400000000000250009c000000000000068001a00002700000000000002404002400044006b000013a0098000000102600100000000005488000000000000000002206b0000008c004004002302a000540000,
    0x1b01000104074100000001b00100101b00000098000000002601b0000000400400400407410000005805405800000540570415c0040000000000700640000000000641001040020481001000040],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b31o b53o b43o l31_53 l31_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_31_59 : Blocks (43,31,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x410000000000800000800000000000000000c0000000000000002001000000000000000000040000000000000001000000000000040000000000000040000000000000000000040080040000001040000000000000000000000000000000000001000001000000000000000000000000000000000000000000000000000040000000000001000080000040000000000000001000000000000000000000000001000000081000000001000000000000000000040000001000000080000000000,
    0x400000000000010000000410000000000400000000000000000000800400000000000400000000000040000000019c00000000000270000000000000000000000000040000000010000000000000010000400000020000000400000000010000000000400d2003000000041040000000000000000000100000000900040000024000000000000000040000040000000000041000000000004000000000000000000000001000000058000000000000001000600000000000000000041000,
    0x2000000001000000040000000001001000040000000000000041000000000000002000980000000040000004026000000000000000000000000040001041000000000000000000001000000001000000000000000040000040000040040000000000001040000000000000000000000000000040000041000001000000001000000001000000000000000002000000100000000000000040000000000000000000040080000000000000001000000000000000000000040000000040000020,
    0x100000005c0000414030000000000000c00000000410000000000000000000000000400000020010000000000000000000000000000010190590000400000010000000000000000020000010000400410000000000000000000000000000010000000410000000000000000010000400000c30000000010000400010000000010004c0001000000082001001000000000000000040000000000000001000741000000000001000000000000680000680000000000001001000,
    0x1000000000000000001040000080000000001002000000040000000000000040000000000001000000040000002040000000000000000000000000040000000040000000000000001000000000040000000000000000000000000000000000000000000000000000000000000001000000000000001000000000000000000000000000100000000000000040000000040000000000000000000000000001001040040080040000000000000040000002000040000001000000,
    0x10000000800000400000000000000000000230400000000008c00001000000000000000010000000400000000000000010000000010000400000000000000000400000000800000000000000800000400000c0000000000000003000000000000000000000001000080000000000000000000040000000001000000000000040000040000000000000000000000001000000000040000040000000016000580000000001000000000000000100000000000000004000000000000000001000,
    0x100000008000000000100000000000100004100000000000100001b0000000000000406c00000000000010010000000000000000800000000000000000000000000000000010400010000000000000000010000000000000000010000000400000010000000000000000000000000000c0001000000000000000000080000000000000000001000000000000001040040000000001000000000000000000040000000000000000040000000000000000080001000040001,
    0x40000000000000000002000001000000000040000000000040002000000000041000000000040000000000000000000000000000000000000000000000000001000000040000000000040000000000001000000001000000000000000000000080000000000003001000000000000000000000004000000022000000000880040000000000000000000000000000000000000000000001000000000000000000000040000000100025025000000000000000000001000000040000000002,
    0x30020000000000000000400000000000400000000000000000000000000400000000000000000000000010000000400000000000800010000000000000000000000400000000000000010000010410000000000000000005c0000001000000017000],
   [⟨⟨-7,8,8⟩,⟨1,1,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-2,-2,13⟩,⟨0,6,1⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b43o b31o b59o l43_31 l43_59 l31_59 s31o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_31_61 : Blocks (43,31,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x1001011001000000000000000000000000000000001001000040040000041000000040000000000000029001000a40000000000000000040000001000001000000000000000000000000000000000001001000001001000000000000000000580000000001016001000000000001000000000000001000001000000000000000040000001000000000000021000001040000000040000000000001000000001000000000000000040000000000000000000041000000000,
    0x1001000000000040000000000000000000000001001000000000000000000000000002000000000001000000000040000000000000001000000000000040000000040000000000000000000000001000040000000000000001000000000000000000001000000000000001000000000000000040040001000000000000040000000000000000000000001000080000000000001000000000000040000000000000000000000000000000000000000000000000000000000000000,
    0x40000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000040000000040040000000001000000000000000000000000000000000000041000000001000000000000000000000002000001000000001000000040000000040000000000000000000001000000000000000000040001000000000000000000000000000000000000000000001000000000000000000000000,
    0x1000000000000040000001000000000000000000040000000001040000001000000000000000001000000000000040000000000000000000000000000000000040000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000040000000000040000040000000000000000000000000000000000000000000000000040040000000000001000000040000000000000000000000040000001000040040000000000,
    0x40700000000000000000000000040001001000020001040000880000000000000000022001000041041000000040000000000000000000001000001040000000040000000080000000000001000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000001001000000000000000000000001001000000000000000000000000000000000000001000000000000000000000000001040000001000000000000000000000,
    0x1000000000000000041000000000012040000000000000000000000001000000040001000001000000000000000000000040000000000000000001000000000000000000040000000000000000040000000002000000000000000040000000000040000000000000080000000000000001000000000000000040000000001000000001000000000000000000001000000001000000000040040000000000000000000040001000000000000000000000000000040000000001001,
    0x4000000000000100000000000000101d0000400400000000000400000000000000100000000000410000000000010010000000000000007c0000000000000001000000001000000040001000001000000000001000000000000000040000000000000040000000000000040000000000001000000000000000000000000041000000000000000000000001000001000000001040000000000040001000000000000000000001000000000000000001000040000000000000001000000540,
    0x40000000000040000018018000000000000000000000000001040000040000000000000000000000000001001001000040000000000000000000000000000000000040040000000000000000000000000000001000040000000000000001000000000000001000000000000001000000000001000000000000000041000000000000000040000000000000000000000040000000000000000001000000000000000001000001000000000040001000000000028028040,
    0x400400010000400000000000000000000000000400000000000400400000000000000400000400000000000000000000400000000000400000000000000000000000010000000000000000400000000400410000000000000000000000000000400000000000000006406400000000000000000000400400010000000000000000000000400000000000000400000400000000000000000000000407800400000000400000400000000000000400000004c0000000040,
    0x501000040001000000000000000000000000000b00000000041000000000000040040000b00000040000040000000],
   [⟨⟨-5,0,6⟩,⟨1,0,1⟩⟩,⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨0,5,6⟩,⟨0,-1,1⟩⟩,
    ⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,11⟩,⟨0,1,0⟩⟩], 0, 0x0⟩)
    b43o b31o b61o l43_31 l43_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_31_53 : Blocks (59,31,53) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0xc00001000000040000000001001040000000000000000000000000000000000000000024900000000000000000000000001000040000dc0dc0000000011000000000001440000000000000000000000000000000040040000000000000000000000040040000000000040000040000000000000000000000000000000000000000000000000000000000000000000000000000000640000000000000000000000000000000000000000000000000000000000841040000001000000000001000,
    0x40001000000000000000001041001000000000000000000000041001000001000000001000000040001000001000001020000001001001000000000000000000000000000000000000000000600000000000000000000000000000000040040000000000000000000000041001040000040700000000000040001040000000000000000033001033040000000000000000000000000000000041040000000000000000001000a41a40000000000040000041000000000000000000c00001,
    0x1000000000000000b00001b0000100000004100000000000000000000000001a000000940000000025000000000000000000000000000000000000001000000041040000000000000001000000001000000040000040000028028040001000041000000001000000000034000001034000000000000001000000001000000000000026000000000026000000000001001000001000001000000000000000000000000000000000032000000041000000000032000001000000001000,
    0x40000000040000000000000000880000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000041000000040000000000000000d80000001040000036001000000,
    0x6c004000000100000000000000000000000100100000000000000000000000000000000000000000000040100000040000000000000000004100000000000000004000004000000000000000000000000000000000004000004000100000000100000000000001600000000000000000000000000106f00000002f0000400000000010410000000000000007c0000040041000000001000540000000000040000000015000000480000012001000000000000000000000000000000000000000,
    0x8c00000000000000000000000000000170000000000400010400000000000400000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000014c000000001300000000000002e000000040001b80000000000000000000000000000000000000000000000000000000001000000c40000000c4000004000101d0010400000000400000000000010010400000000400000009e7000000000000000000000000000000000000000000000000,
    0x14000000000000040000500000000040000040000000000000000000000000000000000000000000000040001780000040000040000001000001000000040001000000023000000000000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-21,-6,34⟩,⟨11,-33,1⟩⟩,⟨⟨-9,16,36⟩,⟨7,4,0⟩⟩,
    ⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,
    ⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b59o b31o b53o l59_31 l59_53 l31_53 s31o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v31_53_61 : Blocks (31,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x84000802108000000000002000020000010000100ae2884000000108000000000000100420004000802100000000000000108001080010000000421080000800000421000000000108020000200000000001084000000100420000200540208000004000001b00801080210000010040000000800008201b0000084200e400100000002100013004400000008400960200000000001000420002008021,
    0x1000010000108413082c000000000000002000000004010800000020084010042000420000010041b002200000000000d0400004200800000600000200000005438004000040000020000200040000001900000800008000002e0080210000008b5410000000010002000401000010000000020000010800108000004000002106414],
   [⟨⟨-17,-12,33⟩,⟨-5,7,0⟩⟩,⟨⟨-3,12,37⟩,⟨12,0,1⟩⟩], 0, 0x0⟩)
    b31o b53o b61o l31_53 l31_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_31_61 : Blocks (59,31,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0xc00000040100000000000502000000082e08000000000080200002000001000200000090020004000e8000000100000000000440100400004160800000020084010000000000a80200640008000000000840008020080000041600414080200040004c0000000080210e801004010042000020000010000100001004200842100021d80009040008000000210040108000003730000008001004000840000000,
    0x8400c00310800000000080200802008021082e100400002a1004000000000401080010060100001000000e420000200042000020000000840008001004000842100401],
   [⟨⟨-21,-6,34⟩,⟨11,-33,1⟩⟩,⟨⟨-9,16,36⟩,⟨7,4,0⟩⟩], 0, 0x0⟩)
    b59o b31o b61o l59_31 l59_61 l31_61 s31o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_37_43 : Blocks (41,37,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0xc452fd0312a1e023f78ae956975230d1a0861d64d550234b187503a1032a84c,
    0xaaa663],
   [], 0, 0x0⟩)
    b41o b37o b43o l41_37 l41_43 l37_43 s37o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_37_53 : Blocks (41,37,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x20080010802108000080000000080010080200800000001080010802108000004200040000020084010000008420004010002000401000010042108000004210000008420000010802000420000010802100400000200000000000002010400000400080210040100001004210000000000000200002008231000010000000000004008c40100000000010040000400a500100000000000040000694],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b41o b37o b53o l41_37 l41_53 l37_53 s37o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_41_59 : Blocks (37,41,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨1,
   [0x90940f2320262280748440d20090e10048d000cb81862480164c4430345032a0,
    0x22940805023896a04020dc1401],
   [], 0, 0x0⟩)
    b37o b41o b59o l37_41 l37_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_37_61 : Blocks (41,37,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x802100020000010000100000080000002000020000000802000001004210000000400004000800000421000000840108021084200002000001080010000080400002d60800200041000100840008000080000840000001000010000008401080210642100040c844000000002310000008401b58020042000000000408c401000000640008000c88200802110400a5000000010030110820000200801800694,
    0x80010840000001080000000000021002010000008702080020040004018080000840000000080000000000401084200000000421084200002000421000010000008000],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,⟨⟨1,6,6⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b41o b37o b61o l41_37 l41_61 l37_61 s37o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v37_53_43 : Blocks (37,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x21a043408020000010000008720004000001900000b0012000000000005a400040100012000210040100640003600800000000000010841b000000000006000062000020098000b80009801700000000000000004400883200000000019003600000000000a00140001b0000000000060200600008021000010834000001068010000000021b000000000000000582100000b8020080170040008000,
    0x54010042008400000150040105400003400000006815000000802008020084000020008200000210c421880200000000020980000000098401080010840100020],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b37o b53o b43o l37_53 l37_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_37_59 : Blocks (43,37,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x10000000000000000000000000000000000000000000000000000000010000000010000000000000000000000000009c0000001000027040000000600000000000000000041000001000000000000001000000001040000000000000000000000000000000000000000000000000000001000000000000000040000000000000000000000000000000000000001000000000000000000000000000000040001000000000000000000000040000000000001000001000000000,
    0x1000001040000000000000000000000000001000000000000000000000001040000000000000001000000000000000001040000000000000000000000000040000000000000000001000000000000000040000000040000000001000000000000000000040000000000000001b00000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000000001040000000000000000000,
    0x250250000000400000000000000010000160010000000000400000010000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000010000000000000000000170000010000400010000000000000210000000004c0000840000000000028000000000000000000000000041000001001000001000000000001000000000000000000000000000000000000040040000000000000000000000000000000,
    0x40000000001000000000000000000040000000000000001000000000040000000041040000001000001000000000000000001000000040000000000000040001000000000001000b40001000000000000000000000000000640000001000001000000001980000000000000040026000001000000000001001000000000001000001000000001000000000000000000040000000000000001000000000000040000001000001000000001000000040000040000000000000000000000000,
    0x1000000000000000000000040000000000000040000001000000000000000000040000000000000000000000000000040000040000000000000000000001000000040000000000001000000001000000000000000000000000001000000001000001000000000000000000000040000000000001000000040000000000000040000000000001000000000000000000000012800000800000000000000000000000000000001000000000000000000040000000000000000,
    0x104100100000004000000000000100000001401e00000000000000000078000000000000000000000000004000000000000000000000000000000000000000000000000000000000074000000040000001d00000000000000000000101b0000000400000000000000000010230010000000008c000100000000000000000000000000004000000100004000000000100000000000000004002b000000001000000000000000000000000001000000000000000000001000000000000000000,
    0x29000000001000000000000000900000040024000000000000000000000000000000000001040000000000000000000000000000040001040000040000000000000040040000040000000000001000000000000000000000000001000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000000000001000000000000001000000000000000000000001000040040001000000000000001,
    0x4004004100000000000000000000000000000100000100000000000000000002200000000188000100004000000000000000004004000104000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000006a040000000040000000000000000040000001001000000000041000000000000000000000000000000000001000000000000000000000040000040000000000000000000000000000000000000000041000000,
    0x4068000004000100000000000000000000000000004000100000000000000000000000000000000004000000044000000000000000000000001c00070000000000000000000001500000000001f01f000000000000000000001000040],
   [⟨⟨-39,-6,40⟩,⟨13,-78,1⟩⟩,⟨⟨-31,30,36⟩,⟨-1,-1,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨24,30,41⟩,⟨-7,7,-1⟩⟩], 0, 0x0⟩)
    b43o b37o b59o l43_37 l43_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_37_43 : Blocks (61,37,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨7,
   [0x200000000408000000010000000000000046000000000000000000000000230000000020000000000000000000020400000000000000000000002f00bc000000000100000000000000013c001013c0020000000000008000000000000001000000000000010000080000000002000000004000000400000000000000000000152a005c00000000000000000000008000000010000000000008100000000000080000000000040000200000000000102000000000001000000000000000000000440000000000000088000000000000014003401400000000000000000000000,
    0x40010004001000000000000000000000000008100040000000080000000004000000004981000400100000000000080a00000000000500000000000010000019806600000000000000040000000000000000000000000070000000001c02000000001b00000000003780010000036000000000000000000000000001f00000000200f800000001000000001480010000052000000000000810000000000005500000000002a800001000000000040000000000000020000000000000000000000400000000010004001000000000000000000080000000002000010000000,
    0x400100000000000000000008000000010000000000008100000000000080000000000040000004000000000002000000004080000000100000000000000000000002040000000001000000000000000400000004808000000010004001000000000000000318000000000101180010000000000008000000800000000000000100000000200000000408000000010000000000000064019000000000000000000000010000000a2000800400000000000001440000000080000000000d406100000010001a800000000020000000040800000001000000000040800000000,
    0x8002d80000000000000000002980000005302040000000000000000002000000000001000400000000000002b80000008000000000202b80000000100000000000e80000001d00000000000001000108000000000000000000108000000000000080a80000000000000350000000000000000800000080020000100040010000000000000000023c700040010000080000000000000000000001000000100000800000000000000000027000000002000404e00000000000000000003e000400100f800100000000000080000009100040000000082000000000000000000081,
    0x201d8002ec0000000000000000100000800200001000400100000000000080000310000000007204039000000000000800000000020000000c00000000000000003000000800004000020400100000000000001000000000000800000001000000000000810000000020000000040010000000000000000000800200a000000001000000000000820000080020008002000000000000000000000000000001b800002f8000000370004080000000000000806801a00000000101800000000000000000000000800000001000008000000400000000b4000000000058,
    0x3c0000000000000078000000000000000000000000000400000b802e00000000000000020400000000000004001000008000000000004000000400000000000002b010000000ac04000000000000000000000000000000000ac000000000000ac01600000800000000020400000080000040001000000000000000000000009800000000260000001000000000040000004000000000000000810000000000000000000000000001000008000000000200000000400000040000000000000008002000000000000000008000000000000080000000100000000000081,
    0x20000000000000000080000000000031800200080000000000e1c0000000000000080000008000040800004080020000002000800200080000000000040000001d0002000000001d00000400000000800000080000000002000000000000000008000000000200000000008000000000004000000008000000000200000000400000040000000000000268000000800134000000010000000000200000000188000c40000000000000008002000800000000000000000000800000a8002000800200000000800000040000002600000000004040000000000000004c0000001,
    0x80000000002000000004000000400000025000202500],
   [⟨⟨-141,69,374⟩,⟨-125,-250,-1⟩⟩,⟨⟨-111,-111,374⟩,⟨0,-155,-46⟩⟩,⟨⟨-29,11,41⟩,⟨3,8,0⟩⟩,
    ⟨⟨-23,-23,47⟩,⟨0,2,1⟩⟩,⟨⟨-23,37,37⟩,⟨8,5,0⟩⟩,⟨⟨-18,-3,47⟩,⟨0,-16,-1⟩⟩,
    ⟨⟨-17,13,53⟩,⟨3,4,0⟩⟩,⟨⟨-11,-11,49⟩,⟨0,-9,-2⟩⟩,⟨⟨1,1,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨1,1,11⟩,⟨0,1,0⟩⟩,⟨⟨1,31,41⟩,⟨1,0,0⟩⟩,⟨⟨7,27,42⟩,⟨4,-1,0⟩⟩,
    ⟨⟨94,279,279⟩,⟨-92,31,0⟩⟩,⟨⟨139,174,339⟩,⟨-5,4,0⟩⟩], 0, 0x0⟩)
    b61o b37o b43o l61_37 l61_43 l37_43 s37o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_37_59 : Blocks (53,37,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x400004000002000020d00000068108280068000400080001004390668000281000010001304c0000412000150000100301902a00e00000000080000042000000004000042000000000200001600001006c0004200822000035d80000c42006ea00000000019064000042000000000000840105c0100001006e00040100000000000000008000d8000004000ec2000001d000008000000200e8000040100000,
    0x80000000000016080200c2d384c0000021000000000008300000200602005e3200400082e00440090001000010000108000],
   [⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨1,6,21⟩,⟨1,0,0⟩⟩], 0, 0x0⟩)
    b53o b37o b59o l53_37 l53_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v53_37_61 : Blocks (53,37,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x8021000200000100001000000800000020000200000008020000010042100000004000040008000004210000008401080210842000020000010800100000804000002108001000210001008400080000800008400000010000100000084010802100421000200842000000002310000008401084010042000000000208c401000000040008000084200802108400a5000000010002108420000200800100694,
    0x80010840000001080000000000021002010000008421080010040004001080000840000000080000000000401084200000000421084200002000421000010000008000],
   [⟨⟨0,0,1⟩,⟨0,0,1⟩⟩], 0, 0x0⟩)
    b53o b37o b61o l53_37 l53_61 l37_61 s37o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_37_59 : Blocks (61,37,59) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x4000040000020000201800000422080600040000400080020044100c2000021000020000100c000040300001000010006208020104000000008000004200000000400004200000000040000030000100460048400802000041180001042000460000000000300c0000a2000000000001040100c1300002008600040100000000000000010000180000500010c200000118000100000002008c000540200000,
    0x800000000000031002010c2108400000410000000000080600020000c4000c21004000802000c0008002000020000108000],
   [⟨⟨-6,-1,9⟩,⟨0,-1,0⟩⟩], 0, 0x0⟩)
    b61o b37o b59o l61_37 l61_59 l37_59 s37o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_53_43 : Blocks (41,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x2610842108020000010000008420004000000100000080010000000000004200040100001000300040104020000200800000000000010840100000000000040000420000200800008000080010000000000000000040008020000000000100020000000000008001000010000000000004200040008021000010802000001004010000000021080000000000000004210000008020080010040008000,
    0x401006400c8000000100401004000002000000004010000008020082400c80000020080200026108421082600000000020080000000008410080010c00100260],
   [⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b41o b53o b43o l41_53 l41_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_41_59 : Blocks (43,41,59) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x40000000000000000000000000000000000040000000000000000000000001000040000001000000000000000000000000000000000001001000000000000000000040000000000040000000000000000001040000000001000000000000000000000000000000040001000000000000000000000000680000680000000000000000000000017000000000000017000000000000000000001000040000000000000001000000000000041000000000040000000,
    0x410000000000000000000000000000000004410110000000000000000000400000000000400000000000000000000000000000000000400000000000000000000000000000000000250000000000000000000000000250000000010010000000000000000000400000000000540000000000000000000000140000400009c0000000027000000000000000000000000040000000000000000000000001000040000001000000000000000000000000000000000001000000000,
    0x40000000000000000000000000000000000040000000000000000000001000000040000000000000000000000000000000000040000040040000000000001001000000000000000000000000000000001040000000000000000000001000000000001001000000000000000000001000000000000000000000640000019000000000000000000000000000000000001000001000000000001000001000000000000000000000000000016016000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000000000000010000000000400000400000000000000000000000000000400000000000000000000010000000400000000000400000000000000000000000400000400000400000000008c0023000000000000000000000000000000000000740000000000000740000000000000040000000000000000000000000000000000000000000000000000000040000000000,
    0x400000000000000000000000400000000000000000000000000000000000000000000000400010000000000000000010000000000000000000000000000000000000000000000000400000000000000000000010400000000000000000010000000000000000000010000000000000010000000000000000000010000000000010010000000000000000000240000009000000000000000000010400004c00004c0000000000000000000001000000000000000000000000000000000000040,
    0x40000000000000000000000000000000000040000000040000001000000000000000000000000000000000000000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000040000001000000000001000000000000000000001001000000000001000000000000000000001000000000001001000000000000000000001000000000000000000000000000001000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000100100004000000000000100000000004000100004000000000000000000000000004000000000000000000000000100000000004000100000000000000000000100000000004000000000004000000000000000000000060000000000000000000000001800000000000000001b0000006c0000000000000000000000001000000000040000000000000000000000000000000400001000000000001010000000000000000000000000000000000000000,
    0x1000000000000000001000000000000000000040000000000000000000000000000000000040000000000000001000000000040000040000000000000000000000000000880000000880000000000001000000000000000000041000000000000000000000000000040000040000000000000000000040000000000000000000000000000000000040000000000000000000000000000001040000040000000000000000000000000001040,
    0x4000000000000000004000000100000000000000000000000000000000100100000000004000000000000000000000100000000000000000000000000000000000100000000000000000000000000100000000000000000000000000000000000000000000000000000000100000000000000001c00000000000000001c000000000000012001000000000040000480000000000000001000000000000040000000000000000000001000000000000000,
    0x40000000000000980980000000000000000000000000040000000040015015000000000000000000000000000040001000000000000000000000000000040000000000000000000000000000040000040000000000000000000000000000040000000040000001000000000000000000000000040000000000000000000000000000800000000000000000000000000800000],
   [⟨⟨-33,32,57⟩,⟨-1,-1,0⟩⟩,⟨⟨-27,3,68⟩,⟨0,23,-1⟩⟩,⟨⟨-1,-1,4⟩,⟨0,-1,0⟩⟩,
    ⟨⟨12,27,67⟩,⟨44,-22,1⟩⟩], 0, 0x0⟩)
    b43o b41o b59o l43_41 l43_59 l41_59 s41o s59o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_41_61 : Blocks (43,41,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x800800000000820c10800150000010037800007805400000800001000010000000010410030180416040000000c00200020008100000400030100400000000020030120400000007400000000dd0000800520030020820000000000000000000020000020000000000d60160000000030010000410410000401040000016400400000000c00010406400400401040030010400400000010430010180006030000001040006410000000000400010416410000c0003104,
    0x71301c0000030014c00010800030000000800800010000005000000000425007c00df0c00001160560400000010010000c00000440400c00000000820000000000000000000000000000820000024610004610000c00010000000420000000c0000000],
   [⟨⟨-18,-3,47⟩,⟨0,-16,-1⟩⟩,⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩,⟨⟨7,27,42⟩,⟨4,-1,0⟩⟩], 0, 0x0⟩)
    b43o b41o b61o l43_41 l43_61 l41_61 s41o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_41_53 : Blocks (59,41,53) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x410040144110049650014400014004005001111040401000000544145409240101010110441104010440111040000041414a40110115a054000414a11140050a,
    0x405001],
   [], 0, 0x0⟩)
    b59o b41o b53o l59_41 l59_53 l41_53 s41o s53o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v41_53_61 : Blocks (41,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x4100004004104000000000000070000004000000100002a00198199c00000002a040000000000000011011040001000b40b4100000000000000001404002a50000100000000106ab0000004000000142c00000000000140004000004000000000002940100000000102940000004002200104000002900000002200102904075d000000040040000000ac000004098198000075dac0b2200004000000006c0000220010400000008200008e3040000000000001000041000b40b40820,
    0x1000001000001041018040600000000000000000040000000011011a000000000400680010010400010400000010010180006000000000000006410000010400400000016400000400000000160560010000010000000400000400010000000016400000400000400000006400400410000007018e3040000000001000a0000101c000028000000000040000014ac0001500000001000000ac1016016],
   [⟨⟨-2,-2,23⟩,⟨0,11,1⟩⟩,⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩,
    ⟨⟨2,2,7⟩,⟨0,-3,1⟩⟩,⟨⟨2,7,22⟩,⟨-3,1,0⟩⟩], 0, 0x0⟩)
    b41o b53o b61o l41_53 l41_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_41_61 : Blocks (59,41,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0x44005541011408804041001511550042105041240011240040060451150000001010005100110550450144004144445114401511050050500041550415,
    0xa101141410044100400588540554011040544005000000000501a0504100500400],
   [], 0, 0x0⟩)
    b59o b41o b61o l59_41 l59_61 l41_61 s41o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_47_61 : Blocks (43,47,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨5,
   [0x4010842080020000000400008000c800008000000000032008020080000000004832080010842100000000010002000000004000040006020c00000000005816000000000008021000000000100000c84000002008000003200000000020000200066198420000000000108400000010000108021002010800000010000010583600000004000000000001004000000100001000000000106000c000000001,
    0x4832000010840000020084200002000000986600842000020000210000000001],
   [⟨⟨-2,3,3⟩,⟨1,1,0⟩⟩,⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩], 0, 0x0⟩)
    b43o b47o b61o l43_47 l43_61 l47_61 s47o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_53_43 : Blocks (59,53,43) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x100000000000004000000000000000000000000000000000000000000000100000000000000000000000100000000004000000000000000000000000100000000000000000000000000000000000000000000000000100000000000000000000000000000000000006b000000000000000000001000040000000001040000000000000000000000000000040040000001001000000000000000040000000000000000000000,
    0x240000240000000400000000000000000000010000000000000000000000000000000000000400000000000000000000010000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000010000000000000000000400000000000000000000000000008c0000040023000000000000000000000000000000000000000001000000000000000040000000000001000000,
    0x10020000000000010000000000000000000010400000000000000000010020000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000010009c0000000000000000001000027000000000000000000000000040001000000a00000000000000001000000000040040000000000000000001001000000040000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40000000040000000000000000000000000000880000000000000000022040000000040000000000000000000000000000000000000000000001001000000000000000000000001000000040000000000000000001000000000000000000000000000040000000000000000000000000000000000001000000000000000000000040001000000040000013000000000003,
    0x100000000000000100000100000000000000000000004000000000000000000000000000004094000000000002500000000000000000000000000000100000000000000104000100000000100000100000000000000100000000000000100000000000000000000000100000000000004000002a000000000000000000018000000000000001600000000040000000000000000001000000000000000000000000000000040000000040000000000000000,
    0x4000000000000000004100100100004000004000000000000000000104000000000000000000000000104000004000000000000000000100000000000000000000000000004000000000000000004000000000000068001a0000000000000000000000c0001000440080000000000000000001001001000000000040000000000000000000000040000000000000000001001000080000000000000000000000000000000000000002000000000040001000000000,
    0x41000000000000001000000000000000000000000001000000000000000000001000020001000000000000000000000000002483001000000000000001000000000000000640000000000640001000000000000000000000000040000000000000001000000000000000000040001000001000000000000001000000000080001000000000000000001000001000000000000000000000000000000001002000000000000040001000000040000000000000000000040002000000000000000,
    0x400010000000000000000400000010000010000c00000000000400000400800000000000000000000000000000000000000000000000000400000000400000400000000000000000000000170005c00400000000000000000400000000000000000000000000000000000000000400000000000400000020400400000000000000000000000d4040000000000000000000080000000040040040000000000000000000000000000000003040001040000000000000000,
    0x400000000000000000000000000000400000400400000000000000000800000000000000000010000005800005800400000400000400000000000000000000000000000400000000000000000000400000000000000000000000000000000000000010000000000400400000000800400000000000000000000000400400000000000000000000400000000400c0080000000000540000000000000000040000000000000000000040000000000040000000000700000001000000040040,
    0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000010000000000000000009800000000260010000000000000000000000000000000000000000000000400000000010000000000000400400400400000000000000400400000000000430000000000400000000c0000000000000000040040040000000000000041000000000000000000000040000000000000000,
    0x1000001000000000000001000000000000002000001000040000000000001000000000002000000000000000000001001000000000040040000000000000000000000000040000000000000000000000000000040000000000000000000000000000000000000000001000000000000000000000000001001000000000000000000000000001000000000000000000000000000000000000000001000000000000000001001000000000000000000000000000001000000,
    0x1b00000004000000000001b0000000000000000407410000000000000000000010010c0040000000000000000000000000000041000000001001001000000000000000000000001000000000010000000083000000000000001000000000000000000000000001000001001000000000000000001003000000000000000000000000001001001000000000000001000000000000000000000000000040000000000000000000000001000040000000000000001000000],
   [⟨⟨-29,31,41⟩,⟨-15,-14,0⟩⟩,⟨⟨-6,9,19⟩,⟨-6,-6,1⟩⟩,⟨⟨-1,-1,59⟩,⟨0,-1,0⟩⟩,
    ⟨⟨1,6,21⟩,⟨1,0,0⟩⟩,⟨⟨11,41,41⟩,⟨15,-4,0⟩⟩], 0, 0x0⟩)
    b59o b53o b43o l59_53 l59_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v61_53_43 : Blocks (61,53,43) :=
  triple_test (c:=false) (d:=false) (C:=⟨6,
   [0x7d70520410400400000010000008a204000100000000100000004000100000000000000104000100100000100065c01400101c0400000400400000000000000240640010000000000000010000010400000400400000400000400010000000000000000000010000400400000000000010000400000000000000400010000010000000000000018c00010000408c10000010400400000250010250000000009810400000000000000000019810000000409c09c0001001000040000,
    0x100100178005e0000000010160130010000000400000000010010000000406c044078005e0000000400400400007c14016810407c000000000004004000000000005801c04000105c0150007c0],
   [⟨⟨-38,2,47⟩,⟨0,-23,1⟩⟩,⟨⟨-17,-2,58⟩,⟨-1,8,0⟩⟩,⟨⟨-1,9,9⟩,⟨-1,0,0⟩⟩,
    ⟨⟨8,28,53⟩,⟨39,-13,1⟩⟩], 0, 0x0⟩)
    b61o b53o b43o l61_53 l61_43 l53_43 s53o s43o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v43_59_61 : Blocks (43,59,61) :=
  triple_test (c:=true) (d:=false) (C:=⟨6,
   [0x4000000104100100004000100000000000004000100000000000000008000100000000000000004000000100000200100000000000000000004000100000000100000100000100000000000000000000004000000000004000100100000100000004004000100000100000000000000000000000000000000000100000000000100000000001c0000000000000000000000000000000009c00019c1001000000000000000000001000000000001000000000000000000001000000,
    0x4004100000000000100004000000000000000000004004000000000200004000000000008000004000100000000000000004000000000000000000004004000000000100000000000000008000004000100000000000000000000000000000000000000100000000100000100000000000000000000000000000000100000000000000000000000000100100000000000000000000000000000000000000000000000000001e000000000000000940001001000000025000001001000000001,
    0x40000000000001000000000000080000080000000000002000002000000000000040000000000041000000000000000000000000000000000000001000000000000001040000040000000000000000001000000000000000001000001000000000040001000000000000000000000040000000000000000000000000000000041000001000000000040001000000040000000000000040000000000000000000000000001000000000000000000001001000000000000000000000000000000,
    0x410010000000000000000000020010000000400000000000000000000000000010000000400000000010010000000000000000010010000000000010000010000000400000580000000000410000000000000000000000008c00000400408c1000000000000040000000000000000000000001000002000001000000000000000000640040000000001000001040000000000001000000040040000001000000040000000000040000040000000000000000000040000040000001000000040,
    0x1000000000000001000000040000000001000000000000000000000000000000000000000000000000000040000001000000040000000000000041000000000000000000000000000000001000001001000000000000000000000041000001000001000000000000000000000000041000000000000000000000000000000000000041000000001000000000000000000000001000001000001000001000000000000000000000000000000041001001000000000000000000000000040040,
    0x1000000000580040001001000000000000000080001000000000040000000000000000000000001001000000040000000001040000000000000080082000000000000002000000000000000000000000000000001000001000001000000040000001000000040001000022000022000000040000001000000000001000000000040001000000000000000000040001000000000000000000000000000000000000001000002000001001000000000000000000040000000001000,
    0x40001000001000040000000000000000040000001001000000000000000000001000000000000040001000001000000000000001000000000000001000000000000000002000040000000000000000001000000040040001001000000000000000082000000000080000002000000000000000000041000000000040000000000040000040000000040000000000040000000001000000000000000000040000000000000001000000000040000000000000000000000000001001000000,
    0x1000000000000000000000000001000000041001000000000040000000000000000040000001000000000001000000000001000000000000000001000000001040000000001000000040000041000000000001000000000001000000040040041000000000001000000000000000000000000040000000001001000000000000000000000000000000000001001000000000002000000000040000000000001000000000000001000000000000001000000000000040000000000000000000,
    0x40000000000000040000000000000000001000000040040000001000000000000000080000000040040000000000000000000000000040000000000040000000000040000000000000080000000040040000000001000000000000000000000000000000000000000000000000000000000000000040000000000001000000001000000000000000040040040000001000000001000000080001000000000040000000000000001000000000001000040040000000001040000000000000040,
    0x2000000000000000040001041000000000000040000000000000040000001001000000000001001000000041000000040001000000000000001040000000001000000000000040000000000000040000000000000000040001000000000000000040000000000000000000000040000000000001000000000000000040040001000000000000001001000000000040001000000000040000000000000000000000900024000000040040000001040000000000000000000000,
    0x10000000000010400010000000000000000000010000000010010000000000000000000400000000000000000010400010000000010000000000010000000000000000007c0000000000000000000000040000000000001015000000000015000000000000000040000000040000000000000000000000000000000000000001000000000001001000000000000000000000041000000000001000000000000000000040000041000000000001040000000040000000000000041,
    0x1000000001001000001001000000000000000000000000001001000000000000001000040000000000000001000000000001000001000040000000000000000001000000001000001000000000000000000001000040000001000001000000000000000000001000000000001000000000040000000000000000000080001001000000000000000000000000000000000001001000001000000000000000001000000040001000000001000000000001000001001000000000000000001,
    0x41040040000000000000000000040040001040000000040000000000000000000000000000000000000000040001000000000000000000001080000040000000000000000000040000000000000001000000000000000000000040000000000000000000040001001000000000000000000000000081000000001000000000000000000040000000000000040041001000000000000000000001000000001000000400010001000000000000000000000000000001000000000000000000040,
    0x100000000000100000100000000000000000005a0000010000000010000000000010000000000010000000000000000000400000000000400000400000000000000000000000010000000000400010000000000000000000400000000400400400010000000000000000000000000000000000406c1000000000000000000040000040040000000000000000000000000000040001000000000000001001000000000040000000000000040000040000000000000000000000000000000,
    0x40001001000000000000000000000000000000000001000000000000000000000001000000000040041001000000000000000000000000000000000001000000040000000000000000000000000001000040000000000000000000000000001000000000001000040000000000000040000001000000001000000000000000001000000000001000001041001000040001000001000000000000000041041001000040001000000000001000001000040000000000040001000000,
    0x1000000000000000000000040040040000000000000000000000040000001000000040000000000000000000000000000000040040000000000001000000000000040040001000000000000000001001000000000000041000000000000040040000000000000001000001000001000000001000000000001000001000040000001000000000000000080000000000000001000000000040000001000000002000000000001000001000040000000000000000000000000041,
    0x1001000000000040000000040040040000000000000000000000040000000000000040000000001000000000000040040000000040040000000000000000000000000000000040000000000000001001000000000000000001000040040000000001000000000000040000000040040000000000001000000000000040000000000040000000040000001000000000040000000040040000000000000000000000000000040001000000000000000001001000000000000000000040,
    0x40001000000000000000000000040000000000000040000000000040000000000001000000001000000000000040040000000000002000000000001041000000040000000000000001000000001001000000000000000000000000000000000000041041000000000000000000000001000000000040000000000040000040000000000000000040040001000000000000040000001000000000000000000000000000000000000000000000000000040000000040000,
    0x400000000010010400000000000000000000000010000000000400400000000000000000000000000000000000010000000000400000000000000010000000010010000000000400000000000000000000000010410000000000400000000000000400000000210000000000000000000000000000000000000000130010000004c0040000000000000000000001000040000000000000000000000000000000001000000000000000000040000000040000000000000800000000000000000,
    0x40001000000000002000000000040000000000000000000000000001000000000000000000001000000000000040001000000000000000000000000001000000040000000000000000040000001000000000000000000000040000000000000000040001000000000002000000000000000000000480012000000040000040000000000000000000041000000000040040040000000001000000000041001000000000040040000000,
    0x40001000000000000000040000040000000001000000000000000001000040000000000000000740000000000000000000000000000000000000000000000000040000000040000000040000001000000000000040000000000000000000000026040000000000040026000040000040040000001000000000000000002000040000000000000000000001000000040001000000000000040000001000000000000000001000000000000080000001000000000000000000000040000040000,
    0x1000000000000000000000000000000001000001000000000001001040000041000000040000000000000000001000000001001000000000000000000000000000000000000000040000041000000000000000000000000041000000000000000000000000000001000000000000040000041000000000000000017001000000000001040001000000040000000000000040000000000080001000000040000000000000000000000000040000000000040001000000000000040000000,
    0x40000001040000001000000040000001000000000000000000000041000000040000001000000000001001000000000040000000000000000000000000000000040040040000000000001000000000001000000000000040000000000000000000000000000040040000000000000000001000000000001002000000000000000001000001000000000001000000040000040000040000001000000000001000000041040040000000000001000000040000001040000000040000040,
    0x40040000001001000000040000000000000000000040040001001000000040000000000000000041000000000000000000040000000000000000000500500001000000040000000000000000040041000000000001000000000000040000000000001000000000000000000000040000000000000041000000000000040000000080000000040000001000000000000040001001000000001000000000000000000000040000000000041040040000001000000,
    0x40040000040000000000000040000000000000000000040080000000000040000000000000000000000000000000000000000000000000000000040000000040000001000040000000000000000000000040000000001000040000000000000000000001000040000001000000000000000000000000040040040000001000000040000000000000000000000040001000000040000000000000000000040040040000000000000040000000000000040001000000000001,
    0x40000040001000000000000000000000001000011000000040000000000000440000000000000040040040001000000000000000000000000000000000041000000000000000000000000000000000040001000000000001000040000000000000000040041000000000000000000000000000000000040001040040000000000000000000000000000040000000000001001000000040000000000000040001000000000000000040000000000000000000040000000000001000040,
    0x41000000001000000000000000000000000000041040000000000000000000040000040000000002000000040000000000000040000000000000000000000000000000000000000000000000000041000040040000000000000000000000001000041000000000000000000000040000040000000040000040041000000000000000000000000000000040000001000000000000000000040000000000000040041000000000000000000000001000001000000040000000000000000000000,
    0x40040000000000000040000000001000040000040000000000000000000000040000000001040000000000000000000040000040000000001040040000000000000000000000040000000040040000040000000000000000000000000000000040000001000000000000000000000001000040040000000000000000000040000040000000001000040001000000000000040000000000000000040040001000000000000000000000000000040000000040000000000000040000000000000,
    0x40],
   [⟨⟨-51,-33,59⟩,⟨-40,60,-1⟩⟩,⟨⟨-41,27,69⟩,⟨-2,-3,0⟩⟩,⟨⟨13,21,81⟩,⟨-8,5,0⟩⟩,
    ⟨⟨39,49,57⟩,⟨-5,4,0⟩⟩], 0, 0x0⟩)
    b43o b59o b61o l43_59 l43_61 l59_61 s59o s61o (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem v59_53_61 : Blocks (59,53,61) :=
  triple_test (c:=false) (d:=false) (C:=⟨2,
   [0xa089400004040101375001400001141045000001414100154040150001440400015001140413401001314500cc004045405450c005011c00505400010f0445,
    0x10202a14400000400114004511428022104000050288014080015202008042001408080044a0075c0010411010004014140100511],
   [], 0, 0x0⟩)
    b59o b53o b61o l59_53 l59_61 l53_61 s53o s61o (by decide +kernel) (by decide +kernel)

theorem lot0 : Safe [(11,3,3),(13,3,3),(17,3,3),(19,3,3),(23,3,3),(29,3,3),(37,3,3),(41,3,3),(47,3,3),(61,3,3),(73,3,3),(109,3,3),(127,3,3),(11,7,7),(17,7,7),(23,7,7),(29,7,7),(31,7,7)] :=
  safe_add v11_3 <|
  safe_add v13_3 <|
  safe_add v17_3 <|
  safe_add v19_3 <|
  safe_add v23_3 <|
  safe_add v29_3 <|
  safe_add v37_3 <|
  safe_add v41_3 <|
  safe_add v47_3 <|
  safe_add v61_3 <|
  safe_add v73_3 <|
  safe_add v109_3 <|
  safe_add v127_3 <|
  safe_add v11_7 <|
  safe_add v17_7 <|
  safe_add v23_7 <|
  safe_add v29_7 <|
  safe_add v31_7 safe_nil

theorem lot1 : Safe [(37,7,7),(43,7,7),(53,7,7),(73,7,7),(13,11,11),(17,11,11),(11,19,19),(23,11,11),(29,11,11),(31,11,11),(37,11,11),(41,11,11),(43,11,11),(47,11,11),(53,11,11),(59,11,11),(61,11,11),(13,23,23)] :=
  safe_add v37_7 <|
  safe_add v43_7 <|
  safe_add v53_7 <|
  safe_add v73_7 <|
  safe_add v13_11 <|
  safe_add v17_11 <|
  safe_add v11_19 <|
  safe_add v23_11 <|
  safe_add v29_11 <|
  safe_add v31_11 <|
  safe_add v37_11 <|
  safe_add v41_11 <|
  safe_add v43_11 <|
  safe_add v47_11 <|
  safe_add v53_11 <|
  safe_add v59_11 <|
  safe_add v61_11 <|
  safe_add v13_23 safe_nil

theorem lot2 : Safe [(17,23,23),(47,17,17),(19,23,23),(29,23,23),(37,23,23),(41,23,23),(43,23,23),(47,23,23),(53,23,23),(23,59,59),(23,61,61),(29,47,47),(41,31,31),(31,47,47),(47,37,37),(41,47,47),(53,47,47),(47,59,59)] :=
  safe_add v17_23 <|
  safe_add v47_17 <|
  safe_add v19_23 <|
  safe_add v29_23 <|
  safe_add v37_23 <|
  safe_add v41_23 <|
  safe_add v43_23 <|
  safe_add v47_23 <|
  safe_add v53_23 <|
  safe_add v23_59 <|
  safe_add v23_61 <|
  safe_add v29_47 <|
  safe_add v41_31 <|
  safe_add v31_47 <|
  safe_add v47_37 <|
  safe_add v41_47 <|
  safe_add v53_47 <|
  safe_add v47_59 safe_nil

theorem lot3 : Safe [(31,3,59),(43,3,53),(13,7,19),(13,7,41),(47,7,13),(13,7,59),(13,7,61),(19,7,41),(19,7,47),(19,7,59),(61,7,19),(41,7,59),(61,7,41),(47,7,61),(61,7,59),(17,13,19),(17,13,29),(13,17,31)] :=
  safe_add v31_3_59 <|
  safe_add v43_3_53 <|
  safe_add v13_7_19 <|
  safe_add v13_7_41 <|
  safe_add v47_7_13 <|
  safe_add v13_7_59 <|
  safe_add v13_7_61 <|
  safe_add v19_7_41 <|
  safe_add v19_7_47 <|
  safe_add v19_7_59 <|
  safe_add v61_7_19 <|
  safe_add v41_7_59 <|
  safe_add v61_7_41 <|
  safe_add v47_7_61 <|
  safe_add v61_7_59 <|
  safe_add v17_13_19 <|
  safe_add v17_13_29 <|
  safe_add v13_17_31 safe_nil

theorem lot4 : Safe [(17,13,37),(13,17,41),(43,13,17),(17,13,53),(13,17,59),(61,13,17),(13,19,29),(13,19,31),(19,13,37),(41,13,19),(13,19,43),(19,13,47),(13,19,53),(13,19,59),(61,13,19),(29,13,31),(13,29,37),(13,29,41)] :=
  safe_add v17_13_37 <|
  safe_add v13_17_41 <|
  safe_add v43_13_17 <|
  safe_add v17_13_53 <|
  safe_add v13_17_59 <|
  safe_add v61_13_17 <|
  safe_add v13_19_29 <|
  safe_add v13_19_31 <|
  safe_add v19_13_37 <|
  safe_add v41_13_19 <|
  safe_add v13_19_43 <|
  safe_add v19_13_47 <|
  safe_add v13_19_53 <|
  safe_add v13_19_59 <|
  safe_add v61_13_19 <|
  safe_add v29_13_31 <|
  safe_add v13_29_37 <|
  safe_add v13_29_41 safe_nil

theorem lot5 : Safe [(13,29,43),(29,13,53),(13,29,59),(61,13,29),(37,13,31),(43,13,31),(13,31,53),(59,13,31),(13,31,61),(13,37,41),(13,37,43),(37,13,53),(13,37,59),(37,13,61),(13,41,43),(13,41,53),(13,41,59),(13,41,61)] :=
  safe_add v13_29_43 <|
  safe_add v29_13_53 <|
  safe_add v13_29_59 <|
  safe_add v61_13_29 <|
  safe_add v37_13_31 <|
  safe_add v43_13_31 <|
  safe_add v13_31_53 <|
  safe_add v59_13_31 <|
  safe_add v13_31_61 <|
  safe_add v13_37_41 <|
  safe_add v13_37_43 <|
  safe_add v37_13_53 <|
  safe_add v13_37_59 <|
  safe_add v37_13_61 <|
  safe_add v13_41_43 <|
  safe_add v13_41_53 <|
  safe_add v13_41_59 <|
  safe_add v13_41_61 safe_nil

theorem lot6 : Safe [(43,13,47),(43,13,53),(13,43,59),(43,13,61),(13,47,61),(13,53,59),(13,53,61),(59,13,61),(19,17,29),(19,17,31),(19,17,37),(19,17,41),(17,19,43),(17,19,53),(59,17,19),(19,17,61),(17,29,31),(29,17,37)] :=
  safe_add v43_13_47 <|
  safe_add v43_13_53 <|
  safe_add v13_43_59 <|
  safe_add v43_13_61 <|
  safe_add v13_47_61 <|
  safe_add v13_53_59 <|
  safe_add v13_53_61 <|
  safe_add v59_13_61 <|
  safe_add v19_17_29 <|
  safe_add v19_17_31 <|
  safe_add v19_17_37 <|
  safe_add v19_17_41 <|
  safe_add v17_19_43 <|
  safe_add v17_19_53 <|
  safe_add v59_17_19 <|
  safe_add v19_17_61 <|
  safe_add v17_29_31 <|
  safe_add v29_17_37 safe_nil

theorem lot7 : Safe [(17,29,41),(17,29,43),(17,29,53),(17,29,59),(29,17,61),(31,17,37),(31,17,43),(31,17,53),(31,17,59),(17,31,61),(17,37,41),(17,37,43),(53,17,37),(17,37,59),(17,37,61),(17,41,43),(17,41,53),(17,41,59)] :=
  safe_add v17_29_41 <|
  safe_add v17_29_43 <|
  safe_add v17_29_53 <|
  safe_add v17_29_59 <|
  safe_add v29_17_61 <|
  safe_add v31_17_37 <|
  safe_add v31_17_43 <|
  safe_add v31_17_53 <|
  safe_add v31_17_59 <|
  safe_add v17_31_61 <|
  safe_add v17_37_41 <|
  safe_add v17_37_43 <|
  safe_add v53_17_37 <|
  safe_add v17_37_59 <|
  safe_add v17_37_61 <|
  safe_add v17_41_43 <|
  safe_add v17_41_53 <|
  safe_add v17_41_59 safe_nil

theorem lot8 : Safe [(41,17,61),(17,53,43),(17,43,59),(17,43,61),(17,53,59),(53,17,61),(59,17,61),(19,29,31),(37,19,29),(41,19,29),(19,29,43),(19,29,53),(19,29,59),(29,19,61),(37,19,31),(43,19,31),(19,31,53),(19,31,59)] :=
  safe_add v41_17_61 <|
  safe_add v17_53_43 <|
  safe_add v17_43_59 <|
  safe_add v17_43_61 <|
  safe_add v17_53_59 <|
  safe_add v53_17_61 <|
  safe_add v59_17_61 <|
  safe_add v19_29_31 <|
  safe_add v37_19_29 <|
  safe_add v41_19_29 <|
  safe_add v19_29_43 <|
  safe_add v19_29_53 <|
  safe_add v19_29_59 <|
  safe_add v29_19_61 <|
  safe_add v37_19_31 <|
  safe_add v43_19_31 <|
  safe_add v19_31_53 <|
  safe_add v19_31_59 safe_nil

theorem lot9 : Safe [(19,31,61),(37,19,41),(43,19,37),(37,19,53),(19,37,59),(61,19,37),(19,41,43),(19,41,53),(19,41,59),(19,41,61),(19,47,43),(19,53,43),(59,19,43),(19,43,61),(19,47,61),(59,19,53),(19,53,61),(59,19,61)] :=
  safe_add v19_31_61 <|
  safe_add v37_19_41 <|
  safe_add v43_19_37 <|
  safe_add v37_19_53 <|
  safe_add v19_37_59 <|
  safe_add v61_19_37 <|
  safe_add v19_41_43 <|
  safe_add v19_41_53 <|
  safe_add v19_41_59 <|
  safe_add v19_41_61 <|
  safe_add v19_47_43 <|
  safe_add v19_53_43 <|
  safe_add v59_19_43 <|
  safe_add v19_43_61 <|
  safe_add v19_47_61 <|
  safe_add v59_19_53 <|
  safe_add v19_53_61 <|
  safe_add v59_19_61 safe_nil

theorem lot10 : Safe [(31,29,37),(31,29,43),(29,31,53),(29,31,59),(29,31,61),(41,29,37),(43,29,37),(37,29,53),(29,37,59),(61,29,37),(43,29,41),(53,29,41),(29,41,59),(41,29,61),(29,53,43),(43,29,59),(43,29,61),(59,29,53)] :=
  safe_add v31_29_37 <|
  safe_add v31_29_43 <|
  safe_add v29_31_53 <|
  safe_add v29_31_59 <|
  safe_add v29_31_61 <|
  safe_add v41_29_37 <|
  safe_add v43_29_37 <|
  safe_add v37_29_53 <|
  safe_add v29_37_59 <|
  safe_add v61_29_37 <|
  safe_add v43_29_41 <|
  safe_add v53_29_41 <|
  safe_add v29_41_59 <|
  safe_add v41_29_61 <|
  safe_add v29_53_43 <|
  safe_add v43_29_59 <|
  safe_add v43_29_61 <|
  safe_add v59_29_53 safe_nil

theorem lot11 : Safe [(29,53,61),(29,59,61),(43,37,31),(31,37,53),(31,37,59),(31,37,61),(31,53,43),(43,31,59),(43,31,61),(59,31,53),(31,53,61),(59,31,61),(41,37,43),(41,37,53),(37,41,59),(41,37,61),(37,53,43),(43,37,59)] :=
  safe_add v29_53_61 <|
  safe_add v29_59_61 <|
  safe_add v43_37_31 <|
  safe_add v31_37_53 <|
  safe_add v31_37_59 <|
  safe_add v31_37_61 <|
  safe_add v31_53_43 <|
  safe_add v43_31_59 <|
  safe_add v43_31_61 <|
  safe_add v59_31_53 <|
  safe_add v31_53_61 <|
  safe_add v59_31_61 <|
  safe_add v41_37_43 <|
  safe_add v41_37_53 <|
  safe_add v37_41_59 <|
  safe_add v41_37_61 <|
  safe_add v37_53_43 <|
  safe_add v43_37_59 safe_nil

theorem lot12 : Safe [(61,37,43),(53,37,59),(53,37,61),(61,37,59),(41,53,43),(43,41,59),(43,41,61),(59,41,53),(41,53,61),(59,41,61),(43,47,61),(59,53,43),(61,53,43),(43,59,61),(59,53,61)] :=
  safe_add v61_37_43 <|
  safe_add v53_37_59 <|
  safe_add v53_37_61 <|
  safe_add v61_37_59 <|
  safe_add v41_53_43 <|
  safe_add v43_41_59 <|
  safe_add v43_41_61 <|
  safe_add v59_41_53 <|
  safe_add v41_53_61 <|
  safe_add v59_41_61 <|
  safe_add v43_47_61 <|
  safe_add v59_53_43 <|
  safe_add v61_53_43 <|
  safe_add v43_59_61 <|
  safe_add v59_53_61 safe_nil

end Quinary

namespace Quinary

private def tests : List Test := [(11,3,3),(13,3,3),(17,3,3),(19,3,3),(23,3,3),(29,3,3),(37,3,3),(41,3,3),(47,3,3),(61,3,3),(73,3,3),(109,3,3),(127,3,3),(11,7,7),(17,7,7),(23,7,7),(29,7,7),(31,7,7),(37,7,7),(43,7,7),(53,7,7),(73,7,7),(13,11,11),(17,11,11),(11,19,19),(23,11,11),(29,11,11),(31,11,11),(37,11,11),(41,11,11),(43,11,11),(47,11,11),(53,11,11),(59,11,11),(61,11,11),(13,23,23),(17,23,23),(47,17,17),(19,23,23),(29,23,23),(37,23,23),(41,23,23),(43,23,23),(47,23,23),(53,23,23),(23,59,59),(23,61,61),(29,47,47),(41,31,31),(31,47,47),(47,37,37),(41,47,47),(53,47,47),(47,59,59),(31,3,59),(43,3,53),(13,7,19),(13,7,41),(47,7,13),(13,7,59),(13,7,61),(19,7,41),(19,7,47),(19,7,59),(61,7,19),(41,7,59),(61,7,41),(47,7,61),(61,7,59),(17,13,19),(17,13,29),(13,17,31),(17,13,37),(13,17,41),(43,13,17),(17,13,53),(13,17,59),(61,13,17),(13,19,29),(13,19,31),(19,13,37),(41,13,19),(13,19,43),(19,13,47),(13,19,53),(13,19,59),(61,13,19),(29,13,31),(13,29,37),(13,29,41),(13,29,43),(29,13,53),(13,29,59),(61,13,29),(37,13,31),(43,13,31),(13,31,53),(59,13,31),(13,31,61),(13,37,41),(13,37,43),(37,13,53),(13,37,59),(37,13,61),(13,41,43),(13,41,53),(13,41,59),(13,41,61),(43,13,47),(43,13,53),(13,43,59),(43,13,61),(13,47,61),(13,53,59),(13,53,61),(59,13,61),(19,17,29),(19,17,31),(19,17,37),(19,17,41),(17,19,43),(17,19,53),(59,17,19),(19,17,61),(17,29,31),(29,17,37),(17,29,41),(17,29,43),(17,29,53),(17,29,59),(29,17,61),(31,17,37),(31,17,43),(31,17,53),(31,17,59),(17,31,61),(17,37,41),(17,37,43),(53,17,37),(17,37,59),(17,37,61),(17,41,43),(17,41,53),(17,41,59),(41,17,61),(17,53,43),(17,43,59),(17,43,61),(17,53,59),(53,17,61),(59,17,61),(19,29,31),(37,19,29),(41,19,29),(19,29,43),(19,29,53),(19,29,59),(29,19,61),(37,19,31),(43,19,31),(19,31,53),(19,31,59),(19,31,61),(37,19,41),(43,19,37),(37,19,53),(19,37,59),(61,19,37),(19,41,43),(19,41,53),(19,41,59),(19,41,61),(19,47,43),(19,53,43),(59,19,43),(19,43,61),(19,47,61),(59,19,53),(19,53,61),(59,19,61),(31,29,37),(31,29,43),(29,31,53),(29,31,59),(29,31,61),(41,29,37),(43,29,37),(37,29,53),(29,37,59),(61,29,37),(43,29,41),(53,29,41),(29,41,59),(41,29,61),(29,53,43),(43,29,59),(43,29,61),(59,29,53),(29,53,61),(29,59,61),(43,37,31),(31,37,53),(31,37,59),(31,37,61),(31,53,43),(43,31,59),(43,31,61),(59,31,53),(31,53,61),(59,31,61),(41,37,43),(41,37,53),(37,41,59),(41,37,61),(37,53,43),(43,37,59),(61,37,43),(53,37,59),(53,37,61),(61,37,59),(41,53,43),(43,41,59),(43,41,61),(59,41,53),(41,53,61),(59,41,61),(43,47,61),(59,53,43),(61,53,43),(43,59,61),(59,53,61)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem library_safe : Safe tests :=
  ((((((((((((lot0).join lot1).join lot2).join lot3).join lot4).join lot5).join lot6).join lot7).join lot8).join lot9).join lot10).join lot11).join lot12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem ram3 : Safe (singles [11,13,17,19,23,29,37,41,47,61,73,109,127] 3) :=
  covers library_safe (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem ram7 : Safe (singles [11,17,23,29,31,37,43,53,73] 7) :=
  covers library_safe (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem mixed3 : Safe ([(31,59,3),(43,53,3)]) :=
  covers library_safe (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem pair7 : Safe (pairs [13,19,41,47,59,61] 7) :=
  covers library_safe (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem exceptions : Safe (special [(11,13),(11,17),(11,19),(11,23),(11,29),(11,31),(11,37),(11,41),(11,43),(11,47),(11,53),(11,59),(11,61),(13,23),(17,23),(17,47),(19,23),(23,29),(23,37),(23,41),(23,43),(23,47),(23,53),(23,59),(23,61),(29,47),(31,41),(31,47),(37,47),(41,47),(47,53),(47,59)]) :=
  covers library_safe (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem upper : Safe (triples [11,13,17,19,23,29,31,37,41,43,47,53,59,61]) :=
  covers library_safe (by decide +kernel)

/-- Supply the data used by each prime test for a hypothetical exception. -/
theorem from_exception (m : ℕ) (big : 20000000002 < m) (hm : m%20=2) (sf : Squarefree m)
    (gap : ¬ ∃ k u v : ℤ, 25*k^2+u^2+v^2=(m:ℤ)) : Stuck m :=
  ⟨gap,sf,hm,big,initial (by omega) (by omega) gap⟩

end Quinary

open Quinary

theorem main : H1 → H2 → H3 → OMA.R_oeis_a377224_R2.H3 := by
  intro h₁ h₂ h₃ n hn sf hu hv ha hb hc hq
  by_cases le : n≤1000000000
  · exact checked n le (by omega)
  by_contra g
  let m := 20*n+2
  have gap : Gap m := by
    unfold m Gap
    push_cast
    exact g
  have e : m%20=2 := by unfold m;omega
  have s := from_exception m (by unfold m;omega) e sf gap
  have se (h : n%7=2) : Hit 7 m :=
    Or.inr ⟨le_rfl,by unfold m;omega⟩
  by_cases h : n%3=2
  · have t : Hit 3 m := Or.inr ⟨by decide,by unfold m;omega⟩
    apply g
    refine h₁ n (by omega) sf hq (by omega) ha hb hc (fun _ v => ram3.one s t v) ?_ ?_
      (fun w _ v => ram7.one s (se w) v)
    · exact fun x y => mixed3 (31,59,3) (by decide) s (Or.inl x) (Or.inl y) t
    exact fun x y => mixed3 (43,53,3) (by decide) s (Or.inl x) (Or.inl y) t
  by_cases w : n%7=2
  · apply g
    exact h₂ n (by omega) sf hq (by omega) w (fun _ v => ram7.one s (se w) v)
      (fun _ v _ u => pair7.two s (se w) v u)
  apply g
  refine h₃ n (by omega) sf hq (by omega) (by omega) ?_
  intro p hp q hq' pq x y
  exact ⟨fun a => exceptions.special s a x y,fun _ hr qr => upper.three s hp hq' hr pq qr x y⟩

end OMA.R_oeis_a377224_R2_H3_R1
