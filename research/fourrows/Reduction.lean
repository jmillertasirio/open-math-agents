import OMAReductions.R_OeisA255916_conjecture_2_R1_H1_R1
import Mathlib

-- Reduction OeisA255916.conjecture_2.R1.H1.R1.H3.R1
-- Credit: @jmillertasirio

/-!
The four sporadic pairs in Sun's mixed heptagonal list.

Each hypothesis is only a sign problem at large arguments with
specified square factors excluded. All four starting representations
are constructed here. The free sign belongs to the generalized term.

* The first two rows start with odd primitive representations of
  cofactors of 120n+47 and 840n+599. We use rational and local
  representations, lattice patching, genus reduction and transfers
  between ternary forms. The two calculations share the general
  patching and basis reduction lemmas.
* The third row uses three squares and Gaussian division. The
  fourth starts with the primitive form x²+xy+9y²+70z².
* When a listed square divides the shifted argument, restore
  that square with a collection of similitudes. Under a sign
  obstruction, each matrix gives a disjunction of two strict
  inequalities. A binary tree ends on every branch with a positive
  linear dependence, which is impossible. Each certificate is
  checked by the kernel. The values of d used here are 7, 11,
  13, 17, 19, 23 for the first row, 19, 23 for the second,
  11, 17, 19, 21, 23 for the third and 29, 37 for the fourth. The
  cofactor need not be coprime to d.
* Finally, the bit masks in the last section verify every n
  through one billion for each of the four rows.

The source credits appear with the adapted proofs below. This
extends my earlier work on the triangular rows and on the two
pentagonal rows. Here the tables recover signs while restoring
square factors.
-/

namespace OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1

/-- Pentagonal and hexagonal signs at a primitive odd point. -/
def H1 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, (d=7 ∨ d=11 ∨ d=13 ∨ d=17 ∨ d=19 ∨ d=23) → ¬d^2 ∣ 120*n+47) →
    ∀ x y z : ℤ, 3*x^2+5*y^2+15*z^2=120*(n:ℤ)+47 →
      x%4=y%4 → y%6=1 → z%4=1 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, 3*u^2+5*v^2+15*w^2=120*(n:ℤ)+47 ∧
      u%2=1 ∧ v%6=1 ∧ w%4=1 ∧ v≤1 ∧ w≤1

/-- Pentagonal and nonagonal signs at a primitive odd point. -/
def H2 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, (d=19 ∨ d=23) → ¬d^2 ∣ 840*n+599) →
    ∀ x y z : ℤ, 21*x^2+35*y^2+15*z^2=840*(n:ℤ)+599 →
      x%4=y%4 → y%6=1 → z%14=5 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, 21*u^2+35*v^2+15*w^2=840*(n:ℤ)+599 ∧
      u%2=1 ∧ v%6=1 ∧ w%14=5 ∧ v≤1 ∧ w≤5

/-- Hexagonal and heptagonal signs. The first two coordinates
can be interchanged. -/
def H3 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, (d=11 ∨ d=17 ∨ d=19 ∨ d=21 ∨ d=23) → ¬d^2 ∣ 40*n+23) →
    ∀ x y z : ℤ, x^2+y^2+5*z^2=40*(n:ℤ)+23 →
      x%10=3 → y%10=3 → z%4=1 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, u^2+v^2+5*w^2=40*(n:ℤ)+23 ∧
      u%10=3 ∧ v%10=3 ∧ w%4=1 ∧ w≤1 ∧ (u≤3 ∨ v≤3)

/-- Move from the oriented form with a cross term to an oriented
diagonal point with both inequalities. -/
def H4 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, (d=29 ∨ d=37) → ¬d^2 ∣ 210*n+211) →
    ∀ x y z : ℤ, 21*x^2+21*x*y+9*y^2+70*z^2=210*(n:ℤ)+211 →
      y%7=5 → z%3=1 → x%2+y%2=1 →
    ∃ u v w : ℤ, 21*u^2+15*v^2+280*w^2=840*(n:ℤ)+844 ∧
      v%14=5 ∧ w%3=1 ∧ v≤5 ∧ w≤1

/- A primitive odd seed for both 120n+23 and 120n+47. Adapted under Apache-2.0 from
proofs/OeisA287616.conjecture.R1.H1.lean
proofs/OeisA287616.conjecture.R1.H2.R1.H1.lean
at 4d614dff6d0d852ea1a7c84b9658fae20d8c6363. We use two
progressions in the rational argument, change the local lifting data
at every prime and recheck the integral and parity transformations. -/

-- Adapted from the merged A287616 proofs. Credits include @Hashflower
-- (#99912), @sturdy4days (#5806), @jared-jasinski (#12570),
-- @OrangeHeadz (#6264) and @rgoldman73-dev (#12676).

namespace SevenMix.FortySeven

/- Use 24n+23 for the common transfer and parity arguments. At indices
n = 0, 1 modulo 5, we prove the genus hypothesis by separate local calculations. -/
private def Seed : Prop :=
  ∀ n : ℕ, (n%5=0 ∨ n%5=1) →  ∃ u v w : ℕ,
    15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * n + 23 ∧ u.gcd (v.gcd w) = 1

/-
Primitive seeds for A287616 via the mate form. The two explicit integral
transfers are from Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035, Section 3.3.
The hypotheses are primitive representation by one of the two genus classes
and escape from the exceptional residue class of the mate.
-/

namespace Transfer

private def genus (m : ℤ) : Prop :=
    (∃ u v w : ℤ,
      15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = m ∧
        Int.gcd u (Int.gcd v w) = 1) ∨
    (∃ x y z : ℤ,
      2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = m ∧
        Int.gcd x (Int.gcd y z) = 1)

private def Patching : Prop := ∀ n : ℕ, (n%5=0 ∨ n%5=1) → genus (24*(n:ℤ)+23)

private def EscapeThree : Prop :=
  ∀ (n : ℕ) (x y z : ℤ),
    2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 24 * (n : ℤ) + 23 →
    Int.gcd x (Int.gcd y z) = 1 →
    (3 : ℤ) ∣ y → (3 : ℤ) ∣ z →
    ∃ x' y' z' : ℤ,
      2 * x' ^ 2 - 2 * x' * y' + 8 * y' ^ 2 + 15 * z' ^ 2 = 24 * (n : ℤ) + 23 ∧
        Int.gcd x' (Int.gcd y' z') = 1 ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z')

theorem mate_not_dvd_add {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 24 * (n : ℤ) + 23) :
    ¬ (3 : ℤ) ∣ x + y := by
  rintro ⟨k, hk⟩
  have hnorm : 2 * (24 * (n : ℤ) + 23) =
      (x + y) ^ 2 + 3 * ((x - y) ^ 2 + 4 * y ^ 2 + 10 * z ^ 2) := by
    rw [← h]
    ring
  rw [hk] at hnorm
  have hdiv : (3 : ℤ) ∣ 2 * (24 * (n : ℤ) + 23) :=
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
    (h : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23) :
    ¬ (3 : ℤ) ∣ v := by
  rintro ⟨k, rfl⟩
  have hdiv : (3 : ℤ) ∣ 24 * (n : ℤ) + 23 :=
    ⟨5 * u ^ 2 + 15 * k ^ 2 + w ^ 2, by rw [← h]; ring⟩
  omega

private theorem transfer_first {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 24 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x + z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s - z := by omega
  let u := -s
  let v := -y + z
  let w := s - 2 * z - y
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 := by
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
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 24 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x - y - z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s + y + z := by omega
  let u := s
  let v := y - z
  let w := s + y + 2 * z
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 := by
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
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 24 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hgood : ¬ ((3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z)) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 ∧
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
      24 * (n : ℤ) + 23 := by simpa only [neg_sq] using h
  have hpneg : Int.gcd x (Int.gcd y (-z)) = 1 := by simpa only [Int.gcd_neg] using hprim
  rcases hchoice with hfirst | hfirstneg | hsecond | hsecondneg
  · exact transfer_first h hprim hfirst
  · exact transfer_first hneg hpneg hfirstneg
  · exact transfer_second h hprim hsecond
  · exact transfer_second hneg hpneg hsecondneg

theorem assemble : Patching → EscapeThree → Seed := by
  intro hgenus hescape n hn
  have hint : ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
    rcases hgenus n hn with hdiag | hmate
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
        3 * (w.natAbs : ℤ) ^ 2 = 24 * (n : ℤ) + 23 := by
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
theorem genus47 (n : ℕ) : Transfer.genus (120*(n:ℤ)+47) := by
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

theorem rational_rep_120n_add_23 (n : ℕ) :
    ∃ a b c : ℚ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
  obtain ⟨a, b, c, h⟩ := A287616RationalProgression.rational_rep_arithmetic_progression (120 * n + 23)
    (by omega) (Or.inl (by omega))
  exact ⟨a, b, c, by exact_mod_cast h⟩

namespace Small23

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
    ∃ a b c : ℤ_[2], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[2]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hdiv : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ -(120 * (n : ℤ)) - 0 :=
    ⟨-15 * (n : ℤ) - 0, by push_cast; ring⟩
  have hres : ‖((-(120 * (n : ℤ)) - 0) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv
  have hthree : ‖(3 : ℤ_[2])‖ = 1 := by
    change ‖((3 : ℕ) : ℤ_[2])‖ = 1
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hsix : ‖2 * (3 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, hthree, mul_one]
    exact PadicInt.norm_p (p := 2)
  have hh : ‖(3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 3)‖ < ‖2 * (3 : ℤ_[2])‖ ^ 2 := by
    rw [show (3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 3) = ((-(120 * (n : ℤ)) - 0) : ℤ_[2]) by
      push_cast; ring, hsix]
    exact hres.trans_lt (by norm_num)
  obtain ⟨z, hz, -⟩ := liftSquare 3 (120 * (n : ℤ_[2]) + 3) hh
  exact ⟨1, 1, z, by linear_combination hz, Or.inl isUnit_one⟩

private theorem caseThree (n : ℕ) :
    ∃ a b c : ℤ_[3], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[3]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (5 : ℤ_[3])‖ = 1 := by
    rw [show 2 * (5 : ℤ_[3]) = ((10 : ℕ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 23)‖ < 1 := by
    rw [show (5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 23) =
      ((-120 * (n : ℤ) - 18 : ℤ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-40 * (n : ℤ) - 6, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 5 (120 * (n : ℤ_[3]) + 23) hder hres
  exact ⟨0, z, 0, by linear_combination hz, Or.inr (Or.inl hunit)⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem caseFive (n : ℕ) :
    ∃ a b c : ℤ_[5], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[5]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (3 : ℤ_[5])‖ = 1 := by
    rw [show 2 * (3 : ℤ_[5]) = ((6 : ℕ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(3 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 23)‖ < 1 := by
    rw [show (3 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 23) =
      ((-120 * (n : ℤ) - 20 : ℤ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-24 * (n : ℤ) - 4, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 3 (120 * (n : ℤ_[5]) + 23) hder hres

  exact ⟨0, 0, z, by linear_combination hz, Or.inr (Or.inr hunit)⟩

theorem smallPrimes (n p : ℕ) [Fact p.Prime] (hp : p ∣ 30) :
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 23 ∧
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
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 23 ∧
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
  let t : ZMod p := 120 * (n : ZMod p) + 8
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
  let u := 120 * (n : ℤ_[p]) + 23 - 5 * b ^ 2 - 3 * c ^ 2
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

end Small23

theorem genus23 (n : ℕ) : Transfer.genus (120*(n:ℤ)+23) := by
  let Q := A287616GenusTransport.baseGram
  let m := 120 * (n : ℤ) + 23
  have hQ : Q.IsSymm := by
    change Qᵀ = Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : m ≠ 0 := by dsimp [m]; positivity
  obtain ⟨a, b, c, hr⟩ := rational_rep_120n_add_23 n
  have hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ) := by
    refine ⟨![a, b, c], (diagonal_progression_value a b c).trans ?_⟩
    simpa [m] using hr
  have hp (p : ℕ) [Fact p.Prime] : ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i) := by
    have h := if hd : p ∣ 30 then Small23.smallPrimes n p hd
      else Small23.otherPrimes n p hd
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

theorem subH1 : Transfer.Patching := by
  intro n h
  rcases h with h|h
  · rw [show 24*(n:ℤ)+23=120*((n/5:ℕ):ℤ)+23 by omega]
    exact genus23 _
  · rw [show 24*(n:ℤ)+23=120*((n/5:ℕ):ℤ)+47 by omega]
    exact genus47 _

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
  have hN3 : ¬ (3 : ℤ) ∣ 24 * (n : ℤ) + 23 := by omega
  have hne : y ≠ 0 ∨ z ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hy0, hz0⟩ := hcon
    rw [hy0, hz0] at hg
    have h2 : 2 * x ^ 2 = 24 * (n : ℤ) + 23 := by
      rw [← hg]
      ring
    generalize x ^ 2 = t at h2
    omega
  obtain ⟨k, y0, z0, hy, hz, hnd⟩ := Escape.decomp _ y z rfl hne
  rw [hy, hz] at hg hgcd
  exact Escape.assemble (24 * (n : ℤ) + 23) hN3 k x y0 z0 hg hgcd hnd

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
    (hn : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 24 * n + 23)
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
  have pq : p ∣ 24 * n + 23 := by
    rw [← hn]
    have dx : p ∣ 15 * x ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left px x) 15
    have dy : p ∣ 5 * y ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left py y) 5
    have dz : p ∣ 3 * z ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pz z) 3
    exact Nat.dvd_add (Nat.dvd_add dx dy) dz
  have hp2 : p ≠ 2 := fun he => (by omega : ¬ 2 ∣ 24 * n + 23) (he ▸ pq)
  have hp3 : p ≠ 3 := fun he => (by omega : ¬ 3 ∣ 24 * n + 23) (he ▸ pq)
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
    (n : ℕ) (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := ((u : ℤ) + (v : ℤ) * s) / 2
    let b := (3 * (u : ℤ) - (v : ℤ) * s) / 2
    15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 24 * n + 23 ∧
      a.natAbs.gcd (b.natAbs.gcd w) = 1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (U + V * s) / 2
  let b := (3 * U - V * s) / 2
  have ha : 2 * a = U + V * s := by dsimp [a, U, V]; omega
  have hb : 2 * b = 3 * U - V * s := by dsimp [b, U, V]; omega
  have hn' : 15 * U ^ 2 + 5 * V ^ 2 + 3 * W ^ 2 = 24 * (n : ℤ) + 23 := by
    dsimp [U, V, W]; exact_mod_cast hn
  have hsq : s ^ 2 = 1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hn'' : 15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 = 24 * (n : ℤ) + 23 := by
    have hscaled : 4 * (15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 - (24 * (n : ℤ) + 23)) = 0 := by
      linear_combination 15 * (2 * a + (U + V * s)) * ha +
        5 * (2 * b + (3 * U - V * s)) * hb + 4 * hn' + 20 * V ^ 2 * hsq
    omega
  have hnat : 15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 24 * n + 23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by simp
    exact_mod_cast (show 15 * (a.natAbs : ℤ) ^ 2 + 5 * (b.natAbs : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 =
      24 * (n : ℤ) + 23 by simpa only [hcast] using hn'')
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
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * n + 23)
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
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 24 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) (hu : u % 2 = 0) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 24 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  obtain ⟨hv, hw, hs⟩ := odd_third_of_even_first hn hu
  have he : (u : ℤ) % 2 = ((v : ℤ) * 1) % 2 := by omega
  obtain ⟨hq, hp⟩ := pair_uv u v w 1 (Or.inl rfl) he n hn hprim
  refine ⟨_, _, w, hq, hp, natAbs_odd ?_, natAbs_odd ?_, hw⟩ <;>
    simp only [mul_one] <;> omega

set_option maxHeartbeats 2000000 in
private theorem pair_uw (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 3 = ((w : ℤ) * s) % 3)
    (n : ℕ) (hn : 15*u^2 + 5*v^2 + 3*w^2 = 24 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := (2*(u : ℤ)+(w : ℤ)*s)/3
    let c := (5*(u : ℤ)-2*((w : ℤ)*s))/3
    15*a.natAbs^2+5*v^2+3*c.natAbs^2=24 * n + 23 ∧
      a.natAbs.gcd (v.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (2*U+W*s)/3
  let c := (5*U-2*(W*s))/3
  have ha : 3*a=2*U+W*s := by dsimp [a,U,W]; omega
  have hc : 3*c=5*U-2*(W*s) := by dsimp [c,U,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=24 * (n : ℤ) + 23 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*a^2+5*V^2+3*c^2=24 * (n : ℤ) + 23 := by
    have hh : 9*(15*a^2+5*V^2+3*c^2-(24 * (n : ℤ) + 23))=0 := by
      linear_combination 15*(3*a+(2*U+W*s))*ha +
        3*(3*c+(5*U-2*(W*s)))*hc + 9*hn' + 27*W^2*hsq
    omega
  have hnat : 15*a.natAbs^2+5*v^2+3*c.natAbs^2=24 * n + 23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(a.natAbs : ℤ)^2+5*(v : ℤ)^2+3*(c.natAbs : ℤ)^2=
      24 * (n : ℤ) + 23 by simpa only [hcast] using hq)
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
    (n : ℕ) (hn : 15*u^2+5*v^2+3*w^2=24 * n + 23)
    (hprim : u.gcd (v.gcd w)=1) :
    let b := ((v : ℤ)+3*((w : ℤ)*s))/4
    let c := (5*(v : ℤ)-(w : ℤ)*s)/4
    15*u^2+5*b.natAbs^2+3*c.natAbs^2=24 * n + 23 ∧
      u.gcd (b.natAbs.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let b := (V+3*(W*s))/4
  let c := (5*V-W*s)/4
  have hb : 4*b=V+3*(W*s) := by dsimp [b,V,W]; omega
  have hc : 4*c=5*V-W*s := by dsimp [c,V,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=24 * (n : ℤ) + 23 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*U^2+5*b^2+3*c^2=24 * (n : ℤ) + 23 := by
    have hh : 16*(15*U^2+5*b^2+3*c^2-(24 * (n : ℤ) + 23))=0 := by
      linear_combination 5*(4*b+(V+3*(W*s)))*hb +
        3*(4*c+(5*V-W*s))*hc + 16*hn' + 48*W^2*hsq
    omega
  have hnat : 15*u^2+5*b.natAbs^2+3*c.natAbs^2=24 * n + 23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(u : ℤ)^2+5*(b.natAbs : ℤ)^2+3*(c.natAbs : ℤ)^2=
      24 * (n : ℤ) + 23 by simpa only [hcast] using hq)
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
    (hn : 15*u^2+5*v^2+3*w^2=24 * n + 23) : v%3≠0 := by
  intro hv
  have h := congrArg (fun x : ℕ => x%3) hn
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hv] at h

set_option maxHeartbeats 4000000 in
private theorem even_pair_of_odd_first {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=24 * n + 23)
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
    (hn : 15*u^2+5*v^2+3*w^2=24 * n + 23)
    (hprim : u.gcd (v.gcd w)=1) (hw : w%2=0)
    (hz : u%3=0 ↔ w%3=0) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=24 * n + 23 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨s, hs, he⟩ := exists_sign_mod_three u w hz
  obtain ⟨hq, hp⟩ := pair_uw u v w s hs he n hn hprim
  apply oddify_third hq hp
  apply natAbs_even
  rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg] at * <;> omega

set_option maxHeartbeats 4000000 in
theorem oddify_first {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=24 * n + 23)
    (hprim : u.gcd (v.gcd w)=1) (hu : u%2=1) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=24 * n + 23 ∧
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
  change 15*u^2+5*b.natAbs^2+3*c.natAbs^2=24 * n + 23 at hq
  change u.gcd (b.natAbs.gcd c.natAbs)=1 at hp
  by_cases hnew : u%2=1 ∧ b.natAbs%2=1 ∧ c.natAbs%2=1
  · exact ⟨u,b.natAbs,c.natAbs,hq,hp,hnew⟩
  · obtain ⟨_,hw',_⟩ := even_pair_of_odd_first hq hu hnew
    exact oddify_via_uw hq hp hw' hc3.symm

theorem odd_seed (n : ℕ) (hn : n%5=0 ∨ n%5=1) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=24 * n + 23 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨u,v,w,h,p⟩ := seed n hn
  rcases Nat.mod_two_eq_zero_or_one u with a|a
  · exact oddify_third h p a
  · exact oddify_first h p a

end Parity
end SevenMix.FortySeven

/-
Cofactors for the two pentagonal rows

The possible cofactor residues modulo 120 are independent of the size
of the removed square. The same primitive representation argument
works on either of the two residues in each row.
-/

namespace Nona

private structure Input where
  n : ℕ
  d : ℕ
  a : ℕ
  eq : d^2*a = 840*n+599

set_option maxHeartbeats 3000000 in
theorem cofactor {a d : ℕ} :
    (d^2*a%120=47 → a%120=47 ∨ a%120=23) ∧
    (d^2*a%120=119 → a%120=119 ∨ a%120=71) := by
  have table : ∀ i j : Fin 120,
      (i.val^2*j.val%120=47 → j.val=47 ∨ j.val=23) ∧
      (i.val^2*j.val%120=119 → j.val=119 ∨ j.val=71) := by decide +kernel
  have t := table ⟨d%120, by omega⟩ ⟨a%120,by omega⟩
  have r : d^2*a%120=(d%120)^2*(a%120)%120 := by
    rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod, Nat.mul_mod ((d%120)^2)]
    simp
  rw [r]
  exact t

theorem Input.res (n : Input) : n.a%120=119 ∨ n.a%120=71 := by
  have h : n.d^2*n.a%120=119 := by rw [n.eq];omega
  exact (cofactor (a:=n.a) (d:=n.d)).2 h

theorem Input.pos (n : Input) : 0<n.a ∧ 0<n.d := by
  have e := n.eq
  constructor
  · have := n.res;omega
  by_contra! h
  rw [show n.d=0 by omega] at e
  simp at e

theorem Input.div (n : Input) : (n.a:ℤ) ∣ 840*(n.n:ℤ)+599 := by
  exact ⟨(n.d:ℤ)^2, by rw [mul_comm (n.a:ℤ)]; exact_mod_cast n.eq.symm⟩

theorem Input.small (n : Input) : (n.a:ℤ)%8=7 ∧ (n.a:ℤ)%3=2 ∧ (n.a:ℤ)%5≠0 := by
  have := n.res
  omega

end Nona

namespace Nona

namespace NonaGenusTransport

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

private def baseGram : Matrix (Fin 3) (Fin 3) ℤ := !![7, 0, 0; 0, 7, 0; 0, 0, 1]

private def InGenus (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M.IsSymm ∧
  (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
    M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℝ) * (T : Matrix _ _ _)) ∧
  (∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
    M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _))

theorem genus_det {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : InGenus M) : M.det = 49 := by
  have hbase : baseGram.det = 49 := by
    rw [Matrix.det_fin_three]
    change (7 : ℤ) * 7 * 1 - 7 * 0 * 0 - 0 * 0 * 1 + 0 * 0 * 0 + 0 * 0 * 0 - 0 * 7 * 0 = 49
    norm_num
  obtain ⟨-, ⟨T, hT⟩, hlocal⟩ := hM
  have hr := congrArg Matrix.det hT
  simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hr
  have hTne : ((T : Matrix (Fin 3) (Fin 3) ℝ).det) ≠ 0 := (Matrix.isUnits_det_units T).ne_zero
  have hpos : 0 < M.det := by
    have hp : 0 < (M.det : ℝ) := by
      rw [hr]
      calc
        0 < ((49 : ℤ) : ℝ) * (T : Matrix (Fin 3) (Fin 3) ℝ).det ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hTne)
        _ = _ := by ring
    exact_mod_cast hp
  let n := M.det.toNat
  have hn : (n : ℤ) = M.det := Int.toNat_of_nonneg hpos.le
  have hn₀ : n ≠ 0 := by omega
  have hpow (p k : ℕ) (hp : p.Prime) : p ^ k ∣ n ↔ p ^ k ∣ 49 := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := hlocal p
    have hu := congrArg Matrix.det hU
    simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hu
    have hu₁ : ‖(U : Matrix (Fin 3) (Fin 3) ℤ_[p]).det‖ = 1 :=
      PadicInt.isUnit_iff.mp (Matrix.isUnits_det_units U)
    have hnorm : ‖(M.det : ℤ_[p])‖ = ‖((49 : ℤ) : ℤ_[p])‖ := by
      rw [hu, norm_mul, norm_mul, hu₁, one_mul, mul_one]
    have hInt : (((p ^ k : ℕ) : ℤ) ∣ M.det) ↔ (((p ^ k : ℕ) : ℤ) ∣ (49 : ℤ)) := by
      simp only [Nat.cast_pow]
      rw [← PadicInt.norm_int_le_pow_iff_dvd, hnorm, PadicInt.norm_int_le_pow_iff_dvd]
    rw [← hn] at hInt
    exact_mod_cast hInt
  have hNat : n = 49 := by
    apply Nat.eq_of_factorization_eq hn₀ (by decide)
    intro p
    by_cases hp : p.Prime
    · apply le_antisymm
      · exact (hp.pow_dvd_iff_le_factorization (by decide)).mp
          ((hpow p (n.factorization p) hp).mp ((hp.pow_dvd_iff_le_factorization hn₀).mpr le_rfl))
      · exact (hp.pow_dvd_iff_le_factorization hn₀).mp
          ((hpow p ((49 : ℕ).factorization p) hp).mpr ((hp.pow_dvd_iff_le_factorization (by decide)).mpr le_rfl))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

end NonaGenusTransport

end Nona

namespace Nona

namespace NonaRationalPrimes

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
    (hm4 : (4 : ℕ).Coprime m) (hm7 : (7 : ℕ).Coprime m) :
    ∃ p : ℕ, max 7 m < p ∧ p.Prime ∧ p % 4 = 1 ∧ (p : ZMod m) = -7 := by
  let : NeZero m := ⟨hm.ne'⟩
  let r := (-7 : ZMod m).val
  have hr : (r : ZMod m) = -7 := ZMod.natCast_zmod_val _
  let s := Nat.chineseRemainder hm4 1 r
  have hs4 : ((s : ℕ) : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.1
  have hsm : ((s : ℕ) : ZMod m) = -7 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.2).trans hr
  have hs4' : (s : ℕ).Coprime 4 := (ZMod.isUnit_iff_coprime _ _).mp (hs4 ▸ isUnit_one)
  have h7 : IsUnit (-(7 : ZMod m)) := ((ZMod.isUnit_iff_coprime 7 m).mpr hm7).neg
  have hsm' : (s : ℕ).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hsm ▸ h7)
  obtain ⟨p, hp, hprime, hps⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 7 m) (q := 4 * m) (a := s)
      (by positivity) (hs4'.mul_right hsm')
  have hps' := (Nat.modEq_and_modEq_iff_modEq_mul hm4).mpr hps
  refine ⟨p, hp, hprime, ?_, ?_⟩
  · have hh := hps'.1.trans s.property.1
    exact hh
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hps'.2).trans hsm
theorem rational (n : ℕ) :
    ∃ a b c : ℚ, 7*a^2 + 7*b^2 + c^2 = 840*n+599 := by
  let m : ℕ := 840*n+599
  have hm : 0 < m := by dsimp [m]; omega
  have hm28 : m % 28 = 11 := by dsimp [m]; omega
  have h4 : (4:ℕ).Coprime m := by
    rw [Nat.Coprime, Nat.gcd_rec 4, show m%4=3 by omega]
    decide
  have h7 : (7:ℕ).Coprime m := by
    rw [Nat.Coprime, Nat.gcd_rec 7, show m%7=4 by omega]
    decide
  obtain ⟨p,hp,pr,hp4,hpm⟩ := prime_with_required_residue hm h4 h7
  let : Fact p.Prime := ⟨pr⟩
  have h7p : (7:ℕ).Coprime p := by
    apply (pr.coprime_iff_not_dvd.mpr ?_).symm
    intro e
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left 7 m) hp)) (Nat.le_of_dvd (by decide) e)
  have hpm' : p.Coprime m := by
    apply pr.coprime_iff_not_dvd.mpr
    intro e
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right 7 m) hp)) (Nat.le_of_dvd hm e)
  have sq : Squarefree (1*(7*p)) := by
    rw [one_mul,Nat.squarefree_mul h7p]
    exact ⟨(by decide : Nat.Prime 7).squarefree,pr.squarefree⟩
  have hm7 : IsSquare (m : ZMod 7) := by
    have h : (m : ZMod 7) = 4 := (ZMod.natCast_eq_natCast_iff m 4 7).mpr (by
      change m%7=4
      omega)
    exact ⟨2,h.trans (by decide)⟩
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hj : J((-7 : ℤ) | m) = 1 := by
    rw [jacobiSym.mod_right (-7) odd]
    change J((-7 : ℤ) | m%28) = 1
    rw [hm28]
    norm_num
  have hp': (p : ℤ) % (m : ℤ) = -7 % (m : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    simpa using hpm
  have j : J((m : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd hp4, jacobiSym.mod_left' hp']
    exact hj
  have hmp : IsSquare (m : ZMod p) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one j
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  obtain ⟨c,t,ct⟩ := SevenMix.FortySeven.LegendreMinkowskiAssembly.binary_representation_of_residues
    (a:=1) (b:=7*p) (c:=m) (by decide) (Nat.mul_pos (by decide) pr.pos) hm
    (by simp) (by simp) (h7.mul_left hpm') sq (by have := pr.pos; omega)
    (by exact ⟨0,Subsingleton.elim _ _⟩)
    (by rw [Nat.cast_one,one_mul]; exact square_cast_of_coprime h7p hm7 hmp)
    (by rw [Nat.cast_mul,hpm]; exact ⟨7,by push_cast; ring⟩)
  refine ⟨x*t,y*t,c,?_⟩
  have h' : (x:ℚ)^2+(y:ℚ)^2=p := by exact_mod_cast h
  dsimp [m] at ct
  push_cast at ct
  linear_combination 7*t^2*h' + ct

end NonaRationalPrimes

end Nona

namespace Nona

namespace NonaSmallPrimes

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
    ∃ a b c : ℤ_[2], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[2]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hdiv : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ -(840 * (n : ℤ)) - 584 :=
    ⟨-105 * (n : ℤ) - 73, by push_cast; ring⟩
  have hres : ‖((-(840 * (n : ℤ)) - 584) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv

  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p:=2)
  have hh : ‖(1 : ℤ_[2]) - (840 * (n : ℤ_[2]) + 585)‖ < ‖2 * (1 : ℤ_[2])‖ ^ 2 := by
    rw [show (1 : ℤ_[2]) - (840 * (n : ℤ_[2]) + 585) = ((-(840 * (n : ℤ)) - 584) : ℤ_[2]) by
      push_cast; ring, mul_one, htwo]
    exact hres.trans_lt (by norm_num)
  obtain ⟨z, hz, -⟩ := liftSquare 1 (840 * (n : ℤ_[2]) + 585) hh
  exact ⟨1, 1, z, by linear_combination hz, Or.inl isUnit_one⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem caseSeven (n : ℕ) :
    ∃ a b c : ℤ_[7], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[7]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (4 : ℤ_[7])‖ = 1 := by
    rw [show 2 * (4 : ℤ_[7]) = ((8 : ℕ) : ℤ_[7]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(4 : ℤ_[7]) - (840 * (n : ℤ_[7]) + 599)‖ < 1 := by
    rw [show (4 : ℤ_[7]) - (840 * (n : ℤ_[7]) + 599) =
      ((-840 * (n : ℤ) - 595 : ℤ) : ℤ_[7]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-120 * (n : ℤ) - 85, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 4 (840 * (n : ℤ_[7]) + 599) hder hres
  have h2 : IsUnit (2 : ℤ_[7]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff (n:=2) (p:=7) |>.mpr (by decide))
  exact ⟨0, 0, 2*z, by linear_combination hz, Or.inr (Or.inr (h2.mul hunit))⟩

theorem otherPrimes (n p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ 14) :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[p]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hprime : p.Prime := Fact.out
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    rcases hprime.eq_two_or_odd with htwo | ho
    · exact (hp (htwo ▸ (by decide : 2 ∣ 14))).elim
    · exact ho
  have hnonzero (d : ℕ) (hd : d ∣ 14) : (d : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp (h.trans hd)
  have c7 : (7 : ZMod p) ≠ 0 := hnonzero 7 (by decide)
  let t : ZMod p := 840 * (n : ZMod p) + 598
  let f : (ZMod p)[X] := C 7 * X ^ 2 - C t
  let g : (ZMod p)[X] := C 7 * X ^ 2
  have hf : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_C_mul c7, degree_X_pow]; rfl
    · rw [degree_C_mul c7, degree_X_pow]
      exact degree_C_le.trans_lt (by decide)
  have hg : g.degree = 2 := by
    dsimp [g]
    rw [degree_C_mul c7, degree_X_pow]; rfl
  obtain ⟨y,z,h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hsum : 7 * y ^ 2 + 7 * z ^ 2 = t := by
    simp [f,g] at h
    linear_combination h
  let b : ℤ_[p] := y.val
  let c : ℤ_[p] := z.val
  let u := 840 * (n : ℤ_[p]) + 599 - 7 * b ^ 2 - 7 * c ^ 2
  have hmap : PadicInt.toZMod (1 - u) = 0 := by
    simp [u,b,c, map_ofNat]
    dsimp [t] at hsum
    linear_combination hsum
  have hsmall : ‖1 - u‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmap

  have hder : ‖2 * (1 : ℤ_[p])‖ = 1 := by
    rw [mul_one]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 2 from fun h => hp (h.trans (by decide))))
  obtain ⟨a, ha, haUnit⟩ := liftSquareUnit 1 u hder hsmall
  dsimp [u] at ha
  exact ⟨b, c, a, by linear_combination ha, Or.inr (Or.inr haUnit)⟩

theorem local_reps (n p : ℕ) [Fact p.Prime] :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = 840 * (n : ℤ_[p]) + 599 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hp : p.Prime := Fact.out
  by_cases h : p ∣ 14
  · rcases hp.dvd_mul.mp (show p ∣ 2*7 from h) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h
      subst p
      exact caseTwo n
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
      subst p
      exact caseSeven n
  · exact otherPrimes n p h

theorem arbitrary (n p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ 14) :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = (n : ℤ_[p]) ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hprime : p.Prime := Fact.out
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    rcases hprime.eq_two_or_odd with htwo | ho
    · exact (hp (htwo ▸ (by decide : 2 ∣ 14))).elim
    · exact ho
  have hnonzero (d : ℕ) (hd : d ∣ 14) : (d : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp (h.trans hd)
  have c7 : (7 : ZMod p) ≠ 0 := hnonzero 7 (by decide)
  let t : ZMod p := (n : ZMod p) - 1
  let f : (ZMod p)[X] := C 7 * X ^ 2 - C t
  let g : (ZMod p)[X] := C 7 * X ^ 2
  have hf : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_C_mul c7, degree_X_pow]; rfl
    · rw [degree_C_mul c7, degree_X_pow]
      exact degree_C_le.trans_lt (by decide)
  have hg : g.degree = 2 := by
    dsimp [g]
    rw [degree_C_mul c7, degree_X_pow]; rfl
  obtain ⟨y,z,h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hsum : 7 * y ^ 2 + 7 * z ^ 2 = t := by
    simp [f,g] at h
    linear_combination h
  let b : ℤ_[p] := y.val
  let c : ℤ_[p] := z.val
  let u := (n : ℤ_[p]) - 7 * b ^ 2 - 7 * c ^ 2
  have hmap : PadicInt.toZMod (1 - u) = 0 := by
    simp [u,b,c, map_ofNat]
    dsimp [t] at hsum
    linear_combination hsum
  have hsmall : ‖1 - u‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmap

  have hder : ‖2 * (1 : ℤ_[p])‖ = 1 := by
    rw [mul_one]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 2 from fun h => hp (h.trans (by decide))))
  obtain ⟨a, ha, haUnit⟩ := liftSquareUnit 1 u hder hsmall
  dsimp [u] at ha
  exact ⟨b, c, a, by linear_combination ha, Or.inr (Or.inr haUnit)⟩

theorem scaled (n : Input) (p : ℕ) [Fact p.Prime] :
    ∃ a b c : ℤ_[p], 7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 = (n.a : ℤ_[p]) ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  by_cases h : p ∣ 14
  · have co : Nat.Coprime (840*n.n+599) 14 := by
      rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
          show (840*n.n+599)%14=11 by omega]
      decide
    have du : IsUnit (n.d : ℤ_[p]) := by
      apply PadicInt.isUnit_iff.mpr
      apply PadicInt.norm_natCast_eq_one_iff.mpr
      have a : n.d ∣ 840*n.n+599 := n.eq ▸ dvd_mul_of_dvd_left
        (dvd_pow_self n.d (by decide : 2≠0)) _
      exact (Nat.Coprime.of_dvd_left a co).symm.of_dvd_left h
    obtain ⟨u,hu⟩ := du
    have hu' : (↑(u⁻¹) : ℤ_[p]) * n.d = 1 := by rw [← hu,Units.inv_mul]
    obtain ⟨a,b,c,e,ha⟩ := local_reps n.n p
    have hq : (n.d:ℤ_[p])^2 * n.a = 840*(n.n:ℤ_[p])+599 := by exact_mod_cast n.eq
    rw [← hq] at e
    refine ⟨↑(u⁻¹)*a,↑(u⁻¹)*b,↑(u⁻¹)*c,?_,?_⟩
    · calc
        _ = (↑(u⁻¹) : ℤ_[p])^2 * (7*a^2+7*b^2+c^2) := by ring
        _ = n.a := by rw [e,← mul_assoc,← mul_pow,hu'];simp
    · rcases ha with ha|ha|ha
      · exact Or.inl ((u⁻¹).isUnit.mul ha)
      · exact Or.inr (Or.inl ((u⁻¹).isUnit.mul ha))
      · exact Or.inr (Or.inr ((u⁻¹).isUnit.mul ha))
  exact arbitrary n.a p h

end NonaSmallPrimes

end Nona

namespace Nona

namespace NonaGenusCertificate

open Finset

private def value (a b c d e f x y z : ℤ) : ℤ :=
  a*x*x + b*y*y + c*z*z - 2*d*y*z - 2*e*x*z - 2*f*x*y

private def residueCount (m : ℕ) (r a b c d e f : ℤ) : ℕ :=
  ((univ : Finset (Fin m × Fin m × Fin m)).filter fun xyz =>
    value a b c d e f xyz.1.val xyz.2.1.val xyz.2.2.val % (m : ℤ) = r).card

private def isRepresentative (a b c d e f : ℤ) : Prop :=
  (a = 1 ∧ b = 7 ∧ c = 7 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∨
    (a = 2 ∧ b = 4 ∧ c = 7 ∧ d = 0 ∧ e = 0 ∧ f = 1)

local instance (a b c d e f : ℤ) : Decidable (isRepresentative a b c d e f) := by
  unfold isRepresentative
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem finite_certificate :
    ∀ (aa : Fin 11) (bb : Fin ((245 / aa.val).sqrt + 1)) (dd : Fin (bb.val + 1))
      (ee ff : Fin (aa.val / 2 + 1)),
      let a : ℤ := aa.val
      let b : ℤ := bb.val
      let d : ℤ := (dd.val : ℤ) - (bb.val : ℤ) / 2
      let e : ℤ := ee.val
      let f : ℤ := ff.val
      let c := (49 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f)
      0 < a → a ≤ b → b ≤ c → a*b*c ≤ 245 →
      2*|d| ≤ b → 2*e ≤ a → 2*f ≤ a →
      a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 49 →
      residueCount 4 0 a b c d e f = 24 → isRepresentative a b c d e f := by
  intro a
  fin_cases a <;> decide +kernel

theorem classify_reduced {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 245) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a)
    (hdet : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 49)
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
  have hbMax : b.toNat ≤ (245 / a.toNat).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < a.toNat)]
    have h := (mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb0)).trans hprod
    have h' : b*b*a ≤ 245 := by linarith only [h]
    exact_mod_cast (show ((b.toNat : ℤ) * (b.toNat : ℤ) * (a.toNat : ℤ)) ≤ (245 : ℤ) by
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
  have hc : (49 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f) = c := by
    have h := show 49 + a*d*d + b*e*e + 2*d*e*f = c * (a*b - f*f) by
      linear_combination -hdet
    rw [h, Int.mul_ediv_cancel _ hden]
  let aa : Fin 11 := ⟨a.toNat, by omega⟩
  let bb : Fin ((245 / aa.val).sqrt + 1) := ⟨b.toNat, Nat.lt_succ_of_le hbMax⟩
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
  exact h ha hab hbc hprod hd he hf hdet h40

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
    (hprod : a*b*c ≤ 245) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a) (hdet : (gram a b c d e f).det = 49)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      (gram a b c d e f).map (Int.castRingHom ℤ_[p]) =
        (T : Matrix _ _ _)ᵀ * (gram 7 7 1 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    isRepresentative a b c d e f := by
  obtain ⟨U,hU⟩ := hloc 2
  let U' := Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) 2) U
  have h4 := descend_congruence (PadicInt.toZModPow (p := 2) 2) U hU
  have hc4 : residueCount 4 0 a b c d e f = residueCount 4 0 7 7 1 0 0 0 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num),
      residue_count_as_gram (by norm_num) (by norm_num)]
    exact card_of_gram_congruence ((0 : ℤ) : ZMod 4) _ _ U' h4
  refine classify_reduced ha hab hbc hprod hd he0 he hf0 hf ?_
    (hc4.trans (by decide))
  rw [Matrix.det_fin_three] at hdet
  change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 49 at hdet
  linear_combination hdet

end NonaGenusCertificate

namespace NonaClassifyGenus

open Matrix Finset
open SevenMix.FortySeven.TernaryBasisReduction
open NonaGenusCertificate (gram)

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
      (gram 7 7 1 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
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
    norm_num only [Int.cast_ofNat, Int.cast_zero, Int.cast_one, one_mul, mul_zero, zero_mul, sub_zero]
    change 0 < (7 : ℝ) * (w 0)^2 + 7*(w 1)^2 + (w 2)^2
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
      (gram 7 7 1 0 0 0).map (Int.castRingHom R) * (S : Matrix _ _ _)) :
    let U := S * Matrix.GeneralLinearGroup.map (Int.castRingHom R) T
    (changeBasis M T).map (Int.castRingHom R) = (U : Matrix _ _ _)ᵀ *
      (gram 7 7 1 0 0 0).map (Int.castRingHom R) * (U : Matrix _ _ _) := by
  rw [map_change, h]
  simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]

private theorem eval_gram_int (a b c d e f : ℤ) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (gram a b c d e f *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simpa [Matrix.map_id] using (gram_eval (R := ℤ) a b c d e f v)

theorem classify (M : Gram) (hSymm : M.IsSymm) (hDet : M.det = 49)
    (hReal : ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _)ᵀ *
        (gram 7 7 1 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
    (hLocal : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _)ᵀ *
        (gram 7 7 1 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 7*(w 0)^2 + 7*(w 1)^2 + (w 2)^2) ∨
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 2*(w 0)^2 - 2*w 0*w 1 + 4*(w 1)^2 + 7*(w 2)^2) := by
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
  have hDetN : N.det = 49 := by
    simp only [N, changeBasis, Matrix.det_mul, Matrix.det_transpose, hDet]
    rw [mul_comm ((S : Gram).det) 49, mul_assoc, hDetS, mul_one]
  have hpoly : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 49 := by
    rw [hN, Matrix.det_fin_three] at hDetN
    change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 49 at hDetN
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
  have hbound : a*b*c ≤ 245 := by
    have hh : a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
      exact_mod_cast SevenMix.FortySeven.TernaryReducedBound.determinant_lower
        (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ)) (e := (e : ℝ)) (f := (f : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
        (by exact_mod_cast neg_nonneg.mpr he0) (by exact_mod_cast neg_nonneg.mpr hf0) (by exact_mod_cast he)
        (by exact_mod_cast hf) (by exact_mod_cast ht)
    rw [hpoly] at hh
    exact hh
  have hrep := NonaGenusCertificate.classify_reduced_padic ha hab hbc hbound hd
    (neg_nonneg.mpr he0) he (neg_nonneg.mpr hf0) hf (by rw [← hN]; exact hDetN) (by
      intro p hp
      obtain ⟨T,hT⟩ := hLocal p
      refine ⟨T * Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[p]) S, ?_⟩
      rw [← hN]
      exact basis_congruence S T hT)
  rcases hrep with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
  · change a = 1 at h1
    change b = 7 at h2
    change c = 7 at h3
    change e = 0 at h5
    change f = 0 at h6
    let P := relabel (Equiv.swap (0 : Fin 3) 2)
    let T := S * P
    have hT : changeBasis M T = gram 7 7 1 0 0 0 := by
      change changeBasis M (S * P) = _
      rw [← change_mul, show changeBasis M S = N from rfl, hN, h1,h2,h3,h4,h5,h6,
        relabel_entries]
      decide
    apply Or.inl
    refine ⟨T⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 7 7 1 0 0 0) T⁻¹ = M := by
      rw [← hT, change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    simpa only [Int.cast_ofNat, Int.cast_zero, Int.cast_one, one_mul, mul_zero, zero_mul, sub_zero] using
      eval_gram_int 7 7 1 0 0 0 ((T⁻¹ : IntegralBasis) *ᵥ v)
  · change a = 2 at h1
    change b = 4 at h2
    change c = 7 at h3
    change e = 0 at h5
    change f = 1 at h6
    rw [h1,h2,h3,h4,h5,h6] at hN
    apply Or.inr
    refine ⟨S⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 2 4 7 0 0 1) S⁻¹ = M := by
      rw [← hN]
      change changeBasis (changeBasis M S) S⁻¹ = M
      rw [change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    have hh := eval_gram_int 2 4 7 0 0 1 ((S⁻¹ : IntegralBasis) *ᵥ v)
    linear_combination hh

end NonaClassifyGenus

end Nona

namespace Nona

open Matrix

private theorem diagonal_progression_value {K : Type*} [CommRing K] (a b c : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ
      (NonaGenusTransport.baseGram.map (Int.castRingHom K) *ᵥ ![a, b, c]) =
      7 * a ^ 2 + 7 * b ^ 2 + c ^ 2 := by
  simp [NonaGenusTransport.baseGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private def Primitive (x y z : ℤ) := Int.gcd x (Int.gcd y z) = 1

theorem rational_scaled (n : Input) :
    ∃ a b c : ℚ, 7*a^2+7*b^2+c^2=n.a := by
  obtain ⟨a,b,c,e⟩ := NonaRationalPrimes.rational n.n
  have hd : (n.d:ℚ)≠0 := by exact_mod_cast n.pos.2.ne'
  have he : (n.d:ℚ)^2 * n.a = 840*(n.n:ℚ)+599 := by exact_mod_cast n.eq
  refine ⟨a/n.d,b/n.d,c/n.d,?_⟩
  field_simp
  linarith only [he,e]

theorem twoForms (n : Input) :
    (∃ a b c : ℤ, 7*a^2+7*b^2+c^2=(n.a:ℤ) ∧ Primitive a b c) ∨
    (∃ x y z : ℤ, 2*x^2-2*x*y+4*y^2+7*z^2=(n.a:ℤ) ∧ Primitive x y z) := by
  let Q := NonaGenusTransport.baseGram
  let m := (n.a:ℤ)
  have hQ : Q.IsSymm := by
    change Qᵀ = Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : m ≠ 0 := by dsimp [m];exact_mod_cast n.pos.1.ne'
  obtain ⟨a, b, c, hr⟩ := rational_scaled n
  have hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ) := by
    refine ⟨![a, b, c], (diagonal_progression_value a b c).trans ?_⟩
    simpa [m] using hr
  have hp (p : ℕ) [Fact p.Prime] : ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i) := by
    have h := NonaSmallPrimes.scaled n p
    obtain ⟨d, e, f, hd, hu⟩ := h
    refine ⟨![d, e, f], (diagonal_progression_value d e f).trans ?_, ?_⟩
    · simpa [m] using hd
    · rcases hu with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  obtain ⟨M, v, hs, hre, hloc, hv, hprim⟩ :=
    SevenMix.FortySeven.PrimitiveGenusAssembly.integral_genus_from_rational_and_primitive_local Q hQ m hm hrat hp
  have hgen : NonaGenusTransport.InGenus M := ⟨hs, hre, hloc⟩
  have hdet := NonaGenusTransport.genus_det hgen
  rcases NonaClassifyGenus.classify M hs hdet hre hloc with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_, _, _, (hT v).symm.trans hv, NonaGenusTransport.primitive_mulVec T v hprim⟩
  · exact Or.inr ⟨_, _, _, (hT v).symm.trans hv, NonaGenusTransport.primitive_mulVec T v hprim⟩

end Nona

namespace Nona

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

private def pair (u v : V) : ℤ := 21*u.x*v.x + 35*u.y*v.y + 15*u.z*v.z

private def Q (u : V) : ℤ := pair u u

private def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

private def Indep (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1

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

theorem remove_factors {m t : ℤ} {n : ℕ} (h : m ∣ 840*(n : ℤ)+599) (k : ℕ) :
    m ∣ t*120^k → m ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    apply ih
    rw [show t * 120^k = t * 120^(k+1) * (7*(n : ℤ)+5) - (840*(n : ℤ)+599) * (t*120^k) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left h _)

theorem primitive_abs {x : V} : Indep x ↔ x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs) = 1 := by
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

private def eval (w t : V) : ℤ := w.x*t.x^2 + w.y*t.y^2 + w.z*t.z^2

private def first : V := ⟨7,7,1⟩

private def target : V := ⟨21,35,15⟩

theorem eval_target (t : V) : eval target t = Q t := by
  simp only [eval, target, Q, pair]
  ring

/-- The target points need not have the required parities yet. -/
private structure Rep (n : Input) (x : V) : Prop where
  norm : Q x = (n.a:ℤ)
  prim : Indep x

private def gramOK (w : V) (A : M) : Bool :=
  decide (Q A.c₁ = w.x*120^2) && decide (Q A.c₂ = w.y*120^2) &&
  decide (Q A.c₃ = w.z*120^2) && decide (pair A.c₁ A.c₂ = 0) &&
  decide (pair A.c₁ A.c₃ = 0) && decide (pair A.c₂ A.c₃ = 0) &&
  decide ((120^3 : ℤ) % A.det = 0)

theorem transfer {w t u : V} {A : M} {n : Input} (g : gramOK w A = true)
    (norm : eval w t = (n.a:ℤ)) (prim : Indep t) (map : A.ev t = u.scale 120) :
    Rep n u := by
  simp only [gramOK, Bool.and_eq_true, decide_eq_true_eq] at g
  rcases g with ⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,d⟩
  have hn : Q u = (n.a:ℤ) := by
    have he := expand A t
    rw [map,e1,e2,e3,e4,e5,e6] at he
    simp only [Q,pair,V.scale] at he ⊢
    unfold eval at norm
    linarith only [he, norm]
  refine ⟨hn,?_⟩
  intro m x y z
  have hm : m ∣ (n.a:ℤ) := by
    rw [← hn]
    exact dot_of_dvd ⟨21*u.x,35*u.y,15*u.z⟩ x y z
  have hx : m ∣ (A.ev t).x := by rw [map]; exact dvd_mul_of_dvd_left x _
  have hy : m ∣ (A.ev t).y := by rw [map]; exact dvd_mul_of_dvd_left y _
  have hz : m ∣ (A.ev t).z := by rw [map]; exact dvd_mul_of_dvd_left z _
  have hd := Int.dvd_iff_emod_eq_zero.mpr d
  have ex : m ∣ (t.scale A.det).x := by
    rw [← adjugate]; exact dot_of_dvd A.adj.u hx hy hz
  have ey : m ∣ (t.scale A.det).y := by
    rw [← adjugate]; exact dot_of_dvd A.adj.v hx hy hz
  have ez : m ∣ (t.scale A.det).z := by
    rw [← adjugate]; exact dot_of_dvd A.adj.w hx hy hz
  exact prim m
    (remove_factors (t := t.x) (hm.trans n.div) 3 (dvd_trans ex (mul_dvd_mul_left t.x hd)))
    (remove_factors (t := t.y) (hm.trans n.div) 3 (dvd_trans ey (mul_dvd_mul_left t.y hd)))
    (remove_factors (t := t.z) (hm.trans n.div) 3 (dvd_trans ez (mul_dvd_mul_left t.z hd)))

theorem rotate {t u : V} {A : M} {n : Input} (g : gramOK target A = true)
    (h : Rep n t) (map : A.ev t = u.scale 120) : Rep n u :=
  transfer g ((eval_target _).trans h.norm) h.prim map

end Nona

/-
Transforming the second reduced form to a diagonal form

Write u = 2r − s and choose v = ±s with u ≡ v modulo 4.
The form in the first two variables is (u² + 7v²)/2.
The map ((u−v)/4,(u+7v)/4) gives the two new entries.
-/

namespace Nona

theorem square_four (x : ℤ) : x^2 % 4 = x%2 := by
  have hl : 0 ≤ x%4 := by omega
  have hu : x%4 < 4 := by omega
  rw [sq, Int.mul_emod]
  interval_cases h : (x%4) <;> omega

theorem mate {r s t : ℤ} {n : Input}
    (e : 2*r^2-2*r*s+4*s^2+7*t^2=(n.a:ℤ))
    (prim : Primitive r s t) :
    ∃ a : V, eval first a = (n.a:ℤ) ∧ Indep a := by
  have congr := n.small
  have rp : r%2=0 ∨ s%2=1 := by
    by_contra! bad
    have h : 2*r*s % 4 = 0 := by
      obtain ⟨k,hk⟩ : (2:ℤ) ∣ s := by omega
      exact Int.dvd_iff_emod_eq_zero.mp ⟨r*k, by rw [hk]; ring⟩
    have := square_four r
    have := square_four t
    omega
  let u := 2*r-s
  obtain ⟨v,sgn,hv⟩ : ∃ v : ℤ, (v=s ∨ v= -s) ∧ (u-v)%4=0 := by
    dsimp [u]
    rcases rp with hr|hs
    · exact ⟨-s, Or.inr rfl, by omega⟩
    · by_cases hr : r%2=0
      · exact ⟨-s, Or.inr rfl, by omega⟩
      · exact ⟨s, Or.inl rfl, by omega⟩
  let y := (u-v)/4
  let z := (u+7*v)/4
  have hy : 4*y = u-v := by dsimp [y]; omega
  have hz : 4*z = u+7*v := by dsimp [z]; omega
  have sv : v^2 = s^2 := by rcases sgn with h|h <;> simp [h]
  have val : 7*t^2+7*y^2+z^2=(n.a:ℤ) := by
    have aux : 16*(7*t^2+7*y^2+z^2) = 16*(7*t^2) + 7*(4*y)^2+(4*z)^2 := by ring
    rw [hy, hz] at aux
    dsimp [u] at aux
    linarith only [aux,e,sv]
  refine ⟨⟨t,y,z⟩,?_,?_⟩
  · simpa [eval,first] using val
  intro m ht hy' hz'
  change m ∣ t at ht
  change m ∣ y at hy'
  change m ∣ z at hz'
  have hm : m ∣ (n.a:ℤ) := by
    rw [← val]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_pow hy' (by decide : 2 ≠ 0)) _))
      (dvd_pow hz' (by decide : 2 ≠ 0))
  have half {a : ℤ} (d : m ∣ 2*a) : m ∣ a := by
    apply remove_factors (hm.trans n.div) 1
    rw [show a*120^1 = 2*a*60 by ring]
    exact dvd_mul_of_dvd_left d _
  have du : m ∣ u := half (by
    rw [show 2*u = z+7*y by omega]
    exact dvd_add hz' (dvd_mul_of_dvd_right hy' _))
  have dv : m ∣ v := half (by
    rw [show 2*v = z-y by omega]
    exact dvd_sub hz' hy')
  have ds : m ∣ s := by
    rcases sgn with h|h
    · exact h ▸ dv
    · rw [h] at dv
      exact dvd_neg.mp dv
  have dr : m ∣ r := half (by
    rw [show 2*r = u+s by dsimp [u]; omega]
    exact dvd_add du ds)
  exact (primitive_abs (x := ⟨r,s,t⟩)).mpr prim m dr ds ht

theorem diagonal (n : Input) :
    ∃ a : V, eval first a = (n.a:ℤ) ∧ Indep a := by
  rcases twoForms n with ⟨r,s,t,e,p⟩|⟨r,s,t,e,p⟩
  · exact ⟨⟨r,s,t⟩, by simpa [eval,first] using e, primitive_abs.mpr p⟩
  · exact mate (n:=n) e p

end Nona

/-
The two finite transfers

We reduce each input coordinate up to sign to the interval from 0 to 60
modulo 120. A common unit multiplier reduces the middle coordinate
to a divisor of 120 or zero. The check on each integral matrix includes the weighted Gram
matrix identity and the determinant. All tests below are reduced by Lean's
kernel, including the two grids of signed residues. In the second grid, a failed
transfer to odd z restricts z and x modulo 12.
-/

namespace Nona

private def fromDiagonal : List M := [
  ⟨⟨20,-40,-20⟩,⟨36,-24,12⟩,⟨56,56,-8⟩⟩,
  ⟨⟨20,-40,20⟩,⟨36,-24,-12⟩,⟨56,56,8⟩⟩,
  ⟨⟨20,40,-20⟩,⟨36,24,12⟩,⟨56,-56,-8⟩⟩,
  ⟨⟨20,40,20⟩,⟨36,24,-12⟩,⟨56,-56,8⟩⟩,
  ⟨⟨40,-20,-20⟩,⟨24,-36,12⟩,⟨56,56,8⟩⟩,
  ⟨⟨40,-20,20⟩,⟨24,-36,-12⟩,⟨56,56,-8⟩⟩,
  ⟨⟨40,20,-20⟩,⟨24,36,12⟩,⟨56,-56,8⟩⟩,
  ⟨⟨40,20,20⟩,⟨24,36,-12⟩,⟨56,-56,-8⟩⟩,
  ⟨⟨20,-40,-20⟩,⟨48,24,0⟩,⟨28,-56,20⟩⟩,
  ⟨⟨20,-40,20⟩,⟨48,24,0⟩,⟨28,-56,-20⟩⟩,
  ⟨⟨20,40,-20⟩,⟨48,-24,0⟩,⟨28,56,20⟩⟩,
  ⟨⟨20,40,20⟩,⟨48,-24,0⟩,⟨28,56,-20⟩⟩,
  ⟨⟨40,-20,-20⟩,⟨24,48,0⟩,⟨56,-28,20⟩⟩,
  ⟨⟨40,-20,20⟩,⟨24,48,0⟩,⟨56,-28,-20⟩⟩,
  ⟨⟨40,20,-20⟩,⟨24,-48,0⟩,⟨56,28,20⟩⟩,
  ⟨⟨40,20,20⟩,⟨24,-48,0⟩,⟨56,28,-20⟩⟩,
  ⟨⟨40,-50,-10⟩,⟨24,36,-12⟩,⟨56,14,22⟩⟩,
  ⟨⟨40,-50,10⟩,⟨24,36,12⟩,⟨56,14,-22⟩⟩,
  ⟨⟨40,50,-10⟩,⟨24,-36,-12⟩,⟨56,-14,22⟩⟩,
  ⟨⟨40,50,10⟩,⟨24,-36,12⟩,⟨56,-14,-22⟩⟩,
  ⟨⟨50,-40,-10⟩,⟨36,24,12⟩,⟨14,56,-22⟩⟩,
  ⟨⟨50,-40,10⟩,⟨36,24,-12⟩,⟨14,56,22⟩⟩,
  ⟨⟨50,40,-10⟩,⟨36,-24,12⟩,⟨14,-56,-22⟩⟩,
  ⟨⟨50,40,10⟩,⟨36,-24,-12⟩,⟨14,-56,22⟩⟩,
  ⟨⟨5,-20,-25⟩,⟨18,-48,6⟩,⟨77,28,-1⟩⟩,
  ⟨⟨5,20,-25⟩,⟨18,48,6⟩,⟨77,-28,-1⟩⟩,
  ⟨⟨20,-5,25⟩,⟨48,-18,-6⟩,⟨28,77,-1⟩⟩,
  ⟨⟨40,-55,5⟩,⟨24,6,-18⟩,⟨56,49,13⟩⟩,
  ⟨⟨40,55,-5⟩,⟨24,-6,18⟩,⟨56,-49,-13⟩⟩,
  ⟨⟨55,-40,-5⟩,⟨6,24,-18⟩,⟨49,56,13⟩⟩,
  ⟨⟨55,40,-5⟩,⟨6,-24,-18⟩,⟨49,-56,13⟩⟩,
  ⟨⟨20,-65,-5⟩,⟨48,18,-6⟩,⟨28,-7,29⟩⟩,
  ⟨⟨20,-65,5⟩,⟨48,18,6⟩,⟨28,-7,-29⟩⟩,
  ⟨⟨5,-20,25⟩,⟨18,-48,-6⟩,⟨77,28,1⟩⟩,
  ⟨⟨5,20,25⟩,⟨18,48,-6⟩,⟨77,-28,1⟩⟩,
  ⟨⟨20,-5,-25⟩,⟨48,-18,6⟩,⟨28,77,1⟩⟩,
  ⟨⟨40,-55,-5⟩,⟨24,6,18⟩,⟨56,49,-13⟩⟩,
  ⟨⟨40,55,5⟩,⟨24,-6,-18⟩,⟨56,-49,13⟩⟩,
  ⟨⟨55,-40,5⟩,⟨6,24,18⟩,⟨49,56,-13⟩⟩,
  ⟨⟨55,40,5⟩,⟨6,-24,18⟩,⟨49,-56,-13⟩⟩]

private def fromEven : List M := [
  ⟨⟨120,0,0⟩,⟨0,48,-72⟩,⟨0,168,48⟩⟩,
  ⟨⟨120,0,0⟩,⟨0,48,72⟩,⟨0,168,-48⟩⟩,
  ⟨⟨20,0,-100⟩,⟨0,120,0⟩,⟨140,0,20⟩⟩,
  ⟨⟨20,0,100⟩,⟨0,120,0⟩,⟨140,0,-20⟩⟩,
  ⟨⟨70,-100,-50⟩,⟨60,0,60⟩,⟨70,140,-50⟩⟩,
  ⟨⟨70,-100,50⟩,⟨60,0,-60⟩,⟨70,140,50⟩⟩,
  ⟨⟨70,100,-50⟩,⟨60,0,60⟩,⟨70,-140,-50⟩⟩,
  ⟨⟨70,100,50⟩,⟨60,0,-60⟩,⟨70,-140,50⟩⟩,
  ⟨⟨40,-80,-80⟩,⟨48,96,-24⟩,⟨112,-56,64⟩⟩,
  ⟨⟨40,-80,80⟩,⟨48,96,24⟩,⟨112,-56,-64⟩⟩,
  ⟨⟨40,80,-80⟩,⟨48,-96,-24⟩,⟨112,56,64⟩⟩,
  ⟨⟨40,80,80⟩,⟨48,-96,24⟩,⟨112,56,-64⟩⟩,
  ⟨⟨30,-60,-90⟩,⟨36,-96,36⟩,⟨126,84,6⟩⟩,
  ⟨⟨30,-60,90⟩,⟨36,-96,-36⟩,⟨126,84,-6⟩⟩,
  ⟨⟨30,60,-90⟩,⟨36,96,36⟩,⟨126,-84,6⟩⟩,
  ⟨⟨30,60,90⟩,⟨36,96,-36⟩,⟨126,-84,-6⟩⟩]

private def integral (a : V) (A : M) : Bool :=
  decide (A.u.dot a % 120 = 0) && decide (A.v.dot a % 120 = 0) &&
  decide (A.w.dot a % 120 = 0)

private def toOdd (a : V) (A : M) : Bool :=
  integral a A && decide ((A.w.quot 2).dot a % 120 = 60)

private def skipped (x : ℕ) : Bool := (x != 119 && x != 71)

private def fromA (i j k : ℕ) : Bool :=
  skipped ((7*i*i+7*j*j+k*k) % 120) ||
    fromDiagonal.any (integral ⟨i,j,k⟩)

private def fromB (i j k : ℕ) : Bool :=
  skipped ((21*i*i+35*j*j+15*k*k) % 120) || k%2 == 1 ||
    (k%12 == 0 && (i%12 == 2*j%12 || (i+2*j)%12 == 0)) ||
    fromEven.any (toOdd ⟨i,j,k⟩)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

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

/- The third coordinate can only be a square root of one of two
residues, with a factor of 15 in the second grid. Reuse those short
lists for each pair of initial coordinates. -/

private def candidates (c : ℕ) : List (List ℕ) :=
  (List.range 120).map fun v =>
    (List.range 61).filter fun k => !skipped ((v+c*k*k)%120)

private def options (c v : ℕ) := ((candidates c)[v]?).getD []

theorem permitted {c t k : ℕ} (h : k≤60) (e : skipped ((t+c*k*k)%120)=false) :
    k ∈ options c (t%120) := by
  have a : t%120<120 := Nat.mod_lt _ (by decide)
  have b : t%120 < (List.range 120).length := by simpa using a
  simp only [options,candidates,List.getElem?_map,List.getElem?_eq_getElem b,
    List.getElem_range,Option.map_some,Option.getD_some,List.mem_filter,List.mem_range]
  refine ⟨by omega,?_⟩
  rw [Nat.mod_add_mod,e];rfl

private def divisors : List ℕ := [0,1,2,3,4,5,6,8,10,12,15,20,24,30,40,60]

private def grid (a b c : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  every (fun i => divisors.all (fun j =>
    (options c ((a*i*i+b*j*j)%120)).all (f i j))) 61

theorem grid_get {a b c : ℕ} {f : ℕ → ℕ → ℕ → Bool} (h : grid a b c f=true) {i j k : ℕ}
    (hi : i ≤ 60) (hj : j ∈ divisors) (hk : k ≤ 60)
    (e : skipped ((a*i*i+b*j*j+c*k*k)%120)=false) : f i j k = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (every_get h i (by omega)) j hj) k (permitted hk e)

theorem gram_first : fromDiagonal.all (gramOK first) = true := by decide +kernel

theorem gram_even : fromEven.all (fun A => gramOK target A &&
    decide ((A.w.quot 2).scale 2 = A.w)) = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem gridA : grid 7 7 1 fromA = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem gridB : grid 21 35 15 fromB = true := by decide +kernel

end Nona

/-
Short signed representatives modulo 120

These lemmas apply to either of the weighted forms.
-/

namespace Nona

private def Signed (x y : ℤ) := x = y ∨ x = -y

theorem Signed.dvd {x y d : ℤ} (h : Signed x y) (e : d ∣ x) : d ∣ y := by
  rcases h with h|h <;> simpa [h] using e

theorem Signed.sq {x y : ℤ} (h : Signed x y) : x^2 = y^2 := by
  rcases h with h|h <;> simp [h]

theorem tiny (x : ℤ) : ∃ y : ℤ, ∃ i : ℕ,
    Signed y x ∧ i ≤ 60 ∧ y ≡ i [ZMOD 120] := by
  by_cases h : x%120 ≤ 60
  · exact ⟨x, (x%120).toNat, Or.inl rfl, by omega, by unfold Int.ModEq; omega⟩
  · exact ⟨-x, (-x%120).toNat, Or.inr rfl, by omega, by unfold Int.ModEq; omega⟩

private structure Short (t u : V) (i j k : ℕ) (s : ℤ) : Prop where
  sx : Signed u.x t.x
  sy : Signed u.y t.y
  sz : Signed u.z t.z
  li : i ≤ 60
  lj : j ∈ divisors
  lk : k ≤ 60
  sq : s^2%120=1 ∨ s^2%120=49
  ci : s*u.x ≡ i [ZMOD 120]
  cj : s*u.y ≡ j [ZMOD 120]
  ck : s*u.z ≡ k [ZMOD 120]

theorem tiny_mul (s x : ℤ) : ∃ y : ℤ, ∃ i : ℕ,
    Signed y x ∧ i ≤ 60 ∧ s*y ≡ i [ZMOD 120] := by
  obtain ⟨_,i,h,l,e⟩ := tiny (s*x)
  rcases h with r|r
  · rw [r] at e; exact ⟨x,i,Or.inl rfl,l,e⟩
  · rw [r,← mul_neg] at e; exact ⟨-x,i,Or.inr rfl,l,e⟩

set_option maxHeartbeats 5000000 in
theorem shorten (t : V) : ∃ u i j k s, Short t u i j k s := by
  have table : ∀ i : Fin 120, ∃ r : Fin 120,
      (r.val^2%120=1 ∨ r.val^2%120=49) ∧ (r.val*i.val)%120 ∈ divisors := by decide +kernel
  obtain ⟨r,h,g⟩ := table ⟨(t.y%120).toNat,by omega⟩
  let s : ℤ := r.val
  obtain ⟨x,i,a,b,c⟩ := tiny_mul s t.x
  obtain ⟨z,k,f,l,m⟩ := tiny_mul s t.z
  refine ⟨⟨x,t.y,z⟩,i,_,k,s,a,Or.inl rfl,f,b,g,l,?_,c,?_,m⟩
  · unfold s;exact_mod_cast h
  · change s*t.y ≡ (↑((r.val*(t.y%120).toNat)%120) : ℤ) [ZMOD 120]
    rw [Int.natCast_emod, Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
    unfold Int.ModEq s
    norm_num only [Nat.cast_ofNat]
    rw [Int.emod_emod,Int.mul_emod (r.val:ℤ) (t.y%120),Int.emod_emod,← Int.mul_emod]

variable {t u : V} {i j k : ℕ} {s : ℤ}

theorem inverse (a : s^2%120=1 ∨ s^2%120=49) : s^4 ≡ 1 [ZMOD 120] := by
  unfold Int.ModEq
  rw [show s^4=s^2*s^2 by ring,Int.mul_emod]
  rcases a with h|h <;> rw [h] <;> decide

theorem cancel_unit {x y : ℤ} (a : s^2%120=1 ∨ s^2%120=49)
    (e : s*x ≡ y [ZMOD 120]) : x ≡ s^3*y [ZMOD 120] := by
  have d := (inverse a).symm.mul_right x
  rw [one_mul,pow_succ,mul_assoc] at d
  exact d.trans (e.mul_left _)

theorem back {u v : ℤ} (a : s^2%120=1 ∨ s^2%120=49)
    (h : s*u ≡ v [ZMOD 120]) (w : v%120=0 ∨ v%120=60) :
    u%120=v%120 := by
  have odd : s^3%2=1 := by
    have o : s%2=1 := by
      by_contra! n
      have m : s^2%2=0 := by rw [sq,Int.mul_emod,show s%2=0 by omega];decide
      omega
    have w : s ≡ 1 [ZMOD 2] := o
    exact w.pow 3
  have e := cancel_unit a h
  unfold Int.ModEq at e
  rw [e,Int.mul_emod]
  rcases w with w|w <;> rw [w] <;> omega

theorem Short.prim (h : Short t u i j k s) (p : Indep t) : Indep u :=
  fun d a b c => p d (h.sx.dvd a) (h.sy.dvd b) (h.sz.dvd c)

theorem Short.eq (h : Short t u i j k s) (w : V) : eval w u = eval w t := by
  simp only [eval,h.sx.sq,h.sy.sq,h.sz.sq]

theorem Short.norm (h : Short t u i j k s) (w : V) :
    s^2*eval w u ≡ eval w ⟨i,j,k⟩ [ZMOD 120] := by
  have q := (((h.ci.pow 2).mul_left w.x).add ((h.cj.pow 2).mul_left w.y)).add ((h.ck.pow 2).mul_left w.z)
  refine Int.ModEq.trans ?_ q
  unfold Int.ModEq
  apply congrArg (fun z : ℤ => z%120)
  simp only [eval]
  ring

theorem Short.dot (h : Short t u i j k s) (r : V) :
    s*(r.dot u) ≡ r.dot ⟨i,j,k⟩ [ZMOD 120] := by
  have q := ((h.ci.mul_left r.x).add (h.cj.mul_left r.y)).add (h.ck.mul_left r.z)
  refine Int.ModEq.trans ?_ q
  unfold Int.ModEq
  apply congrArg (fun z : ℤ => z%120)
  simp only [V.dot]
  ring

theorem Short.natural {n : Input} {a b c : ℕ} (h : Short t u i j k s)
    (norm : eval ⟨a,b,c⟩ t = (n.a:ℤ)) :
    (a*i*i+b*j*j+c*k*k)%120 = 119 ∨ (a*i*i+b*j*j+c*k*k)%120 = 71 := by
  have e := h.norm ⟨a,b,c⟩
  rw [h.eq,norm] at e
  have f : eval ⟨a,b,c⟩ ⟨i,j,k⟩ = ((a*i*i+b*j*j+c*k*k:ℕ):ℤ) := by
    unfold eval
    push_cast
    ring
  rw [f] at e
  unfold Int.ModEq at e
  rw [Int.mul_emod] at e
  have a0 : (n.a:ℤ)%120=119 ∨ (n.a:ℤ)%120=71 := by have := n.res; omega
  rcases h.sq with v|v <;> rcases a0 with r|r <;> rw [v,r] at e <;> omega

theorem Short.out {A : M} (h : Short t u i j k s)
    (fa : A.u.dot ⟨i,j,k⟩ % 120 = 0)
    (fb : A.v.dot ⟨i,j,k⟩ % 120 = 0)
    (fc : A.w.dot ⟨i,j,k⟩ % 120 = 0) :
    ∃ v, A.ev u = V.scale v 120 := by
  refine ⟨(A.ev u).quot 120,?_⟩
  have a := (back h.sq (h.dot A.u) (Or.inl fa)).trans fa
  have b := (back h.sq (h.dot A.v) (Or.inl fb)).trans fb
  have c := (back h.sq (h.dot A.w) (Or.inl fc)).trans fc
  apply V.ext <;> simp only [M.ev,V.scale,V.quot] <;> omega

end Nona

/-
Applying the finite moves

All the matrices act with denominator 120. The even case tests half of
the last row, so the same input modulus controls the parity of the output.
-/

namespace Nona

theorem representation (n : Input) : ∃ t, Rep n t := by
  obtain ⟨a,ea,pa⟩ := diagonal n
  obtain ⟨u,i,j,k,s,h⟩ := shorten a
  have f := h.natural (n:=n) (a:=7) (b:=7) (c:=1) ea
  simp only [one_mul] at f
  have u : skipped ((7*i*i+7*j*j+k*k)%120)=false := by
    rcases f with f|f <;> rw [f] <;> decide
  have e := grid_get gridA h.li h.lj h.lk (by simpa using u)
  simp only [fromA,u,Bool.false_or,List.any_eq_true] at e
  obtain ⟨A,am,fo⟩ := e
  have g := List.all_eq_true.mp gram_first _ am
  simp only [integral,Bool.and_eq_true,decide_eq_true_eq] at fo
  obtain ⟨v,ev⟩ := h.out (A:=A) fo.1.1 fo.1.2 fo.2
  exact ⟨v,transfer g ((h.eq first).trans ea) (h.prim pa) ev⟩

private def OddLast (n : Input) : Prop := ∃ t : V, Rep n t ∧ t.z%2 = 1

theorem cancel_twelve {s x : ℤ} (a : s^2%120=1 ∨ s^2%120=49)
    (u : (s*x)%12=0) : x%12=0 := by
  have e := (inverse a).mul_right x
  unfold Int.ModEq at e
  have d : (12:ℤ) ∣ s^4*x := by
    rw [pow_succ,mul_assoc]
    exact dvd_mul_of_dvd_right (Int.dvd_iff_emod_eq_zero.mpr u) _
  omega

theorem even_case {n : Input} (fail : ¬ OddLast n) (t : V) (p : Rep n t) :
    t.z%12=0 ∧ ((t.x-2*t.y)%12=0 ∨ (t.x+2*t.y)%12=0) := by
  obtain ⟨u,i,j,k,s,h⟩ := shorten t
  have f := h.natural (n:=n) (a:=21) (b:=35) (c:=15) ((eval_target _).trans p.norm)
  have u0 : skipped ((21*i*i+35*j*j+15*k*k)%120)=false := by
    rcases f with f|f <;> rw [f] <;> decide
  have e := grid_get gridB h.li h.lj h.lk u0
  simp only [fromB,u0,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at e
  have ci := h.ci
  have cj := h.cj
  have ck := h.ck
  unfold Int.ModEq at ci cj ck
  rcases e with (hz|⟨hz,hij⟩)|⟨A,am,fo⟩
  · have a : u.z%2=1 := by
      by_contra! g
      have e : (s*u.z)%2=0 := by
        rw [Int.mul_emod,show u.z%2=0 by omega];simp
      omega
    exact (fail ⟨t,p,by rcases h.sz with r|r <;> omega⟩).elim
  · constructor
    · have a := cancel_twelve (x:=u.z) h.sq (by omega)
      rcases h.sz with r|r <;> omega
    · have a : (u.x-2*u.y)%12=0 ∨ (u.x+2*u.y)%12=0 := by
        rcases hij with w|w
        · left;apply cancel_twelve h.sq
          rw [mul_sub,mul_left_comm s 2];omega
        · right;apply cancel_twelve h.sq
          rw [mul_add,mul_left_comm s 2];omega
      rcases h.sx with hx|hx <;> rcases h.sy with hy|hy <;> omega
  · have g := List.all_eq_true.mp gram_even _ am
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [toOdd,integral,Bool.and_eq_true,decide_eq_true_eq] at fo
    obtain ⟨v,ev⟩ := h.out (A:=A) fo.1.1.1 fo.1.1.2 fo.1.2
    have norm : eval target u = (n.a:ℤ) := by
      rw [h.eq,eval_target,p.norm]
    have last : A.w.dot u = v.z*120 := congrArg V.z ev
    have dbl := congrArg (fun r => V.dot r u) g.2
    rw [dot_scale] at dbl
    have rem : (A.w.quot 2).dot u % 120 = 60 := (back h.sq (h.dot _) (Or.inr fo.2)).trans fo.2
    exact (fail ⟨v,transfer g.1 norm (h.prim p.prim) ev,by omega⟩).elim

end Nona

/-
Forcing an odd last coordinate

If every z were even, every represented triple would have z divisible
by 12 and, after choosing a sign, x ≡ 2y modulo 12. Apply the same
rotation with both choices of z sign. The difference of the new last
coordinates gains a factor of three at each step.
-/

namespace Nona

theorem Rep.change {n : Input} {t s : V} (p : Rep n t)
    (a : Signed s.x t.x) (b : Signed s.y t.y) (c : Signed s.z t.z) : Rep n s := by
  refine ⟨?_, fun d x y z => p.prim d (a.dvd x) (b.dvd y) (c.dvd z)⟩
  rw [← eval_target]
  simp only [eval,a.sq,b.sq,c.sq]
  exact (eval_target t).trans p.norm

private def stepThree : M := ⟨⟨70,100,50⟩,⟨60,0,-60⟩,⟨-70,140,-50⟩⟩

theorem step_three {n : Input} {x y z : ℤ} (p : Rep n ⟨x,y,z⟩)
    (h : (x-2*y)%12=0) (g : z%12=0) :
    ∃ s : V, Rep n s ∧ 12*s.z = -7*x+14*y-5*z := by
  let s : V := ⟨(7*x+10*y+5*z)/12,(6*x-6*z)/12,(-7*x+14*y-5*z)/12⟩
  refine ⟨s,rotate (A:=stepThree) (by decide) p ?_,?_⟩
  · apply V.ext <;> simp only [stepThree,M.ev,V.scale,V.dot,s] <;> omega
  · dsimp [s]; omega

theorem three_power {n : Input} (fail : ¬ OddLast n) (j : ℕ) :
    ∀ t : V, Rep n t → (3 : ℤ)^j ∣ t.z := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro t p
    have e := even_case fail t p
    obtain ⟨x,hx,sx⟩ : ∃ x : ℤ, (x-2*t.y)%12=0 ∧ Signed x t.x := by
      rcases e.2 with h|h
      · exact ⟨t.x,h,Or.inl rfl⟩
      · exact ⟨-t.x,by omega,Or.inr rfl⟩
    obtain ⟨u,hu,eu⟩ := step_three (z:=t.z)
      (p.change sx (Or.inl rfl) (Or.inl rfl)) hx e.1
    obtain ⟨v,hv,ev⟩ := step_three (z:= -t.z)
      (p.change sx (Or.inl rfl) (Or.inr rfl)) hx (by omega)
    have cp : IsCoprime (3:ℤ) 10 := ⟨-3,1,by norm_num⟩
    apply cp.pow_left.dvd_of_dvd_mul_left
    rw [show 10*t.z=12*(v.z-u.z) by omega]
    rw [pow_succ, mul_comm (12:ℤ)]
    exact mul_dvd_mul (dvd_sub (ih v hv) (ih u hu)) (by decide)

theorem oddLast (n : Input) : OddLast n := by
  obtain ⟨t,p⟩ := representation n
  by_contra fail
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (three_power fail t.z.natAbs t p)
    (by rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by decide))
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=(n.a:ℤ) :=
    (eval_target t).trans p.norm
  rw [hz] at norm
  have h : (7:ℤ) ∣ n.a := by rw [← norm]; norm_num; omega
  have := h.trans n.div
  omega

end Nona

/-
Forcing all coordinates odd

If z is odd, x and y have the same parity. In the even case both
binary rotations with denominator four are integral. Adding the two
possible first coordinates gains one power of two.
-/

namespace Nona

theorem odd_eight {x : ℤ} (h : x%2=1) : x^2%8=1 := by
  have hl : 0 ≤ x%8 := by omega
  have hu : x%8 < 8 := by omega
  rw [sq, Int.mul_emod]
  interval_cases r : (x%8) <;> omega

theorem even_eight {x : ℤ} (h : x%2=0) : x^2%8=2*(x%4) := by
  have hl : 0 ≤ x%8 := by omega
  have hu : x%8 < 8 := by omega
  rw [sq, Int.mul_emod]
  interval_cases r : (x%8) <;> omega

private def OddRep (n : Input) := ∃ t : V, Rep n t ∧ t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=1

theorem parity {n : Input} (fail : ¬ OddRep n) {t : V} (p : Rep n t) (z : t.z%2=1) :
    t.x%2=0 ∧ t.y%2=0 ∧ t.x%4=t.y%4 := by
  have congr := n.small
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=(n.a:ℤ) :=
    (eval_target t).trans p.norm
  have hx := square_four t.x
  have hy := square_four t.y
  have hz := odd_eight z
  have x : t.x%2=0 := by
    by_contra h
    exact fail ⟨t,p,by omega,by omega,z⟩
  have y : t.y%2=0 := by omega
  have a := even_eight x
  have b := even_eight y
  exact ⟨x,y,by omega⟩

private def stepTwo : M := ⟨⟨30,150,0⟩,⟨90,-30,0⟩,⟨0,0,120⟩⟩

theorem step_two {n : Input} (fail : ¬ OddRep n) {x y z : ℤ}
    (p : Rep n ⟨x,y,z⟩) (odd : z%2=1) :
    ∃ s : V, Rep n s ∧ s.z%2=1 ∧ 4*s.x = x+5*y := by
  obtain ⟨a,b,c⟩ := parity fail p odd
  change x%2=0 at a
  change y%2=0 at b
  change x%4=y%4 at c
  let s : V := ⟨(x+5*y)/4,(3*x-y)/4,z⟩
  refine ⟨s,rotate (A:=stepTwo) (by decide) p ?_,odd,?_⟩
  · apply V.ext <;> simp only [stepTwo,M.ev,V.scale,V.dot,s] <;> omega
  · dsimp [s]; omega

theorem two_power {n : Input} (fail : ¬ OddRep n) (j : ℕ) :
    ∀ t : V, Rep n t → t.z%2=1 → (2 : ℤ)^j ∣ t.x := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro t p odd
    obtain ⟨u,hu,ou,eu⟩ := step_two fail (x:=t.x) (y:=t.y) (z:=t.z) p odd
    obtain ⟨v,hv,ov,ev⟩ := step_two fail (x:=t.x) (y:= -t.y) (z:=t.z)
      (p.change (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)) odd
    rw [show t.x = (u.x+v.x)*2 by omega,pow_succ]
    exact mul_dvd_mul (dvd_add (ih u hu ou) (ih v hv ov)) (dvd_refl _)

theorem odd_rep (n : Input) : OddRep n := by
  obtain ⟨t,p,odd⟩ := oddLast n
  by_contra fail
  have hx := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (two_power fail t.x.natAbs t p odd)
    (by rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  have congr := n.small
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=(n.a:ℤ) :=
    (eval_target t).trans p.norm
  rw [hx] at norm
  norm_num at norm
  omega

theorem seed (n : Input) :
    ∃ x y z : ℤ, 21*x^2+35*y^2+15*z^2=(n.a:ℤ) ∧
      Int.gcd x (Int.gcd y z) = 1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨t,p,a,b,c⟩ := odd_rep n
  exact ⟨t.x,t.y,t.z,(eval_target t).trans p.norm, primitive_abs.mp p.prim,a,b,c⟩

end Nona

/-
A finite sign argument for square factors

Every tested transformation maps the ternary norm of the seed to the
desired scaled norm. In a counterexample, at least one of two indicated
rows has strictly positive dot product with the seed at each matrix.
Each leaf in the binary certificate is a nonzero nonnegative linear
combination of those rows equal to zero. All checks are over integers.

The sign-tree argument is adapted from research/sporadic/Signs.lean.
-/

namespace Lifts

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

private def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

private def V.zero : V := ⟨0,0,0⟩

private def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

private def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
private def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
private def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

private def combine (w : ℕ) : List V → ℕ → V
  | [], _ => V.zero
  | h::t, a => (h.scale (a%(2^w) : ℕ)).add (combine w t (a >>> w))

private def choosePair (pairs : List M) (path : List V) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, data =>
    if data%32 = 0 then
      let w := (data >>> 5)%64+1
      let a := data >>> 11
      if path.length > 0 ∧ a%(2^w) > 0 ∧ combine w path a = V.zero then
        some (a >>> (w*path.length))
      else none
    else
      match pairs[data%32-1]? with
      | none => none
      | some B =>
        match choosePair pairs (B.v::path) f (data >>> 5) with
        | none => none
        | some next => choosePair pairs (B.w::path) f next

private def Negative (t : V) (P : List V) : Prop := ∀ u ∈ P, u.dot t < 0

theorem nonpos (t : V) (w : ℕ) {P : List V} (h : Negative t P) (a : ℕ) :
    (combine w P a).dot t ≤ 0 := by
  induction P generalizing a with
  | nil => simp [combine,V.zero,V.dot]
  | cons b P ih =>
    have e : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [combine, dot_add, dot_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega)
      (h b (by simp)).le) (ih e _)

theorem no_zero {t : V} {w a : ℕ} {P : List V} (h : Negative t P)
    (e : P.length > 0 ∧ a % 2^w > 0 ∧ combine w P a = V.zero) : False := by
  cases P with
  | nil => simp at e
  | cons r P =>
    have g : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have neg : (combine w (r::P) a).dot t < 0 := by
      rw [combine,dot_add,dot_scale]
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (by have := e.2.1; omega) (h r (by simp))) (nonpos t w g _)
    rw [e.2.2] at neg
    simp [V.zero,V.dot] at neg

theorem impossible_tree {P : List M} {t : V}
    (h : ∀ B ∈ P, B.v.dot t < 0 ∨ B.w.dot t < 0)
    {f : ℕ} {L : List V} {data output : ℕ}
    (e : choosePair P L f data = some output) (k : Negative t L) : False := by
  induction f generalizing L data output with
  | zero => simp [choosePair] at e
  | succ f ih =>
    rw [choosePair] at e
    split at e
    · dsimp only at e
      split at e
      · exact no_zero k (by assumption)
      · contradiction
    · split at e
      · contradiction
      · rename_i B hB
        split at e
        · contradiction
        · rename_i tail left
          rcases h B (List.mem_of_getElem? hB) with r|r
          · apply ih left
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s
          · apply ih e
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s

private def PairAt (t : V) (A : M) : Prop := 0<A.v.dot t ∨ 0<A.w.dot t

theorem rejects {P : List M} {t : V} (h : ∀ B ∈ P, PairAt t B)
    {data : ℕ} (e : choosePair P [] 32 data = some 0) : False := by
  apply impossible_tree (t:=t.scale (-1)) _ e (by simp [Negative])
  intro A ha
  rw [dot_right,dot_right]
  have u := h _ ha
  unfold PairAt at u
  omega

private def digit (a : ℕ) : ℤ := ↑(a%4096 : ℕ) - 2048

private def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 12), digit (a >>> 24)⟩

private def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 36), readV (a >>> 72)⟩

theorem dot_dvd {d : ℤ} (u : V) {v : V} (x : d ∣ v.x) (y : d ∣ v.y) (z : d ∣ v.z) :
    d ∣ u.dot v := dvd_add
  (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _)) (dvd_mul_of_dvd_right z _)

theorem all_get {α : Type} {L : List α} {f : α → Bool} (h : L.all f=true)
    {a : α} (ha : a ∈ L) : f a=true := List.all_eq_true.mp h a ha

end Lifts

/-
Three-square representations in the progression 3 modulo 8

The Legendre arguments are adapted under Apache-2.0 from
the sources credited below and research/natural/Reduction.lean.
The present progression is 3 modulo 8.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166). Only the three-square theorem is needed here.

namespace Lifts.Legendre

open MeasureTheory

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

end Lifts.Legendre

/- Integer vector calculations for three squares. -/
namespace TwiceSeven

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

end TwiceSeven

/-
A primitive integral point on every sphere of norm 12n+2.
Lift a squarefree norm by conjugation with prime-norm quaternions.
Choosing the sign of a unit coordinate keeps the point primitive.
-/
namespace TwiceSeven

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

theorem primitive_sphere (n : ℕ) : ∃ t, Primitive t ∧ norm t=200*(n:ℤ)+115 := by
  obtain ⟨m,s,e,sf⟩ := Nat.sq_mul_squarefree (200*n+115)
  have hs : s%2=1 := by
    by_contra h
    obtain ⟨t, rfl⟩ : ∃ t, s=2*t := ⟨s/2,by omega⟩
    have : 4*(t^2*m)=200*n+115 := by rw [←e];ring
    omega
  have hm : m%8=3 := by
    have g : s^2%8=1 := by
      rw [Nat.pow_mod]
      rcases (show s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 by omega) with h|h|h|h <;> rw [h]
    have k := Nat.mul_mod (s^2) m 8
    rw [e,g] at k
    omega
  obtain ⟨x,y,z,h⟩ := Lifts.Legendre.three_squares_squarefree m sf (by omega)
  let v : V := ⟨x,y,z⟩
  have hv : norm v=m := by rw [sqs];dsimp [v];exact_mod_cast h
  obtain ⟨t,pt,et⟩ := lift_all (of_sf hv sf) s hs
  refine ⟨t,pt,?_⟩
  rw [et,hv]
  exact_mod_cast e

end TwiceSeven

/-
A primitive odd representation by x² + y² + 5z²

Take a primitive representation of 5(40n+23) as three squares. Exactly
one of the three entries is 0 modulo 5. Divide that coordinate by 5
and divide the Gaussian integer corresponding to the other two by a
prime above 5.
-/

namespace TwiceSeven

private def Q (u : V) := u.x^2 + u.y^2 + 5*u.z^2

private structure Rep (n : ℕ) (t : V) : Prop where
  eq : Q t = 40*(n:ℤ)+23
  prim : Primitive t

theorem divide {u v w : ℤ} {n : ℕ} (prim : Primitive ⟨u,v,w⟩)
    (h : u^2+v^2+w^2=200*(n:ℤ)+115) (hw : (w:ZMod 5)=0) :
    ∃ t, Rep n t := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  norm_num at hz
  have f := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,hw,
    show (200:ZMod 5)=0 by decide,show (115:ZMod 5)=0 by decide,
    zero_mul,add_zero,zero_pow (by decide : 2≠0)] at f
  have test : ∀ a b : ZMod 5, a^2+b^2=0 → a+2*b=0 ∨ a-2*b=0 := by decide +kernel
  obtain ⟨r,er⟩ := prim
  change r.x*u+r.y*v+r.z*w=1 at er
  obtain ⟨t,s,ht,e,hts⟩ : ∃ t s : ℤ,
      t^2=v^2 ∧ 5 ∣ u+2*t ∧ s*t=r.y*v := by
    rcases test _ _ f with h|h
    · refine ⟨v,r.y,rfl,?_,rfl⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h
    · refine ⟨-v,-r.y,neg_sq _,?_,by ring⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [mul_neg,←sub_eq_add_neg]
      exact h
  obtain ⟨x,hx⟩ := e
  let y := t-2*x
  have ux : u=x-2*y := by dsimp [y]; omega
  have ty : t=2*x+y := by dsimp [y]; omega
  refine ⟨⟨x,y,z⟩,?_,⟨⟨r.x+2*s,s-2*r.x,5*r.z⟩,?_⟩⟩
  · change x^2+y^2+5*z^2=40*(n:ℤ)+23
    rw [←ht,ty,ux,hz] at h
    linarith
  · change (r.x+2*s)*x+(s-2*r.x)*y+5*r.z*z=1
    rw [←hts,ty,ux,hz] at er
    linear_combination er

theorem representation (n : ℕ) : ∃ t, Rep n t := by
  obtain ⟨t,p,e⟩ := primitive_sphere n
  rw [sqs] at e
  have f := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (200:ZMod 5)=0 by decide,show (115:ZMod 5)=0 by decide,zero_mul,zero_add] at f
  have test : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 ∨ b=0 ∨ c=0 := by decide +kernel
  rcases test _ _ _ f with h|h|h
  · apply divide (u:=t.y) (v:=t.z) (w:=t.x) _ (by linarith) h
    obtain ⟨r,er⟩ := p
    refine ⟨⟨r.y,r.z,r.x⟩,?_⟩
    simp only [V.dot] at er ⊢
    linarith
  · apply divide (u:=t.x) (v:=t.z) (w:=t.y) _ (by linarith) h
    obtain ⟨r,er⟩ := p
    refine ⟨⟨r.x,r.z,r.y⟩,?_⟩
    simp only [V.dot] at er ⊢
    linarith
  · exact divide (u:=t.x) (v:=t.y) (w:=t.z) p e h

theorem Rep.residues {n : ℕ} {t : V} (h : Rep n t) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%10=3 ∨ t.y%10=7) ∧ t.z%2=1 := by
  have e := h.eq
  unfold Q at e
  have f := congrArg (Int.castRingHom (ZMod 8)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 8)=0 by decide,zero_mul,zero_add] at f
  have g := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at g
  have t8 : ∀ a b c : ZMod 8, a^2+b^2+5*c^2=23 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide +kernel
  have t5 : ∀ a b : ZMod 5, a^2+b^2=23 →
      (a.val=2 ∨ a.val=3) ∧ (b.val=2 ∨ b.val=3) := by decide +kernel
  obtain ⟨ax,ay,az⟩ := t8 _ _ _ f
  obtain ⟨bx,by'⟩ := t5 _ _ g
  have := ZMod.val_intCast t.x (n:=8)
  have := ZMod.val_intCast t.y (n:=8)
  have := ZMod.val_intCast t.z (n:=8)
  have := ZMod.val_intCast t.x (n:=5)
  have := ZMod.val_intCast t.y (n:=5)
  omega

end TwiceSeven

/-
Primitive points on K = x² + xy + 9y² + 70z²

From my earlier squarefree argument in research/heptagonal/Squarefree.lean.
The rounding lemma, square-root lemma and reduction of the leading
minors adapt work by @northwind-forge in PR 210530. This part works for
all odd norms coprime to 35 that are squares modulo 35.
-/

namespace Lifts.Hep

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

open scoped NumberTheorySymbols
open ZMod

-- The following square-root lemma is from @northwind-forge's PR 210530.
/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

theorem residue {m : ℕ} (ho : Odd m) (hc : m.Coprime 35) :
    ∃ r R : ℕ, Odd r ∧ R%8=3 ∧ 35*r+2=R*m := by
  have H : ∀ k : Fin 35, k.val.Coprime 35 → ∃ a : Fin 35, ((8*a.val+3)*k.val)%35=2 :=
    by decide +kernel
  have hc' : (m%35).Coprime 35 := by
    rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec,Nat.gcd_comm];exact hc
  obtain ⟨a,ha⟩ := H ⟨m%35,by omega⟩ hc'
  let R := 8*a.val+3
  have he : R*m%35=2 := by
    rw [← Nat.mul_mod_mod]
    exact ha
  let r := R*m/35
  have h : 35*r+2=R*m := by unfold r;omega
  have hodd := Nat.odd_iff.mp (Odd.mul (show Odd R from Nat.odd_iff.mpr (by unfold R;omega)) ho)
  exact ⟨r,R,Nat.odd_iff.mpr (by omega),by unfold R;omega,h⟩

theorem sign {m D p u : ℕ} (hD : D%8=3) (hp : Odd p) (he : 35*p+2=D*m)
    (hu : m ≡ u^2 [MOD 35]) : J(-(D:ℤ) | p)=1 := by
  have hD4 : D%4=3 := by omega
  have ho : Odd D := Nat.odd_iff.mpr (by omega)
  have h₁ : J((D:ℤ)*((u:ℤ)*u) | 35) = -1 := by
    have h : D*(u*u) ≡ 2 [MOD 35] := by
      rw [←sq]
      apply (hu.symm.mul_left D).trans
      rw [←he]
      unfold Nat.ModEq;omega
    have h' : J((D:ℤ)*((u:ℤ)*u) | 35) = J(2 | 35) := by
      apply jacobiSym.mod_left'
      exact_mod_cast h
    rw [h']
    norm_num
  rw [jacobiSym.mul_left,jacobiSym.mul_left] at h₁
  have j : J((D:ℤ) | 35)= -1 := by
    have hx : J((u:ℤ) | 35)≠0 := by intro e;rw [e] at h₁;omega
    have hg : (u:ℤ).gcd (35:ℕ) = 1 := by
      by_contra h
      exact hx (jacobiSym.eq_zero_iff.mpr ⟨by decide,h⟩)
    rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> rw [h] at h₁ <;> simpa using h₁
  have j' : J(((35:ℕ):ℤ) | D)=1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide) hD4,j]
    norm_num
  have j₂ : J(-2 | D)=1 := by
    rw [jacobiSym.at_neg_two ho,χ₈'_nat_eq_if_mod_eight]
    simp [hD,show D%2≠0 by omega]
  have j₃ : J(((35:ℕ):ℤ)*p | D)=J(-2 | D) := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    have hh : (35:ℤ)*p+2=D*(m:ℤ) := by exact_mod_cast he
    exact ⟨-(m:ℤ),by push_cast;linear_combination -hh⟩
  rw [jacobiSym.mul_left,j',one_mul,j₂] at j₃
  have : p%4=1 ∨ p%4=3 := by rw [Nat.odd_iff] at hp;omega
  rw [jacobiSym.neg _ hp]
  rcases this with h|h
  · rw [χ₄_nat_one_mod_four h,one_mul,←jacobiSym.quadratic_reciprocity_one_mod_four h ho,j₃]
  · rw [χ₄_nat_three_mod_four h,jacobiSym.quadratic_reciprocity_three_mod_four hD4 h,j₃]
    norm_num

theorem auxiliary {m u : ℕ} (ho : Odd m) (hc : m.Coprime 35) (hu : m ≡ u^2 [MOD 35]) :
    ∃ D p t s : ℤ, 0<D ∧ 0<p ∧ 35*p+2=D*m ∧ t^2+D=4*p*s := by
  obtain ⟨r,R,hr,hR,he⟩ := residue ho hc
  have hm : r.Coprime m := by
    apply Nat.coprime_of_dvd'
    intro q hq hqr hqm
    have hq₂ : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqr 35)).mp
      (he.symm ▸ dvd_mul_of_dvd_right hqm R)
    exact (Nat.coprime_two_left.mpr ho).gcd_eq_one ▸ Nat.dvd_gcd hq₂ hqm
  have hr' : r.Coprime (8*m) := by
    have hw : r.Coprime (2^3) := (Nat.coprime_two_right.mpr hr).pow_right 3
    exact hw.mul_right hm
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r
    (q:=8*m) (by have := ho.pos;omega) hr'
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hp.le).mp hmod.symm
  let D := R+280*j
  have hD : D%8=3 := by unfold D;omega
  have h : 35*p+2=D*m := by
    have h' : p=8*m*j+r := by omega
    unfold D;rw [h'];linear_combination he
  have hpo : Odd p := Nat.odd_iff.mpr (by
    have : p=8*m*j+r := by omega
    rw [this,show 8*m*j=8*(m*j) by ring,Nat.add_mod]
    rw [Nat.odd_iff.mp hr];omega)
  obtain ⟨u,v,huv⟩ := sqrt_of_jac D p hpr (sign hD hpo h hu)
  obtain ⟨t,w,ht,hw⟩ : ∃ t w : ℤ, Odd t ∧ t^2+D=p*w := by
    by_cases he' : Odd u
    · exact ⟨u,v,he',huv⟩
    exact ⟨u+p,v+2*u+p,Int.odd_iff.mpr (by rw [Int.odd_iff] at he';rw [Nat.odd_iff] at hpo;omega),
      by linear_combination huv⟩
  have hv : (4:ℤ) ∣ (p:ℤ)*w := by
    rw [←hw]
    obtain ⟨b,hb⟩ := ht
    rw [hb,show (2*b+1)^2=4*(b^2+b)+1 by ring]
    omega
  have hp' : IsCoprime (4:ℤ) (p:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    exact (Nat.coprime_two_left.mpr hpo).pow_left 2
  obtain ⟨s,hs⟩ := hp'.dvd_of_dvd_mul_left hv
  exact ⟨D,p,t,s,by omega,by omega,by exact_mod_cast h,by rw [hw,hs];ring⟩

/- The reduced even Gram matrix has a single possible shape up to a sign. -/

theorem shortRange {a T : ℤ} (ha : 0<a) (hT : 0<T)
    (h₁ : 3*a^2≤4*T) (h₂ : 3*T^2≤4*a*4900) : a≤22 ∧ T≤380 := by
  have h₃ : 27*a^4 ≤ 64*a*4900 := by
    nlinarith only [h₂, mul_self_le_mul_self (by positivity) h₁]
  have h₄ : 27*a^3≤64*4900 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [h₃]
  have ha' : a≤22 := by
    by_contra! h
    have : (23:ℤ)^3 ≤ a^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    omega
  exact ⟨ha',by nlinarith⟩

theorem leading {a : ℤ} (ha : 0<a) (hb : a≤22) (hs : ∃ r : ℤ, a ≡ 2*r^2 [ZMOD 70]) :
    a=2 ∨ a=8 ∨ a=18 ∨ a=22 := by
  obtain ⟨r,hr⟩ := hs
  have table : ∀ k : Fin 70, let v := 2*(k.val:ℤ)^2%70
    0<v → v≤22 → v=2 ∨ v=8 ∨ v=18 ∨ v=22 := by decide +kernel
  have h : r ≡ r%70 [ZMOD 70] := by simp [Int.ModEq]
  have ht := table ⟨(r%70).toNat,by omega⟩
  dsimp only at ht
  rw [Int.toNat_of_nonneg (by omega)] at ht
  have he := (hr.trans ((Int.ModEq.refl _).mul (h.pow 2))).eq
  rw [Int.emod_eq_of_lt ha.le (by omega)] at he
  rw [←he] at ht
  exact ht ha hb

/- Divide the first two principal minors and the mixed minor by 35.
The determinant identity is then tu = 4a + h². -/
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem terminal {a b c d e f : ℤ}
    (ha : 0<a) (hT : 0<a*b-f^2)
    (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
    (ha₀ : ∃ r : ℤ, a ≡ 2*r^2 [ZMOD 70]) (hb : b%2=0) (hc : c%2=0)
    (hT' : 35 ∣ a*b-f^2) (hU' : 35 ∣ a*c-e^2) (hH' : 35 ∣ a*d-e*f)
    (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*4900)
    (hH : -(a*b-f^2)≤2*(a*d-e*f) ∧ 2*(a*d-e*f)≤a*b-f^2)
    (hf : -a≤2*f ∧ 2*f≤a) (he : -a≤2*e ∧ 2*e≤a) :
    a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by
  have table : ∀ ai : Fin 23, let a := (ai.val:ℤ)
    (a=2 ∨ a=8 ∨ a=18 ∨ a=22) →
    ∀ ti : Fin 11, let t := (ti.val:ℤ)
    0<t ∧ 3*a^2≤140*t ∧ 3*t^2≤16*a →
    ∀ hi : Fin 11, let h := (hi.val:ℤ)-5
    (-t≤2*h ∧ 2*h≤t) ∧ (4*a+h^2)%t=0 →
    ∀ fi : Fin 23, let f := (fi.val:ℤ)-11
    let v := 35*t+f^2
    (-a≤2*f ∧ 2*f≤a) ∧ v%a=0 ∧ v/a%2=0 →
    ∀ ei : Fin 23, let e := (ei.val:ℤ)-11
    let w := 35*((4*a+h^2)/t)+e^2
    let j := 35*h+e*f
    (-a≤2*e ∧ 2*e≤a) ∧ w%a=0 ∧ w/a%2=0 ∧ j%a=0 →
    a=2 ∧ v/a=18 ∧ w/a=140 ∧ j/a=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by decide +kernel
  obtain ⟨ha',hTop⟩ := shortRange ha hT h₁ h₂
  obtain ⟨t,ht⟩ := hT'
  obtain ⟨u,hu⟩ := hU'
  obtain ⟨h,hh⟩ := hH'
  rw [ht] at hT h₁ h₂ hTop
  rw [ht,hh] at hH
  have hi : 4*a+h^2=t*u := by
    have hI : a*4900+(a*d-e*f)^2=(a*b-f^2)*(a*c-e^2) := by linear_combination -a*hd
    rw [ht,hu,hh] at hI
    apply mul_left_cancel₀ (show (1225:ℤ)≠0 by decide)
    linear_combination hI
  have h₂' : 3*t^2≤16*a := by linarith
  have hw := table ⟨a.toNat,by omega⟩
  dsimp only at hw
  rw [Int.toNat_of_nonneg ha.le] at hw
  have hw := hw (leading ha ha' ha₀) ⟨t.toNat,by omega⟩
  dsimp only at hw
  rw [Int.toNat_of_nonneg (by omega)] at hw
  have hw := hw ⟨by omega,by omega,h₂'⟩ ⟨(h+5).toNat,by omega⟩
  dsimp only at hw
  rw [show ((h+5).toNat:ℤ)-5=h by omega,hi,Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ (by omega : t≠0)] at hw
  have hw := hw ⟨by omega,rfl⟩ ⟨(f+11).toNat,by omega⟩
  dsimp only at hw
  rw [show ((f+11).toNat:ℤ)-11=f by omega,show 35*t+f^2=a*b by omega,
    Int.mul_emod_right,Int.mul_ediv_cancel_left _ ha.ne'] at hw
  have hw := hw ⟨hf,rfl,hb⟩ ⟨(e+11).toNat,by omega⟩
  dsimp only at hw
  rw [show ((e+11).toNat:ℤ)-11=e by omega,show 35*u+e^2=a*c by omega,
    show 35*h+e*f=a*d by omega,Int.mul_emod_right,Int.mul_emod_right,
    Int.mul_ediv_cancel_left _ ha.ne',Int.mul_ediv_cancel_left _ ha.ne'] at hw
  exact hw ⟨he,rfl,hc,rfl⟩

/- Producing the initial point by reducing an auxiliary lattice. -/

/- A primitive point on K whenever m is odd and a unit square modulo 35.

The Gram matrix of the auxiliary lattice is

    [ 70p  35t    0 ]
    [ 35t  70s   35 ]
    [   0   35   2m ].

Its determinant is 4900. The value of the quadratic form modulo 70 and
the content of the adjoint are preserved through all the basis changes.
The descent on leading minors is adapted from @northwind-forge's
determinant-one descent in PR 210530. -/
set_option maxHeartbeats 5000000 in
theorem seed {m u : ℕ} (ho : Odd m) (hc : m.Coprime 35) (hu : m ≡ u^2 [MOD 35]) :
    ∃ x y z : ℤ, x^2+x*y+9*y^2+70*z^2=m ∧ ∃ r s t : ℤ, r*x+s*y+t*z=1 := by
  /- Six entries of an integral symmetric Gram matrix in traditional order. -/
  let form (a b c d e f x y z : ℤ) :=
    a*x^2+b*y^2+c*z^2+2*d*y*z+2*e*x*z+2*f*x*y

  let dual (a b c d e f : ℤ) :=
    form (b*c-d^2) (a*c-e^2) (a*b-f^2) (e*f-a*d) (d*f-b*e) (d*e-c*f)

  let primitive (x y z : ℤ) : Prop := ∃ r s t : ℤ, r*x+s*y+t*z=1
  let Prepared (M : ℤ) : Prop :=
    ∃ x y z : ℤ, 2*(x^2+x*y+9*y^2+70*z^2)=M ∧ primitive x y z
  let Local (a b c d e f : ℤ) : Prop :=
    (∀ x y z, ∃ r : ℤ, form a b c d e f x y z ≡ 2*r^2 [ZMOD 70]) ∧
    (∀ x y z, 35 ∣ dual a b c d e f x y z)
  have finish {a b c d e f : ℤ}
      (ha : 0<a) (ht : 0<a*b-f^2) (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
      (hl : Local a b c d e f) (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*4900)
      (hH : -(a*b-f^2)≤2*(a*d-e*f) ∧ 2*(a*d-e*f)≤a*b-f^2)
      (hf : -a≤2*f ∧ 2*f≤a) (he : -a≤2*e ∧ 2*e≤a) :
      a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1) := by
    have even {w : ℤ} (hw : ∃ r : ℤ, w ≡ 2*r^2 [ZMOD 70]) : w%2=0 := by
      obtain ⟨r,h⟩ := hw
      rw [Int.modEq_iff_dvd] at h
      omega
    have t : 35 ∣ a*b-f^2 := by simpa [dual,form] using hl.2 0 0 1
    have u : 35 ∣ a*c-e^2 := by simpa [dual,form] using hl.2 0 1 0
    have v : 35 ∣ (a*c-e^2)+(a*b-f^2)+2*(e*f-a*d) := by
      simpa [dual,form] using hl.2 0 1 1
    exact terminal ha ht hd (by simpa [form] using hl.1 1 0 0)
      (even (by simpa [form] using hl.1 0 1 0))
      (even (by simpa [form] using hl.1 0 0 1)) t u (by omega) h₁ h₂ hH hf he
  have fromShape {a b c d e f : ℤ}
      (h : a=2 ∧ b=18 ∧ c=140 ∧ d=0 ∧ e=0 ∧ (f=1 ∨ f= -1))
      (x y z : ℤ) (hp : primitive x y z) : Prepared (form a b c d e f x y z) := by
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl|rfl⟩
    · exact ⟨x,y,z,by unfold form;ring,hp⟩
    obtain ⟨r,s,t,he⟩ := hp
    exact ⟨x,-y,z,by unfold form;ring,r,-s,t,by simpa using he⟩

  /- Reduce H, then f and e, using upper triangular changes of basis.
  The leading minors are fixed and both local conditions are retained. -/
  have normalize {a b c d e f : ℤ}
      (ha : 0<a)
      (hT : 0<a*b-f^2)
      (hd : a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900)
      (hl : Local a b c d e f)
      (h₁ : 3*a^2≤4*(a*b-f^2)) (h₂ : 3*(a*b-f^2)^2≤4*a*(4900))
      (x y z : ℤ) (hprim : primitive x y z) : Prepared (form a b c d e f x y z) := by
    obtain ⟨j,hj⟩ := round_ex (a*d-e*f) (a*b-f^2) hT
    obtain ⟨i,hi⟩ := round_ex f a ha
    obtain ⟨l,hl'⟩ := round_ex (e+j*f) a ha
    let b' := b+2*i*f+i^2*a
    let c' := c+2*j*d+j^2*b+2*l*(e+j*f)+l^2*a
    let d' := d+j*b+l*f+i*(e+j*f+l*a)
    let e' := e+j*f+l*a
    let f' := f+i*a
    have t : a*b'-f'^2=a*b-f^2 := by unfold b' f';ring
    have u : a*d'-e'*f'=a*d-e*f+j*(a*b-f^2) := by unfold d' e' f';ring
    have base (r s t : ℤ) : form a b' c' d' e' f' r s t =
        form a b c d e f (r+i*s+l*t) (s+j*t) t := by
      unfold b' c' d' e' f' form
      ring
    have newLocal : Local a b' c' d' e' f' := by
      constructor
      · intro r s t
        rw [base]
        apply hl.1
      · intro r s t
        have dualBase : dual a b' c' d' e' f' r s t =
            dual a b c d e f r (s-i*r) (t-j*(s-i*r)-l*r) := by
          unfold b' c' d' e' f' dual form
          ring
        rw [dualBase]
        apply hl.2
    have key := finish ha (by rw [t];exact hT : 0<a*b'-f'^2)
      (by unfold b' c' d' e' f';linear_combination hd) newLocal
      (by rwa [t]) (by rwa [t]) (by rwa [t,u]) hi hl'
    obtain ⟨r,s,t,hprim⟩ := hprim
    have key := fromShape key (x-i*(y-j*z)-l*z) (y-j*z) z
      ⟨r,s+i*r,t+j*s+l*r,by linear_combination hprim⟩
    rwa [base,show x-i*(y-j*z)-l*z+i*(y-j*z)+l*z=x by ring,sub_add_cancel] at key

  have shorter {a T u r : ℤ} (ha : 0<a) (hT : 0<T)
      (h : 4*T<3*a^2) (hr : -a≤2*r ∧ 2*r≤a)
      (hu : a*u=T+r^2) : 0<u ∧ u<a := by
    have : 4*r^2≤a^2 := by nlinarith [hr.1,hr.2]
    constructor
    · apply (mul_pos_iff_of_pos_left ha).mp
      nlinarith [sq_nonneg r]
    · apply lt_of_mul_lt_mul_left _ ha.le
      nlinarith

  /- The descent measure is the sum of the first two leading minors.
  The two swaps act on the adjoint by their inverse transposes. -/
  have descent
      (hp : (0:ℤ)<4900) :
      ∀ n : ℕ, ∀ a b c d e f : ℤ, 0<a → 0<a*b-f^2 →
      a*b*c+2*d*e*f-a*d^2-b*e^2-c*f^2=4900 →
      Local a b c d e f →
      (a+(a*b-f^2)).toNat≤n →
      ∀ x y z, primitive x y z → Prepared (form a b c d e f x y z) := by
    intro n
    induction n with
    | zero => intro a b c d e f ha ht _ _ hn;omega
    | succ n ih =>
      intro a b c d e f ha ht hd hl hn x y z hprim
      obtain ⟨r,s,t₀,hr⟩ := hprim
      by_cases h₁ : 4*(a*b-f^2)<3*a^2
      · obtain ⟨i,hi⟩ := round_ex f a ha
        let a' := b+2*i*f+i^2*a
        have t : a'*a-(f+i*a)^2=a*b-f^2 := by unfold a';ring
        obtain ⟨ha',hlt⟩ := shorter (u:=a') ha ht h₁ hi (by unfold a';ring)
        have hl' : Local a' a c e (d+i*e) (f+i*a) := by
          constructor
          · intro r s t
            have he : form a' a c e (d+i*e) (f+i*a) r s t =
                form a b c d e f (i*r+s) r t := by unfold a' form;ring
            rw [he]
            apply hl.1
          · intro r s t
            have he : dual a' a c e (d+i*e) (f+i*a) r s t =
                dual a b c d e f s (r-i*s) t := by unfold a' dual form;ring
            rw [he]
            apply hl.2
        have key := ih a' a c e (d+i*e) (f+i*a) ha' (by rwa [t])
          (by unfold a';linear_combination hd) hl' (by rw [t];omega) y (x-i*y) z
          ⟨s+i*r,r,t₀,by linear_combination hr⟩
        rwa [show form a' a c e (d+i*e) (f+i*a) y (x-i*y) z =
          form a b c d e f x y z by unfold a' form;ring] at key
      by_cases h₂ : 4*a*(4900)<3*(a*b-f^2)^2
      · obtain ⟨j,hj⟩ := round_ex (a*d-e*f) (a*b-f^2) ht
        let b' := c+2*j*d+j^2*b
        obtain ⟨ht',hlt⟩ := shorter (u:=a*b'-(e+j*f)^2) ht (mul_pos ha hp)
          (by linarith only [h₂]) hj (by unfold b';linear_combination a*hd)
        have hl' : Local a b' b (d+j*b) f (e+j*f) := by
          constructor
          · intro r s t
            have he : form a b' b (d+j*b) f (e+j*f) r s t =
                form a b c d e f r (j*s+t) s := by unfold b' form;ring
            rw [he]
            apply hl.1
          · intro r s t
            have he : dual a b' b (d+j*b) f (e+j*f) r s t =
                dual a b c d e f r t (s-j*t) := by unfold b' dual form;ring
            rw [he]
            apply hl.2
        have key := ih a b' b (d+j*b) f (e+j*f) ha ht'
          (by unfold b';linear_combination hd) hl' (by omega) x z (y-j*z)
          ⟨r,t₀+j*s,s,by linear_combination hr⟩
        rwa [show form a b' b (d+j*b) f (e+j*f) x z (y-j*z) =
          form a b c d e f x y z by unfold b' form;ring] at key
      exact normalize ha ht hd hl (le_of_not_gt h₁) (le_of_not_gt h₂) x y z ⟨r,s,t₀,hr⟩

  obtain ⟨D,p,t,s,hd,hp,he,ht⟩ := auxiliary ho hc hu
  have hl : Local (70*p) (70*s) (2*m) 35 0 (35*t) := by
    constructor
    · intro x y z
      have hm : (m:ℤ) ≡ (u:ℤ)^2 [ZMOD 35] := by
        unfold Int.ModEq
        exact_mod_cast hu
      obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hm
      refine ⟨u*z, Int.modEq_iff_dvd.mpr ⟨r*z^2-p*x^2-s*y^2-y*z-t*x*y,?_⟩⟩
      unfold form
      linear_combination 2*z^2*hr
    · intro x y z
      refine ⟨(4*s*m-35)*x^2+4*p*m*y^2+35*(4*p*s-t^2)*z^2-
        140*p*y*z+70*t*x*z-4*t*m*x*y,?_⟩
      unfold dual form
      ring
  have hT : 70*p*(70*s)-(35*t)^2=1225*D := by linear_combination -1225*ht
  have key := descent (by decide) _ (70*p) (70*s) (2*m) 35 0 (35*t)
    (by positivity) (by rw [hT];positivity) (by linear_combination 2*(m:ℤ)*hT - 2450*he)
    hl le_rfl 0 0 1 ⟨0,0,1,by decide⟩
  have h : Prepared (2*m) := by simpa [form] using key
  obtain ⟨x,y,z,hxyz,hprim⟩ := h
  exact ⟨x,y,z,by omega,hprim⟩

private def K (x y z : ℤ) := x^2+x*y+9*y^2+70*z^2
theorem strip {p : ℤ} (hp : 1<p) (Q : ℤ → ℤ → ℤ)
    (hQ : ∀ a b, Q (p*a) (p*b) = p^2 * Q a b)
    (step : ∀ a b, (¬ p ∣ a ∨ ¬ p ∣ b) →
      ∃ u v, Q u v=p^2*Q a b ∧ (¬ p ∣ u ∨ ¬ p ∣ v)) :
    ∀ n : ℕ, ∀ x y : ℤ, x.natAbs+y.natAbs≤n → (x≠0 ∨ y≠0) →
      ∃ u v, Q u v=Q x y ∧ (¬ p ∣ u ∨ ¬ p ∣ v) := by
  intro n
  induction n with
  | zero => intro x y h hh;omega
  | succ n ih =>
    intro x y h hh
    by_cases hd : ¬p ∣ x ∨ ¬p ∣ y
    · exact ⟨x,y,rfl,hd⟩
    push Not at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hd
    have hn : a≠0 ∨ b≠0 := by
      by_contra! g
      simp [g.1,g.2] at hh
    rw [Int.natAbs_mul,Int.natAbs_mul,←mul_add] at h
    have hlt : a.natAbs+b.natAbs≤n := by
      have : 2≤p.natAbs := by omega
      have := Nat.mul_le_mul_right (a.natAbs+b.natAbs) this
      omega
    obtain ⟨u,v,he,hu⟩ := ih a b hlt hn
    rw [hQ,←he]
    exact step u v hu

theorem sqParity (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem prepare {x y z m : ℤ} (he : K x y z=m) (hn : y≠0 ∨ z≠0) :
    ∃ a b c : ℤ, K a b c=m ∧ b%2=y%2 ∧ (¬3 ∣ b ∨ ¬3 ∣ c) := by
  have step (a b : ℤ) (h : ¬3 ∣ a ∨ ¬3 ∣ b) :
      ∃ u v : ℤ, u^2+8*v^2=3^2*(a^2+8*b^2) ∧ (¬3 ∣ u ∨ ¬3 ∣ v) := by
    by_cases ha : 3 ∣ a+8*b
    · exact ⟨a-8*b,a+b,by ring,Or.inl (by omega)⟩
    exact ⟨a+8*b,a-b,by ring,Or.inl ha⟩
  obtain ⟨b,c,hbc,hc⟩ := strip (p:=3) (by decide) (fun s t => s^2+8*t^2)
    (by intros;ring) step _ y z le_rfl hn
  have hb : b%2=y%2 := by
    have := sqParity b
    have := sqParity y
    omega
  obtain ⟨l,hl⟩ : (2:ℤ) ∣ y-b := by omega
  refine ⟨x+l,b,c,?_,hb,hc⟩
  unfold K at he ⊢
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination 4*he+35*hbc-(4*x+2*l+b+y)*hl

theorem modThree {x y z m : ℤ} (he : K x y z=m) (hm : m%3=1)
    (hp : ¬3 ∣ y ∨ ¬3 ∣ z) : ¬3 ∣ z ∧ (3 ∣ x ∨ 3 ∣ x+y) := by
  have tab : ∀ i j k : Fin 3, let a := (i.val:ℤ)
      let b := (j.val:ℤ)
      let c := (k.val:ℤ)
      (a^2+a*b+c^2)%3=1 → b≠0 ∨ c≠0 → c≠0 ∧ (a=0 ∨ (a+b)%3=0) := by decide +kernel
  have t := tab ⟨(x%3).toNat,by omega⟩ ⟨(y%3).toNat,by omega⟩ ⟨(z%3).toNat,by omega⟩
  dsimp only at t
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)] at t
  have hx := Int.mod_modEq x 3
  have hy := Int.mod_modEq y 3
  have hz := Int.mod_modEq z 3
  have ht := (((hx.pow 2).add (hx.mul hy)).add (hz.pow 2)).eq
  unfold K at he
  have ha := t (by omega) (by omega)
  omega

end Lifts.Hep

/-
A seed for the hexagonal and second heptagonal terms

Write 40 n + 23 = p² m. The odd square factor leaves m congruent to
7 modulo 8. In a representation of 5 m by three squares, a coordinate
is divisible by 5. Divide the other two as a Gaussian integer by a
prime over 5. Orient the three coordinates after multiplication by p.
-/

namespace Lifts.Six

private def m (n : ℕ) : ℤ := 40*n+23

private def Q (u : V) := u.x^2+u.y^2+5*u.z^2

private structure Point (n : ℕ) (u : V) : Prop where
  norm : Q u=m n
  first : u.x%10=3
  second : u.y%10=3
  last : u.z%4=1

private def Goal (n : ℕ) := ∃ u, Point n u ∧ u.z≤1 ∧ (u.x≤3 ∨ u.y≤3)

private def Seed (n p : ℕ) (t : V) := Point n (t.scale p)

theorem divide {u v w : ℤ} {a : ℕ} (h : u^2+v^2+w^2=5*a)
    (hw : (w:ZMod 5)=0) : ∃ t : V, Q t=a := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  norm_num at hz
  have f := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,Int.coe_castRingHom,hw,
    show (5:ZMod 5)=0 by decide,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at f
  have test : ∀ a b : ZMod 5, a^2+b^2=0 → a+2*b=0 ∨ a-2*b=0 := by decide +kernel
  obtain ⟨t,ht,e⟩ : ∃ t : ℤ, t^2=v^2 ∧ 5 ∣ u+2*t := by
    rcases test _ _ f with h|h
    · refine ⟨v,rfl,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h
    · refine ⟨-v,neg_sq _,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [mul_neg,←sub_eq_add_neg]
      exact h
  obtain ⟨x,hx⟩ := e
  let y := t-2*x
  have ux : u=x-2*y := by dsimp [y]; omega
  have ty : t=2*x+y := by dsimp [y]; omega
  refine ⟨⟨x,y,z⟩,?_⟩
  change x^2+y^2+5*z^2=a
  rw [←ht,ty,ux,hz] at h
  linarith

theorem unscaled {a p n : ℕ} (h : p^2*a=40*n+23) : ∃ v, Q v=a := by
  have z : p^2%8=1 := by
    have r := congrArg (fun b : ℕ => b%8) h
    change (p^2*a)%8=(40*n+23)%8 at r
    rw [Nat.mul_mod,Nat.pow_mod] at r
    rw [Nat.pow_mod]
    have u : p%8=0 ∨ p%8=1 ∨ p%8=2 ∨ p%8=3 ∨ p%8=4 ∨ p%8=5 ∨ p%8=6 ∨ p%8=7 := by omega
    rcases u with u|u|u|u|u|u|u|u <;> rw [u] at r ⊢ <;> norm_num at r ⊢ <;> omega
  have l : (5*a)%8=3 := by
    have v := congrArg (fun b : ℕ => b%8) h
    change (p^2*a)%8=(40*n+23)%8 at v
    rw [Nat.mul_mod,z,one_mul,Nat.mod_mod] at v
    omega
  obtain ⟨x,y,z,e⟩ := Legendre.three_squares_of_squarefree
    Legendre.three_squares_squarefree (5*a) (by omega)
  have k : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=5*a := by exact_mod_cast e
  have f := congrArg (Int.castRingHom (ZMod 5)) k
  simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,
    show (5:ZMod 5)=0 by decide,zero_mul] at f
  have test : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 ∨ b=0 ∨ c=0 := by decide +kernel
  rcases test _ _ _ f with g|g|g
  · exact divide (u:=y) (v:=z) (w:=x) (by linarith) (by simpa using g)
  · exact divide (u:=x) (v:=z) (w:=y) (by linarith) (by simpa using g)
  · exact divide k (by simpa using g)

theorem residues {n : ℕ} {t : V} (h : Q t=m n) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%10=3 ∨ t.y%10=7) ∧ t.z%2=1 := by
  have e := h
  unfold m Q at e
  have f := congrArg (Int.castRingHom (ZMod 8)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 8)=0 by decide,zero_mul,zero_add] at f
  have g := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at g
  have t8 : ∀ a b c : ZMod 8, a^2+b^2+5*c^2=23 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide +kernel
  have t5 : ∀ a b : ZMod 5, a^2+b^2=23 →
      (a.val=2 ∨ a.val=3) ∧ (b.val=2 ∨ b.val=3) := by decide +kernel
  obtain ⟨ax,ay,az⟩ := t8 _ _ _ f
  obtain ⟨bx,by'⟩ := t5 _ _ g
  have := ZMod.val_intCast t.x (n:=8)
  have := ZMod.val_intCast t.y (n:=8)
  have := ZMod.val_intCast t.z (n:=8)
  have := ZMod.val_intCast t.x (n:=5)
  have := ZMod.val_intCast t.y (n:=5)
  omega

theorem Qscale (t : V) (v : ℤ) : Q (t.scale v)=v^2*Q t := by
  simp only [Q,V.scale];ring

theorem initial {n p : ℕ} (div : p^2 ∣ 40*n+23) : ∃ v, Seed n p v := by
  obtain ⟨a,e⟩ := div
  obtain ⟨t,ht⟩ := unscaled e.symm
  have f : Q (t.scale p)=m n := by
    rw [Qscale,ht,m]
    exact_mod_cast e.symm
  obtain ⟨x,y,z⟩ := residues f
  simp only [V.scale] at x y z
  have choose (a : ℤ) (h : (a*p)%10=3 ∨ (a*p)%10=7) :
      ∃ b : ℤ, b^2=a^2 ∧ b*p%10=3 := by
    rcases h with h|h
    · exact ⟨a,rfl,h⟩
    · exact ⟨-a,neg_sq _,by rw [neg_mul];omega⟩
  obtain ⟨r,a,i⟩ := choose _ x
  obtain ⟨s,b,j⟩ := choose _ y
  obtain ⟨u,c,k⟩ : ∃ u, u^2=t.z^2 ∧ u*p%4=1 := by
    by_cases h : t.z*p%4=1
    · exact ⟨t.z,rfl,h⟩
    · exact ⟨-t.z,neg_sq _,by rw [neg_mul];omega⟩
  refine ⟨⟨r,s,u⟩,?_,i,j,k⟩
  rw [Qscale,← f,Qscale]
  simp only [Q,a,b,c]

end Lifts.Six

/-
A seed for the octagonal and nonagonal row after removing a square

Let m = 210 n + 211 = p² M. We can take p = 1. For M > 1 obtain
a primitive representation by K. Moving off the axis and preparing
at 3 gives one with 3 dividing the first coordinate. The change of
variables (x,y,z) = (3(r+s),r,t) then gives the integral form below.
-/

namespace Lifts.Eight

private def m (n : ℕ) : ℤ := 210*n+211

private def F (v : V) := 21*v.x^2+21*v.x*v.y+9*v.y^2+70*v.z^2

private def Q (v : V) := 21*v.x^2+15*v.y^2+280*v.z^2

private def Target (n : ℕ) (v : V) : Prop :=
  Q v=4*m n ∧ v.y%14=5 ∧ v.z%3=1

private def Goal (n : ℕ) : Prop := ∃ v, Target n v ∧ v.y≤5 ∧ v.z≤1

private structure Seed (n p : ℕ) (v : V) : Prop where
  norm : (p:ℤ)^2*F v=m n
  second : ((p:ℤ)*v.y)%7=5
  third : ((p:ℤ)*v.z)%3=1
  parity : v.x%2+v.y%2=1

theorem unscaled {a p n : ℕ} (h : p^2*a=210*n+211) (big : 1<a) : ∃ v, F v=a := by
  have o : Odd a := by
    rw [Nat.odd_iff]
    have e := congrArg (fun s : ℕ => s%2) h
    change (p^2*a)%2=(210*n+211)%2 at e
    rw [Nat.mul_mod] at e
    by_contra! w
    rw [show a%2=0 by omega] at e
    simp at e
    omega
  have mod35 : p^2*a ≡ 1 [MOD 35] := by rw [h]; unfold Nat.ModEq; omega
  have cop : a.Coprime 35 := by
    have t := (Nat.modEq_iff_dvd' (show 1 ≤ p^2*a by omega)).mp (show 1 ≡ p^2*a [MOD 35] from mod35.symm)
    exact Nat.coprime_of_dvd' (by
      intro d _ hda hd35
      have s : d ∣ p^2*a := dvd_mul_of_dvd_right hda _
      have w : d ∣ p^2*a-1 := hd35.trans t
      have dv := Nat.dvd_sub s w
      rw [show p^2*a-(p^2*a-1)=1 by omega] at dv
      exact dv)
  have sq : a ≡ (p*a)^2 [MOD 35] := by
    rw [show (p*a)^2=p^2*a*a by ring]
    simpa using (mod35.mul_right a).symm
  obtain ⟨x,y,z,e,r,s,t,u⟩ := Hep.seed o cop sq
  have hn : y≠0 ∨ z≠0 := by
    by_contra! l
    rw [l.1,l.2] at e u
    simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0)] at e u
    have g : x ∣ 1 := ⟨r,by rw [mul_comm,u]⟩
    have k := Nat.eq_one_of_dvd_one (show x.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr g)
    rcases Int.natAbs_eq_iff.mp k with rfl|rfl <;> norm_num at e <;> omega
  obtain ⟨a',b,c,e',_,good⟩ := Hep.prepare (x:=x) (y:=y) (z:=z) (m:=(a:ℤ)) e hn
  have ha : (a:ℤ)%3=1 := by
    have w := congrArg (fun i : ℕ => i%3) h
    change (p^2*a)%3=(210*n+211)%3 at w
    rw [Nat.mul_mod,Nat.pow_mod] at w
    have t : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases t with t|t|t <;> rw [t] at w <;> norm_num at w <;> omega
  have z := (Hep.modThree e' ha good).2
  change a'^2+a'*b+9*b^2+70*c^2=(a:ℤ) at e'
  rcases z with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk] at e'
    exact ⟨⟨b,k-b,c⟩,by simp only [F];linear_combination e'⟩
  · rw [show a'=3*k-b by omega] at e'
    exact ⟨⟨-b,k+b,c⟩,by simp only [F];linear_combination e'⟩

theorem choose_seed {p n : ℕ} {x y z : ℤ}
    (e : (p:ℤ)^2*(21*x^2+21*x*y+9*y^2+70*z^2)=m n)
    (b : ((p:ℤ)*y)%7=5) (c : ((p:ℤ)*z)%3=1) :
    ∃ t, Seed n p t := by
  have a : x%2=1 ∨ y%2=1 := by
    by_contra! w
    obtain ⟨u,hu⟩ : 2 ∣ x := by omega
    obtain ⟨v,hv⟩ : 2 ∣ y := by omega
    rw [hu,hv,m] at e
    have : 2 ∣ 210*(n:ℤ)+211 := ⟨(p:ℤ)^2*(42*u^2+42*u*v+18*v^2+35*z^2),
      by linear_combination -e⟩
    omega
  by_cases r : x%2+y%2=1
  · exact ⟨⟨x,y,z⟩,e,b,c,r⟩
  · exact ⟨⟨-x-y,y,z⟩,by simp only [F];linear_combination e,b,c,by dsimp;omega⟩

theorem initial {n p : ℕ} (div : p^2 ∣ 210*n+211) (lt : p^2<210*n+211) :
    ∃ t, Seed n p t := by
  obtain ⟨a,h⟩ := div
  have gt : 1<a := by
    by_contra! w
    have := Nat.mul_le_mul_left (p^2) w
    omega
  obtain ⟨t,eq⟩ := unscaled h.symm gt
  have e : (p:ℤ)^2*F t=m n := by rw [eq,m]; exact_mod_cast h.symm
  have z7 : ((p:ℤ)*t.y)%7=2 ∨ ((p:ℤ)*t.y)%7=5 := by
    have d : 7 ∣ ((p:ℤ)*t.y)^2-4 := by
      refine ⟨-12*(p:ℤ)^2*t.x^2-12*(p:ℤ)^2*t.x*t.y-
        5*(p:ℤ)^2*t.y^2-40*(p:ℤ)^2*t.z^2+120*n+120,?_⟩
      unfold m F at e
      linear_combination 4*e
    have w := (Int.mod_modEq ((p:ℤ)*t.y) 7).pow 2
    have w' := Int.modEq_iff_dvd.mp w
    set u := ((p:ℤ)*t.y)%7
    have ru : 0≤u ∧ u<7 := by unfold u; omega
    obtain ⟨lo,hi⟩ := ru
    interval_cases u <;> norm_num at w' ⊢ <;> omega
  have z3 : ((p:ℤ)*t.z)%3=1 ∨ ((p:ℤ)*t.z)%3=2 := by
    have d : 3 ∣ ((p:ℤ)*t.z)^2-1 := by
      refine ⟨-7*(p:ℤ)^2*t.x^2-7*(p:ℤ)^2*t.x*t.y-
        3*(p:ℤ)^2*t.y^2-23*(p:ℤ)^2*t.z^2+70*n+70,?_⟩
      unfold m F at e
      linear_combination e
    have w := Int.modEq_iff_dvd.mp ((Int.mod_modEq ((p:ℤ)*t.z) 3).pow 2)
    set u := ((p:ℤ)*t.z)%3
    have ru : 0≤u ∧ u<3 := by unfold u; omega
    obtain ⟨lo,hi⟩ := ru
    interval_cases u <;> norm_num at w ⊢ ; omega
  unfold F at e
  rcases z7 with b|b <;> rcases z3 with c|c
  · exact choose_seed (x:= -t.x) (y:= -t.y) (z:=t.z) (by linear_combination e)
      (by rw [mul_neg];omega) c
  · exact choose_seed (x:= -t.x) (y:= -t.y) (z:= -t.z) (by linear_combination e)
      (by rw [mul_neg];omega) (by rw [mul_neg];omega)
  · exact choose_seed e b c
  · exact choose_seed (x:=t.x) (y:=t.y) (z:= -t.z) (by linear_combination e)
      b (by rw [mul_neg];omega)

end Lifts.Eight

/-
Restoring square divisors for two heptagonal terms

The input is already oriented after scaling by p. Each certificate
uses integral matrices of multiplier p². The tests modulo 5 and 4 on
their rows retain the three orientations on the new triple.
-/

namespace Lifts.Six

private def pair (v w : V) := v.x*w.x+v.y*w.y+5*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

private def scales (A : M) (p : ℤ) : Bool :=
  decide (Q A.c₁=p^2) && decide (Q A.c₂=p^2) && decide (Q A.c₃=5*p^2) &&
    decide (pair A.c₁ A.c₂=0) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {p : ℤ} (e : scales A p=true) (t : V) :
    Q (A.ev t)=Q (t.scale p) := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,Qscale,Q]
  ring

private def tag (k : ℕ) : V :=
  ⟨1+2*↑(k%2 : ℕ),1+2*↑(k/2 : ℕ),1⟩

private def At (p : ℕ) (t : V) (k : ℕ) : Prop :=
  t.x*p%4=(tag k).x ∧ t.y*p%4=(tag k).y

theorem locate {p n : ℕ} {t : V} (h : Seed n p t) : ∃ k ∈ List.range 4, At p t k := by
  have a : t.x*p%10=3 := h.first
  have b : t.y*p%10=3 := h.second
  rcases (show t.x*p%4=1 ∨ t.x*p%4=3 by omega) with f|f <;>
    rcases (show t.y*p%4=1 ∨ t.y*p%4=3 by omega) with g|g
  · exact ⟨0,by decide,f,g⟩
  · exact ⟨2,by decide,f,g⟩
  · exact ⟨1,by decide,f,g⟩
  · exact ⟨3,by decide,f,g⟩

private def correct5 (v : V) (p : ℤ) : Bool :=
  decide ((v.x+v.y-p)%5=0) && decide (v.z%5=0)

private def legal (p k : ℕ) (A : M) : Bool :=
  scales A p && decide ((p:ℤ)%5≠0) && decide ((p:ℤ)%2=1) &&
    correct5 A.u p && correct5 A.v p && decide ((A.w.dot (tag k)-p)%4=0)

theorem row5 {p n : ℕ} {t u : V} (s : Seed n p t) (nz : (p:ℤ)%5≠0)
    (h : correct5 u p=true) (o : u.dot t%10=3 ∨ u.dot t%10=7) : u.dot t%10=3 := by
  simp only [correct5,Bool.and_eq_true,decide_eq_true_eq] at h
  have x : (t.scale p).x%10=3 := s.first
  have y : (t.scale p).y%10=3 := s.second
  have a : 5 ∣ (u.dot t-3)*p := by
    rw [show (u.dot t-3)*p = u.x*((t.scale p).x-3)+u.y*((t.scale p).y-3)+
      u.z*(t.scale p).z+(u.x+u.y-p)*3 by simp only [V.dot,V.scale];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_left (by omega) _)
  have pr : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases pr.dvd_or_dvd a with g|g <;> omega

theorem row4 {p k n : ℕ} {t u : V} (s : Seed n p t) (atCell : At p t k)
    (odd : (p:ℤ)%2=1) (h : (u.dot (tag k)-p)%4=0) : u.dot t%4=1 := by
  have z : t.z*p%4=1 := s.last
  have x := atCell.1
  have y := atCell.2
  have a : 4 ∣ (u.dot t-1)*p := by
    rw [show (u.dot t-1)*p = u.x*(t.x*p-(tag k).x)+u.y*(t.y*p-(tag k).y)+
      u.z*(t.z*p-1)+(u.dot (tag k)-p) by simp only [V.dot,tag];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_right (by omega) _))
      (Int.dvd_iff_emod_eq_zero.mpr h)
  have pr : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have cp : IsCoprime 4 (p:ℤ) := by
    rw [show (4:ℤ)=2^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ (p:ℤ))).pow_left
  have := cp.dvd_of_dvd_mul_right a
  omega

theorem apply_map {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (e : legal p k A=true) : Point n (A.ev t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨g,nz⟩,odd⟩,u⟩,v⟩,w⟩
  have r := (scales_norm g t).trans s.norm
  obtain ⟨x,y,_⟩ := residues r
  exact ⟨r,row5 s nz u x,row5 s nz v y,row4 s a odd w⟩

private def clause (A : M) (side : ℕ) : M := ⟨V.zero,if side=0 then A.u else A.v,A.w⟩

theorem inequality {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (fail : ¬Goal n) (e : legal p k A=true) (side : ℕ) : PairAt t (clause A side) := by
  have h : 1<(A.ev t).z ∨ 3<(A.ev t).x ∧ 3<(A.ev t).y := by
    by_contra! h
    exact fail ⟨_,apply_map s a e,h.1,by omega⟩
  simp only [M.ev] at h
  unfold PairAt
  simp only [clause]
  split <;> omega

end Lifts.Six

/-
Returning the removed square while orienting both coordinates

An input t has norm F. A checked matrix A of denominator d sends it to
the diagonal form Q with multiplier 4 p². Congruences are tested on
a cell of the normalized pair (t.x/t.z,t.y/t.z) modulo q. The last
coordinate of the output must be 1 modulo 3, even when 3 divides d.
-/

namespace Lifts.Eight

private def pair (v w : V) := 21*v.x*w.x+15*v.y*w.y+280*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

private def scales (A : M) (h : ℤ) : Bool :=
  decide (Q A.c₁=84*h^2) && decide (Q A.c₂=36*h^2) && decide (Q A.c₃=280*h^2) &&
    decide (pair A.c₁ A.c₂=42*h^2) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {h : ℤ} (e : scales A h=true) (t : V) :
    Q (A.ev t)=4*h^2*F t := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,F]
  ring

private structure Region where
  q : ℤ
  i : ℤ
  j : ℤ
  k : ℤ

private def Region.dir (r : Region) : V := ⟨r.i,r.j,1⟩

private structure At (t : V) (r : Region) : Prop where
  x : r.q ∣ t.x-r.i*t.z
  y : r.q ∣ t.y-r.j*t.z
  k : t.y%2=r.k

theorem divide {d : ℤ} {r : Region} {t u : V} (h : At t r) (l : d ∣ r.q)
    (e : d ∣ u.dot r.dir) : d ∣ u.dot t := by
  rw [show u.dot t = u.dot r.dir*t.z+u.x*(t.x-r.i*t.z)+u.y*(t.y-r.j*t.z) by
    simp only [Region.dir,V.dot]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right (l.trans h.x) _))
    (dvd_mul_of_dvd_right (l.trans h.y) _)

private def checkB (b : V) (k h : ℤ) : Bool :=
  decide (b.x%7=0) && decide (b.z%7=0) && decide ((b.y-h)%7=0) &&
    decide (b.z%2=0) && decide ((b.x*(1-k)+b.y*k)%2=1)

private def checkC (c : V) (r : Region) (d h : ℤ) : Bool :=
  decide (c.x%3=0) && decide (c.y%3=0) && decide ((c.dot r.dir-h)%(3*d)=0)

private def legal (p : ℕ) (r : Region) (d : ℤ) (A : M) : Bool :=
  decide (0<d) && decide (d%2=1) && decide (d%7≠0) && decide (r.q%d=0) &&
    scales A (d*p) && checkB A.v r.k (d*p) && checkC A.w r d (d*p) &&
    decide (A.u.dot r.dir%d=0) && decide (A.v.dot r.dir%d=0)

theorem middle {d : ℤ} {p n : ℕ} {t b : V} {r : Region} {y : ℤ} (h : At t r)
    (s : Seed n p t) (odd : d%2=1) (nz : d%7≠0)
    (l : checkB b r.k (d*p)=true) (e : b.dot t=y*d) : y%14=5 := by
  simp only [checkB,Bool.and_eq_true,decide_eq_true_eq] at l
  rcases l with ⟨⟨⟨⟨a,c⟩,f⟩,g⟩,w⟩
  have v := s.second
  have s7 : (7:ℤ) ∣ (y-5)*d := by
    rw [show (y-5)*d=b.x*t.x+(b.y-d*p)*t.y+b.z*t.z+d*((p:ℤ)*t.y-5) by
      unfold V.dot at e;linear_combination -e]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (by omega) _)
      (dvd_mul_of_dvd_left (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_right (by omega) _)
  have pr : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have uy : 7 ∣ y-5 := (pr.dvd_or_dvd s7).resolve_right (by omega)
  have k := h.k
  have m := s.parity
  have z : (2:ℤ) ∣ y*d-(b.x*(1-r.k)+b.y*r.k) := by
    rw [← e,show b.dot t-(b.x*(1-r.k)+b.y*r.k) =
      b.x*(t.x-(1-r.k))+b.y*(t.y-r.k)+b.z*t.z by unfold V.dot;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _)
  have : y*d%2=y%2 := by rw [Int.mul_emod,odd]; simp
  omega

theorem last {d : ℤ} {p n : ℕ} {t c : V} {r : Region} (h : At t r)
    (s : Seed n p t) (l : d ∣ r.q) (e : checkC c r d (d*p)=true) :
    ∃ z : ℤ, c.dot t=z*d ∧ z%3=1 := by
  simp only [checkC,Bool.and_eq_true,decide_eq_true_eq] at e
  have v := s.third
  have u : 3*d ∣ c.dot t-d := by
    rw [show c.dot t-d=(c.dot r.dir-d*p)*t.z+
      c.x*(t.x-r.i*t.z)+c.y*(t.y-r.j*t.z)+((p:ℤ)*t.z-1)*d by
        simp only [V.dot,Region.dir]; ring]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr e.2) _)
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.1) (l.trans h.x)))
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.2) (l.trans h.y)))
      (mul_dvd_mul (by omega) (dvd_refl _))
  obtain ⟨k,hk⟩ := u
  exact ⟨3*k+1,by linear_combination hk,by omega⟩

theorem inequality {n p : ℕ} {t : V} {r : Region} {d : ℤ} {A : M}
    (s : Seed n p t) (h : At t r) (fail : ¬ Goal n)
    (ok : legal p r d A = true) : PairAt t A := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨pos,odd⟩,nz⟩,dv⟩,eq⟩,b⟩,c⟩,u⟩,v⟩
  obtain ⟨x,ex⟩ := divide h dv u
  obtain ⟨y,ey⟩ := divide h dv v
  rw [mul_comm d] at ex ey
  have my := middle h s odd nz b ey
  obtain ⟨z,ez,mz⟩ := last h s dv c
  have e := scales_norm eq t
  simp only [Q,M.ev,ex,ey,ez] at e
  have norm : Q ⟨x,y,z⟩=4*m n := by
    rw [← s.norm]
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    simp only [Q]
    linear_combination e
  unfold PairAt
  rw [ey,ez]
  by_contra! w
  have l : y ≤ 5 := by
    by_contra! f
    exact (not_lt.mpr w.1) (mul_pos (by omega) pos)
  have z' : z ≤ 1 := by
    by_contra! f
    exact (not_lt.mpr w.2) (mul_pos (by omega) pos)
  exact fail ⟨⟨x,y,z⟩,⟨norm,my,mz⟩,l,z'⟩

end Lifts.Eight

/-
Checking the sign certificates for the hexagonal row

There are four residue tags. Each record starts with a five-bit
length, then the matrices and one bit per clause for which of the
two heptagonal coordinates is being used. A sign tree follows.
-/

namespace Lifts.Six

private structure Record where
  r : ℕ
  data : ℕ

private def read (p r : ℕ) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 1)
    legal p r A && read p r k (data >>> 109) (clause A (data%2)::L)

private def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

private def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) && (List.range 4).all fun i => L.any (fun e => decide (i=e.r))

theorem read_false {n p r k data : ℕ} {t : V} {L : List M} (s : Seed n p t)
    (h : At p t r) (fail : ¬Goal n) (ok : read p r k data L=true)
    (w : ∀ A ∈ L, PairAt t A) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro A ha
    rcases List.mem_cons.mp ha with rfl|g
    · exact inequality s h fail ok.1 _
    · exact w _ g

theorem restore {n p : ℕ} {L : List Record} (div : p^2 ∣ 40*n+23)
    (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div
  obtain ⟨k,hk,h⟩ := locate s
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get ok.2 hk)
  rw [of_decide_eq_true e] at h
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

private structure Entry where
  p : ℕ
  records : List Record

private def ok (E : Entry) : Bool :=
  certified E.p E.records

end Lifts.Six

/-
Checking the sign certificates for the octagonal and nonagonal row

Each entry covers a region of modulus dividing 9. Store the number of
matrices in five bits, their denominators in four bits, and their nine
signed coefficients in 12 bits each. The remaining data is the tree.
-/

namespace Lifts.Eight

private structure Record where
  r : Region
  data : ℕ

private def read (p : ℕ) (r : Region) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 4)
    legal p r (↑(data%16 : ℕ)) A && read p r k (data >>> 112) (A::L)

private def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

private def includes (i j k : ℕ) (u : Record) : Bool :=
  decide ((9:ℤ)%u.r.q=0) && decide (u.r.k=(k:ℤ)) &&
    decide (((i:ℤ)-u.r.i)%u.r.q=0) && decide (((j:ℤ)-u.r.j)%u.r.q=0)

private def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) &&
  [0,1].all fun k => (List.range 9).all fun i => (List.range 9).all fun j =>
    L.any (includes i j k)

theorem read_false {n p k data : ℕ} {t : V} {r : Region} {L : List M} (s : Seed n p t)
    (h : At t r) (fail : ¬Goal n) (ok : read p r k data L=true)
    (w : ∀ A ∈ L, PairAt t A) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro A ha
    rcases List.mem_cons.mp ha with rfl|g
    · exact inequality s h fail ok.1
    · exact w _ g

theorem normalize {t : V} {n p : ℕ} (s : Seed n p t) (x : ℤ) :
    ∃ i ∈ List.range 9, (9:ℤ) ∣ x-(i:ℤ)*t.z := by
  have pr : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have n : ¬3 ∣ t.z := by
    intro l
    have := dvd_mul_of_dvd_right l (p:ℤ)
    have := s.third
    omega
  have cp : IsCoprime t.z 9 := by
    rw [show (9:ℤ)=3^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr n).symm.pow_right
  obtain ⟨a,b,h⟩ := cp
  refine ⟨(x*a%9).toNat,List.mem_range.mpr (by omega),b*x+(x*a/9)*t.z,?_⟩
  rw [Int.toNat_of_nonneg (by omega),Int.emod_def]
  linear_combination -x*h

theorem checked {n p : ℕ} {L : List Record} (div : p^2 ∣ 210*n+211)
    (big : p^2<210*n+211) (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div big
  obtain ⟨i,hi,x⟩ := normalize s t.x
  obtain ⟨j,hj,y⟩ := normalize s t.y
  let k := (t.y%2).toNat
  have hk : k ∈ [0,1] := by simp only [List.mem_cons,List.not_mem_nil,or_false];dsimp [k];omega
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get (all_get (all_get ok.2 hk) hi) hj)
  simp only [includes,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at e
  have a := e.1.1.1
  have h : At t r.r := by
    constructor
    · rw [show t.x-r.r.i*t.z=t.x-i*t.z+((i:ℤ)-r.r.i)*t.z by ring]
      exact dvd_add (a.trans x) (dvd_mul_of_dvd_left e.1.2 _)
    · rw [show t.y-r.r.j*t.z=t.y-j*t.z+((j:ℤ)-r.r.j)*t.z by ring]
      exact dvd_add (a.trans y) (dvd_mul_of_dvd_left e.2 _)
    · rw [e.1.1.2]
      exact (Int.toNat_of_nonneg (by omega : 0≤t.y%2)).symm
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

private def small (p : ℕ) (v : V) : Bool :=
  decide (p^2%210≠1) ||
    (decide (Q v=4*(p:ℤ)^2) && decide (v.y%14=5) && decide (v.z%3=1) &&
      decide (v.y≤5) && decide (v.z≤1))

theorem restore {n p : ℕ} {L : List Record} {v : V} (div : p^2 ∣ 210*n+211)
    (ok : certified p L=true) (one : small p v=true) : Goal n := by
  have a : p^2≤210*n+211 := Nat.le_of_dvd (by omega) div
  rcases a.eq_or_lt with a|a
  · simp only [small,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at one
    rcases one with z|⟨⟨⟨⟨e,y⟩,z⟩,b⟩,c⟩
    · omega
    have d : (p:ℤ)^2=m n := by unfold m;exact_mod_cast a
    rw [d] at e
    exact ⟨v,⟨e,y,z⟩,b,c⟩
  · exact checked div a ok

private structure Entry where
  p : ℕ
  records : List Record
  witness : V

private def ok (E : Entry) : Bool :=
  certified E.p E.records && small E.p E.witness

end Lifts.Eight

/-
Recovering the polygonal indices

The generalized heptagonal index is unrestricted. Both other indices
are nonnegative, including in the interpretation of the OEIS count.
-/

namespace Lifts

-- Adapted from @zipzagster's doubled polynomial identity in
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem twice (k y : ℕ) :
    2 * Nat.polygonalNumber k y = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_twice (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (twice k y)
  cases y with
  | zero => simp [Nat.polygonalNumber]
  | succ b => push_cast at h ⊢; simpa using h

theorem six {c : ℤ} (h : c%4=1) (l : c≤1) :
    ∃ t : ℕ, 8*(Nat.polygonalNumber 6 t:ℤ)+1=c^2 ∧ 1-4*(t:ℤ)=c := by
  let t := ((1-c)/4).toNat
  have e : 1-4*(t:ℤ)=c := by dsimp [t]; omega
  have f : (1-4*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 6 t
  norm_num at g
  linear_combination 4*g+f

theorem seven {a : ℤ} (h : a%10=3) :
    ∃ t : ℤ, 40*(Nat.generalizedPolygonalNumber 7 t:ℤ)+9=a^2 ∧ 3-10*t=a := by
  let t := (3-a)/10
  have e : 3-10*t=a := by dsimp [t]; omega
  have sq : (3-10*t)^2=a^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have pos : 0≤5*t^2-3*t := by nlinarith [Int.le_self_sq t]
  have ev : 2 ∣ 5*t^2-3*t := by
    have g : 2 ∣ t*(t+1) := by
      rcases (by omega : 2 ∣ t ∨ 2 ∣ t+1) with u|u
      · exact dvd_mul_of_dvd_left u _
      · exact dvd_mul_of_dvd_right u _
    rw [show 5*t^2-3*t=5*(t*(t+1))-2*(4*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_right _ _)
  have r : 2*(Nat.generalizedPolygonalNumber 7 t:ℤ)=5*t^2-3*t := by
    change 2*((((5:ℤ)*t^2-3*t)/2).toNat:ℤ)=_
    rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' ev]
  linear_combination 20*r + sq

theorem other {b : ℤ} (h : b%10=3) (l : b≤3) :
    ∃ t : ℕ, 40*(Nat.polygonalNumber 7 t:ℤ)+9=b^2 ∧ 3-10*(t:ℤ)=b := by
  let t := ((3-b)/10).toNat
  have e : 3-10*(t:ℤ)=b := by dsimp [t]; omega
  have f : (3-10*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 7 t
  norm_num at g
  linear_combination 20*g+f

theorem octagon {c : ℤ} (h : c%3=1) (l : c≤1) :
    ∃ t : ℕ, 3*(Nat.polygonalNumber 8 t:ℤ)+1=c^2 := by
  let t := ((1-c)/3).toNat
  have e : 1-3*(t:ℤ)=c := by dsimp [t];omega
  have f : (1-3*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 8 t
  norm_num at g
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination 3*g+2*f

theorem nonagon {b : ℤ} (h : b%14=5) (l : b≤5) :
    ∃ t : ℕ, 56*(Nat.polygonalNumber 9 t:ℤ)+25=b^2 := by
  let t := ((5-b)/14).toNat
  have e : 5-14*(t:ℤ)=b := by dsimp [t];omega
  have f : (5-14*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 9 t
  norm_num at g
  linear_combination 28*g+f

theorem Six.convert {n : ℕ} (h : Six.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨v,p,c,b⟩ := h
  obtain ⟨x,y,norm,u,w,l⟩ : ∃ x y : ℤ, x^2+y^2+5*v.z^2=40*(n:ℤ)+23 ∧
      x%10=3 ∧ y%10=3 ∧ y≤3 := by
    rcases b with b|b
    · exact ⟨v.y,v.x,by rw [add_comm (v.y^2)];exact p.norm,p.second,p.first,b⟩
    · exact ⟨v.x,v.y,p.norm,p.first,p.second,b⟩
  obtain ⟨a,ha,_⟩ := seven u
  obtain ⟨d,hd,_⟩ := six p.last c
  obtain ⟨e,he,_⟩ := other w l
  exact ⟨a,d,e,by omega⟩

theorem xmod {x : ℤ} (h : x^2%10=9) : x%10=3 ∨ (-x)%10=3 := by
  suffices x%10=3 ∨ x%10=7 by omega
  have a := Int.modEq_iff_dvd.mp ((Int.mod_modEq x 10).pow 2)
  have b : 0≤x%10 := by omega
  have c : x%10<10 := by omega
  interval_cases x%10 <;> norm_num at a ⊢ <;> omega

theorem Eight.odd {n : ℕ} {v : V} (h : Eight.Target n v) :
    v.x%10=3 ∨ (-v.x)%10=3 := by
  obtain ⟨e,a,b⟩ := h
  unfold Eight.Q Eight.m at e
  have z := Int.modEq_iff_dvd.mp ((Int.mod_modEq v.y 2).pow 2)
  rw [show v.y%2=1 by omega] at z
  norm_num at z
  apply xmod
  omega

theorem Eight.convert {n : ℕ} (h : Eight.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 8 9 := by
  obtain ⟨v,t,b,c⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 40*(Nat.generalizedPolygonalNumber 7 k:ℤ)+9=v.x^2 := by
    rcases Eight.odd t with l|l
    · obtain ⟨k,d,_⟩ := seven l
      exact ⟨_,d⟩
    · obtain ⟨k,d,_⟩ := seven l
      rw [neg_sq] at d
      exact ⟨_,d⟩
  obtain ⟨x,hx⟩ := octagon t.2.2 c
  obtain ⟨y,hy⟩ := nonagon t.2.1 b
  have e := t.1
  unfold Eight.Q Eight.m at e
  exact ⟨k,x,y,by omega⟩

end Lifts

/-
A common pointed form for the two pentagonal rows

The Boolean parameter b distinguishes the nonagonal row (true)
from the hexagonal row (false).
-/

namespace Lifts.Pent

private def r (b : Bool) : ℤ := if b then 21 else 3
private def s (b : Bool) : ℤ := if b then 35 else 5
private def l (b : Bool) : ℤ := if b then 14 else 4
private def c (b : Bool) : ℤ := if b then 5 else 1
private def N (b : Bool) (n : ℕ) := if b then 840*n+599 else 120*n+47

private def Q (b : Bool) (v : V) := r b*v.x^2+s b*v.y^2+15*v.z^2

private structure Point (b : Bool) (n : ℕ) (v : V) : Prop where
  norm : Q b v = N b n
  odd : v.x%2=1
  mid : v.y%6=1
  last : v.z%(l b)=c b

private def Goal (b : Bool) (n : ℕ) := ∃ v, Point b n v ∧ v.y≤1 ∧ v.z≤c b

private def Prim (t : V) : Prop := ∀ d : ℤ, d ∣ t.x → d ∣ t.y → d ∣ t.z → d ∣ 1

private structure Seed (b : Bool) (n p : ℕ) (t : V) : Prop where
  scaled : Point b n (t.scale p)
  normed : t.x%4=t.y%4
  primitive : Prim t

private def Raw (b : Bool) (a : ℕ) :=
  ∃ t, Q b t = a ∧ Prim t ∧ t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=1

theorem Qscale (b : Bool) (t : V) (p : ℤ) : Q b (t.scale p)=p^2*Q b t := by
  simp only [Q,V.scale]; ring

theorem odd_left {p x : ℤ} (h : x*p%2=1) : x%2=1 := by
  rw [Int.mul_emod] at h
  by_contra! b
  rw [show x%2=0 by omega] at h
  norm_num at h

theorem odd_times {p x : ℤ} (hp : p%2=1) (h : x%2=1) : x*p%2=1 := by
  rw [Int.mul_emod,hp,h]
  decide

theorem Seed.odd {b : Bool} {n p : ℕ} {t : V} (h : Seed b n p t) :
    t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=1 ∧ t.y%3≠0 := by
  have m : t.y*(p:ℤ)%6=1 := h.scaled.mid
  have v : t.z*(p:ℤ)%(l b)=c b := h.scaled.last
  refine ⟨odd_left h.scaled.odd, odd_left (p:=p) (by omega), odd_left (p:=p) ?_, ?_⟩
  · cases b <;> norm_num [l,c] at v <;> omega
  intro h3
  have e := dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr h3) (p:ℤ)
  omega

theorem root {b : Bool} {n : ℕ} {v : V} (h : Q b v=N b n) (hx : v.x%2=1)
    (hy : v.y%2=1) (hz : v.z%2=1) :
    (v.x%10=3 ∨ (-v.x)%10=3) ∧ (v.y%6=1 ∨ (-v.y)%6=1) ∧
      (v.z%l b=c b ∨ (-v.z)%l b=c b) := by
  have m : v.x^2%5=4 ∧ v.y^2%3=1 := by
    cases b <;> norm_num [Q,r,s,N] at h <;> omega
  obtain ⟨x,y⟩ := m
  refine ⟨?_,?_,?_⟩
  · rw [sq,Int.mul_emod] at x
    have hl : 0 ≤ v.x%5 := by omega
    have hu : v.x%5 < 5 := by omega
    interval_cases w : (v.x%5) <;> omega
  · rw [sq,Int.mul_emod] at y
    have hl : 0 ≤ v.y%3 := by omega
    have hu : v.y%3 < 3 := by omega
    interval_cases w : (v.y%3) <;> omega
  cases b
  · change v.z%4=1 ∨ (-v.z)%4=1
    omega
  change v.z%14=5 ∨ (-v.z)%14=5
  norm_num [Q,r,s,N] at h
  have m : v.z^2%7=4 := by omega
  rw [sq,Int.mul_emod] at m
  have hl : 0 ≤ v.z%7 := by omega
  have hu : v.z%7 < 7 := by omega
  interval_cases w : (v.z%7) <;> omega

private def Flip (x y : ℤ) := x=y ∨ x= -y

theorem Flip.dvd {x y d : ℤ} (g : Flip x y) (h : d ∣ x) : d ∣ y := by
  rcases g with a|a
  · rwa [a] at h
  rw [a] at h
  exact dvd_neg.mp h

theorem Flip.sq {x y : ℤ} (g : Flip x y) : x^2=y^2 := by
  rcases g with rfl|rfl <;> simp

theorem prepare {p a n : ℕ} {b : Bool} (eq : p^2*a=N b n)
    (t : Raw b a) : ∃ v, Seed b n p v := by
  obtain ⟨u,e,prim,hx,hy,hz⟩ := t
  have po : (p:ℤ)%2=1 := by
    have w : (p:ℤ)*(p*a)%2=1 := by
      rw [← mul_assoc,← sq]
      have g : (p:ℤ)^2*a=N b n := by exact_mod_cast eq
      rw [g];cases b <;> norm_num [N] <;> omega
    exact odd_left w
  have f : Q b (u.scale p)=N b n := by
    rw [Qscale,e]
    exact_mod_cast eq
  obtain ⟨_,m,lst⟩ := root f (odd_times po hx) (odd_times po hy) (odd_times po hz)
  obtain ⟨y,gy,ey⟩ : ∃ y, Flip y u.y ∧ y*p%6=1 := by
    rcases m with m|m
    · exact ⟨u.y,Or.inl rfl,m⟩
    · exact ⟨-u.y,Or.inr rfl,by rw [neg_mul];exact m⟩
  obtain ⟨z,gz,ez⟩ : ∃ z, Flip z u.z ∧ z*p%l b=c b := by
    rcases lst with l|l
    · exact ⟨u.z,Or.inl rfl,l⟩
    · exact ⟨-u.z,Or.inr rfl,by rw [neg_mul];exact l⟩
  have yo : y%2=1 := odd_left (p:=p) (by omega)
  obtain ⟨x,gx,normed⟩ : ∃ x, Flip x u.x ∧ x%4=y%4 := by
    rcases (show u.x%4=y%4 ∨ (-u.x)%4=y%4 by omega) with g|g
    · exact ⟨_,Or.inl rfl,g⟩
    · exact ⟨_,Or.inr rfl,g⟩
  refine ⟨⟨x,y,z⟩, ⟨?_,odd_times po (show x%2=1 by omega),ey,ez⟩,normed,?_⟩
  · rw [Qscale,Q,gx.sq,gy.sq,gz.sq]
    rw [Qscale] at f
    exact f
  exact fun d h₁ h₂ h₃ => prim d (gx.dvd h₁) (gy.dvd h₂) (gz.dvd h₃)

end Lifts.Pent

/-
Projective cells for lifting square factors

The two denominators of the ratio coordinates both equal the middle
coordinate, which is coprime to 6. The modulus divides 6^6.
-/

namespace Lifts.Pent

private def frame (q i j : ℕ) : M := ⟨⟨i,q,0⟩,⟨1,0,0⟩,⟨j,0,q⟩⟩

private def At (v : V) (q i j : ℕ) : Prop :=
  v.x ≡ i*v.y [ZMOD (q:ℤ)] ∧ v.z ≡ j*v.y [ZMOD (q:ℤ)]

theorem asFrame {q i j : ℕ} {x : V} (e : At x q i j) :
    ∃ t, x = (frame q i j).ev t := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp e.2.symm
  refine ⟨⟨x.y,a,b⟩, ?_⟩
  apply V.ext <;> simp [frame,M.ev,V.dot] <;> omega

theorem unit_six {q : ℕ} {v : ℤ} (d : (q : ℤ) ∣ 46656) (h : v%6 = 1) :
    ∃ r : ℤ, v*r ≡ 1 [ZMOD (q : ℤ)] := by
  let a := v/6
  have e : v = 1 + 6*a := by dsimp [a]; omega
  refine ⟨1 - 6*a + (6*a)^2 - (6*a)^3 + (6*a)^4 - (6*a)^5, Int.modEq_iff_dvd.mpr ?_⟩
  apply dvd_trans d
  exact ⟨a^6, by rw [e]; ring⟩

theorem reduced (z : ℤ) {q : ℕ} (h : 0 < (q : ℤ)) :
    (z % (q : ℤ)).toNat < q ∧ z ≡ ↑(z % (q : ℤ)).toNat [ZMOD (q : ℤ)] := by
  have r := Int.emod_nonneg z h.ne'
  refine ⟨by have := Int.emod_lt_of_pos z h; omega, ?_⟩
  rw [Int.toNat_of_nonneg r]
  exact (Int.mod_modEq _ _).symm

theorem locate {n p q : ℕ} {t : V} {b : Bool}
    (h : Seed b n p t) (hd : 0<q) (unit : q ∣ 46656) (four : 4 ∣ q) :
    ∃ i j, i<q/4 ∧ j<q/2 ∧ At t q (4*i+1) (2*j+1) := by
  have f : (4:ℤ) ∣ q := by exact_mod_cast four
  obtain ⟨u,hu⟩ := unit_six (v:=t.y*p) (q:=q) (by exact_mod_cast unit) h.scaled.mid
  have un : t.y*((p:ℤ)*u) ≡ 1 [ZMOD (q:ℤ)] := by rw [← mul_assoc];exact hu
  have res (x : ℤ) : ∃ i : ℕ, i<q ∧ x ≡ i*t.y [ZMOD (q:ℤ)] := by
    obtain ⟨l,e⟩ := reduced ((p:ℤ)*u*x) (q:=q) (by omega)
    refine ⟨_,l,?_⟩
    apply Int.ModEq.trans _ (e.mul_right t.y)
    convert (un.symm.mul_right x) using 1 <;> ring
  obtain ⟨i,a,e⟩ := res t.x
  obtain ⟨j,d,g⟩ := res t.z
  have u4 : (i:ℤ) ≡ 1 [ZMOD 4] := by
    have hy : t.y ≡ (i:ℤ)*t.y [ZMOD 4] :=
      Int.ModEq.trans (show t.y ≡ t.x [ZMOD 4] from h.normed.symm) (e.of_dvd f)
    have hz := (hy.mul_right ((p:ℤ)*u)).symm
    rw [mul_assoc] at hz
    exact (show (i:ℤ) ≡ i*1 [ZMOD 4] by rw [mul_one]).trans
      (((un.of_dvd f).symm.mul_left _).trans (hz.trans (un.of_dvd f)))
  have dz : (2:ℤ) ∣ q := dvd_trans (by decide : (2:ℤ) ∣ 4) f
  have r := (g.of_dvd dz).trans
    ((show t.y ≡ 1 [ZMOD 2] from h.odd.2.1).mul_left _)
  rw [mul_one] at r
  have z := h.odd.2.2.1
  unfold Int.ModEq at r u4
  refine ⟨i/4,j/2,by omega,by omega,?_⟩
  rw [show 4*(i/4)+1=i by omega, show 2*(j/2)+1=j by omega]
  exact ⟨e,g⟩

theorem At.reduce {r q i j u v : ℕ} {t : V}
    (e : At t q u v) (a : r ∣ q) (x : u%r=i) (z : v%r=j) :
    At t r i j := by
  subst i
  subst j
  have h : (r:ℤ) ∣ q := by exact_mod_cast a
  unfold At
  push_cast
  exact ⟨(e.1.of_dvd h).trans ((Int.mod_modEq _ _).symm.mul_right _),
    (e.2.of_dvd h).trans ((Int.mod_modEq _ _).symm.mul_right _)⟩

end Lifts.Pent

namespace Lifts.Pent

private def pair (b : Bool) (t u : V) := r b*t.x*u.x+s b*t.y*u.y+15*t.z*u.z

private def congruent (u v : V) (m : ℤ) : Bool :=
  decide ((u.x-v.x)%m=0) && decide ((u.y-v.y)%m=0) && decide ((u.z-v.z)%m=0)

private def times (A : M) (p : ℤ) : M := ⟨A.u.scale p,A.v.scale p,A.w.scale p⟩

private def legal (b : Bool) (A B : M) : Bool :=
  decide (Q b A.c₁=Q b B.c₁) && decide (Q b A.c₂=Q b B.c₂) &&
  decide (Q b A.c₃=Q b B.c₃) && decide (pair b A.c₁ A.c₂=pair b B.c₁ B.c₂) &&
  decide (pair b A.c₁ A.c₃=pair b B.c₁ B.c₃) &&
  decide (pair b A.c₂ A.c₃=pair b B.c₂ B.c₃) &&
  congruent B.u A.u 2 && congruent B.v A.v 6 && congruent B.w A.w (l b)

theorem times_ev (A : M) (p : ℤ) (t : V) : (times A p).ev t=(A.ev t).scale p := by
  apply V.ext <;> simp only [M.ev,times,V.scale,V.dot] <;> ring

theorem matches_dot {u v : V} {m : ℤ} (t : V) (h : congruent u v m=true) :
    u.dot t % m = v.dot t % m := by
  simp only [congruent, Bool.and_eq_true, decide_eq_true_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have e : m ∣ u.dot t - v.dot t := by
    rw [show u.dot t - v.dot t =
      (u.x-v.x)*t.x+(u.y-v.y)*t.y+(u.z-v.z)*t.z by unfold V.dot;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _) (dvd_mul_of_dvd_left h.1.2 _))
      (dvd_mul_of_dvd_left h.2 _)
  exact (Int.modEq_iff_dvd.mpr e).symm

theorem expansion (b : Bool) (A : M) (t : V) :
    Q b (A.ev t) =
      Q b A.c₁ * t.x^2 + Q b A.c₂ * t.y^2 + Q b A.c₃ * t.z^2 +
      2 * (pair b A.c₁ A.c₂ * t.x*t.y + pair b A.c₁ A.c₃ * t.x*t.z + pair b A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

theorem move {b : Bool} {n : ℕ} {A B : M} {t : V} (e : legal b A B=true)
    (h : Point b n (A.ev t)) : Point b n (B.ev t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,a⟩,d⟩,f⟩
  have hn := h.norm
  rw [expansion,e1,e2,e3,e4,e5,e6,← expansion] at hn
  exact ⟨hn,(matches_dot t a).trans h.odd,(matches_dot t d).trans h.mid,
    (matches_dot t f).trans h.last⟩

private def read (b : Bool) (A : M) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let B := readM data
    legal b A B && read b A k (data >>> 108) (B::L)

theorem read_false {n k data : ℕ} {b : Bool} {A : M} {t : V} {L : List M}
    (h : Point b n (A.ev t)) (bad : ¬ Goal b n) (ok : read b A k data L=true)
    (w : ∀ B ∈ L, PairAt t B) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro B hB
    rcases List.mem_cons.mp hB with rfl|hB
    · have pt := move ok.1 h
      have le : 0≤c b := by cases b <;> decide
      by_contra! g
      unfold PairAt at g
      push Not at g
      exact bad ⟨_,pt,show ((readM data).ev t).y≤1 from le_trans g.1 (by decide),
        le_trans g.2 le⟩
    exact w B hB

end Lifts.Pent

/-
Checking the sign tables

For each listed factor the certificates are grouped by the least
modulus at which a sign contradiction is available. The lookup index
assigns a record to every finer cell. The checks require an empty
list of exceptional cells.
-/

namespace Lifts.Pent

private structure Record where
  q : ℕ
  x : ℕ
  z : ℕ
  data : ℕ

private structure Entry where
  p : ℕ
  q : ℕ
  records : List Record
  residual : List (ℕ × ℕ)
  index : ℕ

private def valid (b : Bool) (p : ℕ) (o : Record) : Bool :=
  read b (times (frame o.q o.x o.z) p) (o.data%32) (o.data >>> 5) []

private def hit (e : Entry) (x z : ℕ) : Bool :=
  let k := (e.index >>> (10*(x/4*(e.q/2)+z/2)))%1024
  if k=0 then decide ((x,z) ∈ e.residual)
  else match e.records[k-1]? with
    | none => false
    | some u => decide (u.q ∣ e.q) && decide (x%u.q=u.x) && decide (z%u.q=u.z)

private def ok (b : Bool) (e : Entry) : Bool :=
  decide (0<e.q) && decide (e.q ∣ 46656) && decide (4 ∣ e.q) &&
  e.records.all (valid b e.p) &&
    (List.range (e.q/4)).all fun i => (List.range (e.q/2)).all fun j =>
      hit e (4*i+1) (2*j+1)

theorem exclude {b : Bool} {n : ℕ} {t : V} {e : Entry} (h : Seed b n e.p t)
    (bad : ¬ Goal b n) (test : ok b e=true) :
    ∃ u ∈ e.residual, At t e.q u.1 u.2 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with ⟨⟨⟨⟨a,d⟩,f⟩,v⟩,all⟩
  obtain ⟨i,j,hi,hj,atCell⟩ := locate h a d f
  have w := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  unfold hit at w
  dsimp only at w
  split at w
  · exact ⟨(_, _),of_decide_eq_true w,atCell⟩
  split at w
  · contradiction
  rename_i o ho
  have mem : o ∈ e.records := List.mem_of_getElem? ho
  have valid := List.all_eq_true.mp v o mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at w
  have red := atCell.reduce w.1.1 w.1.2 w.2
  obtain ⟨x,rfl⟩ := asFrame red
  have p := h.scaled
  rw [← times_ev] at p
  exact (read_false p bad valid (by simp)).elim

private def pass (b : Bool) (e : Entry) : Bool := ok b e && e.residual.isEmpty

theorem solve {b : Bool} {n : ℕ} {t : V} {e : Entry} (h : Seed b n e.p t)
    (test : pass b e=true) : Goal b n := by
  by_contra bad
  simp only [pass,Bool.and_eq_true,List.isEmpty_iff] at test
  obtain ⟨u,hu,_⟩ := exclude h bad test.1
  rw [test.2] at hu
  contradiction

end Lifts.Pent

/-
Oriented seeds and ordinary indices

Both rows start at primitive, odd points of the smaller norm after
division by the entire square.
-/

namespace Lifts.Pent

theorem raw_six {a : ℕ} (r : a%120=47 ∨ a%120=23) : Raw false a := by
  obtain ⟨x,y,z,h,g,ox,oy,oz⟩ :
      ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=a ∧ x.gcd (y.gcd z)=1 ∧
        x%2=1 ∧ y%2=1 ∧ z%2=1 := by
    rw [show a=24*(a/24)+23 by omega]
    exact SevenMix.FortySeven.Parity.odd_seed _ (by omega)
  refine ⟨⟨z,y,x⟩,?_,?_,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
  · change 3*(z:ℤ)^2+5*(y:ℤ)^2+15*(x:ℤ)^2=a
    exact_mod_cast (show 3*z^2+5*y^2+15*x^2=a by omega)
  intro m hm hmy hmx
  have k := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hmx)
    (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hmy) (Int.natAbs_dvd_natAbs.mpr hm))
  simp only [Int.natAbs_natCast,g] at k
  exact Int.natAbs_dvd_natAbs.mp k

theorem raw_nine (n : Nona.Input) : Raw true n.a := by
  obtain ⟨x,y,z,h,g,ox,oy,oz⟩ := Nona.seed n
  refine ⟨⟨x,y,z⟩,h,?_,ox,oy,oz⟩
  exact (Nona.primitive_abs (x:=⟨x,y,z⟩)).mpr g

theorem initial {b : Bool} {p n : ℕ} (div : p^2 ∣ N b n) : ∃ t, Seed b n p t := by
  obtain ⟨a,ha⟩ := div
  apply prepare ha.symm
  cases b
  · apply raw_six
    apply (Nona.cofactor (a:=a) (d:=p)).1
    rw [← ha]
    simp only [N, Bool.false_eq_true, ↓reduceIte]
    omega
  exact raw_nine ⟨n,p,a,ha.symm⟩

theorem pentagon {y : ℤ} (hy : y%6=1) (le : y≤1) :
    ∃ u : ℕ, 24*(Nat.polygonalNumber 5 u:ℤ)+1=y^2 := by
  let u := ((1-y)/6).toNat
  have a : 1-6*(u:ℤ)=y := by dsimp [u];omega
  have s : (1-6*(u:ℤ))^2=y^2 := by rw [a]
  have e := cast_twice 5 u
  norm_num at e
  exact ⟨u,by linear_combination 12*e+s⟩

theorem convert {b : Bool} {n : ℕ} (g : Goal b n) :
    OeisA255916.IsSumOfGmPjPk 7 n 5 (if b then 9 else 6) := by
  obtain ⟨v,p,y,z⟩ := g
  have odd : v.z%2=1 := by
    have w := p.last
    cases b <;> norm_num [l,c] at w <;> omega
  obtain ⟨a,ha⟩ : ∃ a : ℤ, 40*(Nat.generalizedPolygonalNumber 7 a:ℤ)+9=v.x^2 := by
    rcases (root p.norm p.odd (by have := p.mid; omega) odd).1 with h|h
    · obtain ⟨a,u,_⟩ := seven h
      exact ⟨a,u⟩
    · obtain ⟨a,u,_⟩ := seven h
      rw [neg_sq] at u
      exact ⟨a,u⟩
  obtain ⟨i,hi⟩ := pentagon p.mid y
  have h := p.norm
  cases b
  · change OeisA255916.IsSumOfGmPjPk 7 n 5 6
    obtain ⟨j,hj,_⟩ := six p.last z
    norm_num [Q,N,r,s] at h
    exact ⟨a,i,j,by omega⟩
  change OeisA255916.IsSumOfGmPjPk 7 n 5 9
  obtain ⟨j,hj⟩ := nonagon p.last z
  norm_num [Q,N,r,s] at h
  exact ⟨a,i,j,by omega⟩

end Lifts.Pent

namespace Lifts.Pent.Sixth

private def b7 : Entry := ⟨7,24,[
  ⟨24,1,1,0x253b07ce92d2c1984f11e661e500c8d191c1f3832a6019ec9a3cc21ca018b189f04ea3c48241b807b6478a0120ca60204eb198c00156045261114020870f42a3f0bc6500b0ea54d7578cb01ce555b850054c4e47d701403973f5fd28b19ecb030376445149201c9fcf8d928094001e542d9ab24031103110fb1006fe9060ff71b9101022f50fe0ffee21060feb0a113101afa9041006ef90c0ff72810b1022f31008fff150f5900f191101022f30f98ff6f70fb8feadd10e0ff30d1041006e810c0ff71410b10230a900100f1f900100f00115100e7⟩,
  ⟨24,1,9,0x708db4d9c682805617f88af048065f31c831c402c59a75a8638a01c37d9c0c6e896502fe86bcfc112cb015882fe22bec906e44962a17d94008c946f3e36301298d24500d673c94247039f9c18a02185f3b9d8018ca00e064b7a01094022a4ec40ac9001931710063844fe1070fff2410010db0510e101aef1010f97090f290271910b90931310390770f0f5904afb10e0fdefa0f70fd700100100ed31060ef7040fb100f1e0fa10b719110109aef1058f9ef70fb8fbb19110109aeb9020f8701906101b0a11310427⟩,
  ⟨24,1,17,0x1acd95aa23813129e6c6005b510a45004b03548c0416db1d0d85a490411caa69ea16918034ca6e0909b920d41a1934e26e2c0609080afbc5003298eb4690028f8d565e27a940689906a488432c071637b028245a8c3a5e89002e0003bd92dcbf1608d741400090370500814187099021066e38fa0eb2ec1130f2aeb8fe0f17018fa101af61130fa2f30fb0f6f090f29056dd1038e6af51020f7f1e1061152f61130fa31290410d7078f41056ec10b0f330b107107ef110a8f66dd1038e6aef0fb0f3eeb10a8f12fb10b8fdf0b107107f16900110ae490e0eda8⟩,
  ⟨24,9,1,0x89c17a5c55612c10ba3744b396500611f378b8a1b058008fc4896120a00c57a22e50bd4481504af5d7a8900ce1151fe208054122bd31100394d5cc9f451ff02580b8a1b17754acb0117261251e984a019e6ba2ee86596020e0c0866698c900700d32613194035308ea33c21203a22b7dd2c24043943129041027078f40fc6ec10b1042f30fb0fdf1c8fa0ff6fd910106af50fe0fe71e0fa0feb0a113107302107102724100101afb10e105eef1059016f70fb8fd319110106aef1039006eb0f58fbafb10e105f0b107102ef110a903edd1038ff27⟩,
  ⟨24,9,9,0x752930e111240af90fa9bc2225804d52118383e25027f0ce53787c4b00833181416587a501b815705018c310b8195c4a05fa58ec282b896011cb74769c430026548fb10801ceaa491155c906aaa1f1ab900289be80e8eadc8a00a9039395261403a7b0541c20294045aa3815720031048fe0ff0ff71810c10dadd10e0f83030fb8fff090f28fdf2d10611330b0fa9026f11078fdf2310e1126ef0fb0f7eeb10a8fbafb10b90370b105905f0f1079092dd10e0f830d1071076f29000fa2df90e0f97110fb1046fe906100f1b910110a7⟩,
  ⟨24,9,17,0xe55704b6ea24061943a4dc517c60112349e0517c850254a2a68a7c8a01834e46d469e762582d912d5cec801fead0dc1a7ac4cc0444d186add8940394605926f44a5e858044a9cf53f0901c67158c5058a8fd18c048a9318c1c6060315e838e035fb3a545e9006936a3f180719491310390ef0f0f59062fb10e100ef50fe0f7ee21060ecb0a11310eaf69040fa71f900115f0a11310eaf31008f77150f590b71911011830d10410a6e810c0f371410b1133110ff10b71090c110aee90e0f82fc0fb0faee20fa0e8ee71100f3f0d0fc1076e80f40ea6ec10b0f53040fb1016e21060ed71911011829⟩,
  ⟨24,17,1,0x3d79410042e66382f84802c27b8b029e8503f57474a493d0b018a7b70d98c602c580ec61b3234058b004bd18a14d14905e8c415e8b92039048554c2dcfa48050881e6653e8b0083a956c7011ca4303c186009c70a900100f1f900100f0011510eeef0ff0feef70f28f5ae710b90670d1071056f29000feadf90e108f021071056dc1000feafb10e108f020ff0fef180f40f8b2310e10b703104902ef70f28f5ad3106102715100100f00100100f0011510ee7⟩,
  ⟨24,17,9,0x23c1cc6d62f4a048d4412443f1402c19aea1a21002a0000004a9e2b3b0a02400002e004005392021f24d780540e041cd06918a1072482a0f1dc4c701ef4511af47017a981247139402a063ae101b94216bc914a0043844478719ca01aea6b858f23398041eb072428ff44a039ab7d71ea9b16029e070a456001402c026634c0028083104eb8fe0f6f018fa0fd2f611310a2f50fe0faee21060f8b0a113111af69040fef1f90010b70a113111b12904109f078f40faeec10b10130b107108ef110a9026dd1038f4b110ff10571090c10f2ee90e102b070f90fd6eb0f58f12dd1038f4b03104903ef70f28f2ad31060f368⟩,
  ⟨24,17,17,0x28ba6526bc1400780d7684eaf030059c24c0f422016ff8ae280868200e3f1813c1a18093da180270a35dd20772402cd42f3b00ee580c202ae15e3831c3fa82bc8018b7a6bf180846a8a011c6ed1040f5700100100f1411311bb0b10590b70f107910add10e0f130e10710ef00100100edd10e0f12fa0f70f5700100100ed31060e47110fb1086fe90610271b91011f3030fb8ff7090f28fc72d1061242ef1058f7ef70fb8f5b1911011ca7⟩,
  ⟨24,1,5,0x188d0633e380ae6c4d4600a321b840419d258e0e0291d5d884034922d46021202af8e197b2d120840320fd2d240940d88f5b4ea88009341db1188e16029d2de6b6ea9140dd1b26b6b8c280742f6915cbd309409f53a8e18070074a7705000622e8951804f315331403104cf68fe0fe6e38fa0f96ec1130fcb020ff100ee810c0fbb2310e107f149021047018fa100ef61130ff2fa0f70fe700100100ed31060f6ef30fb0fd7090f2900edd1038f82f51020fd71e1061062f61130ff30b1071026f110a8fdedd1038f8305904100eef8f40fbad810b0f830b1071027169001056e490e0fb69⟩,
  ⟨24,1,13,0xc2ec2db7e9281684f111e546500c7cd91c16d8e226033ec9a23c96ca018b415d15fb4a4502652b963318901a23b392861762b8d0049c7517dc1d16020ced28d1224381f8d9b80848014b0ea5578cd74b0054c4eb808f94028b1084f64214903414ff20c429402ba348047e76140063322729a428033903110fb108efe9060feb1b91010ff098fc10571f900110b0a113106afe0ff0ff71810c10dadd10e0edaf31008f97150f590b71911010eaf30f98f8ef70fb8fa2dd10e0edb0d104106ee810c0f371410b10c2f69020fb6e39060f071411310ba7⟩,
  ⟨24,1,21,0x1c236d3671a0a01585fe22bc1201f1da63638e083a1d48618e28060df67031ba25940bfa1af3f044b2c05620bf88afb241b91258a85f6500232517d78d8c048d98914032eda91009b7a8c3038081445120140ba03684038020dbf6c280794f4008a18c2409bb20151083808831c4fe1070fef2410011fb0510e1042ef1010f0f090f2906f1910b915b13103910f0f0f590c2fb10e0fb6fa0f70fa700100100ed31060d8f040fb102f1e0fa11a7191101162f51070f6f1690011471b90e1182ef1058f16f70fb8f73191101162ed9040eff0790c107b1410b11128⟩,
  ⟨24,9,5,0x3684eac501453b42561003b47ea9ab8100ec5f52697024030d390591d4bd1405b228c3f1c05fab96e47546e2c111bf2317a400a4331305000621de480df21000930ef2407347127d49a2401b41018232a30a91d4a03480e2fc23a940407641e30c0ab7aa3140828c51310390570f0f58feafb10e1036f50fe0fd6e21060fbb0a113109b098fc100f1f90010630a113109b0d104103ee810c0ff71410b1092fc0fb0fcee20fa0f7ee71101006f9107100f1f90010631190e109b0d0fc100ee80f40f66ec10b0ff2ef9000fcf16900105700115107e8⟩,
  ⟨24,9,13,0x2d48abc500c8b8ebebc1201f1da63638e083a1d48618e28070cd30fce0c0e0dc710058c7bb6af1c1a44f8e15e400232305846131cf51607c401b000292edf2c05b0057c4ca82007087a8bc6021d46e63407041c721a0c04bba2d180c065cf6c101c011984fe107101f24100113b0510e1072ef1010f6f090f28ff71910b91131310110af0f0f8904b051129092fa0f70f9700100100ed31060e9f040fb0fff1e0fa10e71911011330b1071086f110a8fc6dd1038edaf51070fcf1690010cf1b90e113aef1038f7eeb0f58f12fb10e1036ef1058f8ef70fb8f8b1911011329⟩,
  ⟨24,9,21,0x9065438af2013cfdb3795e480f542910d9356503031d412446acb00c33181416587a501b815705018c310b8195c4a05fa58ec282b89603a0af03c67e300247215507020d3a492d5409045d5708029df4e79a2848022277a4509001c720700168c444808907000c956c240891dee10071048fd1000fdf2410011fb00115107ef50f80f3700100100ed810b0e13020ff101ee810c0efb2310e123eef0fb0ef6eb10a8f12fb10b900f0b10590b70f107910add10e0e6b0d10710def29000f36df90e0e93030fb9017090f290272d106129b110fb10cefe90610031b91011e68⟩,
  ⟨24,17,5,0x82dd8df1c1b79c8a7c8b6500c1427aad012e5011ad55a825c9018b6670c95b0403e34f5352240a0173d649424707ee1c18a021840a355961c305002819bec3040a015bb2a440235ea68c0e0209a6882ab087ca05ef07e5a8e025cf81a7fc10026f0252a820013986ed9040fef0790c10ab1410b10b3030fb8fdf090f28f7f2d10610dafe107104f24100107b0510e10a2fa0f70f8700100100ed31060faf110fb0ffefe90610331b9101116ef1059006f70fb8fa3191101102ed1040fef00100100f14113111a7⟩,
  ⟨24,17,13,0x65c162007e86d032c0900ac1f6c3ff5c901683f1085eb9402a229bb41e4b5ca04da376c016b9403787182845b920d15244e00b7280509138489000620ab9406351ac004982ae500cdc7994056205002bc1c401d2814080b4aca021b8188a0441b86011471310390cf0f0f59002fb10e1066fa0f70f6700100100ed31060ebf0d10710bef29000f7edf90e0f8afc0fb0f9ee20fa0ebee71100fd6fd1000fef24100113b0011510ef0d0fc103ee80f40ea6ec10b0fc305908108f1f900110aec10b0fc3021071066dc1000ecafb10e10668⟩,
  ⟨24,17,21,0x2e10f8c5037e5e5828c1202064794348e0c8550c012eac20fc50900be50bcb911422c04d5ae0a8a12017cb0e47b6284580834118de280120e5e5248007a80178c039af3e69670080a03f78b27e0101400df3c38e114120fe6374617024051905098fc105f1f90011b30a113116af30fb0f17090f28fdedd1038e330d10410dee810c0f371410b11a30b10710e6f110a8faedd1038e33110ff10df1090c1176ee90e0f9ef30fb0f171c8fa1152fd910109eef1038f36eb0f58e6afb10e1066f59000f671f90011b30011510ee8⟩,
  ⟨24,5,1,0x5b57f76a8200f8bbec813f05011770016f3a47200cc00216a0472005545104aad20020d88fc3c63c92096cefd500792805c7869675002417ad581e00400e6255c202f071007004e7571d41c11c1aa005be311204110ddc98dc9200c1b8601147020ff1006e810c101b2310e1046fa0f70fdf00100100ed31060ff70d107101ef29000feadf90e101efc0fb0fe6e20fa0fdee7110101efd100100724100101b0011510470d0fc0ff6e80f40fc6ec10b100b0a900100f1f900100f001151046f51059006f1107901b2310e10468⟩,
  ⟨24,5,9,0x6ca2fe318037f746c6380d0dca91400972000021f4e7048f8ca025aaccb38c4b8a00c3235fa152baa503450006e6f245e140dc800cce292f090150622a36e064024c3f065e40ca024876ea3f7b0c52b2c0425a2ee37248025631a0e300aaf5401c7020a26d44041b8604904eb8fe0f7f018fa1002f6113100afa0f70fbf00100100ed31060f06f50fe0fbee21060f5b0a1131082f69040fcf1f90010b70a11310830d0ff9047150f590631911010d312904107f078f4100eec10b0fbb0b1071056f110a8fd2dd1038f2f110ff105f1090c1092ee90e0fbaec9000f8ef29000fa30011510469⟩,
  ⟨24,5,17,0x2ab56871ef3ca027c9182d4a29402e67ba85f8b594073c996c7920071d1eaa53ecf12077e0af8a1c073200170ab9e900ab07180034553e500950f1b0280e6110677978c045c0a342f20084f867816342412a19a35784004596dccc0d8201cf921810ac680a038c2f51070f9f16900110b1b90e115f110fa90aef70fb8f7f19110114aec9000f26f29000f5b001151046fe107100724100119b0510e105b098fe105ee39060ecb1411311231310110df0f0f8908705112906efa0f70f9f00100100ed31060e16fa9040fd6ef90c0f672810b11ea8⟩,
  ⟨24,13,1,0x9ac4a7771c0fd6c1a66380b7a09a7bd24481f8ccec9a489004dea1156cf1ce502339ac7e0134a0112644a45ccc9018da382d8e0204e7028fbaa1265001e7268c47011c19b84074bb060394460f40757e564c06230ff38c011268151d51b94024f1c968bd240409870d1041026e810c10571410b107aed104101700100100f1411310b2ec9000ff6f29000feb0011510b7110fb0fdefe90610271b91010a2fa0f70faf00100100ed31061017071071047150f58fbb23103902b0d0ff8fff150f58fbb1911010a27⟩,
  ⟨24,13,9,0x9f1405047624060107efca4af080540e0178c03d40ebc600449ef311811d83118026e82f952b80a2c032056d2b55c500686f88a0310af68fc0f9f1f90010b6f6113106310900105f1690010930011510b6fd0fb8fcef70f28f4ed31060f26fd1000ff72410010db0011510b6ec9000f8ef29000fa30011510b702107104edc1000f2afb10e104ef9107100f1f90010b71190e10ee7⟩,
  ⟨24,13,17,0x1acd95aa23813129e6c6005b510a45004b03548c0416db1d0d85a490411caa69ea16918034ca6e0909b920d41a1934e26e2c0609080afbc5003298eb4690028f8d565e27a940689906a488432c071637b028245a8c3a5e89002e0003bd92dcbf1608d741400090370500814187099021076e38fa0e82ec1130fc2eb8fe0f07018fa0feaf6113103af30fb0f47090f28feadd1038e86f51020f8f1e1061182f6113103b1290410f7078f40ff6ec10b0f8b0b10710b6f110a8fbadd1038e86ef0fb0f16eb10a8f66fb10b903b0b10710b716900110ae490e0f4a8⟩,
  ⟨24,21,1,0x13e280a08ec480c030ed1c6c68e05c568d2f1c055c562f8d1c136125e5e380a3227bcc4604760c460103a831b96e4902e275b9499003ae27493dc9009b1a1269320070984eb8fe0fd7018fa0fbaf6113110aec9000ff6f29000feb001151126f5102100f1e1061062f6113110b10900100716900101b001151126f50fe0fd71e0fa0fbb0a113110afd100100724100101b001151126eb902100f0190610630a113110a7⟩,
  ⟨24,21,9,0x158c932e49765002a049a3e52ecb010002b36369d18cccb000081cfd8822248075e77d5b2f182c60047eb84002790c010e6180e4098c2010120234d18099b0007e9a3812168e180c862de4ad550240256e4ece040063bc0003fa8f2eca000043ce7049c2128065c87f77180911caed1040fc700100100f141131182f50fa8f770f10790cedd10e0ff3020ff1006e810c101b2310e11970d10710aef29000fa2df90e1006f30f90f4eeb10a900ee71038fab09902104ee38fa0efaec11310930a90010471f90010b7001151126f90fc8f9f1510a910add10e0ff2fa8fc0faeef8f40eeed810b0faa9⟩,
  ⟨24,21,17,0xbcd880bc918d8bd20179233a87e400a78a0831691c00dd318c300b56e101a0dc3008260580023ad392f45008802316cfc7008b9dc30217c3eae531a94b06b9113ff1b92010e8cc41ff05490618b838a0174d327f0c0a1509514020949060f70fc700100100f2d1061252fc0fb0f86e20fa0e5ee71100fbf0d10410c6e810c0f971410b118af9107100f1f900115f1190e1197040fb0feee21060f07191101202fa8f80f4f1f900115eec10b0fab0710710b7150f590632310391b2f50fe0f6ee21060efb0a11311828⟩,
  ⟨24,5,5,0x2d269c041180001d70aa63fce92581187db3140380ba94d5a705b0503f3f23d6c702051c36da08382261d597010901d511f64ee88070e5e9c0dd12011060015983539c20147155b12000d9ca0267432db04d9ca02158e6d0af045cb0207291c02e920214a8b8d5a8480348a9bf8050940415018edae61140888c7cb2b2c2801488cef1010fc7090f28feb1910b906f060f70ff700100100f2d10610aaed9040fcf0790c104b1410b105af69020feee39060faf141131082f50fa8fcf0f1079056dd10e0fbb058fc0ffeef90c0feb2810b10ab0d106903ef70fb8fc6dd10e0fbafe107101724100107b0510e1033040fb0ff71e0fa10571911010829⟩,
  ⟨24,5,13,0xb6afeed50401f177d9027e0a01eee002de748e401980042d408e400aa8a20955a400418de443c9c7240bd1d78038e480ce502e823031add01047015245e0ee1005c957800437260a0155cb46e400310280932f071008004e7571d41c11c1aa005be311203910ddc98dc9200c1b8601147020ff1016e810c0f5b2310e115efa0f70faf00100100ed31060e8f0d1071086f29000f7edf90e0f1afc0fb0fc6e20fa0eeee71100f56fd1000fef24100113b0011510470d0fc105ee80f40f06ec10b0f6af51058faef11078fa32310e115f05908104f1f900110aec10b0f6b1110590a7090fb9032e71100f569⟩,
  ⟨24,5,21,0x10e806ce6380b1de09ea730a01f18b25106052940ad391014038d741ce4d24805d1ce4e0c0194f06c038e018d4927a8072807284e01ca4e9c8007a80178c0307a8bc60096397700a2090529cee420d81401e0fae238144140428f86c180509c8f50fe0f66e21060e6b0a11310d3098fc107f1f90011b30a11310d30b10710aef110a8f5add1038e17110ff10e71090c1116ee90e0f2ef30fb0f3f1c8fa1182fd910101ef59000f671f90011b3001151046ed0ff0ef6f88f40f66ee90e0f2e7⟩,
  ⟨24,13,5,0x188d0633e380ae6c4d4600a321b840419d258e0e0291d5d884034922d46021202af8e197b2d120840320fd2d240940d88f5b4ea88009341db1188e16029d2de6b6ea9140dd1b26b6b8c280742f6915cbd309409f53a8e18070074a7705000622e8951804f315331403104cf68fe0fd6e38fa0f66ec1131063020ff1006e810c101b2310e10ef149021057018fa0fdef6113108afa0f70f9f00100100ed31060f9ef30fb0faf090f28fa2dd1038f9ef51020fe71e1061092f6113108b0b107105ef110a9032dd1038f9f05904102eef8f40f5ad810b0fdb0b107105f169001056e490e10269⟩,
  ⟨24,13,13,0xaf08cbd2d2008b32fa02c968580c3b69502822c85d4dc500a0203363a8c282bc7704501640c4d418704c989b808e02904e46d517a45250107c088dc8a4a0189a04c4187015c698808e0289d6718a8c701aa8e498519202850c6d0bd76c96050830ef44f328083906f90fc8f9f1510a910add10e0f4b110fb1066fe906101b1b910117ef50fe0f96e21060f2b0a1131103098fc10371f900110b0a1131102fe0ff0fef1810c113add10e0f4b0d104108ee810c0f971410b111af50fa8f770f10790cedd10e0f4aed0ff0f56f88f40f4eee90e0fd68⟩,
  ⟨24,13,21,0x7a69010167a52322404804d67f35a8382130fc9a350901c83931aa282bd8e31f8700823758405a19cb0a03906edd2c5ea68480d7aa1fa688012304f0400703708020df771b9c2f49031715048c019d8d0698890029a03db180629c2fe10710272410011fb0510e10b31310111170f0f890870511290defa0f70f5f00100100ed31060dbef50fe0f4f1e0fa116b0a113112af51070fa71690011471b90e11f2ed9040f1f0790c10db1410b116aed1038f16f10f58ecb0510e10b27⟩,
  ⟨24,21,5,0x2954668a0707aa8cd140e018acaab0e0e05735c7140125390591d4bd1405b228c3f1c06bdaca68d128dc3017cac749225e8580253a96e4514d10059b761004b4101c232a30a91d4a03480e2fc23a940407641e30c0ab7aa3140830c4ed0fc8f8f0f0f58f96fb10e10a6f50fe0fc6e21060feb0a1131133098fc0fef1f90010630a11311330d0ff901f150f58fbb19110113b0d104105ee810c10571410b10eafc0fb0fa6e20fa0f4ee71101086f910710471f90010631190e110aef9000fcf1690010570011511268⟩,
  ⟨24,21,13,0x7a69010167a52322404804d67f35a8382130fc9a350901c83931aa282bd8e31f8700823758405a19cb0a03906edd2c5ea68480d7aa1fa688012304f0400703708020df771b9c2f49031715048c019d8d0698890029a03db180629c2fe107105724100113b0510e10e31310110b70f0f8900f051129126fa0f70f4f00100100ed31060ecef50fe0f7f1e0fa10ab0a113115af510710071690010cf1b90e11aaed9040f970790c10f31410b113aed1038f8ef10f58ee30510e10e27⟩,
  ⟨24,21,21,0x126057cc308c50372181d9a118a00875c201c0f920401f807bd1340e019d1ce648d7a3839ec118fc7023f0a705b834905e978e757900208cbf0807f88adaf4403754ea8500ced154401c3860098afe0ff0fcee80f40e0add10e0edaef9000f1f1690011470011511270d0f9905f090fb90332310e12aef69020f9ee39060ebf141131222f50f80ef700100100ed810b0e6aef1050f571510a91b30510b90f7110fb10a6fe90610331b91012670e107112700100100edd10e0eda8⟩,
  ⟨24,1,3,0x1523e29c276481fcb0009204700010d829c50e031e6b754d86051e8a1090e00a3c681077cfc901a4aacd08a9200e239318a09314969d18240610e00f56050060d9c0abc120387a8bc6011a2cbb6a02a0a005c2d81c0e03d2d0aa0fc1007f14181402418b041051012e20fa0fc6e71100fd306109101300100100ed31060fab0d1041023180f410271410b102303109100ae09000fbae99060fe6ef1010fdaef8f40fdeee90e0ff313101102b0790c100eee90e0ff30d0fc1012e80f40fc6ec10b0fd3030fb900b090f290032d106105e8⟩,
  ⟨24,1,11,0x12970e76bd2411874007e0238230e000fc04701d365d9169be402d13804fe37ca00cd5cc3b4cd54c50240000b019d18044057014c88c0469070005e9cc801d3848fa499a46e583483839af48024a4625c000bc30011000a517346e94044d7e02f0c03cd7f78601715f01418ee80a04082f30f90f9b0d9001056df90e0f16ef9000f82e99000f6700115100efe1010feae810c0f5b2310e110b0590410331090c107ad810b0ee306109103300100100ed31060ebaf51020fab1e10610daf61130fcaf50f80fab00100100ed810b0ee2fd1000ff324100110b00115100f0d0fc10631810c10b6ec10b0f829⟩,
  ⟨24,1,19,0x137d24a7c9812580b8000c6f0c0bc27d000008b77224132000dc800e20624810a3df68eaed8499408c858e311c0532f4010ab44b4805e940042268e00de966e74d1001bfbd34601c83fffcd288401b98a684510900d7031c0506e06280a051d2c44c57d2dd8b0583f2e031e914048fc46d9a9900fc8c4d711c034044f69020f831c8fa115f14113110aef9000f2ae99000eef00115100f0710390631510a910add10e0e4f06109105300100100ed31060dcaf50fe0f7ae21060e830a1131092f31008f63150f5910b19110114f0d0f910a30d900109f2090e11aaf30f98f5af70fb8f7edd10e0e4f0d10410a2e810c0ed71410b1112fd1000fe32410011cb00115100ea⟩,
  ⟨24,9,3,0x907e10235472813da384134a8e580ac4f43808cf5e5836242e8269ebcb014555802b88a02202bd322300f519074a300dcf34e61c38276d245838800883625c000bc30011000a517346e9403cd7e02f0c034d7f78601315f01418ee80a03882f30f90fbb0d900100edf90e100eef9000fdae99000fdf00115107f07103902b1510a9062dd10e100f06109104300100100ed31060fcb0210110031810c107add10e100ef50f80fbb00100100ed810b0ff2fd100100324100104b00115107e7⟩,
  ⟨24,9,11,0x11d551a2818d63c56f8410b008a105612d2090508a94230e029132ecfe48c8061c96f2611002db2220eb19007e2f7116320023990b5cc5f8706bf04025a0806d154401c38603882fd1091022e09000f131690610bb15100109b00100100f00115107efa109100b00100100f2d106116eef0fc8f73150f590630510e1086f31050fbaf70f28f6723103910b0d0fc1042e80f40f06ec10b0fa31390010930d900105700115107e7⟩,
  ⟨24,9,19,0xf0003526a028070472a3630254d468860143181c2f4264024ce2f53070221740048224905e58028b88914019c85400ad2482e5003826640fd5d0b0203852b6b82f4a0050d2b2f001f96019af858037e584a0380dcde8b092034968933ed1007df3c4949e240419c5020f90feb2410011cb0510e1086ef1010f2b090f2901b1910b91771310110fb0f0f890870511290a6fc1050ff31e0fa115f191101196f30fb0f43090f2901add1038e4f03109105ae09000e6ae99060f171110110e2ef90c0f7f1190e1126f90f90f82e09000e6aee90e0f828⟩,
  ⟨24,17,3,0x49a40606dd8810053110819f2210280280fc00a53154d09028401349d8b080135671c2f8d0900ea075e300c720d300d4091c03ad80c40c60102a7a6450246a2d85d8704085a49761000a0217a34b470461878803fa23ef198e0840f7c111c080944ed1010fe3078f40f7f1190e10b70b1071062f110a9062dd1038fd70b0f90fcae99000fdf1b90e10df06109107300100100ed31060feafe0f90fb324100104afb10e10a2ef1039002eb0f58f66fb10e10a2f30fb0fb3090f28f72dd1038fd6f51020ffb1e106107af611310cb04105103b1e1061086e7110108a9⟩,
  ⟨24,17,11,0x1ff5c1faf8804ce8a2e65f12023f3383b509001fa1043ca1240356281e0702807e007cc6070400e5a080d0ad1c0282d78780501125508c7f140bc00e2012bc1c401afb6018988c0569e0012618900408ab49b10e0141b8605103020f90fbb24100110b0510e10b6ef1010f8b090f28fa31910b912ef69020fcb1c8fa108714113116aef9000f82e99000f670011510ef0710390631510a910add10e0f9f06109109300100100ed31060efafc10510231e0fa109f191101166f50fe0f931e0fa10930a113111af20f90f4b00100100edd10e0f9f03109107ae09000f12e99060faea⟩,
  ⟨24,17,19,0x92d2a04e04132c11242e312a4010aa6d10b46f2500efdf69fcde4a010575eb28dd687c582f8cb4e625a8a008060d7ce6a7ccb04e012f9901a8960324a9a7ebd783818970002f0c00100000a5597bc803e001ef001fe94400c92cd7f78601f15f01418ee80a048c2f30f90f0b0d900109edf90e0eff13103911b0f0f5903efb10e1052ef9000f2ae99000eef0011510eefe1010feae810c0f5b2310e125b05904107b1090c1152d810b0e82ed8fc0eeaf890c1032ec10b0f72f50f80f1b00100100ed810b0e8303109108ae09000e6ae99060f36fd1000fe32410011cb0011510ee9⟩,
  ⟨24,1,7,0x685cde34ab4a02bbd990f156940352b00004f62c6c4e4c0103e000017102922726811149a280017b948a04b00004a8310af496021d35243b2280e09b7563849012131d24db70907238189f47a140298690e4bb54c4006deb894c7022cfad7d87c805a1aef8a011e959424bcf09010b344368a1202d34ffaf9a900cf0197671c0710c3098fe10331c8fa107b14113106b109001052e99000fa300115100ef50fe0fd2e21060f730a11310430210110031810c107add10e0f66f31008fcb150f590631911010870d0f9103b0d90010332090e10a70d104103ae810c0f971410b1072f31050fc2e38fa0f7f02910102303104900af70f28fc6d31060f329⟩,
  ⟨24,1,15,0x820c381458241c046ff48b0480c182ab11e38243f0de3c7010f6d4cbe1f80c25827a8acd1500184c01289dc702470438ff9c00d92020caa9c77575414501a66a9ce87020106449a6977cb05b5e9c538e03089e43043986021c3020f9100b24100116b0510e102eef1010f53090f2904b1910b90f71310390c30f0f59086fb10e0fcb1090010aae99000f2b00115100f1290410baf890c0fc6ec10b0f33031091022e09000ebee99060f32f69040faae09000ebf0a113106b030fb9023090f2904b2d10611c68⟩,
  ⟨24,1,23,0x11055b24cc800fd3409a999202942906750739400a881f4b509a2c0644fe7c128f29208a653abe1e528047067599bc682818de9c0fde0480c11800292895eae248026b001d144701203140054424402f3860076410400c96c9d58584f240e02614ef09e50067a39c8401812ceb0803012ac680a04044f30f90f330d90010c2df90e0e13109001102e99000eb300115100efe1010fdae810c0e9b2310e1222fa8fc0fa31090c10fed810b0da306109106300100100ed31060d52f30fb0f3b090f2907add1038ddef51020f531e10611caf61130f7af50f80f5300100100ed810b0da309902109b1c90611b2ec1130eda9⟩,
  ⟨24,9,7,0x150015d15c601206a3ba28102a2b6cd0380d007e34b638372fc0e9d85b0b0147a0360758ea481c73f21b3a8901ab6e5ec503fe9ab51d900290f26090c68eee5000c6dfe4493e8b00881e43040398601a09e4304398601983020f90fdb2410010ab0510e105eef1010fb3090f28fd31910b90af109001052e99000fa300115107f1310110630f0f8900f05112907efc10510131e0fa106f1911010cf031091042e09000f66e99060fcb0b107105af110a9002dd1038f66f68fc0fc2e09000f66f6113104a8⟩,
  ⟨24,9,15,0x1dcab34981001deb54d13024091f93581342017bce4a9a3808742328fea0ae2803f931c6803a5002772a80269da200349cf340014512048d273cd1451203a0c126eb70082bc580063bf9da40578c011b39e6a474805b31ae2f8e0114a4c51c79050a040d72a85710013b8642a40e0e3760c020986f30f90f530d900107adf90e0f0b098fe105b1c8fa10f314113113b1090010aae99000f2b00115107efe1010feae810c0f5b2310e11b30710390631510a910add10e0ef6fa8fc0fab1090c10e6d810b0eb306109107300100100ed31060e62f30f98f5af70fb8f7edd10e0ef6f50f80f6300100100ed810b0eb29⟩,
  ⟨24,9,23,0x37514a766e2414b28743da9b858102f609a190ee5017ad295bb88010afb6d99ffc6482c70ce71ef8ca0221b0ccccfca48b05be0c79c794916041ccde59560495b6580703de876634a01d8aac124c70620d9691f90038d4ac58e68864a010b11508599202bb821352eea69608c0907ee32003110313103913b0f0f5909efb10e0ffb109001102e99000eb300115107f129041132f890c0fdeec10b0f02f50fe0f52e21060e530a1131112f31008f43150f5910b1911011e6f31050f52e38fa0e2f029101093031091062e09000e16e99060edb0d0fc10aae80f40e46ec10b0f028⟩,
  ⟨24,17,7,0x90928d899201145bba01132500efe044956381080924501c97182181a298208601ef0f4a600701e0ec4c00e030c53ad018229f10401cffeff4b46c0a010b12abc4812020d353ff0d87038e54fe00912020e55208b410011880c06184b041051052e20fa0f36e7110103b130ff104af10f88f5afb11290b31310390830f0f58fc6fb10e107afe1010ffae810c101b2310e1142f51020feae20fa0f2af611310a3129041082f890c106eec10b10130d0fc100ae80f40f06ec10b10127⟩,
  ⟨24,17,15,0x180017dc611c800fc003ab4208e48021451fcc0a7f25812afaabb7e4d250366f37a0f89a4b0114361c51cd962503ede1c93392c4b013b41ad1287c904410ede68c10f9802a0d0efc18032148ce0701e48aa14fc705956278a008a5315454607c9bf8a8c04ed0ffacbb912079245134c4240831470610910a300100100ed31060e82f50fe0f82e21060f130a1131142f31008f8b150f590631911011b6f30fb0f4b090f28fbadd1038ebf0d10410aae810c0f971410b1152f51020fa31e106116af6113107af31050fb2e38fa0ea70291010daed1010f4b078f40fbb1190e114304105105b1e1061176e71100fc2fe0f90fa324100116afb10e107aa⟩,
  ⟨24,17,23,0x2e3a217b1f12019af9a3711f2801beb9886181854b102300a8acb44fbd1c1666c047e3805c82039971000bd18a3e2403340046e49847ca00548c7c3fedc8a01a8f0ef8860105b28e54621402a1ca4303c186009070210110231810c11fadd10e0e86fc10510031e0fa118f19110122eed1040f0b00100100f14113120aef1058f3af70fb8f3719110122eef1010f02ef8f40e82ee90e0f9f098fe10831c8fa116b14113120af20f90edb00100100edd10e0e86f50fe0f3b1e0fa11830a113116a8⟩,
  ⟨24,5,3,0xb8e4e5b2228b2c0340aea9b24006072764038b2502a460ed460111113ef3409a482a052fe70134a01711f5bb9c70620796268e04904bbe025d05821a6011f13b9d8434a009572295f558ca010da5926a82b198049258846c327b58b01ff360db3a7916023b4446b87100b5c79d25a20053982ef9000fdae99000fdf00115104706109102b00100100ed31060fbaf50fe0feae21060fd30a113105b0d0ff9013150f5900f19110106f0d1041022e810c0ff71410b105af51020feb1e106104af61131032ed1010fdb078f40fdf1190e1047110fc901aeb0f58fbafb10e10330410510131e1061056e7110100a9⟩,
  ⟨24,5,11,0x255618d5c8070ca5c98ab920417bcc460052b7170506160388026167100330486200abcc8803786200ab9988019ce607d67fc90220360d23fa4dc4c02dd438278e03957c70141be280a030450d0f9104b0d90010572090e1122ef9000f82e99000f67001151046ed1040f8300100100f1411310d2f20f90f8300100100edd10e0f2ef90fc8fbb1510a90b6dd10e0f2efd1000ff324100110b001151047098fc1032e09000f130a113108302101100b1810c10dadd10e0f2e8⟩,
  ⟨24,5,19,0x5891acac0200fde7286004002d4414321cd85009562c0f94890b011161659c318bce581adc0a321179cb020104d91dd24904e013c02671a4980290e4e03fdc75579060256059d9a9af20c00da85f19c3b08a000425b66573611803925158a20a96ca01341c7632d9203698cbc415369409a0e04eccf24061944f30f90f430d900109edf90e0e8eed0fc8f030f0f59092fb10e0fe2fe1010fe2e810c0efb2310e11eb05904105b1090c10f2d810b0e2aed8fc0f0af890c0fd2ec10b0f1af50f80f5b00100100ed810b0e2afd1000fe32410011cb0011510471110590eb090fb9056e71100ef28⟩,
  ⟨24,13,3,0x349343294702aaca9be414a160370e4888095a16d4c04428062637534d0c0872e691a1c031c67b11415241162301072d0226c4dc90079c99c0015793050052a2c000000f54052804f80e070803088bc1c401578c4e9016958b00676f5015b9140141b86038c3020f90fc324100104b0510e1076ed0fc8fbb0f0f58fbafb10e1062ef9000fdae99000fdf0011510b6ed8fc0fbaf890c1062ec10b102b06109105b00100100ed31060fdafc105102b1e0fa100f1911010b7031091052e09000fbae990610171310110330790c106eee90e10628⟩,
  ⟨24,13,11,0x12970e76bd2411874007e0238230e000fc04701d365d9169be402d13804fe37ca00cd5cc3b4cd54c50240000b019d18044057014c88c0469070005e9cc801d3848fa499a46e583483839af48024a4625c000bc30011000a517346e94044d7e02f0c03cd7f78601715f01418ee80a04082f30f90f630d9001056df90e0f86ef9000f82e99000f670011510b6fe1010ff2e810c0fbb2310e117b0590410531090c10dad810b0f3b06109107b00100100ed31060eeaf51020fbb1e106110af61131062f50f80f6b00100100ed810b0f3afd1000ff324100110b0011510b70d0fc10431810c1116ec10b0fda9⟩,
  ⟨24,13,19,0x4ec3a3140303c46280ee6e1020521c400cdf754b6282b69c2450130195248604221c18a020c299d18c28173a308500406653958018cb0047a43801092021e4ee8e134702f7ca83f007396042c68ff18c0dcd1fa118012984ed9040f3af88f40f431410b116b0d10410c2e810c0f371410b116af31050f82e38fa0e6b0291010b706109109b00100100ed31060dfaf69020f931c8fa112f1411311a30d0ff909b150f590b71911011cf0b0f91052e99000eef1b90e11df02101101b1810c119add10e0ebe8⟩,
  ⟨24,21,3,0x4d748a803900a5e762021c0233cecc4f420127a76311e84802827606c091f240451436c23e4807674382d882650242a0c6547008851118186cfc24067004ecc5c2200002b1bcd2d8720a00515858db10e40319d4300cb7a6bf180846a8a041ccf90fc8fbb1510a90b6dd10e107efa109107300100100f2d10610af0d0f90fbb0d900100f2090e110afd100100324100104b00115112711105106b01906104ae491010aef20f90f8300100100edd10e107ef30f90f830d900100edf90e107eef9000fdae99000fdf0011511268⟩,
  ⟨24,21,11,0x163286a4455f4b07b01e228c9003a68cccb87599408b20fc03b446b3340518e824128e9694095005102c52d2c07b0839f4a31722c1800d85972400e611e51be3cc09200b1165b911328036a60cb0fcaf72c02d4a1704ed5ee600c21e83a232620125dcc1fa4c4803bf0a8a04148ed0fc8f430f0f58fd2fb10e1092ed8fc0f42f890c107aec10b0ffb0610910ab00100100ed31060f0b0d0ff9053150f5900f19110119f0d1041092e810c0ff71410b113af31050fe2e38fa0ee30291010ff0b0f90ff2e99000f671b90e11971110590cb090fb8ff6e711010228⟩,
  ⟨24,21,19,0xf0003526a028070472a3630254d468860143181c2f4264024ce2f53070221740048224905e58028b88914019c85400ad2482e5003826640fd5d0b0203852b6b82f4a0050d2b2f001f96019af858037e584a0380dcde8b092034968933ed1007df3c4949e240419c5020f90fb32410011cb0510e10f6ef1010f33090f28faf1910b91d31310111030f0f8904b05112913afc105101b1e0fa112f191101216f30fb0f1b090f28faedd1038e6b0310910a2e09000e6ae99060f471110110eaef90c0fdf1190e1196f90f90f4ae09000e6aee90e0ff28⟩,
  ⟨24,5,7,0x825969381c11e13b9c70400e2aea354300b579aa8601c5d94ad4281436a54500b82ad44054301d18c01948497b0a8c3819f9c301881e43040398602214e1c8281880384906043be15cc0c070380c08388315100106300100100f001151046ed0fc8f9b0f0f5901afb10e100b04105102ae20fa0f66e71100fbaf91038ff2eb10a8fbb2310e10d2f51020fdae20fa0f5af6113100b130ff1052f10f88f96fb112901efe1010ff2e810c0fbb2310e10d3111059063090fb900ee71100fba8⟩,
  ⟨24,5,15,0xc47aa535d2012913414aac574600e02c3c9c8184801e696c107018be335fc74c2482a0cd1874701a1cccb89151b8b00abb705e8e029026a3a90879b6501d1aaa9a9536cb004fc86cea32c901ffdc89006594041862facde208062a3750a010268202f8cec16081a019e78200129c7110fc90a2eb0f58f12fb10e100b03109103ae09000ebee99060f430410510331e1061146e71100f42fd1000feb24100116b001151046f50fe0f92e21060ee30a11310ab0d0ff907b150f590b7191101136ed1010f43078f4101b1190e10d2f51020f931e106113af61130fe28⟩,
  ⟨24,5,23,0x54f51880b03e688180703924e151c03116aa1c380c8f95ecb2a1c1e9f0e20062d102b276402e034400349492412045801502f200831488c03eb9e6403badbd403cc701880480c1a8e038c2071b84c9072cc0007bd0e00199403889e4304398602203020f9100324100122b0510e106eef1010efb090f290571910b919b098fe10931c8fa119b141131173109001102e99000eb300115104706109107b00100100ed31060d6302101101b1810c119add10e0e16f20f90f1300100100edd10e0e16fa9080fcae09000e171410b114a8⟩,
  ⟨24,13,7,0x99d539bcb4f2802b9e6f6269e50060961dd149d5e5831f6c462cc8014eaf081859c4010441dc63423807ab85c501571b60e72309046b888755181403203a757c65cc901815f261a900104c80e4366ee960519a1ca91c0538c2f90fc8fbb1510a90b6dd10e0fd706109106b00100100ed31060f62f50fe0fc2e21060fa30a11310db02101100b1810c10dadd10e0fd70d0ff9033150f5900f191101106f31050feae38fa0f4f0291010a30b0f90ffae99000fa31b90e1102fd1049013090f28faf2d10611068⟩,
  ⟨24,13,15,0x52036c381241e811b8a30090447a408a40298563a914801046e96f4282665ab12b4488b020c4714a147049846244290021c3041565c69a4801058563e9a68b00551ca734607e2a1c9269001a0acf830323238801a09e26a0c0b97e8b8180429ccef1010f5b090f28fdf1910b9152ed0fc8f230f0f59032fb10e103b1090010aae99000f2b0011510b71310110cb0f0f8904b0511290cb1290410daf890c1026ec10b0f8afc105100b1e0fa10ff19110117f03109106ae09000ebee99060f62f69040fcae09000ebf0a11311028⟩,
  ⟨24,13,23,0x11055b24cc800fd3409a999202942906750739400a881f4b509a2c0644fe7c128f29208a653abe1e528047067599bc682818de9c0fde0480c11800292895eae248026b001d144701203140054424402f3860076410400c96c9d58584f240e02614ef09e50067a39c8401812ceb0803012ac680a04044f30f90efb0d90010c2df90e0e83109001102e99000eb30011510b6fe1010fe2e810c0efb2310e1292fa8fc0f831090c115ed810b0dfb0610910ab00100100ed31060d82f30fb0f13090f2900edd1038dfaf51020f631e10611faf61131012f50f80f1300100100ed810b0dfb0990210ab1c90611e2ec1130f729⟩,
  ⟨24,21,7,0x150015d15c601206a3ba28102a2b6cd0380d007e34b638372fc0e9d85b0b0147a0360758ea481c73f21b3a8901ab6e5ec503fe9ab51d900290f26090c68eee5000c6dfe4493e8b00881e43040398601a09e4304398601983020f90fa32410010ab0510e10ceef1010fbb090f28f671910b910b109001052e99000fa300115112713101106b0f0f88fd3051129112fc105103b1e0fa103f19110114f03109108ae09000f66e99060ffb0b1071092f110a9056dd1038f82f68fc0fa2e09000f66f611310e28⟩,
  ⟨24,21,15,0x11055b24cc800fd3409a9992028e15aa2e4d12015081f47909a2c083d3f1e13a0ad7960200fc0611c062251a7d6f024162da710f5e0501012004840b41b8e00dfeb200005d8a22c064af2529180200e13b50e89d2c00e27601f5be500c5b0e7c60d82014b26242804ac680a02846f30f90f1b0d900107adf90e0f7b098fe104b1c8fa10c31411311d31090010aae99000f2b001151126fe1010ff2e810c0fbb2310e12230610910bb00100100ed31060e9302101101b1810c119add10e0f66f50f80f2300100100ed810b0f0afd0fb8faaf70f28ee2d31060e928⟩,
  ⟨24,21,23,0x235483032f940803f2a7689378f316086c76f0f50a22c0331dd8be554a9209301884ca952808a8029961b201068016243413260062243bf0600c8523381c075d863e09a76281297b0a8c380441e83a232620125dcc1fa4c4803bf0a8a0498aed0fc8eab0f0f5904afb10e106b109001102e99000eb3001151127129041152f890c103eec10b0f5af50fe0f42e21060e830a11311ab0d0ff90bb150f590b71911012670d10410fae810c0f371410b11daf31050f7ae38fa0dff0291011130b0f9104ae99000eb31b90e1273111059153090fb903ee71100f5a9⟩],
  [],
  0x120240fc1b11c230f81a118220f4190d8120b4090d4110b0080d0100ac07114210f018110200ec1710c1f0e8160cc0f0a8060c80e0a4050c40d0a0041081e0e4151041d0e0141001c0dc130c00c09c030bc0b098020b80a09401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check7 : pass false b7=true := by decide +kernel

private def b11 : Entry := ⟨11,48,[
  ⟨8,1,1,0xfc90808ced1c280d117d83068401d6dd10d0700516a4d20e23807fc0ef887006681310c60804200ddd00e048c4acc3882813d9c82f0a09008ca343024c802068e041c8cf9924dc804307ad409b920087695680b0194001d36af20124091948f80fd0fef060fa0ff2f11040fd7010fd1006f8906100b16904103b070fd100ef28fa0fdaf89041013011030ffef11048ff30f106903b080fd100706106100b0f104103af91018fff091079022f11040fd70110490070f101902ef11040ffef90fe8fe6f71078fff0f1041013010fd10070f104902ef11068ffe9⟩,
  ⟨8,1,5,0xcbe88e88f201296e5311e400f0816946e38161a203a94800508d7761d2382182ecb03a4900876aa52ecc4900153ed18198940490b006655e3011026b8ba2f0a00c02e982708c00042c8d056110028b6a9318950940106bcab9710249070376fc0490019da2d71ee90007e0609f1c09290cf90fd0faef29060f8707904103af80fd0faf060fa1022f11040f5f010fd100ef89060fcf1690410ef070fd1046f28fa0f6ef89040fd7080fd104706106103b0f10410b2f91018fc709107906af11040f5f01104900f0f10190a6f11040f86fa9000fbf10900109b0010b1017010fd100f0f10490a6f11068f869⟩,
  ⟨8,5,1,0xdd2589a302899c4164d090118ec960dc702c49059b8e0321bc45934600b1d5da68e03790768dd8e0b584c3f4bb240a48a62e13846011a1705611003eaaa4ad8c0862dc4145b24071b1a6dc160e047a96dc1620075120dc5c4a42804d0000db7a7ad0a008b5d800fe3d0481471142f90fd0fcef2906102307904101f0b10010170010010170010b106ef80fd0fd7060fa0fc2f11040ff7010fd0feef8906103b16904105b070fd0ff6f28fa0faaf89041033011031016f110490170f106906f080fd0fef06106103b0f104105aff1049026f11018fff0f104105b070fe8ff709107905ef11040ff6ff0fb8fd70f101903af1104101ea⟩,
  ⟨8,5,5,0x79ab240c0974d2c481c0747dac2d78201981bf030a0dadc00888300e9227650510c0855961111c01f78b1fafc20115810210155810210074a061eb2c9a30157920dc134900f7b0be05033d8ddc0c0490748802118c702f801a401a8e01a5410908c0334288658c04ab50c0929c5010fd0ff70f10490caf11068fbaff0fb8fcf0f10190b2f11040fa707101905ef71078ff30f10410ab01103101ef11048f9f0f10690e6ff0fd0fcef88fa0f86e99040f42f90fd0f96f70fe8faaf11088fbaf80fd0f8efa1060ff2f11040fa7070fe902f0910790a6f11040f7efa9000fbf10900109b0010b106e9⟩,
  ⟨24,1,3,0x628f99b5ac241738f8ad935850040ada3b2c8945005876f41c1c98b020db4c69bbd084806afc5c501bfa294a4604501d9a03d92010ca648d1cc6093d26006da63ca4427a4c00ce0395e09ac90486d868613594021c15a7ae73f330b00584284d27aaaa1a040706773bf7514074e0a2292724032982f30f30fdad31048fb6dd10e8faee10fc0fc2f41180ffeec1070fc3030f7100b2d10d906ad31138fc2e81090fd2ee0ee0fc32d10c104f0e105102af41180ff3411021077181091033120ee100ad310c0f9aea8f60fcb288ee1047141071012e890a0fdae68fa0fb72811710528⟩,
  ⟨24,1,11,0xb4d695bd1c19e33de7e380c35b6715e3837976dabc7010b0739cb286e483e5738d4e0dca0266c1ce2ca0dca05460e706a701b980484e748206ebd26501075810007381b9403e558ec00073801b98049dbea43c86cc60b0331481a2b908160292e3158207f834b01742cdd6a2579604ba659319de920336204213f24081047011081002d010c0eaf2811711431810910b3120ee106ad310c0eab188fe10ab168ee10a72811711430e10d1072d010c0ea319102109eeb1090f731b0fb90d72d119915711105108b078e8102ec19020e46eb0f70f5ae50fb8f4ad31198ec2f690e0fc334906117f1410710b2f21050f92f40e80f92bf1020e329⟩,
  ⟨24,1,19,0x74381318c1ce2c09b8eb05838056dd7408467250269f85dc4c801889f839349bd45e60257fb82d7b28a005a2000030c8586201d040014d20004092ca5810ac200142419f06c580b41d5f27e61a500893acb048fa436c11808f0ad5d89ee280822af0080b829b78380dd78700855250600a4358a12397d04afd380145b44000247ffb03000004d06662e0f4ab300623315b103906940b38e2f0af200640871d0f9116af58fa0f632091c11a701101101b3790612c2ee9200f37181091133120ee10cad310c0dbb0110e101ad61060de332107126b15904110aec9180f1b321071292f00f90f3b2a1061226dd11c0e5eea0f50ee3001001016c91160d56ef0f38f22d310d8dd6e71020eaae30ff0e8b030e69016dd1008e5e9⟩,
  ⟨24,9,3,0x91cdc3c98b24115ee6caf3165003b060ad9855d2581eaa2a0154e8cb020901d14a3cc45ac602419c36203c8a01677272d51459b8c0094d0caf03bd160384684a765cc640108363d0870106e11626dec9059601a6929120289adfefc8c08904a4ca2d6c09202f2db9ea53bd14010b52113f2003384d2110010430010010170012110c6eb10910131b0fb902f2d11990ef181091063120ee0faad310c0fdaff0f30fab390fe906b0510f904eef1050ff30791810a73e902107ae11020fd2ee0ee0f62f6117106315904103aec918106b3210710a2e30ff0fbb030e68f6edd1008fd68⟩,
  ⟨24,9,11,0x64bf5caa032406da42bfa50185808e04d0be30243414e62f8901d18f2ff41ca9d8581546a4550700e23a156d52d8a04fb52a3484314041024a199d85199406026578c94a13280c00d338548a0d09033baaa7081a1400890912856cb88310d042ee24a1c57616009082ac5a0e043f6c3c1807418b1810910e3120ee100ad310c0eeaf21050fc30c11810e2bf1020e231790810e30a90c1082ce1170f23030f70feb2d10d91a2d31138f3aeb1090fa31b0fb90bf2d11991deeb0fb8f42e51168fc32d10c117ee81090f82ee0ee0f032d10c117eea8f60f23288ee10bf1410710a28⟩,
  ⟨24,9,19,0x4b91935d1c0c9388f149445c6009227188db4ee5037220d6633b8a008f6d0e9875b86658023940e2e9044b0142a0fd5a46538b057923b8d7b1a16010cc25b374e15be50357d8912b7c901a18a589c31c0a05e2e41131c120311837164a730904c9039398e031ab1627a20d1401555a86af200811c2e10fc0e62f41180ffeec1070f13030f70ffb2d10d9292d31138e4b0e10510daf41180ff3411021336f21050f62f40e80ed2bf1020ce30e10d1102d010c0de319102112f181091163120ee106ad310c0dfb010f60fdaee0ee0ea2ba1070cbaf30f30f0ad31048deedd10e8e868⟩,
  ⟨24,17,3,0xd14c4a557fe2c11475c0652aa85803c7231c926dec583c2b6e836318a01d1e1d5035bac482fd967719830eb0d00bf913dc31e700b04ecf6b495a0140390af5876b9161985814131e17044901479a08d8194e4b0175ec917029c9603069ba76a7cfcf38c04b143df2f1a69600bfcf00889fce118053402196c4b280428871d0f90feaf58fa0f932091c117701101101b3790610b2ee92011470e10d10b2d010c102319102102ef00f90f9b2a10610a6dd11c10ff010f60f9aee0ee0f02ba1070fcb1c101104b1e0fa0fe705120116eef0f38f52d310d9046e71020fcae81091032ee0ee0f032d10c10ce8⟩,
  ⟨24,17,11,0x2765445b98801a8800629945417160ff00800259b90040b75ef61b88cca0771e8fe7e8233180399ac72b4a29f1110d06854da91a10018288c5307c73009a0a56002031acab3008115508c6dbd2c638c01c338760007b1279cc04fc0005cd278cc79603a4d195404b69b84c00e05e941e9259601901f8e46254e244c025ec12d13254c489c0430996ba5f287f9802fa2f4aef30ff300419431f0fb10aafd0f88fab1911d920eeb1090fd32891211f6e990c0fcb1590410c2ec91810833210711d31510910fb288ee105f1690c1146e81090fb2ee0ee0ea32d10c11beeb0f70efae50fb8f1ad31198fd2f50f50f3ace9000e8ae491610430690a10aac89060eaf0a117113af68f20f1b348fa1136ec1070fa29⟩,
  ⟨24,17,19,0x357f081b75240dee1ece000b81204869794f7bc50818044ab62a098e0d87d75568842830093a36204e406512c9a0d17ac9f33d128028cd4dc8222069b34186606c2b9cd366012518a82c9d5bd2b1605d30914c7c5800090b47000068b41e18a0614018a64f461f7f0900191b95e7f12049571452e5a1c5c4c04cbd42c00128b89a0257199cc8bf47e980f5dc309102ff2c03104cf30ff8f4ad310d8e672311c12f3010f20f72d60fa0d9ace1070deae31010ea3198fa11130c920120ee81090f32ee0ee0e432d10c12aeff10e909ae50fb8e8abf1020cd2ff1010ff3378fa127b11920124b100f910732a0fa11df2311c12f3030f70fcb2d10d92dad31138eb2f310d0ff32d104927b2310e924a9⟩,
  ⟨24,1,7,0xcc5417bab08281fbca4f91e610580282691c97c13ea6015c1772dae7d4b020ca9c32632bae50166596e0870178dca6359cc440c04c8fbfbb61003206d18582b5dc2501087a9d6b1258b00b2e254dad2ba4b024739d3f1d19403a34d75e3a5c7a10c0204f1cae8e01bb294ac10e1204d8f58461c070948f69040fe2f89180fe7461071152e30ff0f73030e68ffedd1008f76ef1050fab07918103b3e9021116f00f90fbb2a10610d6dd11c0f76e81090f92ee0ee0f932d10c10c71d101108319906108ef39200fd6ea0f50f93001001016c91160f0f1d0f91082f58fa0fb72091c10a28⟩,
  ⟨24,1,15,0x1dc7a9fccd8f20600e2e0ef94b1e40c024e0d90149ee5070d01094c7420e02066469b79288006355d28c010000229e000067a4e5581f070000021423688c7008d8900ef000165313929c04cd588c7e35e8e1800946879608c8e5b2580e6d4438d28798c00b23c2becef94c4c054195122dd92028d7cfcc306037d6e8ba7600818015f96ca2b3131402b2dbad0c100009390d000026b10d3d8048128390d178f610e2e68fa0eeb281171192ff0ff1002e51168f034110f9297030f710232d10d91d2d31138e5b1110a10ab1e1061142ce1170e22ff0f18feb1b0fb911f41102127ef210d0f7ad00f40e12e71020f22ff1010feb378fa12271192010c71810910f3120ee109ad310c0e32f30ff8f72d310d8e4f2311c116a9⟩,
  ⟨24,1,23,0x12e8174c6e0480f33f242c0800aa754cd481080b0296d7a0b010039620816c351cca061749e2840473180282001143c18e0d9d44010e9710037ce2c3bd3529401888e461cc2800813178ef9268c009b1e01132917cb012395218ba9202193429fdcf7b8a00b1bdf0efd12016e2d733c6100b0eb0c0940c3181091173120ee10fad310c0d42e79020e93168ee115b2811712830e10d10e2d010c0d23191021166e81090e92ee0ee0ed32d10c12a70b0f5109adf0ef8e06c91058ca6eb0f70eb2e50fb8e72d31198d5b098f2108b3490613231410711532110011fb00100101700121101718109117aee1120eead310c0d6a9⟩,
  ⟨24,9,7,0x4ba31f294a1204bb41d58294280452710005981c000b5e814b602009a923394ca4db2c03463bb8613f23b96050d5668fe200645c000b34d9a0900c180053e46ccd01600d100a6b8bb03d99a0110e02d03f1c378c5831daff508ef18b010a6747f4a31ad0c02d6f7dcd1e1204a110d36c23a100b0039bc32c0e0094b1a6420e084f3bd4b45542c0430cb0e105106af4118105341102112ef00f90f82d60fa0f26dd11c0fff1810910a3120ee0fdad310c0f62e79020fa3168ee100b2811711530e10d1092d010c0f63191021067030f70fe32d10d912ad31138fb2e81090fc2ee0ee0f332d10c11070b0f50feadf0ef8f0ec91058f0f098f20fdb3490611131410710a29⟩,
  ⟨24,9,15,0x1aae118507aff8cc0c02c9c646109bd9403067ed6b7b24021dec59292c100d7744cbfd2682c0260164da51c0184d0aabde4804122512050d055179804812e1fba6ca2c09000c96e05d083650171b5a000f7a5794042bea0e9f98694011e87f71b18701f11f8c529004432cde10c010de6d81804104d181091123120ee103ad310c0e730110e1062d61060e7332107120aeb1090f6b1b0fb91072d11992571d1011123199061136f3920103f030f70ff32d10d921ad31138ec2ea0f50ee3001001016c91160e5ee30ff0ed3030e68f86dd1008ebee81090f42ee0ee0ed32d10c11f6ff0f30fa3390fe92330510f90769⟩,
  ⟨24,9,23,0xdc86870b1c15585534b04008296cf1a4aea502891444ff15d4b00cd10411348b2a5016b788f8b654a018dc1c907165fcb02b5526772cbf960394510fae906838fa60042c0ce2ec80134f3f9c4a4e0a03ca2f2b3410011aec39914936ca041559e84e26d9603ee112949ff92073ad30d155240711431c10111bb1e0fa1197051201106e89080ec30a8f410473211713831d0f91192f58fa0f272091c1292f00f90eeb2a10612b6dd11c0e96ff10e904ae50fb8e5abf1020c1aeb0f70e82e50fb8e5ad31198de2f31098f7b0f113914f4110213fe7⟩,
  ⟨24,17,7,0x2b55d2f2ee0c160cc37eacaa6c1830016b9e9df01f9f043404587580bf223e08700c53a9d314a61241592325020a480e5b4d6e1ed612582490c91c08d4a01c4437f6cdd153d8e301aa35200494d0920000172f52e8369d2180298a838cbc5c65d00d045593b88b3e016031188f97e64f00240d02db1dcb00c12022b71629434814085c811a000d2090002d3801d07a04812838871590a10db288ee0ff3141071092e81090ff2ee0ee0ed32d10c11471110a10bb1e10610e2ce1171022e31010f8afd0e68ed32310090c2ff0f30f63390fe90fb0510f90af178f60ffae68fa0f332811711b2ff10e90a2e50fb8f62bf1020edaff1010ffb378fa10bf1192011bef30ff8fb2d310d8fcf2311c11da9⟩,
  ⟨24,17,15,0xa1216b6e3b12813d2599cd240082e7744db91ee58260560673fc901034e082d282f73848008212e11d7368a0421634f0c021d10d6c46ec2cf658164896cd88a4a00800087447b25ffe7723401188000de5d0047a61a04cee6de4fa792c18019181936a13570cb0170244f532e196041f031ecc8e022db01cecfb2804118b1d0f910d2f58fa0f3f2091c127b01101102337906126eee92010bb01108105ad010c0eaf2811712a2e79020f2b168ee10232811712a2e89080f6b0a8f40fcf3211712f30e10d1122d010c0ea31910210f6f00f90f1b2a10611f6dd11c0fe71c101112b1e0fa10d7051201196ef0f38ecad310d8edee71020f029⟩,
  ⟨24,5,3,0xfc2ec3f18169fba2fc380835b6715e3837976dabc700cbb1c728032d812601222faddf00ca01ed3c9ca20991f4c04b61e09c50bf96028d0988193d57020582bc5ceac600484a22c101eccb00912f76d9729118041d1976e653e2ca0208dc814b83c598009f80fec16a5140304cff903a942c0530c51d0f91022f58fa0fc32091c1097188fe1023168ee0fff2811710ab0e10d104ad010c0fc319102101ef00f90fd32a1061076dd11c101eeb1090ffb1b0fb903b2d11990ab1c10110431e0fa101705120106ee81090feaee0ee0f932d10c106eeb0f70fb2e50fb8fced31198ff68⟩,
  ⟨24,5,11,0xadb0829c2cb2809d736cc78596580715cf620238b3254601cd358511b0c7a5c3e7013cbea29f50b87cd012bef5e80c703344d05d867bd42866898019426ce45fa1f0a0c4682b8d060d74890265953fc61b240b004567f41a181402a09d6a038400d20c021b1c20a0e0327ab025613c23281c03e5e6ad7e1770300508c50110e903b1b0fb90cb4110211d6f00f90f6ad60fa0ec6dd11c0f571810910cb120ee103ad310c0ecb0110e103ad61060ed33210711731590410a2ec9180fc332107119b030f710032d10d917ed31138f06ea0f50f3b001001016c91160eb6e30ff0f23030e68fc2dd1008f1af68f20f8b348fa1166ec1070f6a9⟩,
  ⟨24,5,19,0x7ea28251812b4256b086125802cfa39c58104a580b03e65ad0adcb024cafcd9405624820e8c94558ac4b0053d46bd992f10b07cfb22b87d9201888ca2f5188ddd906019b2b91e1033b20d018e7dc1b98f090391f7806d1e1402252726f306f090330d40928e010b23ab5156120f59928e41c07404b010f18fdae50fb8eaebf1020cc31f105119b138e810a702902100af310d0f8b2d10492572310e91d70d10090b2d310d8dfb2311c1213150fb90f31b11691a2d310c0ddae890a0efae68fa0e9728117123ae81090eeaee0ee0ed32d10c124eea8f60ecb288ee11c71410710faf51058f92df1108e8b3711613029⟩,
  ⟨24,13,3,0xa97cad01816a24f368a048022bd8ed6e2400b84853e63d8a0212197724f098ae5804075c6a7821074d01260c5f04607e901e08c0098eb7202bcc392526001af27ecdfc948c0141daf9e124090086fa0d3b060a81a031e346ccc2ea2d4cc0101cccd6145a99803ce611a46675ef9809cc42f0cce3f530033105010f18f82e50fb8fb6bf1020f831f105106b138e80f57029020ffb0110e90831b0fb90234110210870e1051052f411810b341102108718109107b120ee0f7ad310c0ffb0d100902ad310d90232311c1132e890a102ae68fa0f8728117110ae8109101aee0ee0f332d10c10aeea8f60f7b288ee0fb714107104a9⟩,
  ⟨24,13,11,0xb4d695bd1c19e33de7e380c35b6715e3837976dabc700c90739cb286e483e5738d4e0dca0226c1ce2ca0dca05460e706a701b980404e748206ebd26501075810007381b9403e558ec00073801b98041dbea43c86cc60b0331481a2b90816020c8d12386cb2ca00a63f068296596023da07fa56aac39802d0bb79c72d28082845011081042d010c0f0f2811711fb188fe109b168ee10172811711fb0e10d10dad010c0f031910210aeeb1090fbb1b0fb90b32d1199223150fb906b1b116918ad310c0f0b1110510b3078e80f6ec19020e56eb0f70f12e50fb8f26d31198f8ef21050fbaf40e80ed2bf1020e428⟩,
  ⟨24,13,19,0x68a477c4b62401606730ca71c580dc5acd0bb8402b2914f4d123410d02501268137104bae6016fed82c9c175cc00da2021b404cf70c01ef585902cf71603882e82398a49225000e99c915389004b82c02022ae6de0e008561c0dd749418028e2b96dc1e7f1f4c0493a686664bf96036725845fad120424db68f1c0138891d0f91132f58fa0f332091c12870110110233790612f2ee920103718109117b120ee103ad310c0e1b0110e108ad61060e133210712a315904112aec9180fdb3210712caf00f90f032a1061256dd11c0f3eea0f50e8b001001016c91160e06e30ff0e83030e68f4add1008e62e81090f1aee0ee0e732d10c128e9⟩,
  ⟨24,21,3,0xa1deb4316a240cdf68e0e887c58073a51b48c9203c60171fa0bc0744078d00c395c2fcca1248264143dbf0424b0187e30715b260a00fc00b85f10140208eb876cc774ae25816f74e3d995c4b00ccad3ad36cb630c065a22b89090011d6461be0acc608c0308f04007dd616044a60bb0a06c7ea0173c2408198b1490a10bb168ee0f3ece1071013010f20f42d60fa0f4ace1071013150fb8fe31b1169172d310c103aef0fb0fa32d10490a6e711e917eeb109105b1b0fb900b2d11991bae8109104aee0ee0ed32d10c10ef010f20f3b2a106109ace1070feaef105101b0791811673e902108a8⟩,
  ⟨24,21,11,0xb34eedd284831bf12c00025b2f0b00000ae72cf3652e10c02134e28ce6188985837b0261744c900cf4362ce8ceb2e582004cc0427c900d4c542d6ce4674c0436a961960fa960090a9a09d5684402b5c4c8f78c9025f83c44323c7a0c00dde3941bafc1602154bec5dd6c6178c0561212054361798011909f5bca52b160b6b5121408504d010f18f3ae50fb8f0ebf1020e331f105112b138e80f3f029021012f310d105b2d10491972310e91b70110110233790611eaee920113f0d1009072d310d8f7b2311c12830d0f68fd30f11391734110212071110c912ad310d8f7ae71020f4ae81090fcaee0ee0e732d10c11deeb0f70ee2e50fb8f0ed31199016ea8f60ed3288ee102f1410710daa⟩,
  ⟨24,21,19,0x1627459f47001785dee0c9201cc096002d3ec80001fe8e7b40480244bce7b3470111ed12d24c5e4820110c64908bcb02675a33f5d81d410d0000672e18475732800019cb86860744a0082428b27e75a6100c0a31e7ca6240360b4dc9699328023e78b73264808548d83bf93c2401d33bc9e380800046ef78c382640023b1f949240894c44172d2001388d0110e90db1b0fb912b4110213470e1051102f411810b3411021346f00f90ecad60fa0da6dd11c0fc71810911ab120ee0fdad310c0e5b0e10d116ad010c0e4319102113f010f60f8aee0ee0e12ba1070cf3030f70fb32d10d92fed31138ee6f30f30ea2d31048e12dd10e8efaf21050f8af40e80e12bf1020cf29⟩,
  ⟨24,5,7,0xe3cc9d83f2011f551c82a400c77587b0b112ea6036c6e18558c9cb01833185086ce04802daa88ea9c0a00650e06bd21f20a0d05e21c2f4474140208ab92f84770c25010646e7f2184a010775a2d87f191b0d06ed44afde100285fdcf5ab9893cb04b76c16386294022902fa6b8f1202e6015dc8524074187010f18fd2e50fb8f86bf1020ecb1f10510a3138e8100b029020ff6f310d0ff32d10490ef2310e90bf150fb904b1b11690cad310c0f43178f6104ae68fa0f632811710fae81090faaee0ee0f632d10c10e6eb0f70f7ae50fb8f86d31198f7ee11040f7b0c118108f14107105a8⟩,
  ⟨24,5,15,0x193625004382362fa31d5801cc009a9a30056c0e4b012b4a498c0222d257f7a54bb4b03c30e2b8a81769803b0cdf46a1ff6498034a00061b000be1b7c2c000000007f2783f1d59a1802800b70606aa5a92809408c8cb7ecbb432a5814db68c806c901ae2b8d525d490388d010400ba960390f359ab5b49ca01759284e32939603cca0e34ab109406226a5960b240910471d0f9110af58fa0f6f2091c119b01101101b37906123eee9200fbb01108101ad010c0e4f2811711eae89080f2b0a8f4102f32117123aeb1090f531b0fb91132d1199213010f60ff2ee0ee0f02ba1070d631c10111231e0fa1107051201096f69040fbaf89180fff4610712daf78f20f7b0a8fa106aba1070d629⟩,
  ⟨24,13,7,0x8dc6c48472a5033e7ca65e247a4c00ed4cf48bae548b02d22796a654940385ab05408ab9224c06733fd318c1940116db00d27232e11a04ec4f359e4b2801390b7add6b470573c51af1b09401858187ee12fd998096e803c223023dd51900006bc02973403498a631d3e15a7020d00fb5daad2b1203a54dbef448be51801cf57ce1bf72808304b1d0f9104af58fa0f872091c118301101101b379061136ee92010c2e89080fd30a8f40fb73211711ab0110e1082d61060f63321071112ea8fc0f82ec918107732107113af00f90f832a1061106dd11c10571d101108b1990610bef392010d6ea0f50f3b001001016c91160fbee30ff0f6b030e68f32dd1008f7a9⟩,
  ⟨24,13,15,0x21ceb36c9e802c11ee15471cc9d006802143609e9ef61ef8700bddcc8362143df0e0184b293802f23c200e9f808210601a2c85496a482cb02645cd18505105de5141d14031469391f08e64125806bd80a97d048b0085930068f764a03d4ccc1d4f994048cf098512bc2935e4e01e2f19e4e78ce99a0435ee08f2b9dabf9a08d36d51b031d530023989010f18f8ae50fb8edebf1020d7b1f1051163138e80ff302902100ef310d0ff32d10491f72310e91c6f00f90f1ad60fa0e36dd11c0f8f0d1009092d310d8ebb2311c124b150fb90a31b11691d2d310c0e93178f61092e68fa0ebb28117124af210d0fe2d00f40db2e71020f32e11008ecb0311990fae71020f329⟩,
  ⟨24,13,23,0x29314bb181a52ad47638061eebac8bfef40602a51eb13aa80a00480e74ba5efe86460254125d10c550c8d0067b4a9d10eed50c0441052c6ac8e16049ca14a69fe98402a8b7a6d30801752cfc53a8804e1a570085b140090c9a12e23818a03091232fc8094040cb68dd7b1920cdd859f21200510cce79020ea3168ee10cb28117133b0e10d114ad010c0d83191021176eb1090f131b0fb918b2d119938b030f70feb2d10d932ed31138e07150fb91131b1169262d310c0da2e81090edaee0ee0e432d10c13070b0f51042df0ef8d82c91058cd2eb0f70e6ae50fb8e4ed31198e27098f2101b34906135314107118a9⟩,
  ⟨24,21,7,0x4ba31f294a1204bb41d58294280552710005981c000b5e814b602009a923394ca4db2c044521307d3f9000446df7f1c0945c000b34d9a0900c180053e46ccd016015100a6b8bb03d99a0194e02d03f1c378c5831daff508ef18b014a6747f4a31ad0c02d6f7dcd1e1204a000051c237056d4d87340000321496c604e6c39a04ab02b19d4a8d1e1a02b3970c23ab9940672e1a181d12802090d0110e90d31b0fb905341102113f0e1051092f4118111341102113ef00f90f4ad60fa0ef6dd11c10df1810910eb120ee0f4ad310c0fc2e79020fb3168ee0f7b28117120b0e10d10fad010c0fc3191021076e8109100aee0ee0ea32d10c11670b0f50f92df0ef8e8ac91058f3b098f20f6b3490611431410710da9⟩,
  ⟨24,21,15,0x1ea6b513002522400000f900afde188581033aa48fd630500405cbac72f448266fd711f88014832161a4e603866008a0e5a979870cc01f6ed44693823d5cd072102ac05d9204143165165dd24000b72ed6748901021726f4af0ec8c00b8882f78ec940385f12a036b46618c00000b5358132b3320c02d82d60018c49928070f5d8603146ef1050f930791811a33e902127ee31010ef3198fa10bf0c9201242ea0f50e8b001001016c91160f0f1d101112b199061166f3920113f010f20f432a10611eace1070e5b010f20f4ad60fa0dface1070e82e81090f8aee0ee0e432d10c12571110510fb078e80f02c19020dba8⟩,
  ⟨24,21,23,0x25c48063c0948b0497ccdea7c1291802887a425a236140faf3a59c46c2807083718cb0c0b7f0f47dd86c2c05ac701b926ae9f03408ee4e83001d3e0680241a7b6958e8d0f21805e8d6120d60f2300607c0096fe201da5d2fe30061443c184000000086c18f334148b848000001e6d0a2580273400000ed7d6bf014006740008acc00059f8fd83408514fca43f938a9604b54b964361fc96091f60a24e2240131c5010f18f42e50fb8e36bf1020c2af310d0ff32d10492ff2310e92cf1d0f9115af58fa0ef72091c137301101102b3790613a6ee92010b31810911eb120ee100ad310c0de30d10090dad310d8e132311c139ae89080f030a8f40fe732117143af69040fb2f891810d746107149b1110c91b2d310d8e12e71020e82e81090f0aee0ee0de32d10c1346a⟩,
  ⟨48,17,23,0x4ef4dde5d0743300248a454cc920e86700d45db620250b2c6c600cb46648e01e4b9a60296738790dc901af18c58147063318b028e01888661dee1ca4480a43165860160ed62c502f2fa630b1001110d20b869c4858cd07e3c929cb9003aff6e9ca443096009d5ef7b2cb280240c3268f510f352921132ec912c0f66fe0fe0ff2ca12d0f638211f1496ea0ea0ee29d1000cfec912c0f673810211b2c410c0e670a14011bec20fc0e12dc1240fab1412e11b2d71140f332d12412336410e133b020f00fab240d7903b8c1129496e40ff8f33600ec927b3213d12de8⟩,
  ⟨48,17,47,0x2208481a1480019090342900194430e6459cef18072c01c300011d5a7c0d00af84483800010fea4b21e03a51ce18c2cb13a502ff318596274a00eaa1bd8b2d37cb00eadecb2e6f940188c661dee1ca4480a43165860160ed62c502f2fa630b10011235994d1e2c84b01fe07299235909803aff6e9ca443096009d5ef7b2cb280230c2d990b0ddb5292115c2c912c0daefe0fe0fe2ca12d0db38211f18a6ea0ea0e329d10009e6c912c0daf381021372c410c0c870a140120ec20fc0c22dc1240e8b1412e1252e40ff8e53600ec957b3213d146f020e60f93240e991a38c10b98db42100140b00131911f001109043220f611d33c12b94a29c11a8a669⟩,
  ⟨48,41,23,0xd2d71908218a012475db9500c91803766a728a05b0bff7bc2007281e52394662e69801e5cea583724068f0554822892810e38039e91448600e1231d810cc0e008f8408e52f82c01490671f01c00401063bb0380890d00f14081a4944926a888ce0dce016d540a30a92028b58372d0d2e1605a1aea63b3742c0121c5268f5109b529211436c912c10c6fe0fe0fe2ca12d10cb8211f158ee60e60dd2a61090dd6ba11d0f5f3810211c2c410c0ec70a14013bec20fc0df2dc12410cb1412e1322d71140fd32d12413536410e13ab020f00f2b240d78ef78c112952ad60ee0dc2ca0f70dfaa61331002e61010f535a11b142aba13810de9⟩,
  ⟨48,41,47,0x3a1c755bd8324300522d3f74e206486803d9a9ca2816c2ffdef08018b1c6494af818e58269417d467260f8ce01a96dafdef20f0b04f36cc08ada2041e1e009c800835c028aa501241801c7c070010000418eec0e022400d00f14081a6865239fca2dcb03576ff4f3045b98019c944926a888ce0dce016d540a30a9202e6e3d5e624ba79808ce8f99e47c52c072184d990b0e335292116cac912c0f0efe0fe0fd2ca12d0f1b8211f199ee60e60d02a61090b06ba11d0d2f381021382c410c0ce70a140140ec20fc0c02dc1240fab1412e13c3020f00f3b240d790178c112998b1c10091b3600ec94df3213d1656d60ee0c72ca0f70c4aa61330d32e61010e835a11b16faba1380eae9⟩,
  ⟨48,5,23,0xacab1150e92414b11eeb663a4580ff2b9a4928ee2580790e1a9fc800d1626a8a11c44c0bb27821bd3ec2cb207ccd00527bc13a172027cb4f0183abf400010eb448a68047db900ce6000350f3408398a2a691d9bee01060090f7c5c8700d27ea3c71e38a069668adb6712e31a03177ae5e228e34a0458d9e38a0329600cad6dc538a3940cd55c96d21b42c0530891a0ff10bb5a11b12e6ba1380e3f0211c1042ac10c0d836410e1302e60e60f0aa61090d6aba11d0e02d61120ee3360f711a35a1331303220f610ea9e8f10cf2f393b0ff73e0f691cafa10a8fcf3213d11eb1a0f210bb5a11f92e6ba1298e3efa0e50fab5a10912cea61180d8a8⟩,
  ⟨48,5,47,0xd272f05646d28037b9f996411b4600da4db20ac8da500dee34d642368b018a3f5b22a68da500420eef0011b4b00e772364466351cc01bd978db946d1603144524af060d248159edb3054800958803032ee90524e0000508d3b8ae19803908fd2f542f5a9cc00d00e251c13c698011439d0348bcc91802b2c5f3218862c051982e60e60e3aa61090a9aba11d0bd2fa1120fcb2d0dc1293871181866ef11c0f231510c11738c10e18a2e68e50e42f29090f267911807eaec9090ed2e092d0e6787118186730112130b240dc11eaa61180a933e0f613bafa0f10f9f3213b137a7⟩,
  ⟨48,29,23,0x4c052c852aae130132ef36383fa415c2780a1d4bf10a573be603688b8ac3fa4677ce014424882b1d4a8b3a5a783b1c1a1f85b8e74b4f00b4912a1efc80496825ca5d0df98008c80ac0111722b91eb2780287fd9b09fc23d64f015ac23a3b9ae8e6c4e00d2673c091119601904d20b67161bf70d0766ae5ab6d7fa18024535d1e70b120f5c99dab22007284ce60e60e3aa61090db2ba11d0eeb3810211bac410c0e970a14012bec20fc0e02dc124103b1412e126ad71140f832d12412c36410e13732a0ee109b36128932f5a10192ab1a0e88feb1e0ec90178211f15133e0f6117afa0f10f573213b13c27⟩,
  ⟨48,29,47,0x9de9744ddce866004914c9291521d0ce01ad4801e53773548d07638198722a46a91c030ec66e129134903cb4258a0292e31d889c6d160a86249d0968da3007112aec303585b01a2a2cc31a01a5a4d868f228042958e0000148a3143d1ca9e012e10af4140006e59802341169bda66e598019b0b6ecba419404f06eb8144832c083883268f511fb529211646c912c0e5ee60e60d6aa61090ae2ba11d0cbb38102137ac410c0cb70a140130ec20fc0c12dc1240f1b1412e130acf0fc0ce32d124142ab012e0ccad71140e3b2d124142b6410e16931a0e890bb1e0ec91078211f19233e0f6136afa0f10f273213b15528⟩],
  [],
  0x980407803094040740309004070030980407803094040740309004070030a8020340105402030010500202c010a4020340105402030010500202c0108c0406c030880406803084040640308c0406c030880406803084040640304c02028010480202401044020200104c0202801048020240104402020010b804060030800405c0307c04058030b404060030800405c0307c04058030400201c0103c020180103802014010400201c0103c020180103802014010980407803094040740309004070030980407803094040740309004070030a0020340105402030010500202c0109c020340105402030010500202c0108c0406c030880406803084040640308c0406c030880406803084040640304c02028010480202401044020200104c0202801048020240104402020010b004060030800405c0307c04058030ac04060030800405c0307c04058030400201c0103c020180103802014010400201c0103c02018010380201401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check11 : pass false b11=true := by decide +kernel

private def b13 : Entry := ⟨13,8,[
  ⟨8,1,1,0x1da6996180a156fe2c381158699e03a402b9bb74480e8a008a9e4bdeeac403fa2e68155890237c974dcc0803317988011c82e18546a24000ef1ea2544901556de2544fcca05da559a55f99401124aa4b4705854878e030c2f51000fe30c10010030010d101b070fd1012f10f88fd2f11059006f49000fe2f590010030010d101b0b0fd10130310490270f1099022f51030ff30a9061033079081007009000ff2e99000fd30010d101b070fb900b0f101900f0f1081042fc1030ff3121061032f110810068⟩,
  ⟨8,1,5,0x1601f5238125515490045fd8548e0f1a495240023542f0904e32406c3896311c6500a32f4200f548054880e01ea82e9c24fe9403980e547c7a88900aed2abc6a21403c90054968e0b000a90f1c034088ff900100ae99000f1f0010d101afc1030fd31210610c2f11080f8ef51000f9af41000f730010d101b0b900107af59000faf0010d101b0b101906b03107903ef11080f67070fb90430f10190870f10810bb070fd104af10f88f5af11058f8ef51000f8b0c10010630010d101a8⟩,
  ⟨8,5,1,0x75585100bf47a2b0e648041cf2c637640246a801086eca02022a9990a6380811bca14c800e759816b8c68a0537088690c6940414e9990a62a380c84201dfd6454c98890412e341bc989403153900ca48509003547f6e214140142bd608077c366010200538c9009000ff2e99000fd30010d1082f51000ff2f41000fd30010d1082f50fe8fe3031079062f1108101ef9104901b0f101901b0f10810830b10310330a8fa0feaf8908105af5103100b0a9061063079081047070fd0ffaf10f88f96f110590330710310230f0f88fd30f105906e8⟩,
  ⟨8,5,5,0x1601f5238125515490045fd8548e0f1a4952400231c547e5512005334a9c1544500f2401525a382c002a43c700d03371e5840400ad7f7ea080901400b05804f6a4000024892d5db5240842aa5531d20031188ff900100ae99000f1f0010d1082fc1030feb1210610f2f11080fcef51000f9af41000f730010d10830b900107af59000faf0010d1082f91048fe30f10190930f10810fb0b103108b0a8fa103ef8908101f070fd1032f10f88f1ef11058fbaf51000f8b0c10010630010d10828⟩,
  ⟨8,1,3,0x820d008f6e1c01a1b418130c0ccc0a52480ec5eac84302174614fd0738b02072b5b1051c402f386c9a38802719854e8870127897ec0e02982b64fd71e382157b96347890096cd06e08701e1b9477482140325f014051b1c90500977ce76920350713f8a011c379518060949040fd101f12106107af11080fcb040fd1006ee0fa0f8af11080fa30b101903f031079032f11080fa2f90fd0fc7079061026e99080f8f070fd102ef10f88f96f11058fcafc0fd0feeee1060fa30f108107f0b1031046fd104900ef11098faaff9000fef1690010870010d101af99000fe6ec9000f7f0010d101a9⟩,
  ⟨8,1,7,0x12f2b9100380871974100800c4f8b4f88009065c0a38801003a699f47850654ed0f0c0248e8f20a012463421805099db683a0602780389b7a0e062b0f000343dc901d2a7827683021d2035a07004cf597dd435a48268040fc20c09f003c95101c050b7c4d1874b92040fef7dd1c094105040fd103f12106110af11080f53040fd1026ee0fa0efaf11080f2af51000f6ef41000f430010d101b0b101909703107904af11080f2b070fd1066f10f88f1ef11058f52fc0fd0fceee1060f130f10810f70b103109efd1048ff6f11098f3307103105f0f0f890c30f10590f7071049066f11018f1ef11080f529⟩,
  ⟨8,5,3,0x85415142f2018dfc565e3806fcb1a32024031365842404902052348ebac8403a211692c880210e2c8246022ea65048e0204c91b68a9304021dc204c601c6c534606036bac0801053900ca48509003547f6e2141401e0eaf90c0e05db9881401310b040fd10071210610aaf1108100b040fd0feeee0fa0f5af11080fe2f51000fc6f41000fa30010d1082f50fe8fb703107906ef11080fe2f91048fff0f10190570f10810bf070fd1016f10f88f5af11058ff70b103105efd1049032f11098ff707103103f0f0f8900f0f10590aa8⟩,
  ⟨8,5,7,0x2265d7141e9e350942400a52308f1e4a482bb6f0142c94a00c925537e382102a4bf24071585fd48e04978d52400551497ec8007d8548e031c2f51000f5f0c10010930010d108300900101716900113b0010d1082f91048fc70f10190cf0f10811370710310770f0f890870f1059122fc0fd0f9f120fa10c30f108110ef51000f6ef41000f430010d1082f49000f670a90010ab0010d10827⟩],
  [],
  0x200401c030180201401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check13 : pass false b13=true := by decide +kernel

private def b17 : Entry := ⟨17,8,[
  ⟨8,1,1,0x33475c0ad8241276428d25b050119cdae10a380fdf4f488509008b55b9366302215c4450233447c12b1b5cb01982c1c476b94011c32c62f601924819703c10c701d99907c36e518b001bad36cc34a318021a934f7687c0900fd7274a1f01402ccbba0540e011ee20d91c070886f31030fe30f0fe8fff0f10f9042ff1030ff30490c102eda9020fbf01103101b048f40fff25902104aff107900b1b1019046f1102100f0e103101b0c0f40fff0f102104b01106101aee0fa0fe6e21070fbef31030fe2f88f40fcf16902100ef30fb8fe30f0f58ffef11020fbe8⟩,
  ⟨8,1,5,0xa3d01420c201118e26c184005b62831d2381b8d10d33a4901d0bb224c62040156225d107011ff426010202cb000018140f06ed228000eedefb323200438c21de632db50c50297e1ba7a1890251e1188507a3abcc7eca1402084376628a389012c09716d1003087f26d0c09f5e3b781c0438caff1030feae51048f030f10e90c2f21030f72f40f40f6ef11020f971110010ab000f40fdb001070fe6f31030f7b0f0fe90770f10f90bb010fa100aee1060f6f1e107114f011031023048f4102325902117701106100b1210610d6e21070ef7011061022ee0fa0f56e21070ecef30fb8f7b0f0f59076f11020f469⟩,
  ⟨8,5,1,0x3f920f701c07e152ee0380e9d95ac0f84012f2d290f880187dd9ffaa3030e5556198800a628f4eb0701e63c6ab0e0410a61342e2834d863e078c901474cc2434864a0002ec947610c96041e774ca160704bc698160e03429214c0c0bcc44100628c2f2103100b0c10c108ef11020fcef31030ffb0f0fe8ff30f10f90bef21030ffaf40f40f6ef1102101f1110010230010c106b00107106f0e10310330c0f40f9f0f102105b01106104aee0fa0fb6e21070ff6f78fa0fbb198fa0fff00107106f010fa0fd2ee106102f1e10710968⟩,
  ⟨8,5,5,0xa3d01420c201118e26c184005b62831d2381b8d10d33a4901d0bb224c62040156225d107011ff426010202cb000018140f06ed228000eedefb323200438c255e4bba644020256ad8f9cb0b011106288504b7666f243b9403244376628a389012c09716d1003087f26d0c09f5e3b781c0438caff1031002e51048f270f10e9136f21030f8af40f40f0ef11020fa71110010ab000f40f7b00107101ef31030f930f0fe906b0f10f9137010fa0fdaee1060f9f1e107118701103103b048f40fc325902118701106103b121061106e21070f2f011061052ee0fa0f26e21070f06f68fa0f6b078fa0ff2e21070f069⟩,
  ⟨8,1,3,0x88468a218110118b23088500602c8650bfa48202d4f0864fe8b0204b2822a1c1648060a974282c900b20acb53c7e8a047148ecc47e94008ce31379e943801d841e6094901c619890aa0c9053390cb4141940215043e9cb1c80735aba499be31602a81854255cdd1605ee895dd9f2403384cff1030feee51048f6f0f10e9087111001067000f40fdb001070fe6f31030faf0f0fe903b0f10f907f010fa1006ee1060fb71e10710d6ff0fd1006fb90c100b2590210eaf20fd0faf0c0f4102f0f102108701106100712106108ee21070f6eff0fd10071b10490b2f110e8fd28⟩,
  ⟨8,1,7,0x1e0022e3a698608021290b1818480628d826983094041e515203d948903837598dd2914012ca4ea7b6101400a00018ad44604dd30ec4a8000004201604fe2f5c058180820ccff76f765b6482025d19540b6cb016fd76150cfaca03b837b63521f59801880482e7e6480405b600bd3fe96048c0a0783769140eedefb32320054102ff1030fe6e51048e970f10e90ff098fa107ef88fa0f6f1e107119f0e0fd10c6f40f40f3ef11020f5b1110010ef000f40fdb001070fe6f31030f470f0fe90b30f10f90f7010fa100eee1060f271e10711c6ff0fd0ffefb90c0fe725902121701106100f12106111ee21070e7eff0fd0fff1b104918af110e8f5a9⟩,
  ⟨8,5,3,0xa3110018675198b4a5020350c00155ed240b4594004eaf6920310b30844a1aec48255aca3525d8a01a47231286aa0a070b0e554410030c262b510a30105cfcc80880041567cf6ad090445c17b06215a1804143a2bc95d0806c12fe31ae81402d03c1a30369140bdf67bb23200309c4ff1031006e51048f930f10e90fb111001067000f40f7b00107101ef31030fc70f0fe902f0f10f90fb010fa0fd6ee1060fe71e107110eff0fd0feefb90c106b2590210faf20fd0f970c0f40fcf0f10210970110610371210610bee21070fa7010f88fbf1b10190bef11020fe28⟩,
  ⟨8,5,7,0x118884005a262b0c0c95d03a2b200823f128418626140944000f548948903830018ddd625228023039e0031d90e0b2ccb56007f1004f7a451b06ba94040ceff76f765b6482025d19540b6cb016fd76150cfaca03b837b63521f59801880482e7e648000a8004572527359608316d057c0007fd2c0938c0a0783769140eedefb32320054102ff1030ffee51048ebb0f10e9173098fa104ef88fa0f3f1e10711d70e0fd10aef40f40edef11020f6b1110010ef000f40f7b00107101ef31030f5f0f0fe90a70f10f9173010fa0fdeee1060f571e10711feff0fd0fe6fb90c104725902122701106103f12106114ee21070eb7010f88fc71b1019196f11020f6a9⟩],
  [],
  0x200401c030180201401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check17 : pass false b17=true := by decide +kernel

private def b19 : Entry := ⟨19,8,[
  ⟨8,1,1,0x2348aab1c703fda7b8c63920452c44aa04900de87d718092408282801b15ecf080604d40069ca880167894d1a47019179b15946200b07ad057869c4016029060a41b5a2a401a749627cc8a8b0109263c28374c0b0431d3e05436981801147a79c16b3c900fb8b5043921679a0392e8e205b5e940b0c206b4323f2c0711830d0fd1007108fa1033169101053110fe9016f71078fdf0f1101052f31000ff718100104b001131027040fd1016e20fa0fbaf11101016fc9060ff6e99060ff71e10b1066fc0fd0fdee21060fd30f110102b110fd1016f70f28fdf0f1039052fc0fd10071e0fa10330f11010528⟩,
  ⟨8,1,5,0xd6bc6cd180edf681854d050026dd54f6b88482db0084d71090191918a2229b925003215fe999724b004b3851647380cb01b3312b31c7019802246056a8c3cd64810f09b6575358b0040d0d2e28b84cb04d09bdf03a7099802240fa43d29850a04d21a2ac290013c6936c9c5a6160d2b0740a788280909caf31060f8f0610610271e10b1157110fe909ef71078f970f11010caf31000f8f18100110b001131027040fd1036e20fa0ecaf11100f9f0d0fb906f1510190f30f11010a3038fa1026e99060f431e10b1157110fd109ef70f28f970f10390cb1110190b709107904af11100f9eef0fd0f56f29060f66f89100fee9⟩,
  ⟨8,5,1,0x13004e8fa189004cc0757d431401801bacc9ac7880003a8df4523c8022ecd73b5d6d8a0052bf6177366402818a0d35806ccc0058c8e06b1c0ca05b58100b8b394020c543c7bde42400ddbfb4048490263a4c7b82080753da008c04a13982649b540a001b9ad796a81404aae300170212042bc68b431582c07284d0d0fd0fef108fa10031691010d2f30fd0fd710906107ae9910106eef1018ff6f7107901b0f11010d3040fd0ffee20fa0f8af11101096f30fa0fa6fa106100ee210b1046fc0fd0fc6e210610030f11010ab110fd0ffef70f28f730f103906efc0fd0fef1e0fa10030f11010d31310010270010c10630010b10969⟩,
  ⟨8,5,5,0xb62a73a92200ab41010068d7c5ee82502685790249d04b01cbdcfce6da381241afae8884a016a4b0a0e2e70a052878c12690019c53729ac280dd51586e5d8a0123a7b94301c90750c9d0dc03940206290c7881a09002c6750681002b9269b00c04bf992a01c0438ccfc0fd0fcf1e0fa10f30f110114b040fd101ee20fa0e9af1110101f0d0fd1057108fa10871691011871310010bf0010c10630010b1096fc0fd0fa6e21060f130f11011230990610a6e39060f2b0010b1047110fd1086f28fa0f1f0791010d2ef0fd0f3ef29060f96f8910106e8⟩,
  ⟨8,1,3,0x8d468cc601137b598c0579605e50c08840057c1a37090317408020a660d4c404ad5a40a8ed940141caa5936900e3b28c9ea21280429da16ff8ce0802a400c328f30c1801a5e1fad6ee0140004b40013007fb44400005e4005f000928d12407000740013d13b8802800267735b2da240922008929a14c2d4b007d7513b05a9404be083a0f7061400e1b35ee042404384cf31060fbafa0fa0faf1e10b10b70390610131690610aae210b0f77110fe905af71078fbb0f110108ef31000fc31810010ab001131026f69000fdb1090c1086e210b0f4f098fa10231c90610c30010b0fef041031032e21060f5b0f1101066f30fa0fab060fa0ff6e210b0f4ef31030faaef9060fc71691010a3038fa0ffb168fa10931e10b10b6a⟩,
  ⟨8,1,7,0x1724e115b824828706b9e54704b020b92f288ae384b050e34a3cac7096041fb87bc896080480bba820e0354a2c59b0a47160d02648ddea48e300710c6290f9ac449038c2b8d4006224800007ae188f6a594041d96c5a69e4a0a03b9547a50e0305720b9b3e5d8a050e143efa8bb1601b86516a13c351606e1d5941672407410b110fe90e2f71078f730f1101106f69060f931c90611a70010b0fef059001062e09000e53001131026f30fa0f43060fa1026e210b0e5f0d0fb90a31510191470f11010df110fd10e2f70f28f730f1039106f31060f5b06106103f1e10b11cef31000f3ae81000ecb0011310268⟩,
  ⟨8,5,3,0x2609e8402ace448d0e023760e24f711201fb700f2ae22808341eb3157e210960061358b844212c04a8d227c08952b300f9c5f1d8f2a56601091c1fb27a8c0001bc0188deba08036e0662000000644cd10600e00d6b468a02997f43730eac880c03d19ead00e04a256bdc596d10a029ddd192b11a21803b46855123ef616063384e0794a42c092044f31060feafa0fa0f7f1e10b110f0390610431690610dae210b0fcef31000fc31810010ab0011310bef69000fdb1090c10e6e210b0fa6f30fa0f72fa1060ff6e210b0fcf098fa0ff31c90610f30010b1046ef0fe8f83091079062f1110105af30fa0f7b060fa0fc6e210b0fa6f30fb8f7aeb1018faef111010329⟩,
  ⟨8,5,7,0x1738f98100a1cd14c090228dc76dee07b8b065b3b7ee0f71403c1caac1ee00026996005d1e28802456428457a69960184a2e572691d2c5003ba4c800108caf4b01487dd00057b95e9603a101d74652530a00bec4e62990021718fc6904a914b07518da778e037827761c5b07960d2f4812f1c0838c4ef0fe8efb0910790aaf11100fe313100110b0010c10630010b1097110fd10caf70f28f070f1039122f30fa0f0afa1060fc6e210b0edef31000f3ae81000ecb0011310bf111031113090f29002f11038f7ef69060fc31c90611d70010b1047059001062e09000e530011310be8⟩],
  [],
  0x200401c030180201401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check19 : pass false b19=true := by decide +kernel

private def b23 : Entry := ⟨23,8,[
  ⟨8,1,1,0xb006285421c0cb800bfc7c421203c7f4236a601201450c3810da9202e044a4b8c889300122560bea7cf9200999786135240984405d43e1c2800beae20028282c7f6d12bc940dd6b82c95792802b4404b77cc992c03dd36a0000e8f2683009e1774770010cca024c77a307da9a8442c11297d797b90886002bccb8a03107070fa0feee21060fb71e111104b0b0fd102722900102f07916104af51090ffeec8fa0ff325908107ef50fd0fcf22900102ef8916100f070fa10171e0fa10171e1111073071091016da9060fc3079081056fc1090fff120fa0ff32d108107eea0fd0fcf00100102ef1116100f17100102f0010c103b001110ffa9⟩,
  ⟨8,1,5,0x5d3c6af187281a9f318930e4813b4d4bc1b3452580264c657ad8ca018605c86344ed4c583ff89e000ebd7014008a62800495b80500e98440a9a9f752800d5ee200c8282c007efc35b24810addb351c8001014600ec0b87084480a58054da78845c3450196a9c6075868b00c20b8005ba9e261ca01a98004dc1cc0c39604dd71358a02839208ace3a6518073108822b7728051988fc1090fdf120fa10832d10811e70b0fd107f2290011430791610871710010e70010c103b001110ffb0b906106edd9060ea300111104aea0fd0f1f00100102ef11160f97070fa104f1e0fa11071e1111162f90f70f9f0f1049076d31098e43070fa1026e21060ec71e111113af51090fa6ec8fa0f572590811aa9⟩,
  ⟨8,5,1,0x8fb3ef7d4c906cd65e33da99403e5d521ae0e080df9a25c20082ab09cff0c086f972bdbc62806700443a11c0d28834542401011b6a416bbe3a39601ee9b524d0747300223ef7001b1d4c9000012a836683b89e3a680e2bf838b5311dc600667a307da9a8442c11297d797b90886010bccb8a01148f50fd0fb722900102ef891610befc109105eee1060ff32d10810970b0f88fbefd0f58fb72d10810befc1091047120fa0fc32d10810beea0fd0fb700100102ef111610bf0b900102f1990c109ae211110830b107906f030f58fc2d3108100af48fa0fbedd9060fe70011110d28⟩,
  ⟨8,5,5,0x2e4af0ed9490226c5c001bdb1f2803002ecf72fd1c098719c000bd47ba581498fdd05c0392411fabcb8072480a8ec9b8be61924128db4789bf88646808e79ab0008a2c9ca05692fc001b3a1a2808621e02a43a137f340a3040bd9d36b3c4a04598b9b8c04970e4fdac900173243f55924074376cfb108e07e98173c0a528094390000da9b470b2c0fdcf2a001192005ba2d80d7b8d2c300408c50b0f89016fd0f58f9f2d1081227041091076ee0fa0eead31080ea31710010e70010c109b0011110830b0fd1067229001143079161136fc1091027120fa10532d1081226f50fd0f5f229001142f891610830b906109edd9060ed30011110d2f51090feeec8fa0f272590811eaea0fd0f0700100102ef11161047070fa0ff6e21060ef71e11111c2a⟩,
  ⟨8,1,3,0xd0f0f21400b296f80012c8393300187000605192846530084faca9819cd9200c0ced1317362c093cb242465415940f786715e802b2c07cb37393f99028122abec0c6320580451cdddd1c063fd16050a80009f783b5453cd019640010684321714c0146b69bfe9cc063c601afb7fd3980428c01046066d8d0001e10a002c80001d1940a810c02487f1252223c20c00ef7d08041830b9061063228fa10b3001110ffaf51078fdafd0f58fff2d1081132fc0f70fe2ee0fa0f62d31080f1717100108b0010c103b001110ffaf50f70fab138fa108eda9080f52ed9060f9b0490610531e11110c3040f71013120fa103b2d10811330b1031032dd9000f1af8916100ef50fd0fa3031109022d31058f169⟩,
  ⟨8,1,7,0x17b80fd8f0902eba459a0e0340977cf228e94009893403751d2c040ded71004ac0b2a6d4aa58216d0cb05c2954c01c43045dd451811a0806090f18009874d8a0000dbb8b4489a481061fa37197452b7c7004602aa6c2e4222802a5ae8b6e92110680532eb8a0204b0b0f7108b1390611432590811faf50fd0f4b03110903ad31058daeea1030ed300100102f0f11610fef90f70f83258fa12030790810430b103108add9000e06f89160fd31710011430010c103b001110ffafc0f70fc2ee0fa0ed2d31080daf0710610831e1061196e21110e6a8⟩,
  ⟨8,5,3,0x5c035ea974449603f7f4b11b5240595e35906569ab300f2176cb56672580e4cf1170e3220104803c3112c50090cc11b4685cb9a680648b550f619734d01c61025092249652800b5406016b2858104da935c6cfba4602c924bfdbdb7748d010c7395e79f84033717a95070135339900021c400000790f835b22408980a1f5dac4ec30030945040f70fb2ee1060fab2d108114b0b107909b030f58fced31080f56f90f70f73258fa10a7079081046f49000fd2e690c0fcf1e1111172f50fd0f8b0311090a6d31058f4307106107b1e10610d6e21110fe2ed8fa0f53048fa100ae2111100b0b0f70feb1390610d725908110e8⟩,
  ⟨8,5,7,0x48e79fa59241011a2655e96458132bae6e244a045822d286b4771408c004e118f0b392400c7153b2c473920d02763d9d085f108b0442e2ea52f72631a0198809000acfbbfa12060400002563f45c241be0114019fc0380a7625c7d2568162c090440735369132c0638c8c6256244c68124812a6c2e4222800a02570b6844581332eb8a04185129061143048fa102ee21110f1aea1030eeb00100102f0f11611af0b0f89042fd0f58f932d10812db0b0f7104313906117325908123af51030f9add9000e07079161136fc0f70f63121061112d31080dc70710610b31e10611c6e21110ef2fc0f70f7aee0fa0ea2d31080deef50fd0f330311090bed31058dda9⟩],
  [],
  0x200401c030180201401⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check23 : pass false b23=true := by decide +kernel

end Lifts.Pent.Sixth

namespace Lifts.Pent.Ninth

private def b19 : Entry := ⟨19,72,[
  ⟨12,1,1,0xbc91dbd820905696b962b612028f2e8fe127120ab2b892768112c07404c850764b494005f5329029df2c075ae12628e12402f5277d7dac5004320a489478e28c00034a9380845800021a36e15eb34e0210b4add2679d2a4d01e3bd18c9985c0924e06a832ba44821401130232a40b4eb8b00a045d95f225960359565950b11c19939e08a1b3e611c041142e49038fd30490fd002fd913d03b0791f9042f05025002f4d09cfd6fb52150270f10310030dd02d03f1910e1043048ee1002f610b902ae49070feefd0eb0feb05106903efb513504300112100317d02d02afed08cfd3030eb0fdf17d04d0270b0e40fd2f88f4100314103903a8⟩,
  ⟨12,1,5,0x7b831391d20013027ae4fd14dee700babf71187de4815b590e0de16dc48e008e97b0683b80ea58160d711e02d8a0097ca671e7f49042caa01a4fe9403207761bd61f7a7ae60203600a6981a4b92cf01d4c82817ab57e48d043889539ce0940222140c7809593cb01301cb7343120414e4775d10f940098cd7c9e00021f2c0b000d6b15a380c520c30791f904efb906d00ee99054f62e48fc8f52fb90fcfdf02913d04f190f21086fb8ee0fdf0a10b907b1c90010bf00112100300110903f078e0901704906d04b16905508f1c90010bf000ee0fd3001108feee4908cf52fb8ee0fdf0290ed04f079000ffaee1000f7f0011c90268⟩,
  ⟨12,5,1,0x27834d31a7b9530100908e1a24298226781023e9e317c6a45c680f33f8b922f0953fa111008298c78d8be400ab17e65bc8a64c011cb0537b501e3210e06c0ca714d6414041cb3ac88d079fa294682826b15080cc04ba3d000853c8bdc2c77d76bcf05115b0104402ed79c010674b71c00fb6fe8d06ebbe66a26fe960110ad1fab11097c9a0f5a9b19c65328043146e48fc8fd2fb90fd04b02913d0ab078f04fd2fb912108716909d05b15908d07b0790c103ef3916d097190f20fb6fb8ee0f970a10b9082fecdecf2aee1000fdef9d04d047078e08f4704906d0571690550331c9001027000ee0f7300110904715911907af4d06d002f9d16d0aa8⟩,
  ⟨12,5,9,0xdce5c8c091fab05321692c1219b57067ea77c6810602bb6eab0cfd2c0c618b6e2ac48bc68103ff478f09848087f35f278260b008a7d6d0d67b7c3615340348a2d31bf27a6003bfe822208ec45813c866f30010e2407f84000d3b82007299b6d22bbcdaf427f0f03e661aad48d51600aed3c11294920dc8d0b1408188915911918f078ed4feaf3902cfa70791f911efb906d01ae99054f070790fd0930491210c2e9909cf2f1c9001157000ee0f73001109046fb513507700112106317d02d136e48f74e7f048ee0fd2fd90ed06ee4908ceeefb8ee0f670290ed0ab079001022ee1000f1f0011c90be8⟩,
  ⟨12,9,1,0x9348e83c92b72c135a52cb420822602780db8165e2d871e58207227cc0d09463a4f00906d42146836eae6016b03cec63082b4d00e6885f83e4faf1b0e00b4271922528498011c885266cad04c500d8295064bd0850d01656891e8ce40a07f126a1cbb6140223e5f4624e130a03f8c1509484c1602ee223278410087d3010051983078f04f7efb91210e716909d08ef0d08d026f110310270651b51571c90010270011210c30011090eefb51350b3000ee0f1317d02d03b078e08e9f04906d07b16905504f1c9001027000ee0f1300110909ee4907102703115110b051069026e48f90f7f030eb0f12fb10690768⟩,
  ⟨12,9,5,0x10b318330382b0eac08454c8b01bc36d015e1f4cb02e68aef0aa15b629c0205b9e01fd1909026d8ccc903e940307bb200130b68482b37eca0006481dce60047e06cc85948501072c282fa6e4826d76522066e0b016437379b900104cb232814080587e529008c140355d1bf3b078140ccb1de028200229071c90010bf000ee0f1300110909f0790fd0bf04912110ae9909cfdb079000ffaee1000f7f0011c915707900106b12100106f0011c9156f0d08d0330f0fd10570651b516ae48f74ee3048ee0f5afd90ed0cae49070fa6fd0eb0efb05106909ee48f90efefd11510f2fb1068ffe8⟩,
  ⟨12,9,9,0x4d314931a2a858101cec98a3b8a01d0d9921094c9114d06a8a8000766651c20be99e06ae0002da0b393f89804184779e3fbcd2d2582724f88082d7d4c00a36c954f1e72c40d05d0f3b97610019ca86fb27f30e2258681a24fa9b0577834d01764ac86c13bf2318e01fc471b5ac9b41804093049f5c6017c83e3bd9614044e206324f6dc0679c0c3e81100321c3078e08eef04906d0ab16905513ee48fc8e9afb90fd06f02913d12f190f210930491211230a10b90db1c9001157000ee0f1300110909f1910e11c6fb91210b6f610b8feae48fc8e9b00d12d0fef9d0ed03f158f75076f890c101b0c916d1b6e48fc8e7eff4ed4f2af9d0ed08e8⟩,
  ⟨12,1,3,0x640011927c18801d500004e8a092d5f868078f0002e376db8600e6ae80f65d482a6004029e37ab52db8d00d187b6ff21dba8b8680ca8b5060a08e84d022d2db4408ab3e70d075146f40a6920404d252f64bc42fa5815e37afdde49006d65cfb11c0022b0b06f60000ae9686ec9603e9e1519372120288c790a00449fc4c011d5f15f3f894047557b21843318180b0f703d560240130c9158ee90570b506d01b06516d052f0cf74fe70f1031056f9d1b50130791f903afb906d01ae99054f9efb4ecd003000ee0fd2e8502cf9f078f0503afb912101b16909d0631c900107300112100300110903ee48f90f92fd115101afb1068fc7079000fe6ee1000faf0011c90268⟩,
  ⟨12,1,7,0xde4d83c181b0c7bf2663c50086c9c64c3012a3e0ff5e5f98c01c547c747ff0dce5838c7360b21c406cd0189a6bc8877e400414f00be321942d000e9a03103cfd3695a6645021fd2545b305978d01d7e7ab8360db50c008946310c379c180206f0d78068764a0096aff1d149e9601f75cf168c0baf50d1407418b0790fd02b049121056e9909cf371910e110b048ee1026f610b8fdae49070f12fd0eb0fd30510690671c900110b000ee0fd3001108feee48f74ef7048ee1026fd90ed026e49038ef70490fd026fd913d0270791f9062fb906d002e99054f26fed21502aee1000f4f06504d0128⟩,
  ⟨12,1,11,0x3c6e0e01dfa73013d706bfc2f23bb22780e3a8654c7340ac600d3cd406e86c04b4e00cc2e25932c638b4468144539618b44a01e2e5b3d18703a5ac8964c414010c3e30d39d587450107821e11aa44b004a1a2bdb5126cb01ce2ad44ba055f9a020e18b54e2496a04d88f000eb5abf9d920354e7a0ba5a814d1a04c63d3a8942406088b078f0508afb9120feb16909d152e48f90e5b030eb101afb1068fef078e090370fd0250ff0b509d08b1c90011a3000ee0fd3001108feefb4eccf73001121002e8502ceaee48fc8e76fb90fcfbb02913d0630790fd05304912106ee9909cebe7⟩,
  ⟨12,5,3,0xa14d670f96b82c13511c51aa312f08701100a33a0c3fa383270004b2cd383007064e00889d421edc381767d7bc67c28b01863b4cd6e5f594280f0268f7ba3f6b816041cbef5337470cf658263aeba6919b31e3e1001014e0d2d4ca20b03f8c53fe0e0405792329b52a21c05cf01ef5c18c3bc9403c7fc045c1f02e69a05a842a8a520014186e4908cfcafb8ee0f8b0290ed0970b0e40f5af88f40faf141039082e48f74f5b048ee0faefd90ed083158ee8fcaf4cf94f8b06516d0971591190e3078ed4faef3902d00b0791f90e2fb906d03ee99054fbb0790fd05704912109ee9909cfe2fb4eccf3f001121062e8502cfba8⟩,
  ⟨12,5,7,0x8bd211017dd9b9a7608c060082790cecaa402b1c7ed0aa09020c2fc289b9202b03258814dc2c016dd00002dadab2d0f3bd401254b1b800137198330072147d88d1cae00e22601201598796c90126648c83838c74c05b093b47c18e9601244444c89294eece0e07357a33bd9001c86aa113d9001980b7bab32500128024182fecf74ff2fd0eb0f4ee8504cf4307900107f12100109f0011c90befecf74f8303115109ee8504cf42e48fc8ef6fb90fd02702913d0befb4decef70f0fd1062f2502cf6b0791f910afb906d026e99054f42fb4eccf83000ee0f72e8502cf2f15908d1270790c107af3916d033078f0500efb912106316909d10e9⟩,
  ⟨12,9,3,0xecb6581e7130581c80720370c068f9cf0000212bbea4d020b446ed2e038055186b59f49018917f9ae1178480e8365e40b19b4c01ad455e0dc5090061e72b3ec920308721db0d89a7ab14683021c3558f40d9210f01c91953fda4394c02fd0052e111d79e81d5951e038afcedb88048b8b07e8f4a0c213a218044d6fd2d09d920104e61c6920021982e48fc8f76fb90fd09302913d11b078f04f92fb91210db16909d0cb15908d0e30790c1092f3916d0eee49038faf0490fd0b6fd913d106fecf74f5b0311510fee8504cfdb190f20faefb8ee0f2b0a10b90dae49038fcb00ced4f370650ed0f31c9001073000ee0f1300110909e8⟩,
  ⟨12,9,7,0xaf197f58c0282c1f9d1bf038400c0536ffcda8870600fea7f56908018a6bc5efe72c303a680740525ca2082a32cf00dafe8e52676e0504cf021f29d5d11d9402983325da740dec0e6270048a3842463c95cd0175e5e890299ca03df8c1d31f1201857e61b04e71f9fd4e04ba0b708c611539a0221dc5199085940225654ab2200539850791f91b2fb906d04ae99054f5f078e08edb04906d09f1690551030790fd0d3049121116e9909cf9f1c900110b000ee0f1300110909ee4908cf66fb8ee0f130290ed0f2fb4eccebf0011210c2e8502cf4ae48f90ea3030eb0f2afb106904e7⟩,
  ⟨12,9,11,0xf25a02cf201192cae8b7fad48680464891d405a25008040014cb609f5cb044a0005503cba2d9604148007d1df64d58e868288c65148e490141e6b3826808a000ea6d7b2c150101c010ce1c24ec0945c501fb946af872dcb01f64567d45c4904b742709d050b98030a62613c4c705f5f5ec28e028bdcc70f5a920c75018a51c064103158ee9052f4cf94eef06516d153078e08f0304906d0b716905517afb4eccf03000ee0f12e8502cebf0791f91dafb906d032e99054ee7079001036ee1000eef0011c9157078e08ee70fd0251170b509d0f2e48f90e22fd11510dafb1068fd71c90011a30011210c30011090ee8⟩,
  ⟨24,1,9,0x166eb1ac31008da257b1120053ae449a9bdd66e34141ad243b77a501074ebf2d431d42803fb3beb4816c581011d299428160e601eba1db2f85838c00444e8c45d8896ae2c14c8ba428631e580b8f3fb4caf8480e5172fcc08008932b0400d19aeda8ab1402995afa1863c2c05184d3910011570010010270013910270f0c11022dc0f4cf1f0010e4fdb391001157000f04fd30013550130f0e09076f71240ff72d11391171612850770f1199086d811fcf270f1001022dc1000f1f001391026c90f20eb6fa12a1002f610d0f9efd8bd8fcedc1000f1ef39098fea8⟩,
  ⟨24,1,21,0x98b468eb27940149800ab851c093b17c010a2f9000000049b359c1192a38714110048482fc6072401626ba4c601d080be598f5645011215ca847021b02fcce8cc60b04842afa10e041c7c516b4c63c64e080780c57b342544af62381002553e278ce6c8408625d1075b8c853ed8e0b2dd20030dea3eeda6c709a74e055c7a650149940349780ecfaca2b087020088015e288f02804088b0f0c110b70910d90ab2d10a926f160d7d142f11198f5b2811fd2470f13f110ae09048e5ee99138eaafd8bd8fbadc1000dfef39098f8739100131f000f04fd30013550131612851270f11990fed811fcde72b123125ae990d8eb2f392d8f8b17cded10ae38e38e5ee85214eaaea52f4f12e990d8eb321d24d1e29⟩,
  ⟨24,13,9,0x2f70788ba0090335d4e9e0100405fc4fa724945c41c0218e56938a428023374c4e1544814049d20d713b4188340266ff56c84208a2cdc40120d3fe9da4fc580412d3903eda75cd2a9a09147b743c2ed2c02b591fcf18dd92c1015e2d458a480a8d38b8dbf68b18a06840121b38ef42d5e5811e3478d5f424ae607000068b0b55a55240c3768e0136380e310490f0c10e470910d90cf2d10a915afd8bd8dbadc1000f1ef3909903717cc2ce7ee38ef8eb317d0ad0c30f0d0ce9b0911f912f2d100d1270f0e08f7af712411172d11391b30f12f521af711f90c2d3100cf0b391001157000dc0eb30012110f6ea52f513ae990d8fd321d24d1fa8⟩,
  ⟨24,13,21,0x93f2bb1401711cf2d66044600c0fc87e77c492e600b37e1db9b28084d004a9b58e288cc1a5812a2edcba11a96cd01617194424e500b00d861ecad2afca001e038493ed45dfa8b2008a66802a77e561064b0285dd002249e3cff2c803fe4e04ccdc72192c12a29c041366bf3395d2940c022f1d12c0e02791d1e6ea86841806c28f87431160300138c50f0c10ebf0910d91172d10a92c2c910e0d6f0612a11cb0a10d10cefd8bd8da6dc1000dfef39098fd30f0d0cf130911f91772d100d28f0f0e08ff2f712410cf2d113931b0f12f5292f711f907ad3100cda32b0dd1142fc4e14ea71f51c528ee19118ebee21060ea70c936928e8⟩,
  ⟨24,5,5,0x2c4a54f2020139f03192c4ef332078097d2589f1c2ac260032a25713e4be569cf01d187f83a8c380a291792a11324c01c9afe1ace4991394e047a6eab82f0cb7b9c02847777096b6c69c582276cc2350f6cb01973fd87e3139e5710f072a0a519be3d9602866862cb05d061be4e03618cde9a092040260dcbb4e95e991c0ac1377253a332c0519c4f69269033000dc0f732f90590aae19118fa6e21060fc70c93690e73211c10f70ccf7d032efd32d082c90fe4f530910d906efb1365096f694290bf1e10610631b90590970f1000ffadc1000f7f0013910bf2b0dd1032fc4e14f731f51c50ab160c80fa6e5d00cfc71cd1fd0e68⟩,
  ⟨24,5,17,0xd1be185f1c0c0f8c52d9253206804f5f47811404805ef7bd1c08014f64d794b8bc481f6ce9bb524901017e90a0a322c7b0e016d593470e029833493129022241307280023bd19e90461bf0a63d202081fe37bfc9cf6a02485200ff08161765c1859c009ae757c40d80147cd06a0d802e69b516040eb2d8577ac89605aca3f5f1c0139473211c12a3090dc1002ec1170f930f0c10fe70910d90b72d10a9212c91070d9af64f34f8b0153650d2fd9119056fa12a103f2f909923b0f0d0cfe70911f90b72d100d2133211c1286f71241026ec1170f4317cded072e38e38e5ee85214f42e350c4eb2e09048ebf08d37d1228⟩,
  ⟨24,17,5,0x17da230be380629607db24a640d009cb98ca06059dc5295357b629902003a668e801b140e4039511860273e5f94925067e580f01d5157610001585db0600bcde400000299010bf1a01afd30296447596c2bbcb025034292b41342528139e86d7ad512e818780e035f584bc3f0050b8803497b4b7fb8bc58d010cc359b056444b62683194f64b0e0965b10f01e17e2a9a10f01000010158801702c30c000acfb077340aedc77dd6e200941433211c11f3090dc0e9aec11710eb0f0c10d770910d90db2d10a90fec91070f8af64f34f7301536527afd91190f6fa12a11bf2f909910ac910e0fdf0612a11fb0a10d10870f13f130b240f4cff70010e50733910010bf000f04f2b00135524ac91070f8b0911f916afb12791d317cdeceaae38e38e5ee8521510ae350c4ffae09048fdf08d37d29aa⟩,
  ⟨24,17,17,0xc832e1ac71241c687d3a7065146009ab8d2cc6a915a6022501929016dcf2ecf020e40249c6029b3f46802010938d8c2645e0f01cd3cecc6976314909ffa930466d450c1a0903553a002a0505d810a76c3084681d8d8ab916a4a00d961ff0253c9000008e94cf464a716098c43b70d00053c2c0838a28ce1ac08a69af8e0468242806a749af9c02adf6c89402299e3c1e055cc8bd75c2405184d0f13f1366f710d9056d310a8e6b0f0e08f76f712411472d11392d6f69429286e20fa0e531b905914ec910e0e26fa100cfeb0a137d2eb17d16d1df1c9109212e85315126f6926911b000dc0e532f90592530f0c10dd2dc0f4cde70010e5073391001287000de4e9b00124d1c68⟩,
  ⟨24,5,11,0x2690f3f71c0bd685c4394438a68109ec3dc281e72cefa28c6cbf30f01c417edbb900b8500813cb8daa00a10d01d8c566460982320d065ae9bf119120418246ae7726d45d8468021468e863a30b0060366af7461858c0345a16af8592021aaa89a3f84dca05dacbe8f61371602c9b35c3f915940ac375c29172280511c6c91070e770911f9092fb12790830f0d0cfab0911f90932d100d15f0f0e09036f7124104b2d11391870f0c10faae08fb8f1f16913910f0f0c10f8f1f904910b1691390beea4d0cee6e98f28f12de524cf933910011a3000dc0f730012110470f12f5132f711f900ed3100ceca8⟩,
  ⟨24,17,11,0x6120cd7edb8ca180888a6173bc4e2c04b3e194b2302ed33402e826b18fcdda6681079b42ced4c9cd8a3412fc73dc52c8d8a680e47414a6c438aa3f678103089c4a8fd47ece00c8600785fab4c1c02165c800d5d0a0a00ba3002d67b54ad0d020a6653ba30474b0331937ee0e414011af4ec1b4bc72c70d06e2d3bc8bbe7681a016e3bd3b25ad05221c026e1b3b1b6240408cb160c80e3f21d0b516b08d1c51ab0f13f132b18cf04feade500ceef3910011a3000dc0e5300121114f160d7cf02f111990cf2811fd28f3211c129ef7124116aec117104b0f0c10d96dc0f4ce770010e5072c910e0f02fa100d0030a137d2c2c91070ecafa115d0ab0a131528e8⟩,
  ⟨24,17,23,0x474e40143bb32c1073550c39d6a3ca700d1c5f844670d2786806ed24147766120a4f02083cd651e03eb6c0681faea507cf7747fc0f0146fd97f00cb870c038e232f2f7769271c028ce46ab31b9728b7ea7001f2c61724d035a44f01f0513d13cba8452ce012b51a1a208a5980096e9eba680a4ca04818e458a5066f9a02258aed304c2985a01e02477834a9e0280509850f0c10e2b0910d91472d10a931b160d7cfb2f111990572811fd3cec910e0d4b0612a12430a10d10ff0f13f13bf240f4d1a70010e5072ea4d0ccbee98f28df2de524cfab39100136b000f04f2b00135524ac91070cf70911f91d6fb12791973211c142ef71241122ec1170faa8⟩,
  ⟨72,5,23,0x7404e14392010fe6af4304285802122e420fbcb90b307812bc9a59021537b8e01cd7c50a53223a502a64ad50c214a0061a6b8f77978598d04ea545009ac8960398a501942479078660106878a2616b8234e01a88832517227081ec55104db5d7b730b566919e03119447778e2b430c079a47a8de9c14020137aef1219c7e01c002da3daa8200511c73b09e10931e09a103f8214712eef89c790af6c100121f2591c910fab100136b000940f730016310474205810af2d14811537811512632d10010ae941000dcf001ab10be5b1150cdb0488f8faf25958914ae1dbb50229e9018e2342540d1c27⟩,
  ⟨72,5,47,0xa0771b42ac066cb380281db9ada2ac047f48880c22252f7d3204c98701e22585a184c98c020624e86f9d1d7fc6024911952cbc328c02121367da8d75cbc70f048feea83d09bd3ed0200388bb9466aa4d5405f2278124c47dad869b4c00884a188c4b363bfdf2f8891502a94176471b7f5481200190bb0cd6905f09fa0e030660ecf27e9402dc1ff0befae0802d242205bbf13d081410300239832d100120f1b18051a67912acaba690a3496ad31708e9add12ccef3a791896fb1208210271193090bf42058120f2d14812437811514e2a11850c971b0c350b773166551e930900af32d091d16aa1104cc4a9314d0c0aad8b68c42df97e8f1b2d18dd29ae515e8f36791024a928⟩,
  ⟨72,5,71,0x9863e20c02280a42c3a6b622e4c2a14880a7184a9e45ba4392700c114bf6b38ee13ce01c6477dfea2d2547f85a58900d4e72e735fd079bebd100d104101b8b3d16f4e00475ddf8000c35c8fc68005c000027397ee64c340331c42160ac2f23a5010a396c428800bd2809cc4390a03f8831c1508516040c3598b7a727c2ee84f06a44fad405341f459e025c94ec967079960d5ef44a51200411432d0a1928ee516c0ee38713a988ef89c7905f6c100169f2591c929e5e8bd85c31e09a1152e495d8e8f0a03c0fd35d11815eab011d0b5bab1001a8b000940f730016310470a17010eae516c0ee38c11d18caa11a48ae6c70be0c4f5f13396370a03c0fb6a30e80a3eb011d0b0a8⟩,
  ⟨72,29,23,0xe7b9b8141962047774428580c8ef0e42e32481042ca7d9b8fa68cdfe92018a1d1aec2380903a67000f11490788a8998a100235c6151514757874e046389981620da249c0290707ec7faa880050c7027db4cab63d73c700c9e1301c32eae368af5787649000078a143326c93b2420040f1ee8cd14b89009fd5c9be470841a04223824b0ae4969808c43ab5000723300139052d0a18eb6e516c12438713a9426f89c794d76c100121f2591c91a65e8bd8b1b1e09a0df2e495d91a6d218c12c2b50ac0c729c13b0f5f0a03c0b535d118128ab011d0f4bab100136b000940d330016312573b1b615d2b5139cfdea1104ce5ea118511571b0c34ee37316654da8⟩,
  ⟨72,29,47,0x6e64c504d77c90e8c92a9806f4825da122f80533c08084fb9282aab545f9c014d0003a395a3442c02c480014f7b81d6dc1a01998d4aec2bd1c5a8ce045d2140ba920b519c01a0b4586026f34c9986832a43104de38960d01eb7a1c04aa78d3fa4f0431a4b129bd542979e03157de9dd638f11a6cf9d107998b73c5bc248a69e009d2cdc044a461603d43ae1180810c93b09e0fc31e09a0ebf82147171ef89c794af6c100145f2591c926f2d1bd168ae5128900e7911f8b3bab10016fb000940d33001631256691310b2b0f0a48e6b4117495b2a11a4904ec70be0c1f5f133954f420580e8f2d14813c37811515532d100119e941000b8f001ab144e8⟩,
  ⟨72,29,71,0x724c02a852008eaf9497464811bb75c8eee2f45839e5c8a5624ca00cc9bae03d38dd5fe0700354f95a8d6769f20f00c0af5f1063d582d1a6d79302ef9366ff8965980214f0a01d9306ae5008533b0992b4a022613e604c705f5edf428e041e14063c0449fc4c02f823b5f3f8940451208d5c37a9481a0dc3fba1508240311826913107d72d16e557edd1555026a11428bfea30e809970519e943b2d0a19096e516c11238713a99c6f89c794876c100169f2591c93372d1bd177ae51288f7e7911f886aa11428bff1b0940f07731519937a79189afb120820de711930921e93069858b2d0b810daa11428bb28⟩,
  ⟨72,53,23,0x240e9485025eba88040b4c6c7c1692016c72686920083a1804280166094009e0386400000f9694113e6b3c00c18000ab04ef87889a021a0cd0a1935c379bd5100360856aeed92038cb848073618ec421966802549289e57afbf1397b92022d67d8ed78192ae8e008e25fa62392ae9a011a396a77c08e8a254e047d7a13d2d3f06c39e02820552d7e76811807d4e3032c3128033102a11429156a30e80cf70519e97532d0a18cbee516c14838713a955ef89c798ff6c100121f2591c923f2d1bd198ae512891767911f8eb3ab100136b000940af3001631467a79189483120820a871193092672d10010ae941000dcf001ab17df3b07b0b36970e38ca30517b95ea8⟩,
  ⟨72,53,47,0x9863e20c02280a42c3a6b622e4c2a14880c6bf0b31481b4392703b7eddae75d3c278e02083739c826848ef274780f0608291a9ad6a12d0011c616007e8e7d212fd00116eb46a51a2425f9e01a042160ac2f23a5010a396c428800bd2809cc4390a03f8831c150851603903598b7a727c2ee84f06a44fad405341f459e02dc94ec967079960d5ef44a51200511832d0a18daee516c13f38713a982ef89c798d76c100145f2591c93072d1bd1a7ae512890e67911f8be25e8bd865b1e09a0c72e495d93070a03c07735d11814fab011d0e3bab10016fb000940af30016314670a03c0756a30e80b2eb011d0deaa11a11396c70f34cf75f166587e8⟩,
  ⟨72,53,71,0x5a8de2e45b12568700131d6001f2ee09409446c0000321e7246075881102022f807f5601d727270153a0f924d3fa1614f010b11f8eac238010ff906a2c69488e0261684734eee530cd01cc866d6d427160490d8f042bb610e5036cd3de2f17a0b0203f486301b89018aebaf40421b81a03971ee8cd14b89009fd5c9be470841a04223824b0ae4969808c43ab5000723300239073b09e0ef31e09a0d3f821471b4f2d0a18e9ee516c13638713a9afef89c798af6c100169f2591c93ced218c13c2b50ac07929c13b0c6e5e8d98457000940af2d095d913bab1001a8b000940af30016314673b1b61c12b5139cdf2a1104ca82a118510271b0c34ebf731665bc7420580c6f65521d7bf1a554d5ae9⟩],
  [],
  0x3c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c070380603405068040301702c03064040301602c03068040301702c03064040301602c03068040301702c03064040301602c0302813024020200102812024020200102813024020200102812024020200102813024020200102812024020200103c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c07038060340508c040301502c03060040301402c03088040301502c03060040301402c03084040301502c03060040301402c0302811024020200102810024020200102811024020200102810024020200102811024020200102810024020200103c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c070380603405068040301702c03064040301602c03068040301702c03064040301602c03068040301702c03064040301602c0302813024020200102812024020200102813024020200102812024020200102813024020200102812024020200103c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c070380603405080040301502c03060040301402c0307c040301502c03060040301402c03078040301502c03060040301402c0302811024020200102810024020200102811024020200102810024020200102811024020200102810024020200103c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c070380603405068040301702c03064040301602c03068040301702c03064040301602c03068040301702c03064040301602c0302813024020200102812024020200102813024020200102812024020200102813024020200102812024020200103c07038060340503c07038060340503c07038060340503c07038060340503c07038060340503c070380603405074040301502c03060040301402c03070040301502c03060040301402c0306c040301502c03060040301402c03028110240202001028100240202001028110240202001028100240202001028110240202001028100240202001⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check19 : pass true b19=true := by decide +kernel

private def b23 : Entry := ⟨23,24,[
  ⟨12,1,1,0xb0737321124132605c171cee581314a5e56c9435ba6827422b20b86b74c0250f990b52026bed176a8014450b6000102d4aa6000009c81b242a07957340544c801fc283253eaa9e07860e322a73c5a1380730cfb904ae6d09628d05505b3ff2072c14877a20145201e07aa1c09eb9e09d819c58674d3a34033ce13e8570ca9400768c1bef424088eaa10000ae47e5000009c812cf4d13dc93408a60da8661bf12c062848ff9038fbee99024fe7029225036fa528502ef10fd100b15504504af88e08fa30d8f05017169085006fa528502f0f103103b155044ffae70f20fa2fe918100aec109901ae70e40fbf0d8ee0fe6f61098fcaff8d7cfbee99000fe6fd905cfcb031000fbf16900102300122902eff903904b03ce5cfe71cd05d02e9⟩,
  ⟨12,1,5,0x7d881d0231682c1a068d8f48400f64bd8387e4020aad43e6d45064d01c8823f33e35a2326a70036fa67c9cb34eb44f0219230000ae4a3d1ca471c02d60001953114bfd9803189c8cae573a44c9c0188b34e3dc9a7c7d8602e7a4a6c994281b74f023e1c007185090100ad92435c9179a040a927c95e1205e20d003cc2ba860fb160137eb0c3704808941c0fe83d416e20071982ff928503f16900109b02905cfdee00f90f0b078eb0fff05114900ef88e08fceebcfdcf62f4d15cffb1b8e790930cd12d0830650d5006ff8d98fb312cfad08f10509504ae710e0f970191810171410990bb03100105ae99000f6f00122902ef88f04f7b0d912105ee9915cf828⟩,
  ⟨12,1,9,0xe7a99e19f6eba43400594c5561dd7317c780ec4e21778f023c6682154cbbd122f1f4d4f014c389c876e460950680128dacab5d718145f1101c57b5d47794928960f024d92c81e40f16029868e6bfff1b8b31e682126a2b905eda9dd19001cf5e361b35373fcd00411de24c85df90fb20029a29aaee2a21974c043f168b0de76c9803028cc1664a5938ec9e0a3223180ede5f33404288319d01d1670f0fd108f0152250371b8f75166fe91810231190d50baf88e08f531450250e2f4d15cf6f1b8e7912ef34ed4f630650d5092f88e08fa6ebcfdcef6f4d15cfbee00f90e8ef89150fab051149086ff916cfdf07915108ee49094ece7⟩,
  ⟨12,5,1,0x7c08f1dcd1a9405b4e1e6e317280860e91d3ec969983409d88c800ba6868a05520000e7a31f041602984340e46492469660066af8a924d2cb00857b499acad12b963d003d680ada84d26429c0298706847c8e34188603790519958d5c0c01789b1123c61eecc03b41a0010eade48392f8ee0d300001731340839059e8a6820d549cd00e9f0fc51cd8ad9a033e002bc7fb6616068ae4b911c0428c31b8f75012fe91810b31190d5046e711c109f0d91210770a1099082f88e08efb145025016f4d15d05b1b8e78f86f34ed4f870650d5096f88e08f4eebcfdcfc2f4d15d0aae00f90fbef8915106b0511490bf22900102f000ee0fab0011990d3031000fbf1690010230012290e68⟩,
  ⟨12,5,5,0xabdc405881341d2de1be59c02edc03f63d92b65380329d8bc604399359806dea95621f80701da400701bffc0f849e59f95f4403bb00002013d716f460e0279c00012b5c17bfa30380538c55bfa763c801e61087825b5c211678901094e11192a2dcb05017b8802999b45db52ffac660e06aa9b225a963318038ddfa88c5ff52991c09738fc3c66332c072082fa52850e700100102f1cd05d0e71b8fc9076f28f94f56fd92150befa4e24f4300112109ae35044f56ff916d05b0791510d6e49094f92e70f20f27018e80f56ec1098f92e70f20ed2fe9181082ec1098fe319d01d0e70f0fd102f0152250e67⟩,
  ⟨12,5,9,0xabdc404a652719cc00f19a0467b5ea15c10019e9f30a1c942c070927992001021e42808ac40002489043966f8e00cd5773e6da108b02114cf8fa6e5229fd0f05be636ff488dff1a0410a0bdd42018f0d34973b0a017bdb753104547d0d04d6e9a2bf9003225bd6031b3b308c008a14312b309403e1e778d9cc19408d155e82b20072844f890fd04ef29120fc316915d19ae00f90e3b078eb0fb70511490971b8e790a30cd12d12b0650d506eff8d98ee312cfad0d71050950d322900119f00112109b001199082e711c0f8af28ee0ed30a109908303100106ae99000ef70012290e6f88f04eff0d9121106e9915cf7e8⟩,
  ⟨12,9,1,0x1f20c1450705fd2ae0a036bf9e1c241006cf67dea3482803285d92801049205c6585589251147a940070f21182490089b20426413048580eb0bf586e090b01baed33a8e3f9288d01b3c0871fe1b1601968d6345a1689066f259681e120366f258785a1208cc6310061903031000fbf16900102300122919eff92851ef16900102302905d00ee010710130791510eefb114911f03100104ae99000fe700122919ee711c112af28ee0f030a109904ae00f90f6b078eb0ef70511490cf22900102f000ee0f4b00119915a7⟩,
  ⟨12,9,5,0x7c08f1dcd1a9405b4e1e6e317280860e91d3ec969983409d88c800ba6868a05520000e7a31f041602984340e46492469660066af8a924d2cb00857b499acad12b963d003d680ada84d26429c0298706847c8e34188603790519958d5c0c01789b1123c61eecc03b41a0010eade48392f8ee0d300001731340839059e8a6820d549cd00e9f0fc51cd8ad9a033e002bc7fb6616068ae4b911c0428c31b8f75076fe918112b1190d50eae711c10af0d912111f0a10990eaf88e08e2b14502508ef4d15d0931b8e78f96f34ed4edf0650d50fef88e08e7eebcfdcf4af4d15d0e2e00f90eeef891510b30511491472290010e7000ee0f4b00119915b031000fcf16900109b00122919e8⟩,
  ⟨12,9,9,0xcd16b72b1b240906370f28b25002342375f156294e6830ae18d14d2e3a4245001c6846d499e2c0500649ee9b73744d00e019c26deb72889058aae5f67762f41a03a09810866f80cf658079ac3cf129f1f0d00c82fa3c4295a72d0b5001a472c8ee00940410a1c943371490496b8282971202fdb4bcdc0a0d86a9c0867d5ca512ada300831c4ff9038fdee99024f0f0292251bef890fd0a2f2912102316915d20ef88e08e56ebcfdcedef4d15d0a71b8fc90f6f28f94eeafd9215162fa528519ef10fd0f4b15504515b22900119f0011210fb00119910aff903906b03ce5cef71cd05d19f1b903919f0d8f9502f02921519e8⟩,
  ⟨12,1,7,0x33454e830920313a90c9bbcd43340117b8117b1f0eb3012fa5452bdc031d9b4800a8a26f2185b10d4d34129c34f0737a53e6802758528d86d6e6e7a7822766e00864f0dcf4f0186750811fd7ab0d2c1712b865f28b33058e800e20b456fdcaff442d8800451188c5a8b24c01111ced34d2376837aa783fc190c6d6a51cc007a38c5a99c94bccd019845e80024faca160810d10f8800436501262144ff9038fbae99024f3302922504b1b8fc90d2fad174fdb10510d0d6f890fd00ef29120f8716915d0eb1b8e950d2f28ee0f5702910cffb229001143000ee100b00119904b22900114300112103b001198ffaff9269046ed4facf62efd094f46ff8d7cfbae99000f32fd905cfb7031000fd71690010d700122902e9⟩,
  ⟨12,1,11,0x260d1549d0803de449836a611604763fd745a948b18081614551fc29fcd3802314ca24af532fd18002935d5b1652806115b73c687e6000068df3c046801313720a1203912b7e0e04ba2f51c02a093e8089e497a43c683b9c537f4d235230e020ff743fc2ed8a053e91f8a4a067e9a03069adc6f431d5b330cd00014917cbaafac4111e047311c22f34a9001a02b83a38435002c0429c6e00f90e0b078eb103b0511490372290011fb000ee100b00119904af88e08f3f0d8f050cb169085132fa51dd003000ee100b1cd0451b2e710e0ecf01918102314109915b19cfe51a70f10310befed225022e711c0eb2f28ee0f0f0a109906af891f8f93144fdd1130b515d0ea8⟩,
  ⟨12,5,3,0x87291d872b2280a144ab83c648071a7991ca60b2ac683337dfe3d1c390c014c025c07abaa0d68680f4a0005e3be5aa346000f31fdb48000fa4b01c7ddb574b2afc5aa7278130e2e18d1f31c4ce01524feac98b2afa28003126e27322ba6011cd5c5a40d2281e683bfc26e3d6d503cd024b2ec0aa8c194502e904a776807e4c021924e3fbb2e88d78e0580c713000127699c2680000eb0ba2959239a600e53044f890fd08af2912102f16915d0e6e00f90f3b078eb0f7b05114906f1b8e94fc6f28ee0f3f02910d04722900108b000ee0fab0011990d31b9189116f3512d05ef9d0d500afa51dd0df000ee0fab1cd04509719cfe508b0f103102efed2250e6e711c1052f28ee0f3f0a1099032f891f908b144fdd02f0b515d0e69⟩,
  ⟨12,5,7,0x178528a8a6a482ddd008dea1ccb026104ca0851c20da0e05829d99909045f61c041d11c02df8d6ec230e050c1e5fc57f8461a0290fc0beddcfe33e9c0ba8e4e41b1a757b3809192ac41f4e71590b05dd8b8800c0b9937b8002e0280eb1800019509eb08b1a03ec5b2afb6454201a02234c167e5193ea758e026c4773fb7c9401e5991da2b9671e9a0871b688f84bf2c0149851b8f750eefe91810a71190d50d2f890fd062f29120fe716915d15f19cfe50b6f10fd0f3efed2250d2ff8fc8f9efc4e5cf32e3505cf1ae00f90ebef8915102f0511490e7229001143000ee0fab0011990d2f88e08ebf0d8f0502f1690850e6fa4d7cebef11030faaead044f2f1b90391430d8f9502f0292150e69⟩,
  ⟨12,5,11,0x566566ecd224033f984799305004ee4623b4a363e56703159cd353ce72368b5000cc6bf703442e4832ce590a573c33338f0142d79fa27d3d7cc0212513b73cf5f180288f4c110f32269032a7034d49ef59d83f0c0192f230272786f908f1001e02d3b704eeb81a030496f57c6bab2d0b4e03e7caf84eb92b342d200307907e7eca708d1a02c313f2448dc23438053888ff92690e312d05514eefd094f7ee01070e430791510e2fb114906f2290011fb000ee0fab0011990d31b91892330cced5052f9d0d5032f891f908ef28f04eeae99084ecb1b8fc9152f28f94eeafd92150aae70f20e5f018e80f62ec1098ef27⟩,
  ⟨12,9,3,0x2a63c91868c0a0609fd9c2c41201ec3bc9f8281207438fb2f41c02c09105d92c12481842000d352fa8256602b57bac6c77200030d81c03bb8c91104e1b160320ac860e81cda46eaa700d3c50e8660f35dce005a630727a71dc877a3d10591688ca0f504fc29e028dd90e00dc15d0a2d0f0489fb79bbd10481a04cca76257496140b84879f85024092888ff9038fe2e99024fc30292251ab1b8fc901afad1750ef10510d132f890fd0def2912108f16915d15aff8fc8f8efc4e5cebae3505cfd2ff8fc901b03d1a514ee3505cfd322900108b000ee0f4b00119915af88e08e3f0d8f04f9316908509afa4d7ce06f1103100aead044fb71b90390c30d8f94fc302921518a9⟩,
  ⟨12,9,7,0x1088b8ef1424808440b8919d80cc012709644003a9210cb040401951a7f8800cd8e794861bad8c009061b87a186c6346005aa345a63490130dfb341292ca01699b87925920204d83bc87b664b6b8c878104a4bc37ecca01a7927b3ac954a01b3c5265dd71160384846504451668b07b329c7d7a8d121a0407925e6e5a1201ce231001310ae01070f1307915112afb11490f719cfe510b0f103108efed225196f88f04ebf0d9121142e9915d02f031001062e99000f3300122919ee00f90e6b078eb0f330511490f6ff92851eb1690010d702905d022e711c1062f28ee0e970a109909b229001143000ee0f4b00119915a8⟩,
  ⟨12,9,11,0x40a3e5132091089a0421946851c07df182fa42d240d485eb076150581032a0db7ea357970e43c05bb800061e50f05a69a042f0001b6d2775a69802914882e7f3614380d0630fce2f6812019c5d736a93d99232602c8f28c3607dfb84f9ad201005088a0c2f6e4a8e03fd76e0647730e1a031eda51f8a2d9e0b001717100ad49403d3835b9949005cd2180e7200830c31b8f75152fe918111f1190d5176e711c0fe70d912118b0a109913b19cfe5136f10fd0edefed225182e00f90deef8915107705114916eff8e94f22f891510a71b909520f2290011fb000ee0f4b00119915aff8d7ce0ae99000ebafd905cfe7031000fe716900114f00122919e8⟩,
  ⟨24,1,3,0x171971475364a4601063f30d88e698c00fe8cd448a9510f8f0d00033311e25273d0a09e031e512a2e13109042238d203bc78d661e028d652091176955e9c03de4120a26e3f300720b250ba092416490000cbe4d223d99a0122800219882866a9802896ae241230d9601a1a532490a01270c05e58e03c0939403c77e6e280d2140864207140711030614ed052d31048fab001114fd3338fc9036e20fa0f9efd9449023370cf10530310a903b23135905f060b14fc72d104905f001114fd2f113f1036e50e08fced31108f8ece0c80f72e51240fceec113101ac00e24f730f0da9022f612a503745100108b0012f500b00120504a8⟩,
  ⟨24,1,15,0x458b906008b12800eb564480c9f26c622e0002bc034085a92258fce742c023ac0763e705fbb04a02000c565d8450e060340519e284e7799f2c05c6b99ab66a500e61ca8840000df9e2e60b0c99000946d637419e0000045f75001bee49d149b4dfe4d0126855de3e5bc12488f008cedb908a12489a0317faced44abc8b4c0240d61a641cd154d2200456d69b88d5360180497cc523de7e0300511c2ce108cde2e50e08ef6ec1374f7af10c10f171b0e091132d11091aace0f74e371b0e0911314137510ace0c80de2e51240ef6ec1130f7b338fc91d2e20fa0eaefd944900f0614ed082d31048e43001114fd34510012b30012f500b00120504b371311243198da90faf391a8fca8⟩,
  ⟨24,13,3,0x2ca25da50444a0519f6ee6ea30eee1c02093279fce009198012fcda9b3889c0350c44041d6aa0af10a3cc649c0a9624008cbebbce754440334bd022a8c55843402bffb5aaa8805812616f910e54654b1980a8a9545577ed79c38072bf9ce5f95f42c07bd2e43da25ede407812248aab95e000010815b6ac200339c8000307014d79b3282001848b295617df298043d556c791bbe960faedb3179dde2c093143371311212fd10a9082dd135917ef10c10d971b0e08f3f2d11090c6c00f20f1f03d29518aead2a511b370cf0ecb0310a908f23135920af113f11db288fb90171692b91cece0c80db2e512410eeec11310b3371311213198da8f02f391a91033711190df0313011badd11a9076ff0b30d7ade4f4cf3ed9511d0769⟩,
  ⟨24,13,15,0x8aac8a01402fd3010a2b24244c1be468109d164d10e403265d82924eca00d347169a282c0494e1c24f8b02421308b7773580c01c21b8013f2884801b0000921b3b1c02600693914432a04a1745cb1cf056e287936e4227191b8a4047a78351c270046ff232202120024a4d16a85023a00038b1d63240939275bbb4769b23b272900496bacbe03a532729e03f4855f63b6a4a995d2006cdb3ad0464331f380229833713113cafd10a906add1359066ff12150d72d10491eafb13ed207370cf10830310a90a7231359322ce0c80c22e51241016ec11310133713113cb198da8fcef391a909f338fc91b6e20fa0e7efd9449232f10b14ccb1b0f29076d31054e46f113f11b6d79048e7f1692b9232ff0decf16d31048e670513ed26a9⟩],
  [],
  0x44090400803c07044090400803c0703806034050300403806034050300402c03028020540102c030280205001044090400803c07044090400803c0703806034050300403806034050300402c030280204c0102c030280204801⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check23 : pass true b23=true := by decide +kernel

end Lifts.Pent.Ninth

namespace Lifts.Six

private def b11 : Entry := ⟨11,[
  ⟨0,0x24002d6200ee00796b4dc401340d6a6976400fab2d6201af1326884801cb53096203c3ad2c501f88ec3048b411a10e04106002d721000c202c80a011de7ffa841004ce5d910a0677851140239977b080c8bb6c1407ba5081212100c228602e00200200200202e00202e0010170010010010010170010170017fa8048017fb7fc80a7ec7fb7fc3fd402400bfdbfe4053f63fdbfe601a005ff2051ff2015fedfd9ff100d002ff9028ff900aff6fecff97f78028027f68017f67f67f68013fbc013ff3fb400c054054054009fddff9ffa02a005fda029fda0049⟩,
  ⟨1,0xe6ed09b8706542059b8e01b5479ba10e0916e21161c062025c258a051377211808adc1631981241e0c6589a38106393b10858c04e7ea7e212004ebb40c196f0842804704b996141697e58280e150b4dc3002a1680370c080c2100a410c301700100100100101700101700080b80080080080080b80080b800c033fe3ffbfdbfe4053f63fdbfe201a005ff2051ff2015fedfd9ff100d002ff9028ff900aff6fecff98068047ff8057fc7f67ec8057fc3fbc014013fb400bfb3fb3fb4009fddffa00a02a006029fda02a0048⟩,
  ⟨2,0x122c52dd8e08c8e72c0bb24078ec446140d682180c5c9160b141731496280dc47618245a08d087028832bb0c055bacdc3008002ec30405d058604c16e00242180811c82c2c3048e81be4280af6c78374ba4807176180e60c05c00400400400405c00405c00202e00200200200202e00202e002ff5009002ff6ff9014fd8ff6ff87fa8048017fb7fc80a7ec7fb7fcbfd3ffc0240a3fe402bfdbfb3fe1fe9ffe012051ff2015fedfd9ff300cffeff8fd8ff8ff6ff7014ff98067ff8047ec7fc8058057f67fc3fd3ffbfe40a3fe3fdc02c053fe5fde009ff9fda00602a02a02a004a⟩,
  ⟨3,0x5ab6eb0a0129a8f211c06b14200bb6e1c0041601086e380864006b786dc200501bc2b0a03251285ac423006216e1b1880128f31816604903c598e68c0424657618060042df70c0f41600fda51c08777de4d25d24033996db080c8b8ec1408a18cd37181eb1d62010228602e00200200200202e00202e0010170010010010010170010170018067fc7ff7fb7fc80a7ec7fb7fc3fd3ffc0240a3fe402bfdbfb3fe6019ffe011fb1ff2016015fd9ff0ff4ffeff9028ff8ff700b014ff87fa7ff7fc8147fc7fb80580a7fcbfbc014013fb400bfb3fb3fb4009fde009ff9fda00602a02a02a0049⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check11 : ok b11=true := by decide +kernel

private def b17 : Entry := ⟨17,[
  ⟨0,0x9a1dd989920093a86165396500e432aa66ca4003ea84510701cbb8db866303ed4dccc6015d60388502d2d2e20c0410656ad4443013556444601d1c422c0603c11408011843143015692cb003f155299079403ae312880a3e62a85520061943023001001001001023001023000811800800800800811800811800bfc403401bf8bfb4063f13febfb1fe201a00dfc5fda031f89ff5fdafe8ff7005014fecfe7032ff10148118008008007f880f8007f17f83fa4013fdc053f9bfb40cc053fc602200e01a03e031fda079fd9ff68⟩,
  ⟨1,0x72721880c679670a1c03bb50c3cbd2006710521c380475fa7b68648a28009e0d3948a480914433143424502ee92d39848901066797e03140ad4d7d33036500633d4b310440027362c8d08010b9e1eb4280e59bd88e374a010ac2f282576e3cc041e26182e2c1960308e17f480280580a7f380a7e77f67f8c04401bfd407c064053f14053fedfd1fee00a029fd9fce065fe202b023001001000ff101f000fe2ff17f88067fd80f80a80c7e27fd80a4063fdbff4054053f9bf3bfc3fb602200dfea03e032029f8a029ff47⟩,
  ⟨2,0xaf1ed0ce64240bc453266380d151022ee3806bd1dd3960594c01872a7f9130e40211c3303059254c02194423546049239eb059fe16041c8de7a44280e553c44601d6ffc8ad07020117880094615775a87032cd55a8c009af3531cfd1940d3aa87b58724041985023001001001001023001023000811800800800800811800811800bfa402c014054053f9bf3bfc3fb5fe1ff601a03e032029f8a029ff5023001001000ff101f000fe2ff07f48027fb80a7f37f681980a7f8bfc3febfd407c063fb40f3fb3fea021fea00e03e02a031f89ff60288⟩,
  ⟨3,0x5ccc11ff1c0290ef321fe480aba90bfe204005921199988020c941e6a030228b4450600d3765cc2a8802d554c888e031480eae6403005ce22050043d9a94c9298a024aa8553b900314b156e8cc7022d550e199002aa23f080401f1100708c5023001001001001023001023000811800800800800811800811800c043fd3febf8bfb4063f13febfb2021fe9ff5fc5fda031f89ff5fdafe900b005015014fe6fceff0fed7f87fd80680f80c80a7e280a7fd408c004004003fc407c003f8bfc2021ff6019fc603202a07a029ff68⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check17 : ok b17=true := by decide +kernel

private def b19 : Entry := ⟨19,[
  ⟨0,0x14e62021da9fc6d5398b022a2d643b6a18a0399c572730a1960326632277c6044e18c9a559203ca3b9c198c151608eb29c85f2009305a29809ee8800986d521d4b9400a93d3936c4c4960c121ef272298930063b9032af58e055bd3c0eb20013905cb0aa8892c0858c7836a4004321604e00200200200204e00204e002ff4ff300900afecfe0fb1008ff67ff7fa7fa81e8097f681e7f68093ffbfd3fd40f404bfb40f3fb404dfe9fe5ff1fee029fc1f62012014ff501100302900afe10470090158068047f97fb7f07f68287fb8043ffbfd40340f404c053f14054049ffe019fe9f8a02602a07a02a0269⟩,
  ⟨1,0x50d8dc14194324a37540500d31339ea300e1b93c18f2664c020bb980b4e3025351dae138901ac11dce21e0905ab4bc654e01e18029020c76133b32480646c17650cc8b0199e95341470317d0522e81e16011d439ce999749057ed10bef212041398d36a64e7198080442805f5c72c08114700cff0fff02900afe10470090158068048077fb7f080a7d88058043fd400c0440a3f8402c11c054025fe9fe6012015fd9fc1f62011fef00d010fff028ff6fe0fbb008fec7fa7f97fc7fb80a7f07d8804805bfd3fcc02402bfb3f83ec4023fda04e00200200200204e00204e0008⟩,
  ⟨2,0x3f2141db5ca501637236a3dc9008026d20b96308b051021d8d123096029a21273662558a046a5597c391202c49c8900220e0080d33080440b6ae4c14314021c6af317c72381e085da9c88009b5f0d54600031d17a551203a0a40e50a89c90257f6c08ee751601b521ee392c894033e90e0397cb2c0311030270010010010010270010270008068077fc8057f67f07d88047fbbfd3fc400c0a3fdbf83eec023fb1ffdfe9fea07a025fda079fda02500d00f008ff7014fe0fb100900a7fa80780480580a7f0828804805bffbfd40340f404c053f14054049ffdfea01a07a026029f8a02a0268⟩,
  ⟨3,0x21472e68c007c0faa1804b0a71682f201882baa705e480c7ecbf1187b2017e34caa4380f0a918380564826e857497835cb01cc57bd0fd4e42008c210b2d02ac580e4efa414300737c4a0148008289dc82ded365016b60be2e6d1a6cd01476db505be990b0230ce64a4a1416028883813800800800800813800813800409c00400400400409c00409c00601a01e011fee029fc1f6201201500cff0fff02900afe10470090157fa7fc8077fb7f07f68287fb804bfd3ffc043f63f83fdc11bfb4025fea01dff1fedfd9fc20a2011fee7⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check19 : ok b19=true := by decide +kernel

private def b21 : Entry := ⟨21,[
  ⟨0,0x829f16063200486b3973de4808557adaa8380d276251239ca008dc024de979404580f03a94f4701968e5318606cc8f8f68c12041c226721dd32ca5005fac5c9648b28c0110807da4606005a8801190bed230305a88010cb009004fef03d01f00d046fe50017f58007f87d880080b800815800c033fbc0040040040ac16c03400601201e01a029fca03df4e00201b008fef00503d00d01f047000fe47f580880080080081582880b800bfe4013fbbf1407c033eebf94006025fe9fe9f8a019fc5f89fc601a8⟩,
  ⟨1,0x905907353201adc0c3da654c580b19c1962300566880c47024c7b40c61eba482671e31e047ca01e4ce47820705be8e95c0812012083dca6d93644803b408e1e8d90b010a215e5170f4a066dce00d96c880480071f87180219d90cfac4f5e0a05a36e48355e1401e2a51006286011ffa025f8a03e019f75fca001012ff4ff4fc500cfe2fc4fe300c7fc7fe80981e80f8068237f2800c04bfd3fd3f14033f8bf13f8c035fd60220020020020560a202e000feb000ff0fb100101700102b0008107ff80681e8067f17fb814806c023fbc0140f403407c11c003f91fc1ffdfe9f8a01a03dfedfb201a9⟩,
  ⟨2,0x15e150f497e480af0aa282fc900faed6c5534090543e3a0a03923079044602303f0a20e01aa91ad8045269606f901c992a4d2c07208e2757c6b7c901c35861ed96f96028c31f10a9312002008c99691c0ccc08011ad2200539004d288f8c805b3835555e314041edeb1f9d90086339214071182feaff100100100102afb10170018108067ff7fb80681481e7f1806408400c033f1403407bfdbf64032012025ff9f8a01a03df76001fcafeaff100100100102afb10170008097fa7fa7e28067f17e27f1806bfe404bff40f403407c11c003f92011fea01e029fc5fca0b601a0028⟩,
  ⟨3,0xa0b4ae702201f59318902400aa9a8f9a9010501eb4b10500cf7ac533500522583d68c4b7c36ca015577c0fc607f7b0602882310f287238176ba48e4702252e2d97fc8027f9ba2bcff94009cda488fd4704150cd27a9004124a1630c091370c083148ff8ffd01303d01f00d046fe50018047fe8097e280f8067dd7f28003fd404c0040040040ac16c034001fd6001fe1f6200202e002056003008ff2ff4fecfe501f05b00100c7f27f98008008008158237f2800404c0340340f4033f8c0f3f8c035fc2005fea07a019fc5fee05201a8⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check21 : ok b21=true := by decide +kernel

private def b23 : Entry := ⟨23,[
  ⟨0,0x64a2a2dcc12404a8ebc030448066641ca28042e0bf39bc0a01d0dc42622f9c850054f666b7d58a019b702cd7c769bcc048b748f854a8d379c018892ed989979a480960b4360320f34d0157c79b0c95d4a002a52e909a82f98021a05ef7dfc701b6259e71ea40fe1c02c754a0cdf632798026a4e4b432008388302cffb00100100102efe2fd50008128058048197fe7ec7ec8147f9401bfb4013fb3fdbf53e73ff402dfba015ff1f9dffa051fb1fb1fe7007014ffd014ff6fd5064ffd00b7ea8007fd80f8007ea800817800c093fe402c0a3fcbf640cc0a3ff200e00a029fd9faa0160c9fedffa8⟩,
  ⟨1,0x10e788c06046b30880405c00a103d64802d4d1380028a1cc1604d09767d90e009a0866904a28730c045b9452b28731604de288428544c889a039ae6476c9240520d2b0a88566674b001141a1d55a99d1a037ebd73678e073aaa1361c074bf419fa5090056561ac94224083f7bbfd2b22402f6eb8b83810608a05e00200200200205e00205e00302500b009032ffcfd8fd9028ff27ee8057fc7e77fe8147ec7ec7f93f7402bfe3f3bff40a3f63f63fcdfba011fee051fe5fb2066051ff9006fed004fecff6fd4f9cffd00b81680080380f8007ea80081780040b400401c07c003f540040bc00600e00a029fd9faa0160c9fedffa9⟩,
  ⟨2,0x3fd14bb987058171880499732b8a013a11e2e1c0344c08a7317100b02e310099117042732015eb8142e380883aaf7100ab82e2009c0006e04e3f24092ff72000a6d088580e41b71709d08e0391cf84a12007dccf0de61c0539abb8300c228605e00200200200205e00205e00102f00100100100102f00102f0017ee7fb7fc8197fe7ec7ec8147f93f73fdbfe40cbff3f63f640a3fce049fee011f9dffa051fb1fb1fe5024ff900b028ff2fd9033028ffc8037f68027f67fb7ea7ce7fe8053f54003fec07c003f540040bc001faa00e00200200205dfc5faa0029⟩,
  ⟨3,0x49422c7e45120850733f45c2405a25c29731c0bee122e30087ef2ea1e61c072f706280f5a109ccac4035219678ac800ca21a0fd278f472815c4e623f9b4500c3fff41fa8725028c5642b30e4a018829765c28338f797060193bd47cc60551fa170c028c41817800800800800817800817800bf73fdbfe40cbff3f63f640a3fc9fb9fedff2065ff9fb1fb2051fe6fdd008ff7028ff2fd9033028ffc8037f68027f67fb7ea7ce7fe80540b400401c07c003f540040bc005faa00e00200200205dfc5faa0027⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check23 : ok b23=true := by decide +kernel

end Lifts.Six

namespace Lifts.Eight

private def b29 : Entry := ⟨29,[
  ⟨⟨3,0,0,0⟩,0x2275dcc3ef49076baf3e981de96040685c00001af736d6d0be10048a8c00001fd700a4a85f100062e4524120714b01c87c7856ed72b8882703dd536216203753330d101878144d7c175a3994f0149e1ce32a6dc7329e0088a178f17c4078d7668085de16d6651aecd0181a17aa6641b491ce551007530e26d600383018c4a6039050d05eb73da054d03950520fed8140a9c0318cf7d3babc0949e1e00ed71785720051046ff2feeff4fc902d07f0c8ff900e2f8efe900d000f18e6b1e0fb50266fd6fdcfa70a90cb046da904b0626fb30310552a10690b7000f8d03a708afef00d0a910315ee98ffb0b2708b006fe30a8efcef71690390f26f8f02500d0010af1971e10730266ff301301f0e100302afb0fdb00e28⟩,
  ⟨⟨3,0,1,0⟩,0x1da9d14106d0e8602477a600c8dd540b04ba45e683d2e095bc29f2cc00cf06408520269e4e68319f418381119500b5d5200a1b38ed703a0024ce07384a8a45e92038ca009e833caf249667003910637be190f092cd100c19627c3295d6a0ce0047601980002386cd2680137cce2c2a75800021f128010620003aed4281cffd838d12000031bd9c039db15bbb90146980284d30004c8984bcd0422055f35e486f5f430083082fd6fdd0072a0f88f670f109d142702b02b006e790bd15f2090390b6708afef00d0a910315ee98ffb0b26f8efdcff50010af196e210730266fd703705b0a9084fbb2590190626fd6fcafa6f59084fbada9019062703b001001000fd8f8300104502e2ff2ffb00cfc8faef82f3901700e28⟩,
  ⟨⟨3,0,2,0⟩,0xf86afc1049ecb015c46b0d980013d960c010002c31d43ab2c041a8dd776e864500e39e0286c3d4140041300909adf0264406e4ae1c0aaf6bf6a315874340865e930e0001c3fa7b4d0396f80001405d1ef863a9e032ce66dd11535a47e9e019ca09dd62adc93966680acd47fa5e078f2b0c91024e05ffb87cd3758d0041a664483d4f1aaf200398a93e15ebaadebdb5151003a4e87246f4a03ea9a2023513ce5a0e227804c200f07af9a84692a300908c4f8f02504923106910b0510a50266fd7024ffad60f88f66f1109d142708b0130371c0fceef6fb10d70b270af001001000f890630010cd1526ff2feeff4fc902d07f0c8ff900e2fd6fcafa6f59084fbada9019062708afdcfcae78f26f4b0c901b0f26ff2ffb00cfc8faef82f3901700e2f7701f00d1890e710af3902f10669⟩,
  ⟨⟨3,1,0,0⟩,0x488ae746b90060f00027ea4fe1a09809674000ce8c2d30b28d01cb297a23c43c8606682886cfd4668c0cc0048a4410a0b930503ea4e938fc8004527810c43b5edc98f0451205a3201a03adea002a0ccea03983f5fa5826f83e06d332bf4d008391faac125a01d0e006a0fcb00975803a1e0321b8510131398d4c044c6d22c1682a91a03d9dc3625942140edb34914071146ff2feefe2f2100302b050fdb00e2ff2feeff4fc902d07f0c8ff900e2ff2ffb00cfc8faef82f3901700e2ff2ff4fe30e0fd8fd705103500e303b00100100105707f000feb02e2fb3025001070f42e6b23105f03a708afdcfcb1c10d910b050fdd0b2702b03d04ed2903f063028fdf0b668⟩,
  ⟨⟨3,1,1,0⟩,0x2b1784407474e9dbd843960130128076708e09a4d92c1062f00001b113c09687dba8964413b8f39948072a34b06e45baae369c052aca24ba245b15474006c0392161aca9475dd794805cf9bf556083acfe780a208bf56e38633661800586b5251fcaee10b7844c020a1b2614d4a39a938000001533a7d7d881cd13e2a208c840001fe19436cc0d025030f6639ab012fbdd381663f0e740000fc1a0b287839a00a0314084afe3c3d2c7bddfe9220075df7114023948fb2fdd000f90f42e6add105f03a708b013036e78fdd0b6f390d90f26ff301300d03902d07ef38ff900e2fd7037024d28fceff302906b142708afdcfcb1c10d910b050fdd0b26ff2feeff4fc902d07f0c8ff900e308b0130371c0fceef6fb10d70b26f7701f00d1890e710af3902f1066f8efdcfb9230f5eef6fb0f8302669⟩,
  ⟨⟨3,1,2,0⟩,0xe7bc7eb04905ecad90b678c649a019daf5c0061e6319a0169b0a0442f0fed380241eb326be6b661b41c052cef4333861b43402b4dd901706b52791b401c3b8cff44e02229a780e5200ab2764527b19800b89f61b8063dc08a7b48041dafbf3c479ac0d3807a6f7f227ee7146700481a61635d93701b903c0666cf67d0801f80701024b428c80004fc15480e00d12b0000027b8a04320075f48021243dcf48b027a0380648c2fd702505af590cb04725904b062703b00100100105707f000feb02e2ff2ffb00cfc8faef82f3901700e2ff3006ff5038faef830c901700e2f77012ff5188fdcef70c90d91066fb2fdd000f910d9197230fdd03a6fb2fd0facd610690b7000f8d03a708b006fe30a8efcef71690390f2702b01304f2d8fdcf9f0290d90b669⟩,
  ⟨⟨3,2,0,0⟩,0x10cc9f92188481c5c14760a89024f6b4625870450ae784e09616031e322acb5a86ca01e2005741b62a480000160f87d81e84aff1c0227630f46b964907cb12fe57f259180204a631ee500e400dec1d575fb00b4d02514acc1bd34900730a12a4112011ef542dbdfd34a04934bfd3208596010f820ad037391a1a00f540000aec00013db40e341516cb68000001f2c8bc9801054003470fb68481474186ff301301f0e100302afb0fdb00e2ff2feefe2f2100302b050fdb00e2ff301300d03902d07ef38ff900e2ff2feeff4fc902d07f0c8ff900e2ff2ffb00cfc8faef82f3901700e2ff3006ff5038faef830c901700e2ff2ff4fe30e0fd8fd705103500e2fb30250010710d9196dd0fdd03a708b0130371c0fceef6fb10d70b2702b024ffae78f5eea2df907f0b66a⟩,
  ⟨⟨3,2,1,0⟩,0x77ae100a14c6ba1650b446830464d51a109a8c024c15003387145201da7d37e0004cf331e1a024a8a0179e8000018a385da088325004d5000027fc3581c0326d33307d06d1b04d063c38cd547b940314603f646451c5da600937b0433a0504c0257b2f5ef451c1b04e01c1fbf3033a01729c0492f542dbdfd34a04934bfd3208596009f042b41b985e180121f0000080304f6c41c3c11019f60006aefc0580283944ff2feefe2f2100302b050fdb00e2ff301300d03902d07ef38ff900e2ff2feeff4fc902d07f0c8ff900e2ff2ffb00cfc8faef82f3901700e2ff3006ff5038faef830c901700e303b00100100105707f000feb02e2fb30250010710d9196dd0fdd03a6fd6fdcfa70a90cb046da904b062708b006fe30a8efcef71690390f269⟩,
  ⟨⟨3,2,2,0⟩,0xab0fd861c2015330b649a40fc600934b11e924110582ccf6e37db9d80990f0106a084392db6a50252f000020613b1e4b340a2180012f6d988f259a01a3f058324110477d4e076c100d580aa860efaa20188effacb830f3b6306810f2f65b598003630601e9c057800005f363539c031583aa0603c97b900e00b96140cdb7e018040d27a104c5e9510881e110644d9a9612626e41c04911845486296c882c200db055bf91c062882ff2ff4fe30e0fd8fd705103500e2fb30250010710d9196dd0fdd03a6ff300d01ef20fd8fd6fb103500e2fd6fef0252d8fdd00f0290d91426f76fef00ce78fdcef6f390d91066ff2feeff4fc902d07f0c8ff900e308b025037188f26f4af3901b0f26ff301301f0e100302afb0fdb00e302b024ffae78f5eea2df907f0b669⟩,
  ⟨⟨3,0,0,1⟩,0x565346fadc920928e0232ef28a5638037b5a77c0670383019e8f3c8dc7f1e47e0801075e40015c68d27e5007402ba4c84701855326120bd46bcd008ab9c510ff64a0411408a6c666bec81e03a0a39225da47b2500870c03b41060f64e0104fc4367089d6c8ce01fbcc213f5539601140e9a3e4735ca01968b6590992010b95445d284f8708da22004898fa4b52eb30074182fd701304f0a8f0af3d259043070703b00100100103b00100103b0742fd6fd6ffb2a102309af110a71426f8efdcff50010af196e21073026708b02501f0a900710ae990bb0f26f8f02500d0010af1971e10730266fd6feefb2f58f0af3cda90430706fd6fdcfa70a90cb046da904b06268⟩,
  ⟨⟨3,0,1,1⟩,0x1b016eaa974280e3ddc106fc8b8600e191c21eaaa108868141cd35106fc3198e01c650583c6bbaec3c6832b666f9f5163b61e10022c9acdf64218a7f84f052861f160dfb52242a00314801b40fc3d45c86005ff521efb85c8c00412d296258dde64d9d00157a31ee018111cd0a0020c2cdc4512d5299d30851041819a9d3ca63c4b9e0305dcc708b860bffe822209bd46531156477340621c4fd6fcafdcd61006f90f110731346fd701304f0a8f0af3d2590430706ff2feefe2f2100302b050fdb00e308afeefcae40fceef70510d70b27073018ff5230fcf070fb10cf14c70af0010010011030e1001043124702b03d04ed2903f063028fdf0b66fe6ff50010e0fe700100103b07428⟩,
  ⟨⟨3,0,2,1⟩,0x168f8a2015c0b577bc1b0b014d4191e92fc585cd03ddabb244bb4b0b9c040d5ee14e22c4b091ce01faed264259b304636aa4036bf08abe97eda5d49e0be51a23c1d061473805090197d09cf880134aa22a562547f1c038197ad901a34bb1a01316d80502b127c624007284f86c0d9b605600004972e880798003ff35e0594041a82866bd5729f89c03b6e2e033352fcdb61e05dcfdfb3efc58d340120c4fd703705ae78f7b01d208ff3070708b02501f0a900710ae990bb0f26fdaff4fe900103b000f6102704c2fb2fdd000f90f42e6add105f03a6f8f02500d0010af1971e10730266fd701304f0a8f0af3d259043070702f00d013039002facf8903f040302eff4feefc9002fad07903f04028⟩,
  ⟨⟨3,1,0,1⟩,0x8fe09e2822b0009aa0b6f994038775449800000dc90d88a0011d841322868189c4d040cfd4f970883233a9a2030c20ea05e419e28c01a780259f1cd010f6a001d12f10f3c2b8b7891e00af11a9de9c17cd3808310421f0da1d6224dce0079bed503bc0a89a0186e3a794041cc5d1c004ea490200dea2517400410cf6c7513103c6dfa20014f8000f320c4b2998005db005bf91c04405030b7a4b143c1a004bd24251c072982fb3025001070f42e6b23105f03a6fd6fcafdd2d8fceff2fd906b142708b025037188f26f4af3901b0f26ff2ffb00cfc8faef82f3901700e302b03d04ed2903f063028fdf0b66ff301301f0e100302afb0fdb00e308afeefcae40fceef70510d70b26f76fe2ff4e790e710b0c902f10668⟩,
  ⟨⟨3,1,1,1⟩,0x273220b180fdef246b10850094d8bc9142f25035ed49e09491acc004b7ce799028e76582dfe11ad49e1cecd013d5c09e13bfa7d20e0754098e0eb09c18048c41c88cf462f70580d11cd97ab8f70c008a736f9402b74cb00f02a5e6584a7e5701a04145709eb83a090312b72e99606cc1a0416a9daab8658160829a5d0742003390d02f007012fc9057054f89003040302effafef039057055079003040302eff4feefc9002fad07903f0402fdaff4fe900103b000f6102704c2fdb00d01900103b0010a102704c2fe6ff50010e0fe700100103b0742ff2feefe2f2100302b050fdb00e2fd703705ae78f7b01d208ff3070708b0130371c0fceef6fb10d70b269⟩,
  ⟨⟨3,1,2,1⟩,0x99d745075a03080275a610039be51046b1792c1e2297dd2782f2600536d88c4235e716682ff985a7a023589345001d410f7faef2bee2805a5953b823ee58043c52b264e9d28668000003b9b9137c6506340437bcbee06e08000011af40093a0002675d14000ef00034601001de034600fbdd080094d03b00100100103b00100103b074302eff4feefc9002fad07903f0402fdaff4fe900103b000f6102704c2fdb00d01900103b0010a102704c2fe700d000f20fe700100103b0742fe6ff50010e0fe700100103b0742ff301301f0e100302afb0fdb00e2ff2ffb00cfc8faef82f3901700e2fd703d04ef58fcf0c525902f070702afdd007188f5eea320907f0b66a⟩,
  ⟨⟨3,2,0,1⟩,0x133ae8a0eb4061005eb4c200989517a11ac5e4602a0708fca4f05e4d00f5ec075bd06a0949e10065832e15c3a140124203aecc28113e58cb03dca004a736f9402b74cb00f02a5e6584a7e5701a04145709eb83a090312b72e99606cc1a0416a9daab8658160829a5d0742003390d03b00100100103b00100103b074302f007012fc9057054f89003040302eff4feefc9002fad07903f0402fdaff4fe900103b000f6102704c2fdb00d01900103b0010a102704c2fe6ff50010e0fe700100103b0742ff2feefe2f2100302b050fdb00e2fd703705ae78f7b01d208ff3070707302500d230f5ef9105107f14c69⟩,
  ⟨⟨3,2,1,1⟩,0x5e3b48f143b280853d700f599962680261c63b3c0565017a7806d2889a6087c9608dd1024e79101b213b5c66001e69774abc66b8ce0246121ac3ccf16cc04281ce67c020698040ca03aecc280675fa960832f34d0184172c08c5960b01e9632c503f2941a0290414f5618be88b0035059c4b04181f442001cb3c4fbda32c160f6b95e0ce824083844fdb00d01900103b0010a102704c307302500d230f5ef9105107f14c6ff3006ff5038faef830c901700e2fdaff4fe900103b000f6102704c2ff2feefe2f2100302b050fdb00e303b00100100103b00100103b0742fd6fef024d610770710f10c31346ff301301f0e100302afb0fdb00e2fe6ff50010e0fe700100103b07429⟩,
  ⟨⟨3,2,2,1⟩,0x16d659e18e4836221bb58c0954c0137a443330434a04d18a055810804ba9e02a051633c518d418c04c20fa26581c09803fca90a6225ecb949c0b5903820b64079340821810e77cefed9c4c0259d637cb23e96031ec6ffbba516d19a0b11a08c1ae0138f380240000091281f0183ee4f38004a8000ffbdbb6f0c9a044b8825118004608785a201293d7f9cf30653e1c08f293600287fb30020907073018ff5230fcf070fb10cf14c6fd702505b188f5efe520907f070702f007012fc9057054f89003040308afeefcae40fceef70510d70b26f8f025048dd0f5eef7050f830266fe700d000f20fe700100103b0742fdb00d01900103b0010a102704c2ff2ffb00cfc8faef82f3901700e28⟩],⟨7,-9,-2⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check29 : ok b29=true := by decide +kernel

private def b37 : Entry := ⟨37,[
  ⟨⟨1,0,0,1⟩,0x258a5141292831e300786d637132c29a60359f32962d4e0534e01c30c470b2e612501ea4f866bc378b026a7e12431bdd14c040c045a073a1a99a03904696f6dd1154c060073a5d1697b14c0d0087df7c407639760d00d5dc00256920310784096291030b04b2f0c0a011ce98487a40c1606f947c251c0809cb04b00100100104b00100104b0942fdefeefdd00104b000f110230442fdf01302500104b0010f1023044300efe8feeee8fdafacf8901b070300effb012ee902f055079057070303eff4ffaf58fa2facfd9023080303f00d0070a8fa2fad029023080303f006ffb0a8ff7054fd905f0802fdf00cffaee8ff702b02905708e29⟩,
  ⟨⟨3,0,0,0⟩,0x2c037ef18067b5597434534600987415fce0fa1a60123d8da43e71c44d02071528f9c0de63ba68171322ed4bdb28ef590011b2cb0dfbccd86c30251009f42a7eb86e5251c0314e00b6fde3003e706230901a04d0100ab682161d8180d06971bf00c040c2586e75c465cb0013a0f348d80cb9a048908380cbc0c1608d012a5180320450df001001000ed8dfb000f6d04a70df0010010010df2070010df04a6feafe8fdcf9102efd6f1100f03a2feb01902507102efd70f100f03a2feb00d024f9105902b0f102d03a2fdeff5007118ff702afd905708e2f9b03706ccb8f64f13078f590226f9afdd013000ed8dfb2d0fbd02270bb0250431f8ee6e6af88f9b09269⟩,
  ⟨⟨3,0,1,0⟩,0x2dbf78c06042068bbae13bd63c03574cec9e0163e4b381215a0556c1d13f175c29010446d20dd1ee0b50813c129314c196b24511e306901292b313699c82658f68021e481500cf6480abb51008611a06b120eadb9b3411d06affa4816e6c70120001133010e89e29494e00000000003489dc0ca31f2e28e80000000000002e857b6503c7c834c14808480bdb256610a262ef92202842b6082faf9eccc021b211acb787b31a04881e5031ba8302b37c22403aa0ff73ea3ad7340219cd0df0010010010df2070010df04a6feafe8fdcf9102efd6f1100f03a2feaff4fdd07105902af1102d03a2feb00d024f9105902b0f102d03a2fdefeeffb118fccfd702903908e2fd6fb2fa0ee8fff1432f8fc700e6fd6fd6f8f230f02f4b28107b00e6fbefdd0191511091ead310850867067043067119044f12d5909908669⟩,
  ⟨⟨3,0,2,0⟩,0x1a052821b5345035c55f824ca68b0154d7151870c4a077ac3e701822189a0407458a04dd4566842d9005e16040df6e6344301911280349eba0d7e00160ce59a20c05283077840fe8b0df480249c91b4e0c072a20f4e00c6e879215fc15f9c02161dc774000c2751c031c17214803a3c09d44408092e2053fa33bdfa99e0288c000ac407ad9200d018c20201b180912f368ece0cd0e6981e038380c0431470df0010010010df2070010df04a6feafe8fdcf9102efd6f1100f03a2feb01902507102efd70f100f03a2feb00d024f9105902b0f102d03a2fdeff5007118ff702afd905708e2fd702b072dd0f02f4ad8107b00e6f9afcaf95348f64f12f88f5902270bb0250431f8ee6e6af88f9b092702afb8f8ecb8f8eff3168fb309a69⟩,
  ⟨⟨3,1,0,0⟩,0xf86f26e55ac28043c79d0c88fe8220880024f8b922084007cfd84d4417c600209100ca7252252f256a5801dd57c1e096c0decf00f32ca52b44436be68f03a31d17e15e79180188e10c9927fb5fb10e462880446460b176c1f53055a4d402020fd2e72d6dd23348dd202f236ac4029885828a0029832d542f3b89651d8bb065400a163135f198d80356fa4028a6202191c72c34804220b3e9103fca3976e38023848fd6feefa1118ebcebf2f904900e70bb025012f20fb8e6ae710fd112702b04903711906f1b2d0905309a70bafef0130e114f196e710171126f4701f042f20ecaf1319103f13a6fdefeeffb118fccfd702903908e2fdf013006ee8fccfd6fd903908e30c702502b118f3ae16ee90c702e68⟩,
  ⟨⟨3,1,1,0⟩,0x8f4adad7fcb93006078c610e5326600574cf81f00403d0167827670b7502d0e1ae0851010c8f265893093462ee783dbf8ee2d1a8854ccf01a2698d1516124fbce045fe40d8b8061e981de6a602a0e2b9f68fc08a3bc1678023c997c768ff543782d201c2be04337cebefeadcd10115b88d8f00f404c94fa402a028771eb1e7fae3ec4910096588c272f27ec047bc2602890ba545296d895d042204bc30b8182da31dc3c050986feb01902507102efd70f100f03a2fdeff5007118ff702afd905708e2fd704f061118fff142d08fc700e70bafdcfeefc90a71eb1b90db0926f83025060cf0fb8ef70510fd09a70c702502b118f3ae16ee90c702e6f46fe2fbf0e0ecaf12e7103f13a6f8303100d0e0f48e172810ad09a68⟩,
  ⟨⟨3,1,2,0⟩,0x18784f720380486292c3d86c0c022754a5b0b89c8cc043464232d092e20ab4a2040c058063186b8934d04fb6503864d438c66e72401dda6c837ba8e23211181a60c052829698b10784e25480921c8b95f3631a9f0c01c176a3c80d287dd1e03963c3d0e7e837ef0fac1a606382b45b4243dc47a544014304f902d0b37aaa9c03ea8a3d9de000861980f789e10004285632c093bfc738bd8c97ccf21e0a43e4445d5240431450df001001000ed8dfb000f6d04a6feafe8fdcf9102efd6f1100f03a2feaff4fdd07105902af1102d03a2feb00d024f9105902b0f102d03a2fdefeeffb118fccfd702903908e2fd6fb8f8edd0fb90b7280f9500e6f9b03706d3490530ef0790cb02270bafe2fbf1f907d1970790f9092702b02b072cb8f9d00ee990e909a69⟩,
  ⟨⟨3,2,0,0⟩,0xb599f3b5f8241bf6473aab46c06008ab06687ebca5038dcee23406e5a868f00d1c67204212da652d8781768018e187bc07c45001be4d0b2b2c0a2938e07a640aea990602939e0184e44ade9ea858231ac7809beccfeb42453809505201474d379a07029c4743ed2018e323e703d692136a00398702c8fd8e4d5578e066c3254ab59124b1c045c36c6e1e7e0006f206815d3000036b818074834088b6ea843afa28032904feaff4fdd07105902af1102d03a2feb00d024f9105902b0f102d03a2fdf013006ee8fccfd6fd903908e2fdefeeffb118fccfd702903908e2fd7049073230fb90b6d80f9500e70c6ffafd71191251eb118f6902e70bb012fef038ebce171b8fb90926f46fe2fbf0e0ecaf12e7103f13a68⟩,
  ⟨⟨3,2,1,0⟩,0xd823334a6dd6581422961400021da45d341061fe49a28000021cde1b45d2014e5f6d9087820bfc570e883fd58d6360435f8ae1d1010daf45faae384e5838ae2379589019b57d0010ebcce9dca7ea18dcf011d48c73392965e9c020c21ced85c444f12fa7004a6afd9a30e056ce0202559d9e38ccedcdcd9103366c9567a4abacd1e0414c4e89d7bcac5f28e01f3a3c5f07015c1a02875e6e1c2b78c111fc2200a3e71c766862c0408c4f82fdcfa1310fb8ef6fb10fd09a6f9b03706d3490530ef0790cb0226f9afcaf94cb90530eef890cb0226fdefeeffb118fccfd702903908e2feb01902507102efd70f100f03a302afb2fa1349044fbb16900910a704304903d380fb900ef6106d182702b02b072cb8f9d00ee990e909a68⟩,
  ⟨⟨3,2,2,0⟩,0x53a6ca815653530067fdcfe71efb41f3e8012dc7bfd7004026802782128610d6405cf1c2700d3024f1ed08e8ef4985668291750a139d14dcd024e350cc26040917712fcd3066980255074fde0daa0019042101bee22c1ee76700885317f7a126a596c51008937da5e1dcbb228e03078e620978db229c0104ad1a87c7d8f090940a1203480dc6775460549820040494a88302819cc56f402602d287d4da18d8300131cafeafe8fdcf9102efd6f1100f03a2feb01902507102efd70f100f03a2feb00d024f9105902b0f102d03a2fd7049073230fb90b6d80f9500e6fd6fb2fa0ee8fff1432f8fc700e6fd6fd6f8f230f02f4b28107b00e7066fdcf9b1191330ef2a8fef08670bb012fef038ebce171b8fb909270bb0250130390a71eae490db09269⟩],⟨0,0,0⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem check37 : ok b37=true := by decide +kernel

end Lifts.Eight

/-
Cover consecutive intervals by sums of three polygonal numbers

A set bit witnesses an actual representation. Each tile contains a small
block of signed indices with a common offset. The second mask adds ordinary
k-gonal numbers. As the j-gonal term advances, shift the result by the
difference between consecutive j-gonal numbers. The lower bits now cover
the interval up to the next j-gonal number.
-/
namespace Mixed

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

end Mixed

/- Every integer through 10^9 for the triple (7, 5, 6). -/
namespace Mixed.Row7_5_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part0 : ∀ n : ℕ, 0≤n → n<9224360 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=0) (skip:=0) (count:=2480)
    (blocks:=9) (shifts:=393) (d:=202808) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part1 : ∀ n : ℕ, 9224360≤n → n<36899920 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=2440) (skip:=40) (count:=2520)
    (blocks:=14) (shifts:=592) (d:=447549) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part2 : ∀ n : ℕ, 36899920≤n → n<83026680 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=4922) (skip:=38) (count:=2518)
    (blocks:=16) (shifts:=680) (d:=809683) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part3 : ∀ n : ℕ, 83026680≤n → n<147604640 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=7401) (skip:=39) (count:=2519)
    (blocks:=20) (shifts:=872) (d:=1044809) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part4 : ∀ n : ℕ, 147604640≤n → n<230633800 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=9874) (skip:=46) (count:=2526)
    (blocks:=20) (shifts:=884) (d:=1683104) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part5 : ∀ n : ℕ, 230633800≤n → n<332114160 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=12362) (skip:=38) (count:=2518)
    (blocks:=24) (shifts:=1044) (d:=1611820) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part6 : ∀ n : ℕ, 332114160≤n → n<452045720 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=14834) (skip:=46) (count:=2526)
    (blocks:=28) (shifts:=1082) (d:=2376485) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part7 : ∀ n : ℕ, 452045720≤n → n<590428480 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=17318) (skip:=42) (count:=2522)
    (blocks:=28) (shifts:=1212) (d:=2455766) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part8 : ∀ n : ℕ, 590428480≤n → n<666539060 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=19783) (skip:=57) (count:=1297)
    (blocks:=27) (shifts:=1544) (d:=3533893) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part9 : ∀ n : ℕ, 666539060≤n → n<747262440 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=21034) (skip:=46) (count:=1286)
    (blocks:=28) (shifts:=1243) (d:=2955887) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part10 : ∀ n : ℕ, 747262440≤n → n<832598620 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=22273) (skip:=47) (count:=1287)
    (blocks:=28) (shifts:=1252) (d:=3291036) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part11 : ∀ n : ℕ, 832598620≤n → n<922547600 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=23513) (skip:=47) (count:=1287)
    (blocks:=30) (shifts:=1310) (d:=3494000) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part12 : ∀ n : ℕ, 922547600≤n → n<1000073151 → OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  band (m:=7) (j:=5) (k:=6) (b:=24761) (skip:=39) (count:=1060)
    (blocks:=30) (shifts:=1310) (d:=3015049) (by decide +kernel)

theorem billion (n : ℕ) (h : n≤1000000000) : OeisA255916.IsSumOfGmPjPk 7 n 5 6 :=
  (glue (glue (glue part0 (glue part1 part2)) (glue part3 (glue part4 part5))) (glue (glue part6 (glue part7 part8)) (glue (glue part9 part10) (glue part11 part12)))) n (Nat.zero_le n) (by omega)

end Mixed.Row7_5_6

/- Every integer through 10^9 for the triple (7, 5, 9). -/
namespace Mixed.Row7_5_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part0 : ∀ n : ℕ, 0≤n → n<9224360 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=0) (skip:=0) (count:=2480)
    (blocks:=11) (shifts:=344) (d:=256901) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part1 : ∀ n : ℕ, 9224360≤n → n<36899920 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=2439) (skip:=41) (count:=2521)
    (blocks:=14) (shifts:=479) (d:=531811) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part2 : ∀ n : ℕ, 36899920≤n → n<83026680 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=4906) (skip:=54) (count:=2534)
    (blocks:=17) (shifts:=554) (d:=1105209) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part3 : ∀ n : ℕ, 83026680≤n → n<147604640 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=7401) (skip:=39) (count:=2519)
    (blocks:=19) (shifts:=629) (d:=1121195) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part4 : ∀ n : ℕ, 147604640≤n → n<230633800 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=9876) (skip:=44) (count:=2524)
    (blocks:=21) (shifts:=704) (d:=1654235) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part5 : ∀ n : ℕ, 230633800≤n → n<332114160 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=12343) (skip:=57) (count:=2537)
    (blocks:=25) (shifts:=826) (d:=2493416) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part6 : ∀ n : ℕ, 332114160≤n → n<452045720 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=14834) (skip:=46) (count:=2526)
    (blocks:=31) (shifts:=823) (d:=2350391) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part7 : ∀ n : ℕ, 452045720≤n → n<590428480 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=17314) (skip:=46) (count:=2526)
    (blocks:=29) (shifts:=848) (d:=2501862) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part8 : ∀ n : ℕ, 590428480≤n → n<747262440 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=19798) (skip:=42) (count:=2522)
    (blocks:=31) (shifts:=894) (d:=2757456) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part9 : ∀ n : ℕ, 747262440≤n → n<832598620 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=22271) (skip:=49) (count:=1289)
    (blocks:=29) (shifts:=975) (d:=3379427) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part10 : ∀ n : ℕ, 832598620≤n → n<922547600 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=23514) (skip:=46) (count:=1286)
    (blocks:=33) (shifts:=948) (d:=3345472) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part11 : ∀ n : ℕ, 922547600≤n → n<1000073151 → OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  band (m:=7) (j:=5) (k:=9) (b:=24758) (skip:=42) (count:=1063)
    (blocks:=33) (shifts:=948) (d:=3239114) (by decide +kernel)

theorem billion (n : ℕ) (h : n≤1000000000) : OeisA255916.IsSumOfGmPjPk 7 n 5 9 :=
  (glue (glue (glue part0 (glue part1 part2)) (glue part3 (glue part4 part5))) (glue (glue part6 (glue part7 part8)) (glue part9 (glue part10 part11)))) n (Nat.zero_le n) (by omega)

end Mixed.Row7_5_9

/- Every integer through 10^9 for the triple (7, 7, 6). -/
namespace Mixed.Row7_7_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part0 : ∀ n : ℕ, 0≤n → n<15372280 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=0) (skip:=0) (count:=2480)
    (blocks:=11) (shifts:=459) (d:=399993) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part1 : ∀ n : ℕ, 15372280≤n → n<61496560 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=2431) (skip:=49) (count:=2529)
    (blocks:=16) (shifts:=687) (d:=988812) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part2 : ∀ n : ℕ, 61496560≤n → n<138372840 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=4903) (skip:=57) (count:=2537)
    (blocks:=21) (shifts:=929) (d:=1998807) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part3 : ∀ n : ℕ, 138372840≤n → n<246001120 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=7389) (skip:=51) (count:=2531)
    (blocks:=25) (shifts:=1109) (d:=2355237) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part4 : ∀ n : ℕ, 246001120≤n → n<311347260 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=9874) (skip:=46) (count:=1286)
    (blocks:=27) (shifts:=1200) (d:=2469042) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part5 : ∀ n : ℕ, 311347260≤n → n<384381400 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=11108) (skip:=52) (count:=1292)
    (blocks:=29) (shifts:=1285) (d:=3160567) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part6 : ∀ n : ℕ, 384381400≤n → n<465103540 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=12349) (skip:=51) (count:=1291)
    (blocks:=29) (shifts:=1285) (d:=3346201) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part7 : ∀ n : ℕ, 465103540≤n → n<508347610 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=13584) (skip:=56) (count:=676)
    (blocks:=33) (shifts:=1448) (d:=3894000) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part8 : ∀ n : ℕ, 508347610≤n → n<553513680 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=14201) (skip:=59) (count:=679)
    (blocks:=33) (shifts:=1448) (d:=4233871) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part9 : ∀ n : ℕ, 553513680≤n → n<649611820 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=14829) (skip:=51) (count:=1291)
    (blocks:=34) (shifts:=1249) (d:=4035040) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part10 : ∀ n : ℕ, 649611820≤n → n<700543890 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=16062) (skip:=58) (count:=678)
    (blocks:=34) (shifts:=1496) (d:=4743289) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part11 : ∀ n : ℕ, 700543890≤n → n<753397960 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=16689) (skip:=51) (count:=671)
    (blocks:=34) (shifts:=1496) (d:=4290478) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part12 : ∀ n : ℕ, 753397960≤n → n<808174030 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=17311) (skip:=49) (count:=669)
    (blocks:=34) (shifts:=1506) (d:=4388593) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part13 : ∀ n : ℕ, 808174030≤n → n<864872100 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=17931) (skip:=49) (count:=669)
    (blocks:=34) (shifts:=1506) (d:=4471781) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part14 : ∀ n : ℕ, 864872100≤n → n<923492170 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=18549) (skip:=51) (count:=671)
    (blocks:=34) (shifts:=1582) (d:=4937331) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part15 : ∀ n : ℕ, 923492170≤n → n<984034240 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=19167) (skip:=53) (count:=673)
    (blocks:=31) (shifts:=1660) (d:=5241750) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part16 : ∀ n : ℕ, 984034240≤n → n<1000070001 → OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  band (m:=7) (j:=7) (k:=6) (b:=19799) (skip:=41) (count:=202)
    (blocks:=36) (shifts:=1597) (d:=4179619) (by decide +kernel)

theorem billion (n : ℕ) (h : n≤1000000000) : OeisA255916.IsSumOfGmPjPk 7 n 7 6 :=
  (glue (glue (glue (glue part0 part1) (glue part2 part3)) (glue (glue part4 part5) (glue part6 part7))) (glue (glue (glue part8 part9) (glue part10 part11)) (glue (glue part12 part13) (glue part14 (glue part15 part16))))) n (Nat.zero_le n) (by omega)

end Mixed.Row7_7_6

namespace Mixed.Row7_6_7

theorem billion (n : ℕ) (h : n≤1000000000) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨a,b,c,e⟩ := Mixed.Row7_7_6.billion n h
  exact ⟨a,c,b,by rw [add_right_comm];exact e⟩

end Mixed.Row7_6_7

/- Every integer through 10^9 for the triple (7, 8, 9). -/
namespace Mixed.Row7_8_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part0 : ∀ n : ℕ, 0≤n → n<18446240 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=0) (skip:=0) (count:=2480)
    (blocks:=14) (shifts:=470) (d:=525910) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part1 : ∀ n : ℕ, 18446240≤n → n<73794880 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=2440) (skip:=40) (count:=2520)
    (blocks:=19) (shifts:=620) (d:=1203305) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part2 : ∀ n : ℕ, 73794880≤n → n<166045920 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=4916) (skip:=44) (count:=2524)
    (blocks:=24) (shifts:=814) (d:=1837595) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part3 : ∀ n : ℕ, 166045920≤n → n<295199360 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=7392) (skip:=48) (count:=2528)
    (blocks:=29) (shifts:=837) (d:=2570679) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part4 : ∀ n : ℕ, 295199360≤n → n<373614480 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=9868) (skip:=52) (count:=1292)
    (blocks:=28) (shifts:=947) (d:=3431902) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part5 : ∀ n : ℕ, 373614480≤n → n<461255200 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=11114) (skip:=46) (count:=1286)
    (blocks:=30) (shifts:=997) (d:=3323934) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part6 : ∀ n : ℕ, 461255200≤n → n<558121520 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=12345) (skip:=55) (count:=1295)
    (blocks:=27) (shifts:=1112) (d:=4403957) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part7 : ∀ n : ℕ, 558121520≤n → n<664213440 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=13591) (skip:=49) (count:=1289)
    (blocks:=30) (shifts:=1247) (d:=4311453) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part8 : ∀ n : ℕ, 664213440≤n → n<720719000 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=14837) (skip:=43) (count:=663)
    (blocks:=36) (shifts:=1200) (d:=3998218) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part9 : ∀ n : ℕ, 720719000≤n → n<779530960 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=15449) (skip:=51) (count:=671)
    (blocks:=36) (shifts:=1200) (d:=4827713) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part10 : ∀ n : ℕ, 779530960≤n → n<840649320 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=16069) (skip:=51) (count:=671)
    (blocks:=34) (shifts:=1141) (d:=5086467) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part11 : ∀ n : ℕ, 840649320≤n → n<904074080 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=16695) (skip:=45) (count:=665)
    (blocks:=37) (shifts:=1243) (d:=4713056) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part12 : ∀ n : ℕ, 904074080≤n → n<951445825 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=17311) (skip:=49) (count:=498)
    (blocks:=37) (shifts:=1243) (d:=5280618) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part13 : ∀ n : ℕ, 951445825≤n → n<1000027176 → OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  band (m:=7) (j:=8) (k:=9) (b:=17762) (skip:=47) (count:=496)
    (blocks:=37) (shifts:=1243) (d:=5144831) (by decide +kernel)

theorem billion (n : ℕ) (h : n≤1000000000) : OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  (glue (glue (glue part0 (glue part1 part2)) (glue (glue part3 part4) (glue part5 part6))) (glue (glue part7 (glue part8 part9)) (glue (glue part10 part11) (glue part12 part13)))) n (Nat.zero_le n) (by omega)

end Mixed.Row7_8_9

/- Assemble the four rows. -/

theorem six_seven_seed (n : ℕ) : ∃ x y z : ℤ,
    x^2+y^2+5*z^2=40*(n:ℤ)+23 ∧ x%10=3 ∧ y%10=3 ∧ z%4=1 ∧
    (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) := by
  obtain ⟨t,h⟩ := TwiceSeven.representation n
  obtain ⟨ax,ay,az⟩ := h.residues
  have orient (r : ℤ) (s : r%10=3 ∨ r%10=7) :
      ∃ x : ℤ, x%10=3 ∧ Lifts.Pent.Flip x r := by
    rcases s with a|a
    · exact ⟨r,a,Or.inl rfl⟩
    · exact ⟨-r,by omega,Or.inr rfl⟩
  obtain ⟨x,hx,sx⟩ := orient _ ax
  obtain ⟨y,hy,sy⟩ := orient _ ay
  obtain ⟨z,hz,sz⟩ : ∃ z : ℤ, z%4=1 ∧ Lifts.Pent.Flip z t.z := by
    by_cases a : t.z%4=1
    · exact ⟨t.z,a,Or.inl rfl⟩
    · exact ⟨-t.z,by omega,Or.inr rfl⟩
  refine ⟨x,y,z,?_,hx,hy,hz,?_⟩
  · rw [sx.sq,sy.sq,sz.sq];exact h.eq
  intro m a b c
  obtain ⟨r,e⟩ := h.prim
  rw [← e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (sx.dvd a) _)
    (dvd_mul_of_dvd_right (sy.dvd b) _)) (dvd_mul_of_dvd_right (sz.dvd c) _)

theorem case56 (f : H1) (n : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 5 6 := by
  by_cases small : n≤1000000000
  · exact Mixed.Row7_5_6.billion n small
  by_cases sq : ∃ d : ℕ, (d=7 ∨ d=11 ∨ d=13 ∨ d=17 ∨ d=19 ∨ d=23) ∧ d^2 ∣ 120*n+47
  · obtain ⟨d,h,m⟩ := sq
    obtain ⟨t,s⟩ := Lifts.Pent.initial (b:=false) (n:=n) m
    apply Lifts.Pent.convert (b:=false)
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b7) s Lifts.Pent.Sixth.check7
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b11) s Lifts.Pent.Sixth.check11
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b13) s Lifts.Pent.Sixth.check13
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b17) s Lifts.Pent.Sixth.check17
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b19) s Lifts.Pent.Sixth.check19
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Sixth.b23) s Lifts.Pent.Sixth.check23
  push Not at sq
  obtain ⟨t,h⟩ := Lifts.Pent.initial (b:=false) (p:=1) (n:=n) (by simp)
  have h0 := h.scaled
  have ht : Lifts.Pent.Point false n t := by simpa [Lifts.V.scale] using h0
  have e := ht.norm
  norm_num [Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s,Lifts.Pent.N] at e
  obtain ⟨u,v,w,eq,a,b,c,d,g⟩ :=
    f n (by omega) sq t.x t.y t.z e h.normed ht.mid ht.last h.primitive
  apply Lifts.Pent.convert (b:=false)
  refine ⟨⟨u,v,w⟩,⟨?_,a,b,c⟩,d,g⟩
  simpa [Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s,Lifts.Pent.N] using eq

theorem case59 (f : H2) (n : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 5 9 := by
  by_cases small : n≤1000000000
  · exact Mixed.Row7_5_9.billion n small
  by_cases sq : ∃ d : ℕ, (d=19 ∨ d=23) ∧ d^2 ∣ 840*n+599
  · obtain ⟨d,h,m⟩ := sq
    obtain ⟨t,s⟩ := Lifts.Pent.initial (b:=true) (n:=n) m
    apply Lifts.Pent.convert (b:=true)
    rcases h with rfl|rfl
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Ninth.b19) s Lifts.Pent.Ninth.check19
    · exact Lifts.Pent.solve (e:=Lifts.Pent.Ninth.b23) s Lifts.Pent.Ninth.check23
  push Not at sq
  obtain ⟨t,h⟩ := Lifts.Pent.initial (b:=true) (p:=1) (n:=n) (by simp)
  have h0 := h.scaled
  have ht : Lifts.Pent.Point true n t := by simpa [Lifts.V.scale] using h0
  have e := ht.norm
  norm_num [Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s,Lifts.Pent.N] at e
  obtain ⟨u,v,w,eq,a,b,c,d,g⟩ :=
    f n (by omega) sq t.x t.y t.z e h.normed ht.mid ht.last h.primitive
  apply Lifts.Pent.convert (b:=true)
  refine ⟨⟨u,v,w⟩,⟨?_,a,b,c⟩,d,g⟩
  simpa [Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s,Lifts.Pent.N] using eq

theorem case67 (f : H3) (n : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  by_cases small : n≤1000000000
  · exact Mixed.Row7_6_7.billion n small
  by_cases sq : ∃ d : ℕ, (d=11 ∨ d=17 ∨ d=19 ∨ d=21 ∨ d=23) ∧ d^2 ∣ 40*n+23
  · obtain ⟨d,h,m⟩ := sq
    apply Lifts.Six.convert
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact Lifts.Six.restore (L:=Lifts.Six.b11.records) m Lifts.Six.check11
    · exact Lifts.Six.restore (L:=Lifts.Six.b17.records) m Lifts.Six.check17
    · exact Lifts.Six.restore (L:=Lifts.Six.b19.records) m Lifts.Six.check19
    · exact Lifts.Six.restore (L:=Lifts.Six.b21.records) m Lifts.Six.check21
    · exact Lifts.Six.restore (L:=Lifts.Six.b23.records) m Lifts.Six.check23
  push Not at sq
  obtain ⟨x,y,z,h,a,b,c,d⟩ := six_seven_seed n
  obtain ⟨u,v,w,e,i,j,k,l,m⟩ := f n (by omega) sq x y z h a b c d
  exact Lifts.Six.convert ⟨⟨u,v,w⟩,⟨e,i,j,k⟩,l,m⟩

theorem case89 (f : H4) (n : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 8 9 := by
  by_cases small : n≤1000000000
  · exact Mixed.Row7_8_9.billion n small
  by_cases sq : ∃ d : ℕ, (d=29 ∨ d=37) ∧ d^2 ∣ 210*n+211
  · obtain ⟨d,h,m⟩ := sq
    apply Lifts.Eight.convert
    rcases h with rfl|rfl
    · have c := Lifts.Eight.check29
      rw [Lifts.Eight.ok,Bool.and_eq_true] at c
      exact Lifts.Eight.restore (L:=Lifts.Eight.b29.records) (v:=Lifts.Eight.b29.witness) m c.1 c.2
    · have c := Lifts.Eight.check37
      rw [Lifts.Eight.ok,Bool.and_eq_true] at c
      exact Lifts.Eight.restore (L:=Lifts.Eight.b37.records) (v:=Lifts.Eight.b37.witness) m c.1 c.2
  push Not at sq
  obtain ⟨t,h⟩ := Lifts.Eight.initial (p:=1) (n:=n) (by simp) (by norm_num)
  have hn := h.norm
  have hy := h.second
  have hz := h.third
  norm_num [Lifts.Eight.F,Lifts.Eight.m] at hn hy hz
  obtain ⟨u,v,w,e,i,j,k,l⟩ := f n (by omega) sq t.x t.y t.z hn hy hz h.parity
  apply Lifts.Eight.convert
  refine ⟨⟨u,v,w⟩,⟨?_,i,j⟩,k,l⟩
  simp only [Lifts.Eight.m,Lifts.Eight.Q]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA255916_conjecture_2_R1_H1_R1.H3 := by
  intro a b c d t mem h3 h4 n
  simp only [OeisA255916.sunPolygonalPairsSet1,Finset.mem_union,
    Finset.mem_image,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with ((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|rfl|rfl|rfl|rfl)
  · exact (h3 rfl).elim
  · exact (h4 rfl).elim
  · exact case56 a n
  · exact case59 b n
  · exact case67 c n
  · exact case89 d n

end OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1
