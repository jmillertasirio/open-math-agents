import Mathlib

/-!
Part of the primitive representation proof for 840n+599.
Adapted from my research/ordinary/Seed.lean and the A287616 proofs
listed there, under Apache-2.0. See README.md for credits.
-/

namespace Nona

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

end Nona
