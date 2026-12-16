import Range

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

variable {D E Q P m r s q C e z j : ℤ}

/-- Just before a crossing we are much closer to the origin than the
full search length when the denominator is large. -/
lemma Run.before (h : Run D E Q P m r s q C e z) (hj : 0 ≤ j) (le : j ≤ P)
    (neg : test D r s z m q C e j < 0) :
    4*q*j^2 ≤ 3*E ∧ |quad D m q C e j| ≤ 3*(m*(D^2*E)) := by
  have dp := h.dp
  have ep := h.epos
  have pp := h.pp
  have mp := h.mp
  have qp := h.pos
  have rp : 0 < factor D r s j := lt_of_lt_of_le (by positivity) (h.bounds hj le).1
  have before := (h.lower hj le).trans_lt neg
  have lt : C+e*j+4*q*m*D^2*j^2 < 0 :=
    neg_of_mul_neg_right before rp.le
  have small : 4*q*j^2 ≤ 3*E := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < m*D^2)
    linarith only [lt,h.cl,mul_nonneg h.ep hj, show 0 < m*(D^2*E) by positivity]
  refine ⟨small,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold quad
    linarith only [h.cl,mul_nonneg h.ep hj, show 0 ≤ q*m*D^2*j^2 by positivity]
  unfold quad
  linarith only [lt, mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ m*D^2),
    show 0 < m*(D^2*E) by positivity]

lemma Run.square_step (h : Run D E Q P m r s q C e z) (small : 4*q*j^2 ≤ 3*E) :
    4*Q*((j+q)^2-j^2) ≤ 3*E := by
  have ep := h.epos
  have qp := h.pos
  have hp := h.qp
  have den := h.den
  have l : 16*Q*q*j ≤ 5*E := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 256*Q^2*q*(q*j^2) := by ring
      _ ≤ 256*Q^2*Q*(q*j^2) := by gcongr
      _ ≤ (5*E)^2 := by
        linarith only [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ Q^3),
          mul_le_mul_of_nonneg_right h.cube ep.le, sq_nonneg E]
  have k : 8*Q*q^2 ≤ E := calc
    _ ≤ 8*Q*Q^2 := by gcongr
    _ = 8*Q^3 := by ring
    _ ≤ E := h.cube
  linarith only [l,k]

lemma Run.quad_step (h : Run D E Q P m r s q C e z) (small : 4*q*j^2 ≤ 3*E) :
    4*Q*(quad D m q C e (j+q) - quad D m q C e j) ≤ 19*q*(m*(D^2*E)) := by
  have qp := h.pos
  have mp := h.mp
  have l := h.square_step small
  unfold quad
  linarith only [mul_le_mul_of_nonneg_right h.err.le qp.le,
    mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ q*m*D^2)]

lemma Run.jump (h : Run D E Q P m r s q C e z) (hj : 0 ≤ j) (le : j+q ≤ P)
    (neg : test D r s z m q C e j < 0) :
    Q*test D r s z m q C e (j+q) ≤ 15*(D*P)*q*(m*(D^2*E)) := by
  have dp := h.dp
  have ep := h.epos
  have pp := h.pp
  have mp := h.mp
  have qp := h.pos
  have zp := h.zp
  have hp := h.qp
  obtain ⟨small,abs⟩ := h.before hj (by omega) neg
  have r1 := (h.bounds (by omega : 0 ≤ j+q) le).1
  have rp : 0 ≤ factor D r s (j+q) := le_trans (by positivity) r1
  have step := h.quad_step small
  have r64 : 64*factor D r s (j+q) ≤ 193*(D*P) := by
    have dx : 64*D ≤ D*P := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by have := h.size; omega) dp.le
    have bound : D*(s*(j+q)) ≤ D*P := by
      apply mul_le_mul_of_nonneg_left _ dp.le
      rcases sq_eq_one_iff.mp h.sign with e|e <;> rw [e] <;> simp <;> omega
    have := h.hi
    unfold factor
    omega
  have upper := (mul_le_mul_of_nonneg_left step
    (by positivity : 0 ≤ 64*factor D r s (j+q))).trans
    (mul_le_mul_of_nonneg_right r64 (by positivity))
  have aux : s*quad D m q C e j ≤ 3*(m*(D^2*E)) := by
    rw [abs_le] at abs
    rcases sq_eq_one_iff.mp h.sign with e|e <;> rw [e] <;> simp <;> omega
  have shift := mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ D*q*Q)
  have scale := mul_le_mul_of_nonneg_left h.size (by positivity : 0 ≤ D*q*(m*(D^2*E)))
  have same : factor D r s (j+q) = factor D r s j + D*s*q := by unfold factor; ring
  rw [same] at upper
  unfold test at neg ⊢
  rw [same]
  have rem : 0 ≤ Q*q*z*D^2*((j+q)^2-j^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by gcongr; omega))
  linarith only [upper,shift,scale,show 0 ≤ D*P*q*(m*(D^2*E)) by positivity,
    mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ Q) neg.le,rem]

end Refined

end PracticalOrbit
