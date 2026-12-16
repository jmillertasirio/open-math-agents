import Phase

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

/-- P sets the length of the interval and Q limits the denominator.
We choose them on the scales E^(1/2) and E^(1/3) respectively. -/
structure Mesh (D E Q P : ℤ) : Prop where
  dp : 0 < D
  qp : 32 ≤ Q
  cube : 8*Q^3 ≤ E
  size : 16*Q ≤ P
  bot : E ≤ P^2
  top : P^2 ≤ 2*E

/-- Data used for estimating the crossing. -/
structure Run (D E Q P m r s q C e z : ℤ) : Prop extends Mesh D E Q P where
  mp : 0 < m
  zp : 0 < z
  cap : z ≤ m*(D*P)
  lo : 2*(D*P) ≤ r
  hi : r < 2*(D*P) + D
  sign : s^2 = 1
  pos : 0 < q
  den : q ≤ Q
  ep : 0 ≤ e
  err : Q*e < m*(D^2*E)
  cl : -(3*(m*(D^2*E))) ≤ C
  cu : C < -(2*(m*(D^2*E)))

variable {D E Q P m r s q C e z j u : ℤ}

lemma Mesh.epos (f : Mesh D E Q P) : 0 < E := by
  have := f.qp
  exact lt_of_lt_of_le (by positivity) f.cube

lemma Mesh.pp (f : Mesh D E Q P) : 0 < P := by
  have := f.qp
  have := f.size
  omega

lemma Run.bounds (h : Run D E Q P m r s q C e z) (hj : 0 ≤ j) (le : j ≤ P) :
    D*P ≤ factor D r s j ∧ factor D r s j ≤ 4*(D*P) := by
  have pos := h.dp
  have pp := h.pp
  have sign : s = 1 ∨ s = -1 := sq_eq_one_iff.mp h.sign
  have l : -(D*P) ≤ D*(s*j) ∧ D*(s*j) ≤ D*P := by
    have := mul_le_mul_of_nonneg_left le pos.le
    have hz : 0 ≤ D*j := by positivity
    rcases sign with e|e <;> rw [e] <;> simp <;> omega
  have small : D ≤ D*P := le_mul_of_one_le_right pos.le (by omega)
  have := h.lo
  have := h.hi
  unfold factor
  omega

lemma Run.cap_at (h : Run D E Q P m r s q C e z) (hj : 0 ≤ j) (le : j ≤ P) :
    z ≤ m*factor D r s j :=
  h.cap.trans (mul_le_mul_of_nonneg_left (h.bounds hj le).1 h.mp.le)

lemma Run.endpoint (h : Run D E Q P m r s q C e z) (uq : u < q) :
    ∃ J : ℤ, 0 ≤ J ∧ 7*P ≤ 8*(u+q*J) ∧ u+q*J ≤ P := by
  have qp := h.pos
  have := h.den
  have := h.size
  let J := (P-u)/q
  have nonneg : 0 ≤ J := Int.ediv_nonneg (by omega) qp.le
  have eq : q*J+(P-u)%q=P-u := Int.mul_ediv_add_emod _ _
  have rem := Int.emod_lt_of_pos (P-u) qp
  have pos := Int.emod_nonneg (P-u) qp.ne'
  exact ⟨J,nonneg,by omega,by omega⟩

lemma Run.start (h : Run D E Q P m r s q C e z) (hu : 0 ≤ u) (uq : u < q) :
    test D r s z m q C e u < 0 := by
  have dp := h.dp
  have pp := h.pp
  have qp := h.pos
  have qp' := h.qp
  have mp := h.mp
  have zp := h.zp
  have uQ := uq.le.trans h.den
  have lp : u ≤ P := by have := h.size; omega
  have rp : 0 < factor D r s u := lt_of_lt_of_le (by positivity) (h.bounds hu lp).1
  have el : e*u < m*(D^2*E) :=
    lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right uQ h.ep) h.err
  have cp : 5*q*u^2 ≤ E := calc
    5*q*u^2 ≤ 8*Q*Q^2 := by have := h.den; gcongr; norm_num
    _ = 8*Q^3 := by ring
    _ ≤ _ := h.cube
  have neg : quad D m q C e u < 0 := by
    unfold quad
    linarith only [h.cu,el,mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ m*D^2)]
  unfold test
  exact sub_neg_of_lt (lt_of_lt_of_le (mul_neg_of_pos_of_neg rp neg) (by positivity))

lemma Run.lower (h : Run D E Q P m r s q C e z) (hj : 0 ≤ j) (le : j ≤ P) :
    factor D r s j * (C+e*j+4*q*m*D^2*j^2) ≤ test D r s z m q C e j := by
  have qp := h.pos
  unfold test quad
  linarith only [mul_le_mul_of_nonneg_left (h.cap_at hj le) (by positivity : 0 ≤ q*D^2*j^2)]

lemma Run.finish (h : Run D E Q P m r s q C e z) (big : 7*P ≤ 8*j) (le : j ≤ P) :
    0 ≤ test D r s z m q C e j := by
  have pp := h.pp
  have dp := h.dp
  have mp := h.mp
  have qp := h.pos
  have jp : 0 ≤ j := by omega
  have square : 3*E ≤ 4*q*j^2 := by
    have h₁ : (7*P)^2 ≤ (8*j)^2 := by gcongr
    have h₂ := le_mul_of_one_le_left (sq_nonneg j) (by omega : 1 ≤ q)
    linarith only [h.bot,h₁,h₂,sq_nonneg P]
  refine le_trans (mul_nonneg (le_trans (by positivity) (h.bounds jp le).1) ?_) (h.lower jp le)
  linarith only [h.cl,mul_nonneg h.ep jp,
    mul_le_mul_of_nonneg_left square (by positivity : 0 ≤ m*D^2)]

end Refined

end PracticalOrbit
