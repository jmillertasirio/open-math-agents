import Increment
import Window

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

lemma Run.crossing {D E Q P m r s q C e z u : ℤ} (h : Run D E Q P m r s q C e z)
    (hu : 0 ≤ u) (uq : u < q) :
    ∃ i : ℤ, 0 ≤ u+q*i ∧ 8*(u+q*i) ≤ 7*P ∧ 0 ≤ test D r s z m q C e (u+q*i) ∧
      Q*test D r s z m q C e (u+q*i) ≤ 15*(D*P)*q*(m*(D^2*E)) := by
  obtain ⟨J,hj,last,top⟩ := h.endpoint uq
  let F := fun i => test D r s z m q C e (u+q*i)
  have start : F 0 < 0 := by simpa [F] using h.start hu uq
  have finish : 0 ≤ F J := h.finish last top
  obtain ⟨i,ip,ij,neg,after⟩ := cross hj start finish
  have qp := h.pos
  have jp : 0 ≤ u+q*i := by positivity
  have je : u+q*(i+1) ≤ P :=
    (add_le_add_right (mul_le_mul_of_nonneg_left ij qp.le) u).trans top
  have short : 8*(u+q*(i+1)) ≤ 7*P := by
    have s := (h.before jp (le_trans (by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (by omega : i ≤ i+1) qp.le) u) je) neg).1
    have pp := h.pp
    have ep := h.epos
    have := h.den
    have := h.size
    have := h.qp
    rw [show u+q*(i+1) = u+q*i+q by ring]
    by_cases one : q = 1
    · have bound : 15*(u+q*i) ≤ 13*P := by
        apply le_of_sq_le_sq _ (by positivity)
        linarith only [s,h.bot,sq_nonneg P,
          le_mul_of_one_le_left (sq_nonneg (u+q*i)) one.ge]
      omega
    have bound : 8*(u+q*i) ≤ 5*P := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [s,h.bot,sq_nonneg P,
        mul_le_mul_of_nonneg_right (by omega : 2 ≤ q) (sq_nonneg (u+q*i))]
    omega
  refine ⟨i+1,by positivity,short,after,?_⟩
  rw [show u+q*(i+1) = u+q*i+q by ring] at je ⊢
  exact h.jump jp je neg

lemma Mesh.capacity {D E Q P A r : ℤ} (f : Mesh D E Q P) (ha : D*P ≤ A) (hr : 2*(D*P) ≤ r) :
    8*(D^2*E)^2 ≤ 2*A*r^2*(D*P) := by
  have dp := f.dp
  have ep := f.epos
  have pp := f.pp
  have ap : 0 ≤ A := le_trans (by positivity) ha
  calc
    8*(D^2*E)^2 ≤ 8*(D^2*P^2)^2 := by have := f.bot; gcongr
    _ = 2*(D*P)*(2*(D*P))^2*(D*P) := by ring
    _ ≤ 2*A*r^2*(D*P) := by gcongr

/-- The refined one-sided approximation. Here Q is of order E^(1/3). -/
theorem product {t : ℕ} (ht : 0 < t) {D E Q P A z a w : ℤ}
    (hD : D = 2 ^ t) (f : Mesh D E Q P) (ed : E ∣ D) (dv : Q ∣ D)
    (oa : Odd a) (ha : D*P ≤ A) (ha' : 15*A ≤ 16*(D*P)) (ow : Odd w)
    (hz : 0 < z) (hz' : z ≤ 8*(D^2*E)^2) :
    ∃ x y : ℤ, 9*(D*P) ≤ 8*x ∧ x ≤ 4*(D*P) ∧ 0 < y ∧ a*x*y ≡ w [ZMOD (D^2*E)] ∧
      z ≤ 2*A*x*y ∧ Q*(2*A*x*y) ≤ Q*z + 64*(D^2*E)^2 := by
  obtain ⟨r,lo,hi,ro,hc⟩ := choose_center ht oa ow hD (D*P) (show Odd (5 : ℤ) by decide)
  have ca : IsCoprime a D := by rw [hD]; exact odd_coprime oa _
  have cr : IsCoprime r D := by rw [hD]; exact odd_coprime ro _
  have dp := f.dp
  have ep := f.epos
  have pp := f.pp
  have qp := f.qp
  have ap : 0 < A := lt_of_lt_of_le (by positivity) ha
  have rp : 0 < r := lt_of_lt_of_le (by positivity) lo
  let m := 2*A*r^2
  have mp : 0 < m := by unfold m; positivity
  obtain ⟨s,q,e,C,u,sg,hq,den,ep,err,cl,cu,up,uq,path⟩ :=
    progression (z := z) dp ep ed (by omega) dv mp (rfl : m = 2*A*r^2) ca cr hc
  have run : Run D E Q P m r s q C e z :=
    ⟨f,mp,hz,hz'.trans (f.capacity ha lo),lo,hi,sg,hq,den,ep,err,cl,cu⟩
  obtain ⟨i,ip,ij,after,bound⟩ := run.crossing up uq
  obtain ⟨y,cy,ey⟩ := path i
  let x := factor D r s (u+q*i)
  obtain ⟨xl,xu⟩ := run.bounds ip (by omega)
  have xbig : 9*(D*P) ≤ 8*x := by
    have ie : -(7*P) ≤ 8*(s*(u+q*i)) := by
      rcases sq_eq_one_iff.mp sg with e|e <;> rw [e] <;> simp <;> omega
    unfold x factor
    linarith only [lo,mul_le_mul_of_nonneg_left ie dp.le]
  rw [ey] at after bound
  have xp : 0 < x := lt_of_lt_of_le (by positivity) xl
  have large : z ≤ 2*A*x*y :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right after (by positivity))
  have yp : 0 < y := by
    by_contra! neg
    exact (hz.trans_le large).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)
  refine ⟨x,y,xbig,xu,yp,cy,large,?_⟩
  have cap : 15*(D*P)*q*(m*(D^2*E)) ≤ q*r^2*(64*(D^2*E)^2) := calc
    _ = 2*q*r^2*(D*P)*(D^2*E)*(15*A) := by unfold m; ring
    _ ≤ 2*q*r^2*(D*P)*(D^2*E)*(16*(D*P)) := by gcongr
    _ = 32*q*r^2*D^4*E*P^2 := by ring
    _ ≤ 32*q*r^2*D^4*E*(2*E) := mul_le_mul_of_nonneg_left f.top (by positivity)
    _ = _ := by ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q*r^2)
  unfold x
  linarith only [bound,cap]

lemma product_nat {k : ℕ} (pos : 0 < k) {D E Q P A z a w : ℕ}
    (hD : D = 2 ^ k) (f : Mesh (D : ℤ) E Q P) (ed : E ∣ D) (dv : Q ∣ D)
    (oa : Odd a) (ha : (D*P) ≤ A) (ha' : 15*A ≤ 16*(D*P)) (ow : Odd w)
    (hz : 0 < z) (hz' : z ≤ 8*(D^2*E)^2) :
    ∃ x y : ℕ, 9*(D*P) ≤ 8*x ∧ x ≤ 4*(D*P) ∧ 0 < y ∧ a*x*y ≡ w [MOD (D^2*E)] ∧
      z ≤ 2*A*x*y ∧ Q*(2*A*x*y) ≤ Q*z + 64*(D^2*E)^2 := by
  obtain ⟨x, y, hl, hu, hy, congr, left, right⟩ :=
    product pos (A := (A : ℤ)) (z := (z : ℤ)) (by exact_mod_cast hD) f
      (by exact_mod_cast ed) (by exact_mod_cast dv)
      ((Int.odd_coe_nat a).mpr oa) (by exact_mod_cast ha) (by exact_mod_cast ha')
      ((Int.odd_coe_nat w).mpr ow) (by exact_mod_cast hz) (by exact_mod_cast hz')
  have hx : 0 ≤ x := by
    have : (0:ℤ) ≤ 9*(D*P) := by positivity
    omega
  lift x to ℕ using hx
  lift y to ℕ using hy.le
  refine ⟨x,y,by exact_mod_cast hl,by exact_mod_cast hu,by exact_mod_cast hy,
    Int.natCast_modEq_iff.mp ?_, by exact_mod_cast left, by exact_mod_cast right⟩
  push_cast
  exact congr

end Refined

end PracticalOrbit
