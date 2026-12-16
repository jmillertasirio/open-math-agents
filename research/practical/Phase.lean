import Slope

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Refined

open Split

/-- Choose the starting point of a progression. Shifting the constant
by an integral number of periods makes the linear model start just
below the target. -/
lemma phase {p q L : ℤ} (cp : IsCoprime p q) (qp : 0 < q) (lp : 0 < L) (a : ℤ) :
    ∃ C u : ℤ, -(3*L) ≤ C ∧ C < -(2*L) ∧ 0 ≤ u ∧ u < q ∧
      ∀ i : ℤ, ∃ k : ℤ, q*a + L*p*(u+q*i) = C + L*q*k := by
  obtain ⟨C,cl,ch,cc⟩ := move_residue (q*a) (-(3*L)) lp
  obtain ⟨n,en⟩ := Int.modEq_iff_dvd.mp cc
  obtain ⟨x,ex⟩ := solve_congruence cp (-n)
  obtain ⟨u,ul,uh,cu⟩ := move_residue x 0 qp
  obtain ⟨v,ev⟩ := Int.modEq_iff_dvd.mp ((cu.mul_left p).trans ex)
  refine ⟨C,u,cl,by omega,ul,by omega,fun i => ⟨p*i-v,?_⟩⟩
  linear_combination en - L*ev

/-- R is the moving factor. U is a quadratic term in the numerator
after including the derivative of the target in the chosen slope. -/
def factor (D r s j : ℤ) := r + D*(s*j)
def quad (D m q C e j : ℤ) := C + e*j + 5*q*m*D^2*j^2
def test (D r s z m q C e j : ℤ) :=
  factor D r s j * quad D m q C e j - q*z*D^2*j^2

lemma model_identity {A z D r s q S C e j m : ℤ} (em : m = 2*A*r^2)
    (hs : s^2 = 1) (eq : q*(m*S-z*r+z*D*s*j) = quad D m q C e j) :
    test D r s z m q C e j = q*r^2*(2*A*factor D r s j*S - z) := by
  unfold test factor
  rw [← eq,em]
  linear_combination q*z*D^2*j^2*hs

/-- A rational approximation to the slope gives a progression of exact
residue solutions. The sign of test decides which side of the target
the product lies on, with no division or rounding. -/
lemma progression {D E Q r a w A z m : ℤ} (dp : 0 < D) (epos : 0 < E) (ed : E ∣ D) (qp : 0 < Q) (dv : Q ∣ D)
    (mp : 0 < m) (em : m = 2*A*r^2) (ha : IsCoprime a D) (hr : IsCoprime r D)
    (hc : 5*a*r^3 ≡ w [ZMOD D]) :
    ∃ s q e C u : ℤ, s^2 = 1 ∧ 0 < q ∧ q ≤ Q ∧ 0 ≤ e ∧ Q*e < m*(D^2*E) ∧
      -(3*(m*(D^2*E))) ≤ C ∧ C < -(2*(m*(D^2*E))) ∧ 0 ≤ u ∧ u < q ∧
      ∀ i : ℤ, ∃ S : ℤ, a*factor D r s (u+q*i)*S ≡ w [ZMOD (D^2*E)] ∧
        test D r s z m q C e (u+q*i) =
          q*r^2*(2*A*factor D r s (u+q*i)*S - z) := by
  obtain ⟨α,β,h⟩ := inverse_progression ha hr hc
  have lp : 0 < m*(D^2*E) := by positivity
  have dl : Q ∣ m*(D^2*E) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dv.trans (dvd_pow_self _ (by decide))) _) _
  obtain ⟨s,q,p,e,hs,hq,hq',he,ep,el,es⟩ := slope lp qp dl (m*D*β+z*D)
  obtain ⟨C,u,cl,ch,up,ul,ek⟩ := phase he hq lp (m*α-z*r)
  refine ⟨s,q,e,C,u,hs,hq,hq',ep,el,cl,ch,up,ul,?_⟩
  intro i
  let j := u+q*i
  obtain ⟨k,hk⟩ := ek i
  let S := α+D*β*(s*j)+5*D^2*j^2-(D^2*E)*k
  refine ⟨S,?_,model_identity em hs ?_⟩
  · have cg := h (s*j)
    rw [mul_pow s j,hs,one_mul] at cg
    have c : S ≡ α+D*β*(s*j)+5*D^2*j^2 [ZMOD (D^2*E)] :=
      Int.modEq_iff_dvd.mpr ⟨k, by unfold S; ring⟩
    apply (c.mul_left _).trans
    apply cg.of_dvd
    rw [pow_succ D 2]
    exact mul_dvd_mul_left _ ed
  unfold quad S j
  linear_combination hk + (u+q*i)*es

end Refined

end PracticalOrbit
