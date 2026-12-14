import Estimate

/-!
# A version with just the literature inputs

Here h(-D) is written as the number of reduced positive binary forms.
The only discriminants needed are fundamental, of the shape -4N where
N is squarefree and 2 mod 4. Each of the three literature inputs
remains a hypothesis in the Lean theorem.
-/

namespace TriCount.Analytic

open OMA.R_OeisA240088_conjecture_R3_H2_R1 Real

def reduced (D : ℕ) (u : Triple) : Prop :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  0<a ∧ -a<b ∧ b≤a ∧ a≤c ∧ (a=c → 0≤b) ∧ 4*a*c-b^2=D

theorem box {D : ℕ} {a b c : ℤ} (p : reduced D (a,b,c)) :
    1≤a ∧ a≤D ∧ -(D:ℤ)≤b ∧ b≤D ∧ 1≤c ∧ c≤D := by
  obtain ⟨h,j,k,l,_,e⟩ := p
  change 0<a at h
  change -a<b at j
  change b≤a at k
  change a≤c at l
  change 4*a*c-b^2=(D:ℤ) at e
  have g : (3:ℤ)*c≤D := by
    have h₁ := mul_nonneg (show (0:ℤ)≤a-1 by omega) (show 0≤c by omega)
    have h₂ := mul_nonneg h.le (show (0:ℤ)≤c-a by omega)
    have h₃ := mul_nonneg (show (0:ℤ)≤a+b by omega) (show 0≤a-b by omega)
    linarith only [e,h₁,h₂,h₃]
  omega

def h (D : ℕ) : ℕ :=
  let I := Finset.Icc (1:ℤ) D
  let J := Finset.Icc (-(D:ℤ)) D
  ((I ×ˢ J ×ˢ I).filter (fun u => decide (
    -u.1<u.2.1 ∧ u.2.1≤u.1 ∧ u.1≤u.2.2 ∧ (u.1=u.2.2 → 0≤u.2.1) ∧
      4*u.1*u.2.2-u.2.1^2=(D:ℤ)))).card

theorem counts_reduced (D : ℕ) :
    ∃ S : Finset Triple, S.card=h D ∧ ∀ u : Triple, u∈S ↔ reduced D u := by
  unfold h
  refine ⟨_,rfl,?_⟩
  rintro ⟨a,b,c⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,_⟩,w⟩
    exact ⟨by change 0<a;omega,w⟩
  intro p
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := box p
  exact ⟨⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩⟩,p.2⟩

/-- All ordered signed representations in Gauss's three-square formula. -/
def Gauss : Prop := ∀ N : ℕ, N%4=2 → Squarefree N →
  ∃ S : Finset Triple, S.card=12*h (4*N) ∧ ∀ u, u∈S ↔ On N u

/-- Kimura, Theorem 2, restricted to the discriminants in this problem. -/
def Table : Prop := ∀ N : ℕ, N%4=2 → Squarefree N → 1062350083<4*N → 2000<h (4*N)

/-- Pointwise inequality in the proof of Proposition 9, constant in
the proof of Theorem 10 (last row), and the class number formula.
The factor of π has been absorbed into C. -/
def Estimate : Prop := ∃ C : ℝ, 2000*35.0131 < C*exp (35.0131/2) ∧
  ∀ N : ℕ, N%4=2 → Squarefree N → 35.0131≤log (4*(N:ℝ)) →
    C*√(4*(N:ℝ)) ≤ (h (4*N):ℝ)*log (4*(N:ℝ))

theorem middle_range (a : Gauss) (b : Table) : H1 := by
  intro N r s lo _
  obtain ⟨S,t,u⟩ := a N (by omega) s
  have c := b N (by omega) s (by omega)
  exact ⟨S,by omega,fun v p => (u v).mp p⟩

theorem large_range (a : Gauss) (b : Estimate) : H2 := by
  intro N k r s j lo _
  obtain ⟨S,t,u⟩ := a N (by omega) s
  obtain ⟨C,m,v⟩ := b
  have d : (12:ℝ)*9^k≤4*(N:ℝ) := by
    exact_mod_cast (show 12*9^k≤4*N by omega)
  have c := enough j d m (v N (by omega) s (threshold j d).le)
  refine ⟨S,?_,fun w p => (u w).mp p⟩
  rw [t]
  calc
    12*3^k < 12*(400*(k+1)*h (4*N)) := Nat.mul_lt_mul_of_pos_left c (by decide)
    _ = _ := by ring

theorem from_literature (a : Gauss) (b : Table) (c : Estimate) :
    type_of% @OeisA240088.conjecture :=
  OMA.R_OeisA240088_conjecture_R3_H2_R1.full (middle_range a b) (large_range a c)

end TriCount.Analytic
