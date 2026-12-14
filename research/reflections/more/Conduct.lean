import Rates

/-!
# From the fundamental-discriminant estimate to arbitrary inputs

Here h counts all reduced forms, including the imprimitive forms.
The discriminants are -4N with N = 2 mod 4, so the unit weights are
all one. The conductor factors are at least the conductor itself.
-/

namespace Multiplicity

open TriCount TriCount.Analytic Real

/-- The Hurwitz version of Gauss's formula in the residue class used here. -/
def SphereFormula : Prop := ∀ N : ℕ, N%4=2 →
  ∃ S : Finset Triple, S.card=12*h (4*N) ∧ ∀ u, u∈S ↔ On N u

def factor (D p e : ℕ) :=
  p^e + (1-jacobiSym (-(D:ℤ)) p).toNat * ∑ i∈Finset.range e, p^i

def correction (D f : ℕ) := f.factorization.prod (factor D)

/-- The Euler product in the class number formula for nonfundamental discriminants. -/
def ConductorFormula : Prop := ∀ N f : ℕ, N%4=2 → Squarefree N → Odd f →
    h (4*(f^2*N))=h (4*N)*correction (4*N) f

/-- Jaswal's Theorem 1.3, restricted to the discriminants needed here.
The reference assumes hypothesis (H), a zero-free interval. -/
def Fundamental : Prop := ∀ N : ℕ, N%4=2 → Squarefree N →
    √(4*(N:ℝ)) < 5*log (4*(N:ℝ))*h (4*N)

theorem correction_ge (D f : ℕ) (p : 0<f) : f ≤ correction D f := by
  nth_rw 1 [←Nat.prod_factorization_pow_eq_self p.ne']
  unfold correction Finsupp.prod
  apply Finset.prod_le_prod'
  intro i _
  exact Nat.le_add_right _ _

theorem lower_all (u : ConductorFormula) (v : Fundamental) (M : ℕ) (r : M%4=2) :
    √(4*(M:ℝ)) < 5*log (4*(M:ℝ))*h (4*M) := by
  obtain ⟨N,f,a,b,e,s⟩ := Nat.sq_mul_squarefree_of_pos (show 0<M by omega)
  have q : f%2=1 ∧ N%4=2 := by
    rw [←e,sq,Nat.mul_mod,Nat.mul_mod f f] at r
    rcases (show f%4=0 ∨ f%4=1 ∨ f%4=2 ∨ f%4=3 by omega) with t|t|t|t <;>
      rw [t] at r <;> norm_num at r <;> omega
  have g : h (4*N)*f ≤ h (4*M) := by
    rw [←e,u N f q.2 s (Nat.odd_iff.mpr q.1)]
    exact Nat.mul_le_mul_left _ (correction_ge _ _ b)
  have i : √(4*(M:ℝ))=√(4*(N:ℝ))*f := by
    rw [←e,Nat.cast_mul,Nat.cast_pow,
      show (4:ℝ)*(f^2*N)=4*N*f^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have y : N≤M := by
    rw [←e]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have l : log (4*(N:ℝ))≤log (4*(M:ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 4 y)
  have m : 0<log (4*(M:ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1<4*M by omega)
  rw [i]
  calc
    _ < 5*log (4*(N:ℝ))*h (4*N)*f := mul_lt_mul_of_pos_right (v N q.2 s) (by positivity)
    _ = 5*log (4*(N:ℝ))*((h (4*N):ℝ)*f) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num))
      (by exact_mod_cast g) (by positivity) (by positivity)

theorem input_all (a : SphereFormula) (u : ConductorFormula) (v : Fundamental)
    (n : ℕ) : Input n := by
  obtain ⟨S,p,q⟩ := a _ (mod4 n)
  exact ⟨_,lower_all u v _ (mod4 n),S,p,fun t g => (q t).mp g⟩

end Multiplicity
