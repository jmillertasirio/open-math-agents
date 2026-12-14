import Growth
import Billion

/-!
# Reduction to two bounds for unrestricted three-square counts

Both hypotheses use all ordered, signed triples. There is no required
sign, congruence or angular condition on any of the summands.
-/

namespace OMA.R_OeisA240088_conjecture_R3_H2_R1

/-- In the finite middle range it suffices that r₃(N) exceeds 12·2000. -/
def H1 : Prop := ∀ N : ℕ, N%12=2 → Squarefree N →
    12000000002<N → N<3*9^15 →
    ∃ S : Finset (ℤ × ℤ × ℤ), 24000 < S.card ∧
      ∀ t ∈ S, t.1^2+t.2.1^2+t.2.2^2=(N:ℤ)

/-- On each subsequent geometric interval a lower
bound of order √N / log N suffices. -/
def H2 : Prop := ∀ N k : ℕ, N%12=2 → Squarefree N →
    15≤k → 3*9^k≤N → N<3*9^(k+1) →
    ∃ S : Finset (ℤ × ℤ × ℤ), 12*3^k < 400*(k+1)*S.card ∧
      ∀ t ∈ S, t.1^2+t.2.1^2+t.2.2^2=(N:ℤ)

open TriCount

theorem all_indices (a : H1) (b : H2) (n : ℕ) (sq : Squarefree (6*n+1)) :
    Filled n := by
  by_contra g
  have lo : 1000000000<n := by
    by_contra! h
    exact small h g
  have s : Squarefree (radius n) := by
    rw [show radius n=2*(6*n+1) by unfold radius; omega]
    have h : Nat.Coprime 2 (6*n+1) := Nat.coprime_two_left.mpr ⟨3*n,by omega⟩
    exact (Nat.squarefree_mul h).mpr ⟨Nat.prime_two.squarefree,sq⟩
  have r : radius n%12=2 := by unfold radius; omega
  by_cases h : radius n<3*9^15
  · obtain ⟨S,u,v⟩ := a _ r s (by unfold radius; omega) h
    exact (show ¬ (24000 < S.card) from not_lt.mpr
      ((upper_low g h S v).trans (by decide))) u
  obtain ⟨k,j,x,y⟩ := band_index (le_of_not_gt h)
  obtain ⟨S,u,v⟩ := b _ k r s j x y
  exact (not_lt_of_ge (upper_high g j y S v).le) u

theorem all_squarefree (a : H1) (b : H2) (m : ℕ) (hm : m%6=1) (s : Squarefree m) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x := by
  let n := m/6
  have e : m=6*n+1 := by unfold n; omega
  rw [e] at s ⊢
  push_cast
  exact all_indices a b n s

theorem primitive (a : H1) (b : H2) : OMA.R_OeisA240088_conjecture_R3.H1 :=
  fun m hm s _ => all_squarefree a b m hm s

theorem product (a : H1) (b : H2) : OMA.R_OeisA240088_conjecture_R3.H2 := by
  intro u v _ _ i j s t p _ _
  have r := all_squarefree a b (u*v) (by rw [Nat.mul_mod,i,j]) ((Nat.squarefree_mul p).mpr ⟨s,t⟩)
  rw [Nat.cast_mul,←mul_assoc] at r
  exact r

theorem full (a : H1) (b : H2) : type_of% @OeisA240088.conjecture :=
  OMA.R_OeisA240088_conjecture_R3.main (primitive a b) (product a b)

theorem main : H1 → H2 → OMA.R_OeisA240088_conjecture_R3.H2 := product

end OMA.R_OeisA240088_conjecture_R3_H2_R1
