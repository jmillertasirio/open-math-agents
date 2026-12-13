import Reduction

/-!
# The natural-index problem

These theorems state the unconditional results directly in the notation
of the three formal conjectures. The last theorem identifies precisely
what would still be needed to close the universal claim.
-/

namespace NaturalIndices

open OeisA160324 OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2
open OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456

def Ordinary (n : ℕ) :=
  ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z=n

def Tested (n : ℕ) : Prop :=
  n≤1000000000 ∨ ¬IsSquare (6*(n:ZMod 35)+1)

theorem counted_iff (n : ℕ) : 0<a n ↔ Ordinary n := by
  refine ⟨?_,counted⟩
  intro h
  simp only [a,Finset.sum_pos_iff] at h
  obtain ⟨x,_,y,_,z,_,h⟩ := h
  split at h
  · exact ⟨x,y,z,by assumption⟩
  contradiction

theorem norm_iff (n : ℕ) : 0<a n ↔
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3) :=
  (counted_iff n).trans ⟨sector_of,of_sector⟩

theorem on_classes {n : ℕ} (h : n%35∈[1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33]) : 0<a n :=
  counted (classes h)

theorem initial {n : ℕ} (h : n≤1000000000) : 0<a n := counted (billion n h)

theorem residue_square {n : ℕ} (h : (6*n+1)%35∈[0,14,15,21,25,30] ∨
    (6*n+1)%35∈[1,4,9,11,16,29]) : IsSquare (6*(n:ZMod 35)+1) := by
  have q : ∀ i : Fin 35, i.val∈[0,14,15,21,25,30] ∨ i.val∈[1,4,9,11,16,29] →
      ∃ j : Fin 35, (i.val:ZMod 35)=j.val*j.val := by decide +kernel
  obtain ⟨j,hj⟩ := q ⟨(6*n+1)%35,by omega⟩ h
  refine ⟨j.val,?_⟩
  dsimp only at hj
  rw [ZMod.natCast_mod] at hj
  push_cast at hj
  exact hj

theorem consecutive {n : ℕ} (h : Tested n) : Ordinary n := by
  rcases residual n with g|⟨l,r⟩
  · exact g
  exact False.elim ((h.resolve_left (not_le.mpr l)) (residue_square r))

theorem conjecture1_cases {n : ℕ} (h : Tested n) : 0<a n :=
  counted (consecutive h)

theorem four_square (x : ℕ) : polygonalNumber 4 x=x^2 := by
  have f := poly 4 x
  norm_num at f
  zify
  linarith

theorem conjecture2_three {n : ℕ} (h : Tested n) :
    ∃ x : Fin 3 → ℕ, n=∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (x i) := by
  obtain ⟨x,y,z,e⟩ := consecutive h
  refine ⟨![x,y,z],?_⟩
  simpa [Fin.sum_univ_succ,four_square,OeisA160324.pentagonal,hexagonal,Nat.add_assoc] using e.symm

theorem conjecture4_three {n : ℕ} (h : Tested n) :
    ∃ x y z r : ℕ, r≤3-3 ∧
      n=polygonalNumber 4 x+polygonalNumber 5 y+polygonalNumber 6 z+r := by
  obtain ⟨x,y,z,e⟩ := consecutive h
  exact ⟨x,y,z,0,le_rfl,by rw [four_square,Nat.add_zero];exact e.symm⟩

theorem infinitely_many : Set.Infinite {n : ℕ | 0<a n} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨35*n+1,on_classes (by simp),by omega⟩

theorem exact_remainder : (∀ n : ℕ, 0<a n) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun n _ _ => (norm_iff n).mp (h n),fun n _ _ => (norm_iff n).mp (h n)⟩
  exact fun h => OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.main h.1 h.2

end NaturalIndices
