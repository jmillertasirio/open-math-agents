import Reduction

/-!
# Direct statements for the generalized heptagonal plus triangular rows

The two residual statements are equivalent together to the original family.
All results before the last equivalence are independent of those statements.
-/

namespace TriangularRows

open OeisA255916 OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1
open OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1.SevenMix

def splitPart (t : ℕ) : Prop :=
  ∃ d s : ℕ, d^2*s=20*t+7 ∧ Squarefree s ∧
    ∀ p : ℕ, p.Prime → p ∣ s → p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9

theorem factorization {n k : ℕ} : IsSumOfGmPjPk 7 n 3 k ↔
    ∃ y t : ℕ, t+Nat.polygonalNumber k y=n ∧ splitPart t :=
  Binary.iff_split

theorem prime {n : ℕ} (k : ℕ) (p : (20*n+7).Prime) : IsSumOfGmPjPk 7 n 3 k :=
  Binary.convert (t:=n) (y:=0) (by simp [Nat.polygonalNumber]) (Binary.prime p)

theorem next_prime {n : ℕ} (k : ℕ) (p : (20*n+7).Prime) : IsSumOfGmPjPk 7 (n+1) 3 k :=
  Binary.convert (t:=n) (y:=1) (by simp [Nat.polygonalNumber]) (Binary.prime p)

theorem unbounded (n : ℕ) :
    IsSumOfGmPjPk 7 n 3 3 ∧ IsSumOfGmPjPk 7 n 3 4 ∧ IsSumOfGmPjPk 7 n 3 5 :=
  ⟨three n, four n, five n⟩

def primes : List ℕ := [3,7,11,13,17,19,23,29,31,89,97,101,107,131,137,151,179,193]

theorem root {n p : ℕ} (hp : p ∈ primes)
    (h : IsSquare (-(40*(n:ZMod p)+19))) : IsSumOfGmPjPk 7 n 3 6 := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Hex.covers3 h
  · exact Hex.covers7 h
  · exact Hex.covers11 h
  · exact Hex.covers13 h
  · exact Hex.covers17 h
  · exact Hex.covers19 h
  · exact Hex.covers23 h
  · exact Hex.covers29 h
  · exact Hex.covers31 h
  · exact Hex.covers89 h
  · exact Hex.covers97 h
  · exact Hex.covers101 h
  · exact Hex.covers107 h
  · exact Hex.covers131 h
  · exact Hex.covers137 h
  · exact Hex.covers151 h
  · exact Hex.covers179 h
  · exact Hex.covers193 h

theorem billion {n : ℕ} (h : n≤1000000000) : IsSumOfGmPjPk 7 n 3 6 :=
  SevenMix.Finite.row6 (by omega)

theorem all_small {k n : ℕ} (hk : (3,k) ∈ sunPolygonalPairsSet1) (hn : n<49208160) :
    IsSumOfGmPjPk 7 n 3 k := by
  have hk3 : 3≤k := by
    have test : ∀ p ∈ sunPolygonalPairsSet1, 3≤p.2 := by decide +kernel
    exact test _ hk
  rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|rfl|h
  · exact three n
  · exact four n
  · exact five n
  · exact billion (by omega)
  exact SevenMix.Finite.small hk h hn

theorem six {n : ℕ} : IsSumOfGmPjPk 7 n 3 6 ↔
    ∃ a b c : ℤ, 40*(n:ℤ)+19=a^2+5*b^2+5*c^2 ∧ c%4=1 ∧ c≤1 := by
  constructor
  · rintro ⟨z,x,y,rfl⟩
    refine ⟨10*z-3,2*(x:ℤ)+1,1-4*(y:ℤ),?_,by omega,by omega⟩
    have positive : 0≤5*z^2-3*z := by
      by_cases hn : z≤0
      · nlinarith only [sq_nonneg z,hn]
      · nlinarith only [mul_nonneg (by omega : 0≤z) (by omega : 0≤z-1)]
    have h : 2 ∣ 5*z^2-3*z := by
      have q := Int.emod_two_eq_zero_or_one z
      rw [Int.dvd_iff_emod_eq_zero, sq, Int.sub_emod, Int.mul_emod, Int.mul_emod 3,
        Int.mul_emod z]
      rcases q with q|q <;> rw [q] <;> decide
    rw [Nat.cast_add,Nat.cast_add]
    change 40*(((((5*z^2-3*z)/2).toNat:ℕ):ℤ)+(Nat.polygonalNumber 3 x:ℤ)+
      (Nat.polygonalNumber 6 y:ℤ))+19=_
    rw [Int.toNat_of_nonneg (by omega)]
    have u := cast_two_mul_polygonal 3 x
    have v := cast_two_mul_polygonal 6 y
    norm_num at u v
    linear_combination 20*Int.mul_ediv_cancel' h + 20*u + 20*v
  rintro ⟨a,b,c,e,h,g⟩
  exact six_of_small e h g

theorem exact_remainder :
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro original
    constructor
    · intro n _ _ _
      exact six.mp (original 6 (by decide +kernel) n)
    intro k hk _ n _ off
    obtain ⟨y,t,e,h⟩ := factorization.mp (original k hk n)
    have hy : 2≤y := by
      by_contra! lo
      refine off t ?_ h
      interval_cases y <;> simp [Nat.polygonalNumber] at e <;> omega
    obtain ⟨d,s,f,sf,hp⟩ := h
    exact ⟨y,t,d,s,hy,e,f,sf,hp⟩
  rintro ⟨a,b⟩
  exact OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H1_R1.main a b

end TriangularRows
