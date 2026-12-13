import Reduction

/-! Consequences for the polygonal formulation, using the square
completion already formalized by @zipzagster in the parent. -/

namespace TwoSquares

open OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1_H1_R1.Ten OeisA255916

def primes : List ℕ := [7,11,13,17,19,23,31,37,43,47,53,71]

def Sufficient (n : ℕ) : Prop :=
  let m := 40*n+9
  n≤1000000000 ∨ n%3≠1 ∨ ¬Squarefree m ∨ m.Prime ∨ IsSquare ((-10:ℤ):ZMod m) ∨
    ∃ p ∈ primes, ∃ r : ZMod p, r≠0 ∧ r^2= -(m:ZMod p)

theorem covered {n : ℕ} (h : Sufficient n) : IsSumOfGmPjPk 7 n 4 4 := by
  let m := 40*n+9
  suffices ∃ a b c : ℤ, (m:ℤ)=a^2+10*b^2+10*c^2 by
    obtain ⟨a,b,c,he⟩ := this
    unfold m at he
    push_cast at he
    exact OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1.Arithmetic.polygonal_of_ternary _ a b c he
  by_cases le : n≤1000000000
  · exact checked n le
  by_contra hn
  have h8 : m%8=1 := by unfold m;omega
  have h5 : m%5=4 := by unfold m;omega
  have hh := three (m:=m) (by constructor <;> assumption)
  have sf := squarefree (m:=m) (by constructor <;> assumption)
  have hl : 40000000009 < m := by unfold m;omega
  rcases h with h|h|h|h|h|⟨p,hp,r⟩
  · contradiction
  · unfold m at hh;omega
  · exact h sf
  · exact not_prime (m:=m) (by constructor <;> assumption) h
  · exact from_root (m:=m) (by constructor <;> assumption) h
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban7 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban11 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban13 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban17 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban19 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban23 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban31 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban37 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban43 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban47 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban53 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r
  · exact ban71 (m:=m) (by constructor;exact (by constructor <;> assumption);exact hh;exact hl) r

theorem billion {n : ℕ} (h : n≤1000000000) : IsSumOfGmPjPk 7 n 4 4 :=
  covered (Or.inl h)

theorem two_thirds {n : ℕ} (h : n%3≠1) : IsSumOfGmPjPk 7 n 4 4 :=
  covered (Or.inr (Or.inl h))

theorem has_square {n : ℕ} (h : ¬ Squarefree (40*n+9)) : IsSumOfGmPjPk 7 n 4 4 :=
  covered (Or.inr (Or.inr (Or.inl h)))

theorem prime {n : ℕ} (h : (40*n+9).Prime) : IsSumOfGmPjPk 7 n 4 4 :=
  covered (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- A representation just beyond the finite bound using explicit indices. -/
theorem sample : IsSumOfGmPjPk 7 1000000519 4 4 :=
  ⟨3,6250,30999,by decide +kernel⟩

/-- The parity premise preceding She and Wu's (2.3) does not
make the inverse substitution integral. The example only tests this
substitution. The number 9 itself is represented by the first form. -/
theorem parity :
    ∃ x y z : ℤ, 4*x^2+5*y^2+6*z^2+4*z*x=9 ∧ (x-y-z)%2=0 ∧
      (¬ ∃ Y Z : ℤ, y= -Y+Z ∧ z=Y+Z) ∧
      ∃ a b c : ℤ, a^2+10*b^2+10*c^2=9 :=
  ⟨1,1,0,rfl,rfl,by rintro ⟨Y,Z,h,k⟩;omega,3,0,0,rfl⟩

end TwoSquares
