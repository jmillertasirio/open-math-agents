import Residues

/-!
# What follows from the finite sign certificates

The hypotheses of 'from_cases' are supplied in Signed.lean.
-/

namespace Coupled

def SplitPart := ∀ n : ℕ, Hit 3 n → FirstTest n → Goal n
def RamPart := ∀ n : ℕ, Ram.Once n → PairTest n → Goal n

theorem from_cases (s : SplitPart) (r : RamPart) {n : ℕ} (h : Condition n) : Goal n := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact s n (at_three a) b
  exact r n (ramified a) b

theorem polynomials (s : SplitPart) (r : RamPart) {n : ℕ} (h : Condition n) :
    ∃ (x : ℤ) (y z : ℕ), (5*x^2-3*x)/2 + (y:ℤ)*(2*(y:ℤ)-1) +
      (5*(z:ℤ)^2-3*z)/2 = (n:ℤ) ∧ PrimitiveIndices x y z :=
  polynomial_at (from_cases s r h)

theorem many_classes (s : SplitPart) (r : RamPart) :
    ∃ S : Finset (ZMod 2074763691), S.card=1038920287 ∧
      ∀ n : ℕ, (n:ZMod 2074763691) ∈ S → OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨T,h,w⟩ := Count.exact_classes
  exact ⟨T,h,fun n z => sun_at (from_cases s r ((w n).mp z))⟩

theorem easy_split {n : ℕ} (h : n%21=11 ∨ n%21=14 ∨ n%21=20) : Condition n := by
  refine Or.inl ⟨by omega,Or.inl ?_⟩
  apply (Count.test_iff (by decide : 0<7) n).mp
  have a : n%7=4 ∨ n%7=0 ∨ n%7=6 := by omega
  unfold Count.test
  rcases a with a|a|a <;> rw [a] <;> decide +kernel

theorem easy_ram {n : ℕ} (h : n%693=4 ∨ n%693=7) : Condition n := by
  refine Or.inr ⟨by omega,Or.inl ⟨?_,Or.inl ?_⟩⟩
  · apply (Count.test_iff (by decide : 0<7) n).mp
    have a : n%7=4 ∨ n%7=0 := by omega
    unfold Count.test
    rcases a with a|a <;> rw [a] <;> decide +kernel
  apply (Count.test_iff (by decide : 0<11) n).mp
  have a : n%11=4 ∨ n%11=7 := by omega
  unfold Count.test
  rcases a with a|a <;> rw [a] <;> decide +kernel

theorem big_split : Condition (10^100+1) := by
  apply Or.inl
  refine ⟨by decide,?_⟩
  exact (Count.matches_first _).mp (by decide +kernel)

theorem big_ram : Condition (10^100+3) := by
  apply Or.inr
  refine ⟨by decide,?_⟩
  exact (Count.matches_pair _).mp (by decide +kernel)

end Coupled
