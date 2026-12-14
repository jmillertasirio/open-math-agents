import Combined
import Q27P7
import Q27P11
import Q27P13
import Q27P17
import Q27P19
import Q27P23
import Q27P31
import A7P11
import A7P13
import A7P17
import A7P19
import A7P23
import A11P13
import A11P17
import A11P19
import A13P17
import A13P19
import A17P19

/-!
# A generalized heptagonal number, a hexagonal number and a heptagonal number

All results below include the signs of the two ordinary indices.
-/

namespace Coupled

theorem split_cases : SplitPart := by
  intro n h t
  rcases t with a|a|a|a|a|a|a
  · exact L27R7.solve h a
  · exact L27R11.solve h a
  · exact L27R13.solve h a
  · exact L27R17.solve h a
  · exact L27R19.solve h a
  · exact L27R23.solve h a
  · exact L27R31.solve h a

theorem ram_cases : RamPart := by
  intro n h t
  rcases t with ⟨a,b|b|b|b|b⟩|⟨a,b|b|b⟩|⟨a,b|b⟩|⟨a,b⟩
  · exact Ram.L7R11.solve h a b
  · exact Ram.L7R13.solve h a b
  · exact Ram.L7R17.solve h a b
  · exact Ram.L7R19.solve h a b
  · exact Ram.L7R23.solve h a b
  · exact Ram.L11R13.solve h a b
  · exact Ram.L11R17.solve h a b
  · exact Ram.L11R19.solve h a b
  · exact Ram.L13R17.solve h a b
  · exact Ram.L13R19.solve h a b
  · exact Ram.L17R19.solve h a b

theorem covered {n : ℕ} (h : Condition n) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 :=
  sun_at (from_cases split_cases ram_cases h)

theorem primitive {n : ℕ} (h : Condition n) :
    ∃ (x : ℤ) (y z : ℕ), (5*x^2-3*x)/2 + (y:ℤ)*(2*(y:ℤ)-1) +
      (5*(z:ℤ)^2-3*z)/2 = (n:ℤ) ∧ PrimitiveIndices x y z :=
  polynomials split_cases ram_cases h

theorem majority :
    ∃ S : Finset (ZMod 2074763691), S.card=1038920287 ∧
      ∀ n : ℕ, (n:ZMod 2074763691) ∈ S → OeisA255916.IsSumOfGmPjPk 7 n 6 7 :=
  many_classes split_cases ram_cases

theorem examples :
    OeisA255916.IsSumOfGmPjPk 7 (10^100+1) 6 7 ∧
    OeisA255916.IsSumOfGmPjPk 7 (10^100+3) 6 7 :=
  ⟨covered big_split,covered big_ram⟩

end Coupled
