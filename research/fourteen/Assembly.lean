import Listed
import VerifiedPrefix
import VerifiedSplit

/-!
# Combining the table and the finite reduction with the earlier steps

The two verified modules are prepared by verify.py --full from the
pinned upstream proofs. Their final declarations have different names
here so that they can both be imported.
-/

namespace TetradecagonalTable
open OMA.S_oeis_a373617 OMA.R_oeis_a373617_R1_H2_R1_H2_R3

theorem exact_through (n : ℕ) (hn : 0 < n) (hu : n ≤ 10^8) :
    ¬IsRepresentable n ↔ n ∈ exceptions := by
  by_cases h : n ≤ 106878
  · exact exact_table n hn h
  exact ⟨fun hf => False.elim (hf (OMA.prefix373617 n (by omega) hu)),listed_fails⟩

theorem classes {n : ℕ} (hn : 10^8 < n) (hf : ¬IsRepresentable n) :
    n%5=0 ∨ n%5=2 ∨ n%5=3 := by
  by_cases h₄ : n%5=4
  · apply False.elim
    apply hf
    rcases lt_or_ge n 13060694016 with h | h
    · exact OMA.residues373617 n hn (Or.inl ⟨h₄,h⟩)
    · exact PracticalTetradecagonal.cover_4 n h h₄
  by_cases h₁ : n%5=1
  · apply False.elim
    apply hf
    rcases lt_or_ge n 3265173504 with h | h
    · exact OMA.residues373617 n hn (Or.inr ⟨h₁,h⟩)
    · exact PracticalTetradecagonal.cover_1 n h h₁
  omega

/-- Every positive exception either appears in the table or satisfies
all three remaining restrictions. -/
theorem remaining :
    let u : ℕ := 23864578683863467689547734808655862053169190848916649282711
    let s : ℕ := 1778705085807004305932491328424254468073112831016824627291
    ∀ n : ℕ, 0 < n → ¬ IsRepresentable n → n ∈ exceptions ∨
      (10^8 < n ∧ (n%5=0 ∨ n%5=2 ∨ n%5=3) ∧
        n ≤ polygonal (2^189*(2^(80+u)*3^(65+s)))) := by
  dsimp only
  intro n hn hf
  rcases le_or_gt n (10^8) with h | h
  · exact Or.inl ((exact_through n hn h).mp hf)
  exact Or.inr ⟨h,classes h hf,le_of_not_gt fun h' => hf (TetradecagonalTail.effective n h')⟩

/-- The two remaining hypotheses would give the complete list. -/
theorem exact_if (a : H1) (b : H2) (n : ℕ) (hn : 0 < n) :
    ¬IsRepresentable n ↔ n ∈ exceptions := by
  rcases le_or_gt n (10^8) with h | h
  · exact exact_through n hn h
  refine ⟨fun hf => False.elim (hf ?_),listed_fails⟩
  exact OMA.R_oeis_a373617_R1_H2_R1_H2_R3.main a b n h (classes h hf)

/-- The original maximum also follows conditionally from the two hypotheses. -/
theorem maximum_if (a : H1) (b : H2) :
    IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 106878 :=
  OMA.R_oeis_a373617_R1.main OMA.prefix373617
    (OMA.R_oeis_a373617_R1_H2_R1.main OMA.residues373617
      (OMA.R_oeis_a373617_R1_H2_R1_H2_R3.main a b))

end TetradecagonalTable
