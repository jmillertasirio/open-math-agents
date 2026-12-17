import Except
import First
import Five
import Last

open OMA.S_oeis_a373421

/-- The exact original assertion, assembled from the three upstream
reductions and four proofs, including the final step in PR #304418
by @damred. The dependencies are pinned in verify_maximum.py. -/
theorem verify_maximum : IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 2671 :=
  OMA.R_oeis_a373421_R1.main OMA.exception
    (OMA.R_oeis_a373421_R1_H2_R1.main OMA.initial
      (OMA.R_oeis_a373421_R1_H2_R1_H2_R1.main OMA.byfive OMA.solution))
