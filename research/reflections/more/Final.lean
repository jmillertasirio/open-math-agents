import Rows
import Abundant
import Effective

/-!
# Classification of small multiplicities in A240088

The finite statements are unconditional. The global versions assume
the precise external inputs listed in Conduct.lean.
-/

namespace Multiplicity

open TriCount Real

theorem classified_finite (n k : ℕ) (hn : n≤1000000000) (hk : k≤9) :
    OeisA240088.a n=k ↔ n∈row k := by
  by_cases p : n≤960
  · exact first_counts n k p hk
  have m := many_has_ten (ten n (by omega) hn)
  exact iff_of_false (by omega) (not_in (by omega) hk)

theorem last : OeisA240088.a 553=7 := by
  exact (first_counts 553 7 (by decide) (by decide)).mpr (by decide)

theorem first_above (n : ℕ) (p : 554≤n) (q : n≤1000000000) :
    10≤OeisA240088.a n := by
  by_contra! g
  have e : ∀ i : Fin 10, (row i.val).all (fun x => decide (x≤553))=true := by
    decide +kernel
  have v : (row (OeisA240088.a n)).all (fun x => decide (x≤553))=true :=
    e ⟨_,g⟩
  have w := (classified_finite n _ q (Nat.le_of_lt_succ g)).mp rfl
  exact (not_le_of_gt p) (of_decide_eq_true (List.all_eq_true.mp v n w))

theorem classified (A : SphereFormula) (U : ConductorFormula) (V : Fundamental)
    (n k : ℕ) (hk : k≤9) : OeisA240088.a n=k ↔ n∈row k := by
  by_cases f : n≤1000000000
  · exact classified_finite n k f hk
  have s := ten_large (input_all A U V n) (by omega)
  exact iff_of_false (by omega) (not_in (by omega) hk)

theorem at_least_ten (A : SphereFormula) (U : ConductorFormula) (V : Fundamental)
    (n : ℕ) (p : 554≤n) : 10≤OeisA240088.a n := by
  by_cases f : n≤1000000000
  · exact first_above n p f
  exact ten_large (input_all A U V n) (by omega)

theorem from_counts (A : SphereFormula) (U : ConductorFormula) (V : Fundamental) :
    type_of% @OeisA240088.conjecture := by
  intro n
  exact Nat.pos_of_ne_zero (fun p => List.not_mem_nil ((classified A U V n 0 (by decide)).mp p))

theorem rate (A : SphereFormula) (U : ConductorFormula) (V : Fundamental)
    (n : ℕ) (p : 1000000000<n) :
    √(4*(radius n:ℝ)) < 45*(log (4*(radius n:ℝ)))^2*OeisA240088.a n :=
  effective (input_all A U V n) p

theorem rate_large (A : SphereFormula) (U : ConductorFormula) (V : Fundamental)
    (n : ℕ) (p : 3*9^15≤radius n) :
    119*√(4*(radius n:ℝ)) < 2400*(log (4*(radius n:ℝ)))^2*OeisA240088.a n :=
  stronger (input_all A U V n) p

end Multiplicity
