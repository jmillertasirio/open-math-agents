import Amplification
import Density
import Eleven

/-! Unconditional applications of the three-prime local theorem. -/

namespace ThreePrimes
open Finset OMA.S_oeis_a373634

theorem all_laws : Laws := Sol.local_law

theorem quadratic_tail {s : Triple} {w : ℕ} {f : Curve} (hw : Eligible s w f) :
    ∃ T, ∀ n ≥ T, (∀ a : ℕ, ∃ u, f.val u ≡ n [MOD w*s.base^a]) → f.represented n :=
  eventual (all_laws s) hw

theorem odd_tail {b p q : ℕ} (hb : 3 ≤ b) (ho : Odd b) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p*q ∣ b) : FiniteExceptions (b+2) :=
  odd_sides all_laws hb ho hp hq hne hd

theorem even_tail {a p q : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hp' : 2 ≠ p) (hq' : 2 ≠ q) (hne : p ≠ q) (hd : 2*p*q ∣ a) :
    FiniteExceptions (2*a+2) :=
  even_sides all_laws ha hp hq hp' hq' hne hd

theorem three_odd_tail {a p q : ℕ} (ha : 1 ≤ a) (ho : Odd a) (hp : p.Prime) (hq : q.Prime)
    (hp' : 3 ≠ p) (hq' : 3 ≠ q) (hne : p ≠ q) (hd : 3*p*q ∣ a) :
    FiniteExceptions (2*a+2) :=
  triple_odd all_laws ha ho hp hq hp' hq' hne hd

theorem examples : FiniteExceptions 23 ∧ FiniteExceptions 62 ∧ FiniteExceptions 212 := by
  refine ⟨odd_tail (b := 21) (p := 3) (q := 7) ?_ ?_ ?_ ?_ ?_ ?_,
    even_tail (a := 30) (p := 3) (q := 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    three_odd_tail (a := 105) (p := 5) (q := 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

open scoped Classical in
/-- Among the conjectured side counts below X, at most a fraction 1/k
can fail the finiteness claim once X is sufficiently large. -/
theorem relative_density (k : ℕ) :
    ∃ N, ∀ X ≥ N, k * #{s ∈ range X | Candidate s ∧ ¬ FiniteExceptions s}
      ≤ #{s ∈ range X | Candidate s} :=
  relative all_laws k

/-- A fixed prime suffices whenever the discriminant is a square there.
The threshold can depend on that prime. -/
theorem eleven_tail {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) :
    ∃ T, ∀ n ≥ T, SquareAt p (72*n+49) →
      ∃ y k : ℕ, IsPractical y ∧ y + k*(9*k-7)/2 = n :=
  eleven all_laws hp hl

end ThreePrimes
