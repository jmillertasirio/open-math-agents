import Stronger
import B1
import B79
import B109
import B121
import B151
import B169

/-! Assemble the bounded results without any proof parameters. -/

namespace Oct.Shift.Sweep

theorem done : Six :=
  ⟨B1.checked,B79.checked,B109.checked,B121.checked,B151.checked,B169.checked⟩

theorem four {d : ℕ} (h : Eligible d) (lt : d<233929829253120) :
    (∀ p ∈ primes, ¬Root p d) ↔
      d=54953066439391 ∨ d=228024422731849 ∨ d=102402903031909 ∨ d=37580212935001 :=
  identify done h lt

theorem bounded {d : ℕ} (h : Eligible d) (lt : d<233929829253120) : Equation d :=
  finite done checked h lt

theorem trillion {n : ℕ} (lt : n≤1113951567870) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 :=
  interval_at done checked lt

theorem unique_miss {n : ℕ} (lt : n≤1113951567870) :
    (∀ p ∈ primes, ¬Root p (210*n+211)) ↔ n=261681268758 :=
  without_test done lt

theorem factor {d m k : ℕ} (h : Eligible m) (e : k^2*d=m)
    (l : d<233929829253120 ∨ ∃ p ∈ primes, Root p d) : Equation m :=
  lifted done checked h e l

theorem residual_equiv : Beyond ↔ ∀ d, Eligible d → Equation d :=
  (narrow done checked).trans (reduce checked)

theorem factor_all {m d k : ℕ} (h : Eligible m) (e : k^2*d=m)
    (a : d<233929829253120 ∨ Binary.Rooted d ∨ d.Prime ∨ ∃ p ∈ primes, Root p d) :
    Equation m :=
  almost done checked h e a

theorem remaining_equiv : Remaining ↔ ∀ d, Eligible d → Equation d :=
  restrict.trans residual_equiv

theorem to_original (tail : Remaining) (signs : OMA.R_OeisA255916_conjecture_1_R1.H2) :
    ∀ n : ℕ, 0 < OeisA255916.a n :=
  sun checked ((narrow done checked).mp (restrict.mp tail)) signs

end Oct.Shift.Sweep
