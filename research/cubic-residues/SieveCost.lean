import Mathlib

namespace CubicResidues

/-!
Test 6i+5 by excluding factors up to 736. The proof only relies on the
fact that a prime passes. Extra composite factors could weaken the bound.
The three entries in counts are the number of candidates, their product
of p² and their product of p²+p+1. Results are evaluated by the kernel.
-/

def passes (B p : ℕ) : Bool :=
  p < B && (p.gcd (Nat.factorial (min (p-1) 736)) == 1)

def tally (B : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0,n =>
    let p := 6*n+5
    if passes B p then (1,p*p,p*p+p+1) else (0,1,1)
  | d+1,n =>
    let a := tally B d n
    let b := tally B d (n+2^d)
    (a.1+b.1,a.2.1*b.2.1,a.2.2*b.2.2)

theorem shortCertificate :
    (tally 71 4 0).1 = 9 ∧
    7 * (tally 71 4 0).2.2 < 12 * (tally 71 4 0).2.1 ∧
    10^29 < 2 * 71^2 * (tally 71 4 0).2.1 := by
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem longCertificate :
    (tally 542063 17 0).1 = 22384 ∧
    (tally 542063 17 0).2.2 < 3 * (tally 542063 17 0).2.1 ∧
    10^235271 < 542063^2 * (tally 542063 17 0).2.1 := by
  decide +kernel

#print axioms shortCertificate
#print axioms longCertificate

end CubicResidues
