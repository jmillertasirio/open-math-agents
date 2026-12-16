import After

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

set_option maxRecDepth 49152 in
set_option maxHeartbeats 5000000 in
/-- A finite residue calculation. Only the state after two steps is
needed, always reduced modulo the least common multiple. -/
theorem check_gap : excludes (stateMod 12961 24970) 12961 1585 = true := by
  decide +kernel

/-- Infinitely many even starts exhibit two exact rises followed by a
split gap of at least 1586. This measures q before testing for halving. -/
theorem double_rise_gap (N : ℕ) :
    ∃ n : ℕ, N < n ∧ n%24 = 12 ∧ a n = n+6 ∧ a (a n) = n+18 ∧
      n+18+1585 < q (n+18) :=
  with_gap (by decide) (by decide) (by decide) check_gap N

end Runs

end PracticalOrbit
