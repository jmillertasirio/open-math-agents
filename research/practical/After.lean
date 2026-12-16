import Periodic
import Scan

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Runs

/-- A finite check at any sufficiently late index extends to infinitely
many examples. The bound measures the next split before any halving. -/
theorem with_gap {k R D : ℕ} (hr : 0 < R) (hk : R ≤ k) (hd : D ≤ R)
    (hc : excludes (stateMod R k) R D = true) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ n%24 = 12 ∧ a n = n+6 ∧ a (a n) = n+18 ∧
      n+18+D < q (n+18) := by
  let b := N+D
  let j := k+R.factorial*b
  let p := center (term j)
  have big : N+D ≤ R.factorial*b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have ge : k+N+D+9 ≤ term j := by
    have t := term_large j
    unfold j at t ⊢
    omega
  have high : term j+40 ≤ p := center_large (by omega)
  obtain ⟨mo,five,seven⟩ := center_mod j
  obtain ⟨_,a1,_,a2⟩ := two_steps (by omega : 40 ≤ p) mo five seven (three_practical j)
  refine ⟨p-6,by omega,by omega,by omega,by rw [a1,a2]; omega,?_⟩
  rw [show p-6+18 = p+12 by omega]
  exact gap_of_excludes (by omega) (by omega) (hd.trans (stateMod_ge hr k))
    (fun _ pos le => repeated_state pos le hk b) hc

end Runs

end PracticalOrbit
