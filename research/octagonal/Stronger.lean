import Interval
import Planes
import Table

/-! Combine the binary forms, pairings, rotations and the 42 local tests. -/

namespace Oct.Shift.Sweep

theorem with_square {k d m : ℕ} (h : Eligible m) (e : k^2*d=m)
    (a : Binary.Rooted d ∨ d.Prime) : Equation m := by
  by_cases one : d=1
  · apply Lattice.square_case h k
    rw [←e,one,mul_one]
    push_cast
    rfl
  have q := lower h e one
  apply enlarge h e
  exact a.elim (Binary.from_root q) (Binary.prime q)

theorem prime_at {n : ℕ} (h : (210*n+211).Prime) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 :=
  at_index (Binary.prime (eligible_at n) h)

theorem almost (s : Six) (tests : Covered) {m d k : ℕ} (h : Eligible m)
    (e : k^2*d=m) (a : d<limit ∨ Binary.Rooted d ∨ d.Prime ∨ ∃ p ∈ primes, Root p d) :
    Equation m := by
  rcases a with a|a|a|a
  · exact lifted s tests h e (Or.inl a)
  · exact with_square h e (Or.inl a)
  · exact with_square h e (Or.inr a)
  · exact lifted s tests h e (Or.inr a)

open scoped NumberTheorySymbols

/-- Additional arithmetic constraints on a putative failure, independently
of the finite sieve. The character tests on the primes are decidable without
finding the binary points. -/
structure Constraints (d : ℕ) : Prop where
  composite : ¬d.Prime
  hard : Binary.Hard d
  factors : Products.Unresolved d
  pairs : Products.Split d → Pairing.Paired d
  planes : ∀ t, Pairing.End d t → Pairing.Required t
  semiprimes : ∀ p q : ℕ, p*q=d → p.Prime → q.Prime →
    ¬Pairs.test (p%24) (q%24) J(-35 | p) (decide (Pairs.square5 p)) J(q | p)

theorem constrain {d : ℕ} (sf : Squarefree d) (h : Eligible d) (e : ¬Equation d) :
    Constraints d := by
  have b : Pairing.Bad d := ⟨h,e⟩
  have c := (Binary.hard_iff sf h).mpr (fun r => e (Binary.from_root h r))
  refine ⟨c.composite,c,Products.classify sf h e,Pairing.all_tests b,
    fun _ p => Pairing.required b p.toBase p.zero,?_⟩
  rintro p q rfl hp hq t
  exact e (Pairs.refined h hp hq t)

theorem except {m d k : ℕ} (h : Eligible m) (e : k^2*d=m)
    (sf : Squarefree d) (f : ¬Constraints d) : Equation m := by
  by_cases t : d=1
  · apply Lattice.square_case h k
    rw [←e,t,mul_one]
    push_cast
    rfl
  apply enlarge h e
  exact by_contradiction fun g => f (constrain sf (lower h e t) g)

def Remaining : Prop :=
  ∀ d : ℕ, Squarefree d → limit≤d → Eligible d → Constraints d →
    (∀ p ∈ primes, ¬Root p d) → Equation d

theorem restrict : Remaining ↔ Beyond := by
  constructor
  · intro r d sf lt h no
    by_contra e
    exact e (r d sf lt h (constrain sf h e) no)
  exact fun t d sf lt h _ => t d sf lt h

end Oct.Shift.Sweep
