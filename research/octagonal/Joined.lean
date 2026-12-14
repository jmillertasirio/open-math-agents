import Columns
import Bounded
import Diagonal
import Zero23
import FactorCount

/-!
# The resulting parity theorem and its precise remaining case

The equivalence at the original indices only needs the progression
d ≡ 1 mod 210. Neither that statement nor the stronger version on
all six classes requires a separate assumption about prime squares.
-/

namespace Oct.Shift.Network

theorem solve {d : ℕ} (h : Eligible d) (a : Applies d) : Equation d := by
  rcases (meaning d).mp a with ⟨p,v,g⟩|f|⟨r,i,u,q,t,w⟩
  · exact checked h p v g
  · exact Lattice.Zero23.divides h f
  exact all_pairs r i q t h u w

theorem guaranteed :
    ∃ S : Finset (ZMod Count.modulus),
      S.card=37142485912767459640726023161068726855213781989558038145593876413209750172212861 ∧
      ∀ n : ℕ, (n:ZMod Count.modulus) ∈ S →
        ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  obtain ⟨S,c,h⟩ := exact_classes
  exact ⟨S,c,fun n q => at_index (solve (eligible_at n) ((h n).mp q))⟩

theorem with_squares {d : ℕ} (h : Eligible d) (a : Second.Accepts d) : Equation d := by
  rcases Second.reduce h a with b|c
  · exact solve h b
  exact c

theorem prime_powers :
    ∃ S : Finset (ZMod (Count.modulus^2)), S.card=Second.covered ∧
      ∀ n : ℕ, (n:ZMod (Count.modulus^2)) ∈ S →
        ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  obtain ⟨S,c,h⟩ := Second.exact_classes
  exact ⟨S,c,fun n q => at_index (with_squares (eligible_at n) ((h n).mp q))⟩

theorem factor {k d m : ℕ} (h : Eligible m) (e : k^2*d=m)
    (f : Applies d) : Equation m := by
  by_cases t : d=1
  · exact Sweep.factor h e (Or.inl (by omega))
  exact enlarge h e (solve (lower h e t) f)

def Left (d : ℕ) : Prop :=
  Squarefree d ∧ Sweep.limit≤d ∧ Sweep.Constraints d ∧ ¬Applies d

theorem necessary {d : ℕ} (h : Eligible d) (e : ¬Equation d) : Left d := by
  have s : Squarefree d := by_contradiction (fun f => e (Lattice.Similitude.repeated h f))
  exact ⟨s,le_of_not_gt (fun lt => e (Sweep.bounded h lt)),
    Sweep.constrain s h e,fun x => e (solve h x)⟩

theorem diagonal {d : ℕ} (h : Eligible d) (f : ¬Left d) : Diagonal d :=
  forward (by_contradiction fun e => f (necessary h e))

theorem universal :
    (∀ d, Eligible d → Left d → Diagonal d) ↔ ∀ d, Eligible d → Equation d := by
  constructor
  · intro a d h
    by_contra e
    exact e (backward h (a d h (necessary h e)))
  exact fun a d h _ => forward (a d h)

def Tail : Prop :=
  ∀ d : ℕ, d%210=1 → Left d → ∃ x y z : ℤ, x^2+35*y^2+70*z^2=d

theorem exact_tail : Tail ↔ OMA.R_OeisA255916_conjecture_1_R1.H1 := by
  constructor
  · intro a n
    apply at_index
    have h := eligible_at n
    by_contra e
    exact e (backward h (a _ (by omega) (necessary h e)))
  intro a d c l
  have g : Sweep.limit≤d := l.2.1
  unfold Sweep.limit at g
  have eq : 210*((d-211)/210)+211=d := by omega
  obtain ⟨u,v,w,h,i⟩ := a ((d-211)/210)
  apply forward
  refine ⟨u,v,w,?_,i⟩
  have k := congrArg (fun x : ℕ => (x:ℤ)) eq
  push_cast at k h
  linear_combination h+4*k

theorem original (a : Tail) (signs : OMA.R_OeisA255916_conjecture_1_R1.H2) :
    ∀ n : ℕ, 0<OeisA255916.a n :=
  OMA.R_OeisA255916_conjecture_1_R1.main (exact_tail.mp a) signs

end Oct.Shift.Network
