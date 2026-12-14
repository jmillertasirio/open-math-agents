import All
import Bands

/-!
# The bounded parity result and all omitted inputs in this interval
-/

namespace Oct.Shift.Sweep

def Six : Prop :=
  complete 1 ∧ complete 79 ∧ complete 109 ∧ complete 121 ∧ complete 151 ∧ complete 169

theorem identify (s : Six) {d : ℕ} (h : Eligible d) (lt : d<limit) :
    (∀ p ∈ primes, ¬Root p d) ↔ extra d := by
  refine ⟨fun f => ?_,fun u => no_root (extra_gap u)⟩
  obtain ⟨a,b,c,e,g,k⟩ := s
  have r : d%210=1 ∨ d%210=79 ∨ d%210=109 ∨ d%210=121 ∨ d%210=151 ∨ d%210=169 :=
    (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.residues h.2.choose_spec).1
  rcases r with r|r|r|r|r|r
  · exact found (no_hit f) lt r a
  · exact found (no_hit f) lt r b
  · exact found (no_hit f) lt r c
  · exact found (no_hit f) lt r e
  · exact found (no_hit f) lt r g
  · exact found (no_hit f) lt r k

theorem finite (s : Six) (tests : Covered) {d : ℕ} (h : Eligible d) (lt : d<limit) :
    Equation d := by
  by_cases r : ∃ p ∈ primes, Root p d
  · obtain ⟨p,u,v⟩ := r
    exact tests h p u v
  push Not at r
  exact extra_solution ((identify s h lt).mp r)

theorem interval_at (s : Six) (tests : Covered) {n : ℕ} (lt : n≤1113951567870) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 :=
  at_index (finite s tests (eligible_at n) (by unfold limit; omega))

theorem without_test (s : Six) {n : ℕ} (lt : n≤1113951567870) :
    (∀ p ∈ primes, ¬Root p (210*n+211)) ↔ n=261681268758 := by
  rw [identify s (eligible_at n) (by unfold limit;omega)]
  unfold extra
  omega

theorem exceptional_row : OeisA255916.IsSumOfGmPjPk 7 261681268758 8 9 :=
  ⟨0,226707,175250,by decide +kernel⟩

theorem exceptional_count : 0 < OeisA255916.a 261681268758 := by
  unfold OeisA255916.a
  dsimp only
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨261681268759,Finset.mem_range.mpr (by decide),?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨226707,Finset.mem_range.mpr (by decide),?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨175250,Finset.mem_range.mpr (by decide),?_⟩
  decide +kernel

theorem original_miss (s : Six) {n : ℕ} (lt : n≤1113951567870)
    (r : ∀ p ∈ primes, ¬Root p (210*n+211)) : 0 < OeisA255916.a n := by
  rw [(without_test s lt).mp r]
  exact exceptional_count

def Beyond : Prop :=
  ∀ d : ℕ, Squarefree d → limit≤d → Eligible d →
    (∀ p ∈ primes, ¬Root p d) → Equation d

theorem narrow (s : Six) (tests : Covered) : Beyond ↔ Residual := by
  constructor
  · intro z d sf _ h r
    rcases lt_or_ge d limit with l|l
    · exact finite s tests h l
    exact z d sf l h r
  · intro z d sf l h r
    exact z d sf (by unfold limit at l;omega) h r

theorem lifted (s : Six) (tests : Covered) {d m k : ℕ} (h : Eligible m) (e : k^2*d=m)
    (l : d<limit ∨ ∃ p ∈ primes, Root p d) : Equation m := by
  by_cases u : d=1
  · exact on_divisor tests h e (Or.inl (by omega))
  rcases l with l|l
  · exact enlarge h e (finite s tests (lower h e u) l)
  exact on_divisor tests h e (Or.inr l)

end Oct.Shift.Sweep
