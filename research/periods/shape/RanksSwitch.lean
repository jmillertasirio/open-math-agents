import MarkedRun

/-!
# A rank-dependent length bound for a switch

Use the actual prefix index minus one. This avoids sorting or
numbering the permitted switches before counting them.
-/

namespace Gaps
namespace Tall
open Finset

variable {p q k i n : ℕ} {l : List ℕ}

def Switch (p : ℕ) (l : List ℕ) : Prop :=
  Legal (p::l) ∧ Rank.Single p l ∧ p ≤ l.sum

theorem switch_pos (e : Switch p (q::l)) :
    ∃ i, 1 ≤ i ∧ i ≤ l.length ∧ p = q+part l i := by
  obtain ⟨g,s,b⟩ := e
  have a := ((grow g.1 g.2.1).mp g).resolve_left (not_lt.mpr b)
  obtain ⟨j,u,w⟩ := mem_part a.1
  cases j with
  | zero =>
    rw [part_zero] at w
    have := g.2.1
    omega
  | succ i =>
    rw [part_succ] at w
    rw [List.length_cons] at u
    refine ⟨i,?_,by omega,w.symm⟩
    by_contra! h
    rw [show i = 0 by omega,part_zero,Nat.add_zero] at w
    exact s w.symm

theorem lower_part (g : Legal l) (a : i ≤ l.length) :
    i*l.sum ≤ l.length*part l i := by
  have b := Rank.fraction g i
  have u : part l i + (l.drop i).sum = l.sum := List.sum_take_add_sum_drop l i
  have c := congrArg (fun z => l.length*z) u
  simp only [Nat.mul_add] at c
  have d := congrArg (fun z => z*l.sum) (Nat.sub_add_cancel a)
  simp only [Nat.add_mul] at d
  omega

theorem switch_rank (e : Switch p (q::l)) (a : i ≤ l.length)
    (w : p = q + part l i) :
    l.length*(q::l).sum ≤ (2*l.length-i)*p := by
  have c := Rank.switch e.1 e.2.1
  have d := lower_part e.1.1.1 a
  have y := Nat.mul_le_mul_left (l.length-i) c.le
  have z := congrArg (fun b => b*l.sum) (Nat.sub_add_cancel a)
  have u : l.length+(l.length-i) = 2*l.length-i := by omega
  rw [← u,Nat.add_mul,List.sum_cons,Nat.mul_add]
  simp only [Nat.add_mul] at z
  have b := congrArg (fun b => l.length*b) w
  simp only [Nat.mul_add] at b
  omega

/-- Only positive ranks less than the old height are available. -/
def ranks (l : List ℕ) (k n : ℕ) : Finset ℕ :=
  (Icc 1 (l.length-1)).filter fun i =>
    k*((l.length-1)*l.sum) ≤ (2*(l.length-1)-i)*(n-l.sum)

theorem covered (e : Switch p l) (t : (List.replicate k p ++ l).sum ≤ n) :
    p ∈ (ranks l k n).image (fun i => part l (i+1)) := by
  cases l with
  | nil =>
    have a := e.1.2.1
    have b := e.2.2
    simp at b
    omega
  | cons q l =>
    obtain ⟨i,a,b,w⟩ := switch_pos e
    have c := switch_rank e b w
    apply mem_image.mpr
    refine ⟨i,?_,by rw [part_succ,w]⟩
    rw [ranks,mem_filter,mem_Icc,List.length_cons,Nat.add_sub_cancel]
    rw [List.sum_append,List.sum_replicate,smul_eq_mul] at t
    refine ⟨⟨a,b⟩,?_⟩
    calc
      _ ≤ k*((2*l.length-i)*p) := Nat.mul_le_mul_left _ c
      _ = (2*l.length-i)*(k*p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem choices (s : Finset ℕ)
    (a : ∀ p ∈ s, Switch p l ∧ (List.replicate k p ++ l).sum ≤ n) :
    s.card ≤ (ranks l k n).card := by
  have d : s ⊆ (ranks l k n).image (fun i => part l (i+1)) := by
    intro p u
    exact covered (a p u).1 (a p u).2
  exact (card_le_card d).trans card_image_le

theorem count_bound (l : List ℕ) (k n : ℕ) :
    (ranks l k n).card ≤ l.length-1 := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

end Tall
end Gaps
