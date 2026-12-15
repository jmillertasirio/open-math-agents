import Weights

/-!
# A finite formula for the starts at every step

The set of scripts depends only on the step and number of gaps in
the old list. Actual gap lengths enter only in the final linear form.
-/

namespace Gaps
namespace Script
open Finset

variable {m d n : ℕ} {l : List ℕ} {s : Script}

/-- The next reach has any permitted label. Stops need only a valid index
here. The divisibility test on the projected list comes at the end. -/
def choices (m : ℕ) : ℕ → Finset Script
  | 0 => {empty}
  | n+1 =>
    insert empty ((choices m n).biUnion fun t =>
      ((Icc 1 t.height).image fun i => stop i t) ∪
      (((range (m+1)).filter fun j => t.ban ≠ some j).image fun j => reach j t))

theorem mem_choices :
    s ∈ choices l.length n ↔ s.height ≤ n ∧ s.Fit l ∧ s.Allowed := by
  induction n generalizing s with
  | zero => cases s <;> simp [choices,height,Fit,Allowed]
  | succ n ih =>
    simp only [choices,mem_insert,mem_biUnion,mem_union,mem_image,mem_Icc,
      mem_filter,mem_range,ih]
    constructor
    · rintro (rfl|⟨t,⟨b,c,h⟩,(⟨i,⟨e,k⟩,rfl⟩|⟨j,⟨e,k⟩,rfl⟩)⟩)
      · exact ⟨Nat.zero_le _,trivial,trivial⟩
      · exact ⟨Nat.succ_le_succ b,⟨c,e,k⟩,h⟩
      exact ⟨Nat.succ_le_succ b,⟨c,Nat.le_of_lt_succ e⟩,h,k⟩
    rintro ⟨b,c,h⟩
    cases s with
    | empty => exact .inl rfl
    | stop i t =>
      exact .inr ⟨t,⟨Nat.le_of_succ_le_succ b,c.1,h⟩,.inl ⟨i,c.2,rfl⟩⟩
    | reach j t =>
      exact .inr ⟨t,⟨Nat.le_of_succ_le_succ b,c.1,h.1⟩,
        .inr ⟨j,⟨Nat.lt_succ_of_le c.2,h.2⟩,rfl⟩⟩

theorem gap_limit (v : Legal l) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have g := ih v.1
    have b := v.2.1
    rw [List.sum_cons,List.length_cons]
    omega

def plans (d m : ℕ) : Finset Script :=
  (choices m d).filter fun s => s.core ∈ family (d-1) ∧ s.core.sum+1 = d

theorem mem_plans :
    s ∈ plans d l.length ↔ s.Fit l ∧ s.Allowed ∧ Legal s.core ∧ s.core.sum+1 = d := by
  rw [plans,mem_filter,mem_choices,member]
  constructor
  · rintro ⟨⟨_,a,b⟩,⟨c,_⟩,e⟩
    exact ⟨a,b,c,e⟩
  rintro ⟨a,b,c,e⟩
  have w := gap_limit c
  rw [core_length] at w
  exact ⟨⟨by omega,a,b⟩,⟨c,by omega⟩,e⟩

def origin (d : ℕ) (l : List ℕ) (s : Script) : ℕ :=
  (d+1)*l.sum+d+∑ i ∈ range s.marks, s.weight i*part l (s.entry i)

def pairs (d n : ℕ) : Finset (List ℕ × Script) :=
  (range (n+1)).biUnion fun m => (family m).biUnion fun l =>
    ((plans d l.length).filter fun s => origin d l s = n).image fun s => (l,s)

theorem mem_pairs : (l,s) ∈ pairs d n ↔
    Legal l ∧ s ∈ plans d l.length ∧ origin d l s = n := by
  simp only [pairs,mem_biUnion,mem_image,member,mem_filter,Prod.mk.injEq,mem_range]
  constructor
  · rintro ⟨m,_,t,⟨v,_⟩,r,⟨b,c⟩,rfl,rfl⟩
    exact ⟨v,b,c⟩
  rintro ⟨v,b,c⟩
  have u : l.sum ≤ (d+1)*l.sum := by rw [Nat.succ_mul];omega
  have x : l.sum < n+1 := by unfold origin at c;omega
  exact ⟨l.sum,x,l,⟨v,rfl⟩,s,⟨b,c⟩,rfl,rfl⟩

theorem corresponds : (l,s) ∈ pairs d n ↔ s.Fit l ∧ s.lift l ∈ starts d n := by
  rw [mem_pairs,mem_plans,mem_starts]
  constructor
  · rintro ⟨a,⟨b,c,h,rfl⟩,e⟩
    exact ⟨b,(accepted b).mpr ⟨a,h,c⟩,step b,(birth_formula b).trans e⟩
  rintro ⟨b,a,t,h⟩
  obtain ⟨v,w,k⟩ := (accepted b).mp a
  rw [step b] at t
  subst d
  exact ⟨v,⟨b,k,w,rfl⟩,(birth_formula b).symm.trans h⟩

theorem projection (d n : ℕ) : births d n = (pairs d n).card := by
  let f (x : List ℕ × Script) := x.2.lift x.1
  have e : starts d n = (pairs d n).image f := by
    ext r
    rw [mem_image]
    constructor
    · intro h
      obtain ⟨l,s,b,rfl⟩ := encode (mem_starts.mp h).1.1
      exact ⟨(l,s),corresponds.mpr ⟨b,h⟩,rfl⟩
    rintro ⟨⟨l,s⟩,h,rfl⟩
    exact (corresponds.mp h).2
  rw [births,e]
  apply card_image_of_injOn
  rintro ⟨l,s⟩ h ⟨a,t⟩ c w
  have g := congrArg decode w
  change decode (s.lift l) = decode (t.lift a) at g
  rwa [decode_lift (corresponds.mp h).1,decode_lift (corresponds.mp c).1] at g

end Script
end Gaps
