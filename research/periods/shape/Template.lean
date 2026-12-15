import Projection

/-!
# Separating the projection from the labels

Erase the prefix indices at reaches. For any one projected script all
labels on the old list are legal subject only to an explicit set of
inequalities between consecutive indices.
-/

namespace Gaps
namespace Script
open Finset

variable {s t : Script} {d n i j : ℕ} {l : List ℕ} {u v : ℕ → ℕ}

def rename : Script → (ℕ → ℕ) → Script
  | empty, _ => empty
  | stop i s, u => stop i (s.rename u)
  | reach _ s, u => reach (u s.marks) (s.rename u)

def erase (s : Script) := s.rename (fun _ => 0)

def links : Script → Finset ℕ
  | empty => ∅
  | stop _ s => s.links
  | reach _ s => if s.ban.isSome then insert s.marks s.links else s.links

theorem positive_marks (h : s.ban.isSome) : 0 < s.marks := by
  induction s with
  | empty => simp [ban] at h
  | stop i s ih =>
    rw [ban] at h
    split at h
    next => exact ih h
    next => contradiction
  | reach j s ih => simp [marks]

theorem link_range (h : i ∈ s.links) : 0 < i ∧ i < s.marks := by
  induction s with
  | empty => simp [links] at h
  | stop i t ih => exact ih h
  | reach j t ih =>
    rw [marks]
    rw [links] at h
    split at h
    next b =>
      rcases mem_insert.mp h with rfl | g
      · exact ⟨positive_marks b,Nat.lt_succ_self _⟩
      exact ⟨(ih g).1,Nat.lt_succ_of_lt (ih g).2⟩
    next => exact ⟨(ih h).1,Nat.lt_succ_of_lt (ih h).2⟩

theorem mark_count (s : Script) (u : ℕ → ℕ) :
    (s.rename u).marks = s.marks := by
  induction s <;> simp_all [marks,rename]

theorem size (s : Script) (u : ℕ → ℕ) :
    (s.rename u).height = s.height := by
  induction s <;> simp_all [height,rename]

theorem unchanged (s : Script) (u v : ℕ → ℕ) (p : ℕ) :
    (s.rename u).front p v = s.front p v := by
  induction s <;> simp_all [rename,front,mark_count]

theorem same_core (s : Script) (u : ℕ → ℕ) : (s.rename u).core = s.core :=
  unchanged _ _ _ _

theorem same_weight (s : Script) (u : ℕ → ℕ) (i : ℕ) :
    (s.rename u).weight i = s.weight i := by
  rw [weight,weight,unchanged]

theorem replaced (s : Script) (u v : ℕ → ℕ) :
    (s.rename u).rename v = s.rename v := by
  induction s <;> simp_all [rename,mark_count]

theorem restricted (s : Script) (h : ∀ i < s.marks, u i = v i) :
    s.rename u = s.rename v := by
  induction s with
  | empty => rfl
  | stop i s ih => rw [rename,rename,ih h]
  | reach j s ih =>
    rw [marks] at h
    rw [rename,rename,ih (fun i w => h i (by omega)),h s.marks (by omega)]

theorem recover_label (s : Script) (u : ℕ → ℕ) (h : i < s.marks) :
    (s.rename u).entry i = u i := by
  induction s with
  | empty => simp [marks] at h
  | stop j s ih => exact ih h
  | reach j s ih =>
    rw [marks] at h
    rw [rename,entry,mark_count]
    split
    next b => rw [b]
    next => exact ih (by omega)

theorem restore (s : Script) : s.rename s.entry = s := by
  induction s with
  | empty => rfl
  | stop i s ih => rw [rename,show (stop i s).entry = s.entry from rfl,ih]
  | reach j s ih =>
    have e : s.rename (reach j s).entry = s.rename s.entry :=
      restricted s (fun i h => by rw [entry,if_neg h.ne])
    rw [rename,e,ih,entry,if_pos rfl]

theorem ban_label (s : Script) (u : ℕ → ℕ) :
    (s.rename u).ban = if s.ban.isSome then some (u (s.marks-1)) else none := by
  induction s with
  | empty => rfl
  | stop i s ih => by_cases h : i = 1 <;> simp [rename,ban,marks,h,ih]
  | reach j s ih => simp [rename,ban,marks]

def Avoid (E : Finset ℕ) (u : ℕ → ℕ) : Prop := ∀ i ∈ E, u (i-1) ≠ u i

theorem allowed_labels (s : Script) (u : ℕ → ℕ) :
    (s.rename u).Allowed ↔ Avoid s.links u := by
  induction s with
  | empty => simp [rename,Allowed,Avoid,links]
  | stop i s ih => exact ih
  | reach j s ih =>
    rw [rename,Allowed,ban_label,ih,links]
    split <;> simp [Avoid,and_comm]

theorem fit_blank (f : s.Fit l) : s.erase.Fit [] := by
  induction s with
  | empty => trivial
  | stop i s ih =>
    exact ⟨ih f.1,f.2.1,by rw [size];exact f.2.2⟩
  | reach j s ih => exact ⟨ih f.1,le_rfl⟩

theorem erase_empty (f : s.Fit []) : s.erase = s := by
  have t : ∀ i < s.marks, 0 = s.entry i := by
    intro i h
    exact Nat.eq_zero_of_le_zero (valid_entry f h) |>.symm
  exact (restricted s (u:=fun _ => 0) (v:=s.entry) t).trans (restore s)

theorem fit_labels (blank : s.Fit []) (valid : ∀ i < s.marks, u i ≤ l.length) :
    (s.rename u).Fit l := by
  induction s with
  | empty => trivial
  | stop i s ih =>
    exact ⟨ih blank.1 valid,blank.2.1,by rw [size];exact blank.2.2⟩
  | reach j s ih =>
    rw [marks] at valid
    exact ⟨ih blank.1 (fun i h => valid i (by omega)),valid s.marks (by omega)⟩

/-- A skeleton contains no old labels. Each reach adds the current step
as a gap of the core. -/
def outlines : ℕ → Finset Script
  | 0 => {empty}
  | n+1 => insert empty ((outlines n).biUnion fun s =>
      insert (reach 0 s) ((Icc 1 s.height).image fun i => stop i s))

theorem mem_outlines : s ∈ outlines n ↔ s.height ≤ n ∧ s.Fit [] := by
  induction n generalizing s with
  | zero => cases s <;> simp [outlines,height,Fit]
  | succ n ih =>
    simp only [outlines,mem_insert,mem_biUnion,mem_image,mem_Icc,ih]
    constructor
    · rintro (rfl|⟨t,⟨h,b⟩,rfl|⟨i,⟨u,v⟩,rfl⟩⟩)
      · exact ⟨Nat.zero_le _,trivial⟩
      · exact ⟨Nat.succ_le_succ h,b,le_rfl⟩
      exact ⟨Nat.succ_le_succ h,b,u,v⟩
    rintro ⟨h,b⟩
    cases s with
    | empty => exact .inl rfl
    | reach i s =>
      have e := Nat.eq_zero_of_le_zero b.2
      subst i
      exact .inr ⟨s,⟨Nat.le_of_succ_le_succ h,b.1⟩,.inl rfl⟩
    | stop i s =>
      exact .inr ⟨s,⟨Nat.le_of_succ_le_succ h,b.1⟩,.inr ⟨i,b.2,rfl⟩⟩

def templates (d : ℕ) : Finset Script :=
  (outlines d).filter fun s => s.core ∈ family (d-1) ∧ s.core.sum+1 = d

theorem mem_templates :
    s ∈ templates d ↔ s.Fit [] ∧ Legal s.core ∧ s.core.sum+1 = d := by
  rw [templates,mem_filter,mem_outlines,member]
  constructor
  · rintro ⟨⟨_,a⟩,⟨b,_⟩,c⟩
    exact ⟨a,b,c⟩
  rintro ⟨a,b,c⟩
  have h := gap_limit b
  rw [core_length] at h
  exact ⟨⟨by omega,a⟩,⟨b,by omega⟩,c⟩

theorem maps (h : s ∈ plans d l.length) : s.erase ∈ templates d := by
  obtain ⟨a,_,b,c⟩ := mem_plans.mp h
  refine mem_templates.mpr ⟨fit_blank a,?_⟩
  rw [erase,same_core]
  exact ⟨b,c⟩

theorem label_origin (s : Script) (u : ℕ → ℕ) (d : ℕ) (l : List ℕ) :
    origin d l (s.rename u) = (d+1)*l.sum+d+
      ∑ i ∈ range s.marks, s.weight i*part l (u i) := by
  rw [origin,mark_count]
  congr 1
  apply sum_congr rfl
  intro i h
  rw [same_weight,recover_label s u (mem_range.mp h)]

end Script
end Gaps
