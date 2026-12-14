import Frame

/-!
# Splitting the count into arithmetic progressions

A nonempty list belongs to exactly one progression. For each fixed
step d, the total increases by the number of progressions beginning
at the later length.
-/

namespace Gaps

open Finset Form OMA.S_oeis_a005434

variable {l k : List ℕ} {s t : Form} {x y n d : ℕ}

theorem slope_below (s : Form) (i : ℕ) :
    part s.slopes i≤ part (s.eval 0) i := by
  induction s generalizing i with
  | beginAt l =>
    cases i with
    | zero => simp [part]
    | succ i =>
      simp [slopes,eval,part,List.take_replicate]
      omega
  | add j s ih =>
    cases i with
    | zero => simp [part]
    | succ i =>
      simp only [slopes,eval,part_succ]
      exact Nat.add_le_add (ih j) (ih i)

theorem step_le (s : Form) : s.step≤ s.start := by
  have e := slope_below s s.slopes.length
  unfold part at e
  rwa [List.take_length,List.take_of_length_le (s.len 0).le] at e

noncomputable def form (l : List ℕ) : Form := by
  classical
  exact if v : Legal l ∧ l≠[] then (extract v.1 v.2).choose else beginAt []

theorem spec_form (v : Legal l) (e : l≠[]) :
    ∃ x, (form l).Accepted ∧ (form l).eval x=l := by
  unfold form
  rw [dif_pos (show Legal l ∧ l≠[] from ⟨v,e⟩)]
  exact (extract v e).choose_spec

theorem left (h : s.Accepted) (x : ℕ) : form (s.eval x)=s := by
  obtain ⟨_,t,u⟩ := spec_form (valid h x) (nonempty _ _)
  exact (Form.unique t h u).1

noncomputable def active (n : ℕ) := ((family n).erase []).image form
noncomputable def lines (d n : ℕ) := (active n).filter (fun s => s.step=d)
noncomputable def starts (d n : ℕ) := (lines d n).filter (fun s => s.start=n)
noncomputable def total (d n : ℕ) := (lines d n).card
noncomputable def births (d n : ℕ) := (starts d n).card

theorem mem_active :
    s∈active n ↔ s.Accepted ∧ ∃ x, s.start+s.step*x=n := by
  simp only [active,mem_image,mem_erase,member]
  constructor
  · rintro ⟨l,⟨e,v,b⟩,rfl⟩
    obtain ⟨x,a,t⟩ := spec_form v e
    exact ⟨a,x,by rw [←affine,t,b]⟩
  rintro ⟨a,x,t⟩
  exact ⟨s.eval x,⟨nonempty _ _,valid a x,(affine s x).trans t⟩,left a x⟩

theorem mem_lines :
    s∈lines d n ↔ s.Accepted ∧ s.step=d ∧ ∃ x, s.start+d*x=n := by
  simp only [lines,mem_filter,mem_active]
  constructor
  · rintro ⟨⟨a,x,t⟩,rfl⟩
    exact ⟨a,rfl,x,t⟩
  rintro ⟨a,rfl,x,t⟩
  exact ⟨⟨a,x,t⟩,rfl⟩

theorem mem_starts :
    s∈starts d n ↔ s.Accepted ∧ s.step=d ∧ s.start=n := by
  rw [starts,mem_filter,mem_lines]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h =>
    ⟨⟨h.1,h.2.1,0,by simp [h.2.2]⟩,h.2.2⟩⟩

theorem card_active (e : 0< n) : (active n).card=a n := by
  have h : []∉family n := by simp [member];omega
  rw [active,erase_eq_of_notMem h,equality]
  apply card_image_of_injOn
  intro l p k q g
  obtain ⟨u,x⟩ := member.mp p
  obtain ⟨v,y⟩ := member.mp q
  obtain ⟨b,_,t⟩ := spec_form u (by rintro rfl; exact h p)
  obtain ⟨c,_,r⟩ := spec_form v (by rintro rfl; exact h q)
  rw [g] at t
  have m : (form k).step*b = (form k).step*c := by
    apply Nat.add_left_cancel (n:=(form k).start)
    rw [←affine,←affine,t,r,x,y]
  obtain rfl := Nat.eq_of_mul_eq_mul_left (width _) m
  exact t.symm.trans r

theorem partition (e : 0< n) : a n=∑ i∈Icc 1 n, total i n := by
  rw [←card_active e]
  unfold total lines
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  symm
  apply filter_true_of_mem
  intro s h
  obtain ⟨_,x,rfl⟩ := mem_active.mp h
  exact mem_Icc.mpr ⟨width s,(step_le s).trans (Nat.le_add_right _ _)⟩

theorem within (h : n< d) : total d n=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro s v
  obtain ⟨_,rfl,x,rfl⟩ := mem_lines.mp v
  have := step_le s
  omega

theorem increment (d n : ℕ) :
    total d (n+d)=total d n+births d (n+d) := by
  have join : lines d (n+d)=lines d n ∪ starts d (n+d) := by
    ext s
    rw [mem_union,mem_lines,mem_lines,mem_starts]
    constructor
    · rintro ⟨a,h,x,j⟩
      cases x with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero] at j
        exact .inr ⟨a,h,j⟩
      | succ x =>
        rw [Nat.mul_succ,←Nat.add_assoc] at j
        exact .inl ⟨a,h,x,Nat.add_right_cancel j⟩
    rintro (⟨a,h,x,j⟩|⟨a,h,j⟩)
    · exact ⟨a,h,x+1,by rw [Nat.mul_succ,←Nat.add_assoc,j]⟩
    exact ⟨a,h,0,by simpa using j⟩
  have f : Disjoint (lines d n) (starts d (n+d)) := by
    apply disjoint_left.mpr
    intro s h g
    obtain ⟨_,rfl,x,t⟩ := mem_lines.mp h
    have j := (mem_starts.mp g).2.2
    have := width s
    omega
  exact (congrArg Finset.card join).trans (card_union_of_disjoint f)

theorem monotone_step (d n r : ℕ) : total d n≤ total d (n+d*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,increment]
    omega

end Gaps
