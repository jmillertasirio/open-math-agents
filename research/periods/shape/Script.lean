import Seed

/-!
# Projecting an arbitrary progression

Save the gaps before the free gap separately. A stop instruction copies
some of these gaps only. A reach instruction copies through the free gap
and takes one prefix of the old tail. It has one new label, the number
of earlier reaches, starting at zero.
-/

namespace Gaps
inductive Script where
  | empty
  | stop (i : ℕ) (s : Script)
  | reach (j : ℕ) (s : Script)
  deriving DecidableEq

namespace Script

variable {s t : Script} {l a b : List ℕ} {i j p : ℕ}

def height : Script → ℕ
  | empty => 0
  | stop _ t | reach _ t => height t+1

def marks : Script → ℕ
  | empty => 0
  | stop _ t => marks t
  | reach _ t => marks t+1

def Fit (l : List ℕ) : Script → Prop
  | empty => True
  | stop i t => Fit l t ∧ 0 < i ∧ i ≤ t.height
  | reach j t => Fit l t ∧ j ≤ l.length

def entry : Script → ℕ → ℕ
  | empty, _ => 0
  | stop _ t, i => entry t i
  | reach j t, i => if i = t.marks then j else entry t i

/-- Independent variables, indexed in the order of the reaches. -/
def front : Script → ℕ → (ℕ → ℕ) → List ℕ
  | empty, _, _ => []
  | stop i t, p, u => part (front t p u) i :: front t p u
  | reach _ t, p, u => ((front t p u).sum+p+u t.marks) :: front t p u

def core (s : Script) := s.front 1 (fun _ => 0)

def values (s : Script) (l : List ℕ) (i : ℕ) := part l (s.entry i)

def actual (s : Script) (l : List ℕ) := s.front (l.sum+1) (s.values l)

def lift (l : List ℕ) : Script → Form
  | empty => .beginAt l
  | stop i t => .add i (lift l t)
  | reach j t => .add (t.height+1+j) (lift l t)

def decode : Form → List ℕ × Script
  | .beginAt l => (l,empty)
  | .add i r =>
    let z := decode r
    (z.1, if i ≤ z.2.height then stop i z.2 else reach (i-(z.2.height+1)) z.2)

theorem decode_lift (h : s.Fit l) : decode (s.lift l) = (l,s) := by
  induction s with
  | empty => rfl
  | stop i t ih =>
    rw [lift,decode,ih h.1]
    simp [h.2.2]
  | reach j t ih =>
    rw [lift,decode,ih h.1]
    simp [show ¬t.height+1+j ≤ t.height by omega]

theorem front_length (s : Script) (p : ℕ) (u : ℕ → ℕ) :
    (s.front p u).length = s.height := by
  induction s <;> simp_all [front,height]

theorem actual_length (s : Script) (l : List ℕ) :
    (s.actual l).length = s.height := front_length _ _ _

theorem core_length (s : Script) : s.core.length = s.height := front_length _ _ _

theorem agree {u v : ℕ → ℕ} (e : ∀ i < s.marks, u i = v i) :
    s.front p u = s.front p v := by
  induction s with
  | empty => rfl
  | stop i t ih =>
    rw [front,front,ih e]
  | reach j t ih =>
    rw [marks] at e
    rw [front,front,ih (fun i a => e i (by omega)), e t.marks (by omega)]

theorem core_stop (i : ℕ) (s : Script) :
    (stop i s).core = part s.core i::s.core := rfl

theorem core_reach (j : ℕ) (s : Script) :
    (reach j s).core = (s.core.sum+1)::s.core := rfl

theorem actual_stop (l : List ℕ) (i : ℕ) (s : Script) :
    (stop i s).actual l = part (s.actual l) i::s.actual l := rfl

theorem actual_reach (l : List ℕ) (j : ℕ) (s : Script) :
    (reach j s).actual l = ((s.actual l).sum+(l.sum+1)+part l j)::s.actual l := by
  have e : s.front (l.sum+1) ((reach j s).values l) = s.actual l := by
    apply agree
    intro i h
    simp only [values,entry,if_neg h.ne]
  rw [actual,front,e]
  simp only [values,entry,if_true]

theorem part_before (h : i ≤ a.length) (b : List ℕ) :
    part (a++b) i = part a i := by
  induction a generalizing i with
  | nil => simp at h; simp [h,part_zero]
  | cons q a ih =>
    cases i with
    | zero => simp [part_zero]
    | succ i =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      rw [List.cons_append,part_succ,part_succ,ih h]

theorem part_reach (a l : List ℕ) (p i : ℕ) :
    part (a++p::l) (a.length+1+i) = a.sum+p+part l i := by
  induction a with
  | nil =>
    simp only [List.length_nil,List.nil_append,List.sum_nil,Nat.zero_add,
      show 1+i = i+1 by omega,part_succ]
  | cons q a ih =>
    rw [List.length_cons,show a.length+1+1+i = a.length+1+i+1 by omega,
      List.cons_append,part_succ,ih,List.sum_cons]
    omega

theorem representation (h : s.Fit l) :
    (s.lift l).eval 0 = s.actual l++(l.sum+1)::l ∧
    (s.lift l).slopes = s.core++1::List.replicate l.length 0 ∧
    (s.lift l).Fits := by
  induction s with
  | empty => simp [lift,Form.eval,Form.slopes,Form.Fits,actual,core,front]
  | stop i s ih =>
    obtain ⟨x,y,z⟩ := ih h.1
    have a : i ≤ (s.actual l).length := (actual_length s l).symm ▸ h.2.2
    have b : i ≤ s.core.length := (core_length s).symm ▸ h.2.2
    rw [lift,Form.eval,Form.slopes,Form.Fits,x,y,
      part_before a,part_before b,actual_stop,core_stop]
    simp only [List.cons_append,List.length_append,List.length_cons]
    exact ⟨trivial,trivial,z,h.2.1,by omega⟩
  | reach j s ih =>
    obtain ⟨x,y,z⟩ := ih h.1
    have g := h.2
    have a := part_reach (s.actual l) l (l.sum+1) j
    have b := part_reach s.core (List.replicate l.length 0) 1 j
    rw [actual_length] at a
    rw [core_length] at b
    have u : part (List.replicate l.length 0) j = 0 := by simp [part,List.take_replicate]
    rw [u,Nat.add_zero] at b
    rw [lift,Form.eval,Form.slopes,Form.Fits,x,y,a,b,actual_reach,core_reach]
    simp only [List.cons_append,List.length_append,List.length_cons,actual_length]
    exact ⟨trivial,trivial,z,by omega,by omega⟩

theorem step (h : s.Fit l) : (s.lift l).step = s.core.sum+1 := by
  simp [Form.step,(representation h).2.1]

theorem start (h : s.Fit l) :
    (s.lift l).start = (s.actual l).sum+(l.sum+1)+l.sum := by
  rw [Form.start,(representation h).1,List.sum_append,List.sum_cons]
  omega

theorem encode {r : Form} (h : r.Fits) : ∃ (l : List ℕ) (s : Script), s.Fit l ∧ s.lift l = r := by
  induction r with
  | beginAt l => exact ⟨l,empty,trivial,rfl⟩
  | add i r ih =>
    obtain ⟨u,p,b⟩ := h
    obtain ⟨l,s,v,rfl⟩ := ih u
    rw [(representation v).1,List.length_append,actual_length,List.length_cons] at b
    by_cases e : i ≤ s.height
    · exact ⟨l,stop i s,⟨v,p,e⟩,rfl⟩
    refine ⟨l,reach (i-(s.height+1)) s,⟨v,by omega⟩,?_⟩
    rw [lift,show s.height+1+(i-(s.height+1)) = i by omega]

end Script
end Gaps
