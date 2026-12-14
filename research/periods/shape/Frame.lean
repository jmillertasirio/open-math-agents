import Twin

/-!
# Arithmetic progressions of period sets

Stop at the first free gap when reading from the front. Increasing
that gap and replaying the preceding copying instructions changes
the total length by a constant positive step.
-/

namespace Gaps

inductive Form where
  | beginAt (l : List ℕ)
  | add (j : ℕ) (s : Form)
  deriving DecidableEq

namespace Form

def eval : Form → ℕ → List ℕ
  | beginAt l,x => (l.sum+1+x)::l
  | add j t,x => part (eval t x) j::eval t x

def slopes : Form → List ℕ
  | beginAt l => 1::List.replicate l.length 0
  | add j t => part (slopes t) j::slopes t

def step (s : Form) := s.slopes.sum

def start (s : Form) := (s.eval 0).sum

def Fits : Form → Prop
  | beginAt _ => True
  | add j t => Fits t ∧ 0< j ∧ j≤ (t.eval 0).length

def Accepted (s : Form) := s.Fits ∧ Legal (s.eval 0)

variable {s t : Form} {x y i j : ℕ} {l k : List ℕ}

theorem len (s : Form) (x : ℕ) : (s.eval x).length=s.slopes.length := by
  induction s with
  | beginAt l => simp [eval,slopes]
  | add j s ih => simp [eval,slopes,ih]

theorem nonempty (s : Form) (x : ℕ) : s.eval x≠[] := by
  cases s <;> simp [eval]

theorem width (s : Form) : 0< s.step := by
  induction s with
  | beginAt l => simp [step,slopes]
  | add j t ih =>
    unfold step at ih ⊢
    rw [slopes,List.sum_cons]
    omega

theorem affine_part (s : Form) (x j : ℕ) :
    part (s.eval x) j=part (s.eval 0) j+part s.slopes j*x := by
  induction s generalizing j with
  | beginAt l =>
    cases j with
    | zero => simp [part]
    | succ j =>
      simp [eval,slopes,part,List.take_replicate]
      omega
  | add i s ih =>
    cases j with
    | zero => simp [part]
    | succ j =>
      simp only [eval,slopes,part_succ,ih i,ih j]
      ring

theorem affine (s : Form) (x : ℕ) :
    (s.eval x).sum=s.start+s.step*x := by
  have e := affine_part s x s.slopes.length
  unfold part at e
  rwa [List.take_of_length_le (len s x).le,List.take_of_length_le (len s 0).le,
    List.take_length] at e

theorem identical (v : Legal l) : Twin l l := by
  induction l with
  | nil => exact Twin.nil
  | cons p l ih =>
    have e := ih v.1
    rcases v.2.2 with a|a
    · exact Twin.fresh e a a
    obtain ⟨i,h,g⟩ := mem_part a.1
    have z : 0< i := by
      have := v.2.1
      by_contra! t
      rw [show i=0 by omega,part_zero] at g
      omega
    rw [←g]
    exact Twin.copy e z h

theorem sync (h : s.Fits) (v : Legal (s.eval x)) (y : ℕ) :
    Twin (s.eval x) (s.eval y) := by
  induction s with
  | beginAt l =>
    rw [eval] at v
    exact Twin.fresh (identical v.1) (by omega) (by omega)
  | add i s ih =>
    obtain ⟨b,d,a⟩ := h
    rw [eval] at v
    have q := ih b v.1
    rw [len] at a
    rw [eval,eval]
    exact Twin.copy q d (by rw [len];exact a)

theorem valid (a : s.Accepted) (x : ℕ) : Legal (s.eval x) :=
  (sync a.1 a.2 x).legal.mp a.2

theorem accept (h : s.Fits) (v : Legal (s.eval x)) : s.Accepted :=
  ⟨h,(sync h v 0).legal.mp v⟩

theorem extract (v : Legal l) (h : l≠[]) :
    ∃ s : Form, ∃ x : ℕ, s.Accepted ∧ s.eval x=l := by
  induction l with
  | nil => exact (h rfl).elim
  | cons p l ih =>
    have a := v.2.1
    rcases v.2.2 with b|⟨c,_⟩
    · have e : (beginAt l).eval (p-(l.sum+1))=p::l := by
        rw [eval,show l.sum+1+(p-(l.sum+1))=p by omega]
      exact ⟨_,_,accept (s:=beginAt l) (x:=p-(l.sum+1)) True.intro (by rwa [e]),e⟩
    have ne : l≠[] := by
      rintro rfl
      simp [cuts] at c
      omega
    obtain ⟨s,x,u,rfl⟩ := ih v.1 ne
    obtain ⟨i,f,e⟩ := mem_part c
    have d : 0< i := by
      by_contra! z
      rw [show i=0 by omega,part_zero] at e
      omega
    have j : (add i s).eval x=p::s.eval x := by rw [eval,e]
    have t : (add i s).Fits := ⟨u.1,d,by rwa [len,←len s x]⟩
    exact ⟨_,_,accept (x:=x) t (by rwa [j]),j⟩

theorem tail (a : (add i s).Accepted) : s.Accepted :=
  ⟨a.1.1,a.2.1⟩

theorem unique (a : s.Accepted) (b : t.Accepted) (e : s.eval x=t.eval y) :
    s=t ∧ x=y := by
  induction s generalizing t with
  | beginAt l =>
    cases t with
    | beginAt k =>
      simp only [eval,List.cons.injEq] at e
      obtain ⟨w,rfl⟩ := e
      exact ⟨rfl,by omega⟩
    | add j t =>
      simp only [eval,List.cons.injEq] at e
      obtain ⟨w,rfl⟩ := e
      have := part_le (t.eval y) j
      omega
  | add i s ih =>
    cases t with
    | beginAt k =>
      simp only [eval,List.cons.injEq] at e
      obtain ⟨w,rfl⟩ := e
      have := part_le (s.eval x) i
      omega
    | add j t =>
      simp only [eval,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih (tail a) (tail b) e.2
      have r : i≤ (s.eval x).length := by rw [len,←len s 0]; exact a.1.2.2
      have u : j≤ (s.eval x).length := by rw [len,←len s 0]; exact b.1.2.2
      have f := (part_same (positive (valid (tail a) x)) r u).mp e.1
      exact ⟨by rw [f],rfl⟩

end Form

end Gaps
