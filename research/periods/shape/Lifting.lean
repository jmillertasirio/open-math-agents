import Script

/-!
# Which choices lift to legal gaps?

The projected list alone decides the legality of every stop.
On a reach a possible extra prohibition is equality to the previous
choice. The prohibition persists across copies of the first gap.
-/

namespace Gaps
namespace Script

variable {a b l : List ℕ} {i j p q : ℕ} {o : Option ℕ} {s : Script}

/-- One possible forbidden index for the next reach. -/
def ban : Script → Option ℕ
  | empty => none
  | stop i t => if i = 1 then ban t else none
  | reach j _ => some j

def Allowed : Script → Prop
  | empty => True
  | stop _ t => Allowed t
  | reach j t => Allowed t ∧ t.ban ≠ some j

def old (l : List ℕ) := (l.sum+1)::l

def Match (l : List ℕ) (o : Option ℕ) : List ℕ → List ℕ → Prop
  | [], [] => o = none
  | p::a, q::b =>
    (∀ i ≤ a.length, p ∣ part a i ↔ q ∣ part b i) ∧
    (∀ j ≤ l.length, p ∣ a.sum+(l.sum+1)+part l j ↔ o = some j)
  | _, _ => False

theorem old_ok (h : Legal l) : Legal (old l) :=
  ⟨h,Nat.succ_pos _,.inl (Nat.lt_succ_self _)⟩

theorem tail_ok (h : Legal (a++old l)) : Legal l := by
  induction a with
  | nil => exact h.1
  | cons p a ih => exact ih h.1

theorem before_pos (h : Legal (a++old l)) : Positive a := by
  intro x hx
  exact positive h x (List.mem_append_left _ hx)

theorem first_only (v : Positive (p::a)) (e : i ≤ (p::a).length) :
    part (p::a) i = p ↔ i = 1 := by
  have h := part_same v e (j:=1) (by simp)
  simpa [part] using h

theorem copying (v : Legal (p::a)) (u : 0 < i) (e : i ≤ (p::a).length) :
    Legal (part (p::a) i::p::a) ↔ i = 1 ∨ ¬p ∣ part (p::a) i := by
  rw [grow v (part_pos (positive v) u e)]
  simp only [not_lt.mpr (part_le _ _),false_or,part_mem,true_and,first_only (positive v) e]

theorem stop_test (h : Match l o a b) (len : a.length = b.length)
    (x : Legal (a++old l)) (y : Legal b) (u : 0 < i) (e : i ≤ a.length) :
    Legal (part a i::(a++old l)) ↔ Legal (part b i::b) := by
  cases a with
  | nil => simp at e; omega
  | cons p a =>
    cases b with
    | nil => simp at len
    | cons q b =>
      have v := part_before e (old l)
      have r := e.trans len.le
      have t : i ≤ ((p::a)++old l).length := by rw [List.length_append];omega
      erw [←v,copying x u t,copying y u r,v]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
      simp only [List.length_cons,Nat.succ_le_succ_iff] at e
      rw [part_succ,part_succ,Nat.dvd_add_right (dvd_refl p),
        Nat.dvd_add_right (dvd_refl q),h.1 j e]

theorem reach_test (h : Match l o a b) (len : a.length = b.length)
    (x : Legal (a++old l)) (e : j ≤ l.length) :
    Legal ((a.sum+(l.sum+1)+part l j)::(a++old l)) ↔ o ≠ some j := by
  cases a with
  | nil =>
    cases b with
    | cons q b => simp at len
    | nil =>
      rw [Match] at h
      have v := part_le l j
      have w := Nat.lt_succ_self l.sum
      simp only [List.nil_append,List.sum_nil,Nat.zero_add,old] at x ⊢
      rw [grow x (by omega),h]
      refine iff_of_true (.inr ⟨shift_in.mpr (.inr ⟨_,part_mem l j,rfl⟩),?_⟩) (by simp)
      rw [small_dvd (by omega) (by omega)]
      omega
  | cons p a =>
    cases b with
    | nil => simp at len
    | cons q b =>
      have z := part_reach (p::a) l (l.sum+1) j
      have u : (p::a).length+1+j ≤ ((p::a)++old l).length := by
        simp only [old,List.length_append,List.length_cons]
        omega
      erw [←z,copying x (by omega) u,z,List.sum_cons, Nat.add_assoc p,
        Nat.add_assoc p,Nat.dvd_add_right (dvd_refl p),h.2 j e]
      simp [Nat.add_assoc]
      intro w
      omega

theorem match_reach (v : Legal l) (u : j ≤ l.length) (len : a.length = b.length) :
    Positive a → Positive b → Match l (some j) ((a.sum+(l.sum+1)+part l j)::a) ((b.sum+1)::b) := by
  intro pa pb
  constructor
  · intro i e
    have h := part_le a i
    have k := part_le b i
    rw [small_dvd (by omega) (by omega),small_dvd (by omega) (by omega)]
    have eq : part a i = 0 ↔ part b i = 0 := by
      cases i with
      | zero => simp [part_zero]
      | succ i =>
        have x := part_pos pa (Nat.succ_pos i) e
        have y := part_pos pb (Nat.succ_pos i) (e.trans len.le)
        exact iff_of_false x.ne' y.ne'
    omega
  · intro i e
    have h := part_le l i
    rw [small_dvd (by omega) (by omega),Option.some.injEq]
    have q := part_same (positive v) u e
    omega

theorem match_first (h : Match l o (p::a) (q::b)) :
    Match l o (p::p::a) (q::q::b) := by
  constructor
  · intro i e
    cases i with
    | zero => simp [part_zero]
    | succ i =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at e
      rw [part_succ,part_succ,Nat.dvd_add_right (dvd_refl p),
        Nat.dvd_add_right (dvd_refl q),h.1 i e]
  · intro j e
    rw [List.sum_cons,Nat.add_assoc p,Nat.add_assoc p,Nat.dvd_add_right (dvd_refl p),h.2 j e]

theorem match_switch (len : a.length = b.length)
    (x : Legal (part a i::(a++old l))) (y : Legal (part b i::b))
    (u : 1 < i) (e : i ≤ a.length) :
    Match l none (part a i::a) (part b i::b) := by
  have pos := before_pos x.1
  have good := positive y.1
  have ub := e.trans len.le
  have m : (a++old l).sum < 2*part a i := by
    cases a with
    | nil => simp at e;omega
    | cons p t => exact larger x (mt (first_only pos e).mp (by omega))
  have n : b.sum < 2*part b i := by
    cases b with
    | nil => simp at ub;omega
    | cons q t => exact larger y (mt (first_only good ub).mp (by omega))
  simp only [old,List.sum_append,List.sum_cons] at m
  constructor
  · intro j f
    by_cases w : j = 0
    · simp [w,part_zero]
    have g := f.trans len.le
    have z := part_pos pos (show 0 < j by omega) f
    have r := part_pos good (show 0 < j by omega) g
    have d := part_le a j
    have a' := part_le b j
    rw [small_dvd (by omega) (by omega),small_dvd (by omega) (by omega),
      part_same pos e f,part_same good ub g]
    omega
  · intro j f
    have d := part_le a i
    have g := part_le l j
    rw [small_dvd (by omega) (by omega)]
    exact iff_of_false (by omega) (by simp)

theorem match_stop (h : Match l o a b) (len : a.length = b.length)
    (x : Legal (part a i::(a++old l))) (y : Legal (part b i::b))
    (u : 0 < i) (e : i ≤ a.length) :
    Match l (if i = 1 then o else none) (part a i::a) (part b i::b) := by
  split
  next w =>
    subst i
    cases a with
    | nil => simp at e
    | cons p a =>
      cases b with
      | nil => simp at len
      | cons q b => simpa [part] using match_first h
  next w => exact match_switch len x y (by omega) e

theorem criterion (v : Legal l) (f : s.Fit l) :
    (Legal (s.actual l++old l) ↔ Legal s.core ∧ s.Allowed) ∧
    (Legal (s.actual l++old l) → Match l s.ban (s.actual l) s.core) := by
  induction s with
  | empty => exact ⟨iff_of_true (old_ok v) ⟨trivial,trivial⟩,fun _ => rfl⟩
  | stop i s ih =>
    obtain ⟨c,d⟩ := ih f.1
    have len := (actual_length s l).trans (core_length s).symm
    have b : i ≤ (s.actual l).length := by rw [actual_length];exact f.2.2
    rw [actual_stop,core_stop,List.cons_append,Allowed,ban]
    by_cases r : Legal (s.actual l++old l)
    · have y := c.mp r
      have w := stop_test (d r) len r y.1 f.2.1 b
      exact ⟨w.trans (and_iff_left y.2).symm,
        fun t => match_stop (d r) len t (w.mp t) f.2.1 b⟩
    exact ⟨iff_of_false (fun u => r u.1) (fun u => r (c.mpr ⟨u.1.1,u.2⟩)),
      fun u => (r u.1).elim⟩
  | reach j s ih =>
    obtain ⟨c,d⟩ := ih f.1
    have len := (actual_length s l).trans (core_length s).symm
    rw [actual_reach,core_reach,List.cons_append,Allowed,ban]
    constructor
    · constructor
      · intro t
        have y := c.mp t.1
        exact ⟨old_ok y.1,y.2,(reach_test (d t.1) len t.1 f.2).mp t⟩
      rintro ⟨g,b,w⟩
      have x := c.mpr ⟨g.1,b⟩
      exact (reach_test (d x) len x f.2).mpr w
    intro t
    exact match_reach v f.2 len (before_pos t.1) (positive (c.mp t.1).1)

theorem accepted (f : s.Fit l) :
    (s.lift l).Accepted ↔ Legal l ∧ Legal s.core ∧ s.Allowed := by
  rw [Form.Accepted,and_iff_right (representation f).2.2,(representation f).1]
  exact ⟨fun h => ⟨tail_ok h,(criterion (tail_ok h) f).1.mp h⟩,
    fun h => (criterion h.1 f).1.mpr h.2⟩

end Script
end Gaps
