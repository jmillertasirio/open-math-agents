import Foundation

/-!
# Gap lists for period sets

A list p :: L represents the periods 0, p and p+i for i in the
period set of L. The list includes the final jump to the length.
-/

namespace Gaps

open Finset

def cuts : List ℕ → Finset ℕ
  | [] => {0}
  | p::l => put p (cuts l)

def Legal : List ℕ → Prop
  | [] => True
  | p::l => Legal l ∧ Possible l.sum p (cuts l)

def Positive (l : List ℕ) := ∀ x∈l, 0<x

variable {x p q n : ℕ} {l k : List ℕ} {w : ℕ → Bool}

theorem zero_cut (l : List ℕ) : 0 ∈ cuts l := by
  cases l <;> simp [cuts,put]

theorem shift_in : x∈cuts (p::l) ↔ x=0 ∨ ∃ i∈cuts l, p+i=x := by
  simp [cuts,put]

theorem head_cut (p : ℕ) (l : List ℕ) : p∈cuts (p::l) :=
  shift_in.mpr (.inr ⟨0,zero_cut l,rfl⟩)

theorem head_le (e : x∈cuts (p::l)) (h : 0<x) : p≤x := by
  obtain ⟨i,_,t⟩ := (shift_in.mp e).resolve_left h.ne'
  omega

theorem bound (e : x∈cuts l) : x≤l.sum := by
  induction l generalizing x with
  | nil => simpa [cuts] using e
  | cons p l ih =>
    rw [List.sum_cons]
    rcases shift_in.mp e with rfl|⟨i,h,rfl⟩
    · omega
    exact Nat.add_le_add_left (ih h) _

theorem positive_cons : Positive (p::l) ↔ 0<p ∧ Positive l := by
  simp [Positive]

theorem positive (v : Legal l) : Positive l := by
  induction l with
  | nil => simp [Positive]
  | cons p l ih => exact positive_cons.mpr ⟨v.2.1,ih v.1⟩

theorem undo {s u : Finset ℕ} (h : 0<p) (a : put p s=put p u) : s=u := by
  ext i
  have e : p+i∈put p s ↔ p+i∈put p u := by rw [a]
  simpa [put,h.ne'] using e

theorem recover (a : Positive l) (b : Positive k) (e : cuts l=cuts k) : l=k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons q k =>
      have h := head_cut q k
      rw [←e,cuts,mem_singleton] at h
      exact False.elim ((positive_cons.mp b).1.ne' h)
  | cons p l ih =>
    obtain ⟨x,y⟩ := positive_cons.mp a
    cases k with
    | nil =>
      have h := head_cut p l
      rw [e,cuts,mem_singleton] at h
      exact False.elim (x.ne' h)
    | cons q k =>
      obtain ⟨r,s⟩ := positive_cons.mp b
      have u := head_cut p l
      have v := head_cut q k
      rw [e] at u
      rw [←e] at v
      obtain rfl := le_antisymm (head_le v r) (head_le u x)
      exact congrArg _ (ih y s (undo x e))

theorem empty (w : ℕ → Bool) : spec w 0=cuts [] := by
  ext i
  simp [mark,cuts,Shift]

theorem realize (v : Legal l) : ∃ w, spec w l.sum=cuts l := by
  induction l with
  | nil => exact ⟨fun _ => false,empty _⟩
  | cons p l ih =>
    obtain ⟨u,e⟩ := ih v.1
    have g := v.2
    rw [←e] at g
    obtain ⟨w,_,f⟩ := extend g
    rw [List.sum_cons,cuts,←e]
    exact ⟨w,f⟩

theorem least_of_cuts (h : 0<p) (v : spec w (p+l.sum)=cuts (p::l)) :
    First w (p+l.sum) p ∧ spec w l.sum=cuts l := by
  have c : p ∈ spec w (p+l.sum) := by rw [v]; exact head_cut _ _
  have f : First w (p+l.sum) p := by
    refine ⟨h,(mark.mp c).2,?_⟩
    intro d i j r
    have e : d∈spec w (p+l.sum) := mark.mpr ⟨by omega,r⟩
    rw [v] at e
    exact (not_le_of_gt j) (head_le e i)
  rw [cut f] at v
  exact ⟨f,undo h v⟩

theorem criterion (h : Positive l) : Legal l ↔ ∃ w, spec w l.sum=cuts l := by
  refine ⟨realize,?_⟩
  induction l with
  | nil => exact fun _ => True.intro
  | cons p l ih =>
    rintro ⟨w,v⟩
    obtain ⟨a,b⟩ := positive_cons.mp h
    obtain ⟨f,e⟩ := least_of_cuts a v
    refine ⟨ih b ⟨w,e⟩,?_⟩
    rw [←e]
    exact restriction f

theorem encode (w : ℕ → Bool) (n : ℕ) :
    ∃ l : List ℕ, Legal l ∧ l.sum=n ∧ cuts l=spec w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨[],True.intro,rfl,(empty w).symm⟩
    obtain ⟨p,d,q⟩ := least_exists w (by omega : 0<n)
    have a := q.1
    obtain ⟨l,e,s,u⟩ := ih (n-p) (by omega)
    have t : p+l.sum=n := by omega
    rw [←t] at q
    rw [←s] at u
    refine ⟨p::l,⟨e,?_⟩,t,?_⟩
    · rw [u];exact restriction q
    rw [←t,cut q,cuts,u]

/-- For an actual tail the test for proper divisors only needs its first gap. -/
theorem grow (h : Legal (q::l)) (a : 0<p) :
    Legal (p::q::l) ↔ (q::l).sum<p ∨ (p∈cuts (q::l) ∧ (p=q ∨ ¬q∣p)) := by
  have s := h.2.1
  rw [Legal,Possible,and_iff_right h,and_iff_right a]
  refine or_congr_right (and_congr_right fun e => ?_)
  constructor
  · intro b
    have g := head_le e a
    by_cases i : p=q
    · exact Or.inl i
    exact Or.inr (b q (head_cut q l) s (by omega))
  rintro b d t x y j
  obtain ⟨w,r⟩ := realize h
  have f := (least_of_cuts s r).1
  have u : 2*d≤p := by
    obtain ⟨b,e⟩ := j
    have c : 2≤b := by
      by_contra! g
      interval_cases b <;> simp_all
    have v := Nat.mul_le_mul_left d c
    omega
  have r' := bound e
  rw [←r] at t
  have k := (least_dvd f.1 f.2.1 f.2.2 (show 2*d≤q+l.sum by simpa using u.trans r')).mp (mark.mp t).2
  rcases b with rfl|z
  · have := Nat.le_of_dvd x k
    omega
  exact z (dvd_trans k j)

end Gaps
