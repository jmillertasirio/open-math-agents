import Forms
import Marks

/-!
# Short forbidden strings

A leaf contains a positive linear dependence between the strict
inequalities already encountered. Each natural number specifies
a position by its low byte and a positive weight in the remaining bits.
No proof of completeness of the search is required.
-/

namespace TriCount

def zero : V := ⟨0,0,0⟩

def mix (L : List V) : List ℕ → V
  | [] => zero
  | i::s => ((L.getD (i%256) zero).scale ((i/256:ℕ)+1:ℤ)).add (mix L s)

def blocks (L : List V) (s : List ℕ) :=
  !s.isEmpty && s.all (fun i => decide (i%256<L.length)) && decide (mix L s=zero)

theorem mix_positive {L : List V} {t : V} (g : Light L t)
    {s : List ℕ} (f : ∀ i ∈ s, i%256<L.length) (a : s≠[]) : 0<(mix L s).dot t := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    have h := f i (by simp)
    have p : 0<(L.getD (i%256) zero).dot t := by
      apply g
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
      exact List.getElem_mem h
    rw [mix,dot_add,dot_scale]
    have k : 0<((i/256:ℕ)+1:ℤ)*(L.getD (i%256) zero).dot t :=
      mul_pos (by positivity) p
    by_cases e : s=[]
    · simpa [e,mix,zero,V.dot] using k
    exact add_pos k (ih (fun _ j => f _ (List.mem_cons_of_mem _ j)) e)

theorem refute {L : List V} {t : V} {s : List ℕ}
    (g : Light L t) (a : blocks L s=true) : False := by
  simp only [blocks,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq] at a
  have v := mix_positive g a.1.2 (by intro r;have := a.1.1;simp [r] at this)
  rw [a.2] at v
  simp [zero,V.dot] at v

inductive Exclusions where
  | o
  | f (weights : List ℕ)
  | b (x y z : Exclusions)

open Exclusions

def reject : Exclusions → List ℕ → Bool
  | o, _ => false
  | f _, _ => true
  | b _ _ _, [] => false
  | b x y z, i::w => if i=0 then reject x w else if i=1 then reject y w else reject z w

def check : Exclusions → ℕ → M → List V → Bool
  | o, _, _, _ => true
  | f s, e, A, L => blocks (wall e A ++ L) s
  | b x y z, e, A, L =>
    let S := wall e A ++ L
    check x 0 (A.turn (diff e 0)) S &&
    check y 1 (A.turn (diff e 1)) S &&
    check z 2 (A.turn (diff e 2)) S

def valid : Exclusions → Bool
  | b x y z => check x 0 eye [] && check y 1 eye [] && check z 2 eye []
  | _ => false

variable {n : ℕ} {t v : V} {A : M} {L : List V} {T : Exclusions}

theorem transfer (g : Gap n) (a : Point (radius n) v)
    (p : Picture A t v) (l : Light L t)
    (c : check T (color v) A L=true) (k : ℕ) :
    reject T (marks k (step v))=false := by
  induction T generalizing A L v k with
  | o => simp [reject]
  | f s =>
    have r := append_light l (confined g a (marked a (mod4 n)).2) p
    exact (refute r c).elim
  | b x y z ix iy iz =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have r := append_light l (confined g a (marked a (mod4 n)).2) p
      have w := follow a p
      simp only [check,Bool.and_eq_true] at c
      rw [marks,reject]
      rw [←recover a] at w
      have lo := (marked (step_point a) (mod4 n)).1
      split
      · rename_i i
        apply ix (step_point a) w r
        rw [i]
        exact c.1.1
      split
      · rename_i i
        apply iy (step_point a) w r
        rw [i]
        exact c.1.2
      apply iz (step_point a) w r
      rw [show color (step v)=2 by omega]
      exact c.2

theorem survives (h : valid T=true) (g : Gap n) (a : Point (radius n) t) (k : ℕ) :
    reject T (marks k t)=false := by
  cases T with
  | o | f => simp [valid] at h
  | b x y z =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have lo := (marked a (mod4 n)).1
      have l : Light [] t := by simp [Light]
      simp only [valid,Bool.and_eq_true] at h
      rw [marks,reject]
      split
      · apply transfer g a (start t) l
        rw [show color t=0 by assumption]
        exact h.1.1
      split
      · apply transfer g a (start t) l
        rw [show color t=1 by assumption]
        exact h.1.2
      apply transfer g a (start t) l
      rw [show color t=2 by omega]
      exact h.2

end TriCount
