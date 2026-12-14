import Prism

/-!
# A violation gives a forward or backward projection

Place the even coordinate last by a cyclic permutation. In this
frame the forward projection succeeds unless the third coordinate
lies strictly between the first two, in a prescribed order.
-/

namespace Multiplicity

open TriCount

def align (e : ℕ) (t : V) : V :=
  if e=0 then t else if e=1 then ⟨t.y,t.z,t.x⟩ else ⟨t.z,t.x,t.y⟩

def frame (t : V) := align (color t) t

def Out (t : V) := (frame t).x ≤ (frame t).z ∨ (frame t).z ≤ (frame t).y

variable {n : ℕ} {t u : V}

theorem rev_color (t : V) : color (rev t)=color t := by
  change (if (-t.z)%2=0 then 0 else if t.x%2=0 then 1 else 2)=color t
  rw [show (-t.z)%2=t.z%2 by omega]
  rfl

theorem inner (a : Point (radius n) t) (p : ¬Out t) (q : ¬Out (rev t)) :
    Cone (color t) t := by
  have c := (marked a (mod4 n)).1
  unfold Out frame at p q
  rw [rev_color] at q
  rcases (show color t=0 ∨ color t=1 ∨ color t=2 by omega) with e|e|e <;>
    rw [e] at p q ⊢ <;> norm_num [align,Cone,rev] at p q ⊢ <;> omega

theorem aligned_height (t : V) : height (frame t)=height t := by
  unfold height sum frame align
  split_ifs <;> simp only <;> omega

theorem transport (a : Point (radius n) t) : frame (rev (step t))=mirror (frame t) := by
  have i := (marked a (mod4 n)).1
  have j := (marked (step_point a) (mod4 n)).1
  have d := recover a
  rw [mirror,aligned_height,frame,rev_color,
    show rev (step t)=rotate (digit t) (mirror t) by rw [step,rev_twice],←d]
  rcases (show color t=0 ∨ color t=1 ∨ color t=2 by omega) with b|b|b <;>
    rcases (show color (step t)=0 ∨ color (step t)=1 ∨ color (step t)=2 by omega)
      with c|c|c <;> simp only [frame,b,c] <;> rfl

theorem out_next (a : Point (radius n) t) (p : Out t) : Out (rev (step t)) := by
  unfold Out at p ⊢
  rw [transport a]
  simp only [mirror]
  omega

theorem trapped (a : Point (radius n) t) (p : ¬Out t) (q : ¬Out (step t)) :
    Cone (color (step t)) (step t) :=
  inner (step_point a) q (fun h => p (by
    have r := out_next (rev_point (step_point a)) h
    rwa [inverse a,rev_twice] at r))

theorem safe_distance {k : ℕ} (a : Point (radius n) t)
    (p : ∀ i, i<k+1 → ¬Out (walk i t)) : Fits k (step t) := by
  intro i h
  rw [walk_step]
  apply trapped (walk_pt i a) (p i (by omega))
  have r := p (i+1) (by omega)
  rwa [walk,walk_step] at r

end Multiplicity
