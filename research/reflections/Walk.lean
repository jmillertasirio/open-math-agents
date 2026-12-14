import OMAReductions.R_OeisA240088_conjecture_R3

/-!
# The directed three-square walk

At each point of the sphere there are two reflections with denominator
three. Put the residues in the order 1, -1, 0 and use the normal (1,1,1).
The reverse direction has normal (1,1,-1). After each reflection a cyclic
permutation and a sign on the last coordinate restore the convention.
-/

namespace TriCount

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

theorem V.ext {t u : V} (a : t.x=u.x) (b : t.y=u.y) (c : t.z=u.z) : t=u := by
  cases t
  cases u
  simp_all

def Q (t : V) := t.x^2+t.y^2+t.z^2

structure Point (N : ℕ) (t : V) : Prop where
  norm : Q t=N
  a : t.x%3=1
  b : t.y%3=2
  c : t.z%3=0

def sum (t : V) := t.x+t.y+t.z

def height (t : V) := sum t/3

def digit (t : V) := (height t%3).toNat

def rev (t : V) : V := ⟨t.x,t.y,-t.z⟩

def rotate (i : ℕ) (t : V) : V :=
  if i=0 then t else if i=1 then ⟨t.z,t.x,t.y⟩ else ⟨t.y,t.z,t.x⟩

def mirror (t : V) : V :=
  ⟨t.x-2*height t,t.y-2*height t,t.z-2*height t⟩

def step (t : V) := rev (rotate (digit t) (mirror t))

/-- Location of the even coordinate, ordered cyclically as z, x, y. -/
def Mark (e : ℕ) (t : V) : Prop :=
  if e=0 then t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=0
  else if e=1 then t.x%2=0 ∧ t.y%2=1 ∧ t.z%2=1
  else t.x%2=1 ∧ t.y%2=0 ∧ t.z%2=1

def color (t : V) : ℕ := if t.z%2=0 then 0 else if t.x%2=0 then 1 else 2

def after (e i : ℕ) : ℕ := (e+i)%3

variable {t u : V} {N e i : ℕ}

theorem height_eq (a : Point N t) : sum t=3*height t := by
  have := a.a
  have := a.b
  have := a.c
  unfold height sum
  omega

theorem digit_lt (t : V) : digit t<3 := by unfold digit; omega

theorem digit_cases (t : V) : digit t=0 ∨ digit t=1 ∨ digit t=2 := by
  have := digit_lt t
  omega

theorem rev_twice (t : V) : rev (rev t)=t := by simp [rev]

theorem rev_point (a : Point N t) : Point N (rev t) := by
  refine ⟨by simpa [Q,rev] using a.norm,a.a,a.b,?_⟩
  have := a.c
  simp only [rev]
  omega

theorem step_point (a : Point N t) : Point N (step t) := by
  have p : Q (mirror t)=N := by
    have q := height_eq a
    unfold sum at q
    simp only [Q,mirror]
    have w := a.norm
    unfold Q at w
    linear_combination w-4*height t*q
  apply rev_point
  have h := a.a
  have j := a.b
  have k := a.c
  rcases digit_cases t with d|d|d <;> rw [d] <;>
    unfold digit at d <;> constructor
  all_goals norm_num [rotate,mirror,Q] at p ⊢
  all_goals first | linarith only [p] | omega

theorem reverse_height (a : Point N t) : height (rev (step t))= -height t := by
  have s := height_eq a
  rw [step,rev_twice]
  unfold sum at s
  rcases digit_cases t with d|d|d <;> rw [d] <;>
    norm_num [height,sum,rotate,mirror] at s ⊢ <;> omega

theorem inverse (a : Point N t) : step (rev (step t))=rev t := by
  have k := reverse_height a
  have w : digit (rev (step t))=(3-digit t)%3 := by
    rw [digit,k,digit]
    omega
  rw [step,w,mirror,k,step,rev_twice]
  rcases digit_cases t with d|d|d <;> rw [d] <;> apply V.ext <;>
    norm_num [rev,rotate,mirror]

theorem injective (a : Point N t) (b : Point N u) (h : step t=step u) : t=u := by
  have w := inverse a
  rw [h,inverse b] at w
  exact (rev_twice t).symm.trans ((congrArg rev w.symm).trans (rev_twice u))

theorem square4 (x : ℤ) : x^2%4=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with k|k|k|k <;>
    rw [k] <;> omega

theorem marked (a : Point N t) (w : N%4=2) : color t<3 ∧ Mark (color t) t := by
  have h := a.norm
  unfold Q at h
  have i := square4 t.x
  have j := square4 t.y
  have k := square4 t.z
  have cases₂ (x : ℤ) : x%2=0 ∨ x%2=1 := by omega
  rcases cases₂ t.x with a|a <;> rcases cases₂ t.y with b|b <;> rcases cases₂ t.z with c|c <;>
    first | exact False.elim (by omega) | norm_num [color,Mark,a,b,c]

theorem next_mark (h : e<3) (w : Mark e t) : Mark (after e (digit t)) (step t) := by
  rw [step]
  interval_cases e <;> rcases digit_cases t with a|a|a <;> rw [a] <;>
    norm_num [Mark,after,rev,rotate,mirror] at w ⊢ <;> omega

end TriCount
