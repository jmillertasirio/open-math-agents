import Arrows
import Reps

/-!
# Projecting an outgoing point

When the natural representation is fixed, the sign of the odd
coordinate Y is fixed modulo four. There are two possibilities
for the sign of the square coordinate and two cyclic orderings.
-/

namespace Multiplicity

open TriCount

def swap (v : V) : V := ⟨-v.y,-v.x,-v.z⟩

def label (t : V) := decide ((frame t).x ≤ (frame t).z)

def source (t : V) := if label t then frame t else swap (frame t)

structure Ordered (n : ℕ) (v : V) : Prop where
  value : Q v=radius n
  first : v.x%2=1
  second : v.y%2=1
  third : v.z%2=0
  residue : (v.x-v.z)%3=1
  total : (v.x+v.y+v.z)%3=0
  good : v.x≤v.z

variable {n : ℕ} {t u : V}

theorem ordered_source (a : Point (radius n) t) (o : Out t) : Ordered n (source t) := by
  obtain ⟨i,j⟩ := marked a (mod4 n)
  have x := a.a
  have y := a.b
  have z := a.c
  have q := a.norm
  unfold Q at q
  unfold Out frame at o
  unfold source label frame
  rcases (show color t=0 ∨ color t=1 ∨ color t=2 by omega) with e|e|e <;>
    rw [e] at o j ⊢ <;> norm_num [align,Mark] at j o ⊢ <;> split <;> constructor
  all_goals try simp only [Q,swap,neg_sq]
  all_goals omega

theorem frame_inj (a : Point (radius n) t) (b : Point (radius n) u)
    (p : frame t=frame u) : t=u := by
  have x := a.a
  have y := a.b
  have z := a.c
  have w := b.a
  have i := (marked a (mod4 n)).1
  have j := (marked b (mod4 n)).1
  have h := congrArg V.x p
  have g := congrArg V.y p
  have f := congrArg V.z p
  rcases (show color t=0 ∨ color t=1 ∨ color t=2 by omega) with q|q|q <;>
    rcases (show color u=0 ∨ color u=1 ∨ color u=2 by omega) with r|r|r <;>
    norm_num [frame,align,q,r] at h g f <;> apply V.ext <;> omega

theorem source_inj (a : Point (radius n) t) (b : Point (radius n) u)
    (e : label t=label u) (p : source t=source u) : t=u := by
  unfold source at p
  rw [e] at p
  apply frame_inj a b
  split at p
  · exact p
  simp only [swap,V.mk.injEq,neg_inj] at p
  exact V.ext p.2.1 p.1 p.2.2

def X (v : V) := v.z-v.x
def Y (v : V) := (v.x+v.z-2*v.y)/3
def Z (v : V) := (v.x+v.y+v.z)/6

def project (v : V) : Solution :=
  ((Y v).natAbs/2,(Z v).natAbs,((X v+1)/6).toNat)

theorem projection {v : V} (h : Ordered n v) :
    X v ^ 2 + 3*Y v ^ 2 + 24*Z v ^ 2=24*(n:ℤ)+4 := by
  have a := h.first
  have b := h.second
  have c := h.third
  have d := h.total
  have s : v.x+v.y+v.z=6*Z v := by unfold Z;omega
  have r : v.x+v.z-2*v.y=3*Y v := by unfold Y;omega
  have q : v.x^2+v.y^2+v.z^2=12*(n:ℤ)+2 := by
    have g := h.value
    unfold Q radius at g
    omega
  unfold X
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination 6*q - (v.x+v.z-2*v.y+3*Y v)*r - 2*(v.x+v.y+v.z+6*Z v)*s

theorem restrictions {v : V} (h : Ordered n v) :
    0≤X v ∧ X v%6=5 ∧ Y v%2=1 ∧ (X v+Y v)%4=0 ∧
      3*Y v=v.x+v.z-2*v.y ∧ 6*Z v=v.x+v.y+v.z := by
  have a := h.first
  have b := h.second
  have c := h.third
  have d := h.total
  have e := h.residue
  have f := h.good
  unfold X Y Z
  omega

end Multiplicity
