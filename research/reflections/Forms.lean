import Cones

/-!
# Pulling the inequalities back to the first point

At any stage the matrix takes the starting triple to a positive
multiple of the current one. All rows used by the checker are integral.
-/

namespace TriCount

def V.dot (r t : V) := r.x*t.x+r.y*t.y+r.z*t.z

def V.add (r t : V) : V := ⟨r.x+t.x,r.y+t.y,r.z+t.z⟩

def V.sub (r t : V) : V := ⟨r.x-t.x,r.y-t.y,r.z-t.z⟩

def V.scale (r : V) (p : ℤ) : V := ⟨r.x*p,r.y*p,r.z*p⟩

structure M where
  a : V
  b : V
  c : V

def eye : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

def M.act (A : M) (t : V) : V := ⟨A.a.dot t,A.b.dot t,A.c.dot t⟩

def M.turn (A : M) (i : ℕ) : M :=
  let s := ((A.a.add A.b).add A.c).scale 2
  let a := (A.a.scale 3).sub s
  let b := (A.b.scale 3).sub s
  let c := (A.c.scale 3).sub s
  if i=0 then ⟨a,b,c.scale (-1)⟩
  else if i=1 then ⟨c,a,b.scale (-1)⟩
  else ⟨b,c,a.scale (-1)⟩

def wall (e : ℕ) (A : M) :=
  if e=0 then [A.a.add A.c,A.a.sub A.c,(A.b.scale (-1)).add A.c,(A.b.scale (-1)).sub A.c]
  else if e=1 then [A.b.sub A.a,A.a.add A.c,A.a.sub A.c]
  else [A.b.sub A.a,(A.b.scale (-1)).add A.c,(A.b.scale (-1)).sub A.c]

def Picture (A : M) (t v : V) := ∃ c : ℤ, 0<c ∧ A.act t=v.scale c

def Light (L : List V) (t : V) := ∀ r ∈ L, 0<r.dot t

theorem dot_add (r s t : V) : (r.add s).dot t=r.dot t+s.dot t := by
  simp only [V.add,V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t=r.dot t-s.dot t := by
  simp only [V.sub,V.dot]; ring

theorem dot_scale (r t : V) (c : ℤ) : (r.scale c).dot t=c*r.dot t := by
  simp only [V.scale,V.dot]; ring

variable {t v : V} {A : M} {N e : ℕ} {L : List V}

theorem start (t : V) : Picture eye t t :=
  ⟨1,by decide,by simp [eye,V.dot,M.act,V.scale]⟩

theorem follow (a : Point N v) (p : Picture A t v) :
    Picture (A.turn (digit v)) t (step v) := by
  obtain ⟨c,h,k⟩ := p
  have q : c*v.x+c*v.y+c*v.z=3*c*height v := by
    have w := height_eq a
    unfold sum at w
    linear_combination c*w
  simp only [M.act,V.scale,V.mk.injEq] at k
  refine ⟨3*c,by positivity,?_⟩
  unfold step
  rcases digit_cases v with i|i|i <;> rw [i] <;> apply V.ext <;>
    norm_num [M.act,M.turn,rev,rotate,mirror,dot_scale,dot_add,dot_sub,k.1,k.2.1,k.2.2] <;>
    simp only [V.scale] <;> linarith only [q]

theorem append_light (l : Light L t) (f : Cone e v) (p : Picture A t v) :
    Light (wall e A ++ L) t := by
  obtain ⟨c,h,k⟩ := p
  simp only [M.act,V.scale,V.mk.injEq] at k
  intro r i
  rcases List.mem_append.mp i with j|j
  · unfold wall at j
    unfold Cone at f
    split_ifs at f j <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j <;>
      rcases j with rfl|rfl|rfl|rfl <;>
      simp only [dot_add,dot_sub,dot_scale,k.1,k.2.1,k.2.2] <;> nlinarith
  exact l r j

end TriCount
