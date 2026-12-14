import Pairing

/-!
# Invariants of the two involutions

At a prime p dividing the norm, fix a root r of -35. On the conic the
three coordinates X+rY, X-rY, rZ are proportional to a², 8b², ab.
The two reflections act by linear changes of a and b and explicit
changes of the proportionality factor. The parity of Z and the first
coordinate modulo 7 record those changes up to a square.
-/

namespace Oct.Shift.Pairing

structure Code (p : ℕ) where
  prime : p.Prime
  two : (2:ZMod p) ≠ 0
  three : (3:ZMod p) ≠ 0
  r : ZMod p
  d : ZMod p
  one : 6*d=8*(1-r)
  other : d*(1+r)=48

variable {m p : ℕ} {t u : V}

def Code.tag (k : Code p) (c : ZMod p) (v : V) : Prop :=
  ∃ a b : ZMod p, c*(v.x+k.r*v.y)=a^2 ∧ c*(v.x-k.r*v.y)=8*b^2 ∧ c*k.r*v.z=a*b

theorem Code.nz (k : Code p) : k.d ≠ 0 := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  have e : (48:ZMod p)≠0 := by
    rw [show (48:ZMod p)=3*2^4 by ring]
    exact mul_ne_zero k.three (pow_ne_zero _ k.two)
  intro h
  exact e (by rw [←k.other,h,zero_mul])

theorem Code.remove (k : Code p) {c a : ZMod p} (ha : a≠0)
    (h : k.tag (a*(a*c)) t) : k.tag c t := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  obtain ⟨u,v,f,g,j⟩ := h
  refine ⟨u/a,v/a,?_,?_,?_⟩
  · field_simp
    linear_combination f
  · field_simp
    linear_combination g
  · field_simp
    linear_combination j

theorem Code.turn (k : Code p) {c : ZMod p} (pt : Point m t)
    (h : k.tag c t) : k.tag (3*c) (Pairing.turn t) := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  obtain ⟨a,b,f,g,j⟩ := h
  obtain ⟨x,y,z⟩ := turn_eq pt
  have e : (3:ZMod p)*(Pairing.turn t).y= -(t.y:ZMod p)+8*t.z := by
    simpa using congrArg (Int.castRingHom (ZMod p)) y
  have l : (3:ZMod p)*(Pairing.turn t).z=(t.y:ZMod p)+t.z := by
    simpa using congrArg (Int.castRingHom (ZMod p)) z
  refine ⟨a+4*b,(a-2*b)/2,?_,?_,?_⟩
  · rw [x]
    linear_combination f+2*g+8*j+c*k.r*e
  · rw [x]
    have e₂ := k.two
    field_simp
    linear_combination 4*(2*f+g-8*j-c*k.r*e)
  · have e₂ := k.two
    field_simp
    linear_combination f-g+2*j+2*c*k.r*l

theorem Code.reflect (k : Code p) {c : ZMod p} (b : Bad m) (pt : Point m t)
    (y : ¬3∣t.y) (h : k.tag c t) : k.tag (k.d*c) (step t) := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  have six : (6:ZMod p) ≠ 0 := by
    rw [show (6:ZMod p)=2*3 by ring]
    exact mul_ne_zero k.two k.three
  obtain ⟨a,w,f,g,j⟩ := h
  obtain ⟨x,v,z⟩ := step_eq b pt y
  have e : (6:ZMod p)*(step t).x=(t.x:ZMod p)-35*t.y := by
    simpa using congrArg (Int.castRingHom (ZMod p)) x
  have l : (6:ZMod p)*(step t).y= -((t.x:ZMod p)+t.y) := by
    simpa using congrArg (Int.castRingHom (ZMod p)) v
  have r : k.r^2= -35 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 k.two)
    linear_combination (1+k.r)*k.one-6*k.other
  have s : k.d*c*((step t).x+k.r*(step t).y)=(k.d*w)^2 := by
    apply mul_left_cancel₀ six
    linear_combination k.d*c*e + k.r*k.d*c*l - k.d*c*t.y*r +
      k.d*(1-k.r)*g - k.d*w^2*k.one
  have t₀ : k.d*c*((step t).x-k.r*(step t).y)=8*a^2 := by
    apply mul_left_cancel₀ six
    linear_combination k.d*c*e - k.r*k.d*c*l - k.d*c*t.y*r +
      k.d*(1+k.r)*f + a^2*k.other
  rcases z with q|q
  · exact ⟨k.d*w,a,s,t₀,by rw [q];linear_combination k.d*j⟩
  exact ⟨k.d*w,-a,s,by simpa using t₀,by rw [q,Int.cast_neg];linear_combination -k.d*j⟩

theorem Code.flip (k : Code p) {c : ZMod p} (h : k.tag c t) : k.tag c (Pairing.flip t) := by
  obtain ⟨a,b,f,g,j⟩ := h
  exact ⟨a,-b,f,by simpa [Pairing.flip] using g,by simpa [Pairing.flip] using j⟩

def Code.mark (k : Code p) (t v : V) : ZMod p :=
  if v.x%7=t.x%7 then 2*t.x else k.d*(2*t.x)

def Code.factor (k : Code p) (t v : V) : ZMod p :=
  if v.z%2=0 then k.mark t v else 3*k.mark t v

def Code.follows (k : Code p) (t v : V) := k.tag (k.factor t v) v

theorem Code.start (k : Code p) (z : t.z=0) (r : (t.x:ZMod p)=k.r*t.y) :
    k.follows t t := by
  unfold follows factor mark
  rw [z,if_pos rfl,if_pos (by decide : (0:ℤ)%2=0)]
  refine ⟨2*t.x,0,?_,?_,?_⟩
  · rw [←r];ring
  · rw [←r];ring
  · simp [z]

theorem Code.first (k : Code p) (pt : Point m u) (h : k.follows t u) :
    k.follows t (Pairing.turn u) := by
  obtain ⟨e,_,j⟩ := turn_eq pt
  have o := pt.odd
  have w : k.mark t (Pairing.turn u)=k.mark t u := by simp [mark,e]
  unfold follows factor at h ⊢
  rw [w]
  by_cases a : u.z%2=0
  · rw [if_neg (by omega : (Pairing.turn u).z%2≠0)]
    rw [if_pos a] at h
    exact k.turn pt h
  rw [if_pos (by omega : (Pairing.turn u).z%2=0)]
  rw [if_neg a] at h
  exact k.remove k.three (k.turn pt h)

def Signs (t v : V) := v.x%7=t.x%7 ∨ v.x%7=(-t.x)%7

theorem minus (b : Bad m) (pt : Point m t) : t.x%7≠(-t.x)%7 := by
  have j := b.unit.2.2
  have e := pt.value
  unfold norm at e
  intro h
  obtain ⟨x,c⟩ : 7∣t.x := by omega
  rw [c,show (7*x)^2=49*x^2 by ring] at e
  omega

theorem Code.next (k : Code p) (b : Bad m) (pt : Point m t) (pu : Point m u)
    (s : Signs t u) (h : k.follows t u) : k.follows t (step u) := by
  by_cases y : 3∣u.y
  · rw [step,if_pos y]
    have e : k.factor t (Pairing.flip u)=k.factor t u := by
      unfold factor mark
      rw [show (Pairing.flip u).z%2=u.z%2 by simp only [Pairing.flip]; omega]
      rfl
    unfold follows
    rw [e]
    exact k.flip h
  have a := seven b pu
  rw [if_neg y] at a
  have c := minus b pt
  have z := (step_eq b pu y).2.2
  have f : (step u).z%2=u.z%2 := by omega
  have g := k.reflect b pu y h
  unfold follows factor mark at g ⊢
  rw [f]
  rcases s with i|i
  · rw [if_pos i] at g
    rw [if_neg (by omega : (step u).x%7≠t.x%7)]
    by_cases j : u.z%2=0 <;> simpa only [j,if_true,if_false,mul_left_comm k.d 3] using g
  · rw [if_neg (by omega : u.x%7≠t.x%7)] at g
    rw [if_pos (by omega : (step u).x%7=t.x%7)]
    apply k.remove k.nz
    by_cases j : u.z%2=0 <;> simpa only [j,if_true,if_false,mul_left_comm k.d 3] using g

/-- A single companion point must satisfy all the local square tests
simultaneously. -/
def Linked (t v : V) : Prop :=
  v.x%5=t.x%5 ∧ Signs t v ∧
  ∀ (p : ℕ) (k : Code p), (t.x:ZMod p)=k.r*t.y → k.follows t v

theorem companion (b : Bad m) (pt : Point m t) (z : t.z=0) :
    ∃ v, Point m v ∧ v.z=0 ∧ Linked t v ∧ v≠t := by
  apply second (C:=Linked t) b pt z
  · exact ⟨rfl,Or.inl rfl,fun _ k r => k.start z r⟩
  · intro v pv h
    exact ⟨h.1,h.2.1,fun p k r => k.first pv (h.2.2 p k r)⟩
  intro v pv h
  refine ⟨(five b pv).trans h.1,?_,fun p k r => k.next b pt pv h.2.1 (h.2.2 p k r)⟩
  have a := seven b pv
  have e := h.2.1
  unfold Signs at *
  split at a <;> omega

end Oct.Shift.Pairing
