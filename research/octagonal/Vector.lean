import Mathlib

/-! Basic identities for integral vectors, matrices, and projective directions. -/

namespace Oct.Shift

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

def V.zero : V := ⟨0,0,0⟩

def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩

def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_id (t : V) : ident.ev t = t := by
  apply V.ext <;> simp [ident, M.ev, V.dot]

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t = r.dot t - s.dot t := by
  simp only [V.sub, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

def m (n : ℕ) : ℤ := n

theorem sq3 (x : ℤ) : x^2%3=0 ∧ 3 ∣ x ∨ x^2%3=1 ∧ ¬3 ∣ x := by
  have lo : 0 ≤ x%3 := by omega
  have hi : x%3 < 3 := by omega
  rw [sq,Int.mul_emod]
  interval_cases h : (x%3) <;> omega

def V.divides (t : V) (d : ℤ) := d ∣ t.x ∧ d ∣ t.y ∧ d ∣ t.z

def V.vanish (t : V) (d : ℤ) : Bool :=
  decide (t.x%d=0) && decide (t.y%d=0) && decide (t.z%d=0)

theorem vanish_iff {t : V} {d : ℤ} : t.vanish d = true ↔ t.divides d := by
  simp only [V.vanish,V.divides,Int.dvd_iff_emod_eq_zero,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem V.divides.out {t : V} {d : ℤ} (h : t.divides d) :
    ∃ v : V, t=v.scale d := by
  obtain ⟨⟨a,r⟩,⟨b,s⟩,⟨c,u⟩⟩ := h
  exact ⟨⟨a,b,c⟩,V.ext (r.trans (mul_comm _ _)) (s.trans (mul_comm _ _)) (u.trans (mul_comm _ _))⟩

theorem div_scale (t : V) (k : ℤ) : (t.scale k).divides k :=
  ⟨dvd_mul_left _ _,dvd_mul_left _ _,dvd_mul_left _ _⟩

theorem div_add {a b : V} {d : ℤ} (ha : a.divides d) (hb : b.divides d) :
    (a.add b).divides d :=
  ⟨dvd_add ha.1 hb.1,dvd_add ha.2.1 hb.2.1,dvd_add ha.2.2 hb.2.2⟩

theorem div_mul {t : V} {d : ℤ} (h : t.divides d) (a : ℤ) :
    (t.scale a).divides d :=
  ⟨dvd_mul_of_dvd_left h.1 _,dvd_mul_of_dvd_left h.2.1 _,dvd_mul_of_dvd_left h.2.2 _⟩

theorem div_cancel {t : V} {d a : ℤ} (ha : IsCoprime a d)
    (h : (t.scale a).divides d) : t.divides d :=
  ⟨ha.symm.dvd_of_dvd_mul_right h.1,ha.symm.dvd_of_dvd_mul_right h.2.1,
   ha.symm.dvd_of_dvd_mul_right h.2.2⟩

theorem div_drop {t : V} {e d : ℤ} (ed : e ∣ d) (h : t.divides d) : t.divides e :=
  ⟨ed.trans h.1,ed.trans h.2.1,ed.trans h.2.2⟩

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.dot,V.scale] <;> ring

theorem right_add (A : M) (x y : V) : A.ev (x.add y) = (A.ev x).add (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.dot,V.add] <;> ring

def Ray (q : ℤ) (t s : V) :=
  ∃ a, IsCoprime a q ∧ ∃ r : V, s=(t.scale a).add (r.scale q)

def V.red (t : V) (q : ℤ) : V := ⟨t.x%q,t.y%q,t.z%q⟩

theorem Ray.red {q a : ℤ} (t : V) (h : IsCoprime a q) :
    Ray q t ((t.scale a).red q) := by
  refine ⟨a,h,⟨-(t.x*a/q),-(t.y*a/q),-(t.z*a/q)⟩,?_⟩
  apply V.ext <;> simp only [V.red,V.scale,V.add,Int.emod_def] <;> ring

theorem Ray.div {q : ℤ} {t s : V} {B : M} (h : Ray q t s)
    (g : (B.ev s).divides q) : (B.ev t).divides q := by
  obtain ⟨a,ha,r,rfl⟩ := h
  rw [right_add,right_scale,right_scale] at g
  apply div_cancel ha
  have e := div_scale (B.ev r) q
  exact ⟨(dvd_add_left e.1).mp g.1,(dvd_add_left e.2.1).mp g.2.1,
    (dvd_add_left e.2.2).mp g.2.2⟩

theorem inverse {x q : ℤ} (h : IsCoprime x q) (l : 1 < q) :
    ∃ a, IsCoprime a q ∧ x*a%q=1 := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,⟨x,b,by rwa [mul_comm x]⟩,?_⟩
  have eq : x*a ≡ 1 [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨b,by linarith⟩
  exact Eq.trans eq (Int.emod_eq_of_lt (by decide) l)

def Hit (p n : ℕ) : Prop :=
  ¬ (p:ℤ) ∣ m n ∧ ∃ b : ℤ, (p:ℤ) ∣ b^2+2*m n

theorem Ray.drop {q e : ℤ} {t s : V} (h : Ray q t s) (d : e ∣ q) :
    Ray e t s := by
  obtain ⟨u,⟨x,y,z⟩,r,rfl⟩ := h
  obtain ⟨w,rfl⟩ := d
  refine ⟨u,⟨x,y*w,by linear_combination z⟩,r.scale w,?_⟩
  apply V.ext <;> simp only [V.add,V.scale] <;> ring

theorem Ray.cross {q : ℤ} {t x y s : V} {d : ℤ} {B : M}
    (h : Ray q t s) (l : Ray q x y) (e : B.ev t=x.scale d) :
    ((B.ev s).cross y).divides q := by
  obtain ⟨a,_,u,rfl⟩ := h
  obtain ⟨b,_,v,rfl⟩ := l
  rw [right_add,right_scale,right_scale,e]
  have f (r : V) : ((((x.scale d).scale a).add (r.scale q)).cross
      ((x.scale b).add (v.scale q))).divides q := by
    let z := (((x.scale d).scale a).cross v).add (r.cross ((x.scale b).add (v.scale q)))
    convert div_scale z q using 1
    apply V.ext <;> simp only [z,V.scale,V.add,V.cross] <;> ring
  exact f _

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Oct.Shift
