import Diagonal

/-!
# The norm form for two heptagonal terms and one hexagonal term

A negative sign is prescribed for at least one of the first two
coordinates and for the third, with the shifts in `Goal` allowing 0
as a polygonal index. The first two coordinates are interchangeable.
-/

namespace Coupled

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
def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

def pair (u v : V) : ℤ := u.x*v.x + u.y*v.y + 5*u.z*v.z

def Q (u : V) : ℤ := pair u u

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

def Indep (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1


theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_sub (A B : M) (t : V) : (A.sub B).ev t = (A.ev t).sub (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.sub, V.sub, V.dot] <;> ring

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


theorem expand (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2 * (pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q, pair, M.ev, V.dot, M.c₁, M.c₂, M.c₃]
  ring

def M.adj (A : M) : M :=
  ⟨A.c₂.cross A.c₃, A.c₃.cross A.c₁, A.c₁.cross A.c₂⟩

theorem adjugate (A : M) (t : V) : A.adj.ev (A.ev t) = t.scale A.det := by
  apply V.ext <;> simp only [V.scale, M.det, M.adj, M.ev, V.dot, V.cross, M.c₁, M.c₂, M.c₃] <;> ring



def m (n : ℕ) : ℤ := 40*n+23

structure Point (n : ℕ) (t : V) : Prop where
  norm : Q t = m n
  prim : Indep t
  first : t.x%10=3
  second : t.y%10=3
  last : t.z%4=1

def Goal (n : ℕ) := ∃ t, Point n t ∧ t.z ≤ 1 ∧ (t.x ≤ 3 ∨ t.y ≤ 3)

def Failure (n : ℕ) : Prop := ∀ t, Point n t → 1 < t.z ∨ (3 < t.x ∧ 3 < t.y)

theorem failure {n : ℕ} (f : ¬ Goal n) : Failure n := by
  intro t pt
  by_contra e
  exact f ⟨t,pt,by omega,by omega⟩

theorem Qeq (t : V) : Q t = t.x^2+t.y^2+5*t.z^2 := by
  simp only [Q,pair]
  ring

theorem Qscale (t : V) (k : ℤ) : Q (t.scale k) = k^2*Q t := by
  simp only [Q,pair,V.scale]
  ring

def swap (t : V) : V := ⟨t.y,t.x,t.z⟩

theorem Point.swap {n : ℕ} {t : V} (p : Point n t) : Point n (Coupled.swap t) := by
  refine ⟨?_,fun b x y z => p.prim b y x z,p.second,p.first,p.last⟩
  rw [← p.norm,Qeq,Qeq]
  simp only [Coupled.swap]
  ring

theorem start (n : ℕ) : ∃ t, Point n t := by
  obtain ⟨t,h⟩ := TwiceSeven.representation n
  obtain ⟨ax,ay,az⟩ := h.residues
  have orient (r : ℤ) (s : r%10=3 ∨ r%10=7) :
      ∃ x : ℤ, x%10=3 ∧ (x=r ∨ x= -r) := by
    rcases s with a|a
    · exact ⟨r,a,Or.inl rfl⟩
    · exact ⟨-r,by omega,Or.inr rfl⟩
  obtain ⟨x,hx,sx⟩ := orient _ ax
  obtain ⟨y,hy,sy⟩ := orient _ ay
  obtain ⟨z,hz,sz⟩ : ∃ z : ℤ, z%4=1 ∧ (z=t.z ∨ z= -t.z) := by
    by_cases a : t.z%4=1
    · exact ⟨t.z,a,Or.inl rfl⟩
    · exact ⟨-t.z,by omega,Or.inr rfl⟩
  refine ⟨⟨x,y,z⟩,?_,?_,hx,hy,hz⟩
  · rw [Qeq]
    rcases sx with rfl|rfl <;> rcases sy with rfl|rfl <;> rcases sz with rfl|rfl <;>
      simp only [neg_sq] <;> exact h.eq
  · intro b a c d
    obtain ⟨r,hr⟩ := h.prim
    rw [← hr]
    change b ∣ x at a
    change b ∣ y at c
    change b ∣ z at d
    have orig {u v : ℤ} (e : u=v ∨ u= -v) (l : b ∣ u) : b ∣ v := by
      rcases e with rfl|rfl
      · exact l
      · exact dvd_neg.mp l
    exact dot_of_dvd (t:=⟨t.x,t.y,t.z⟩) ⟨r.x,r.y,r.z⟩ (orig sx a) (orig sy c) (orig sz d)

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

theorem div_pair {t : V} {a b : ℤ} (co : IsCoprime a b)
    (h : t.divides a) (k : t.divides b) : t.divides (a*b) :=
  ⟨co.mul_dvd h.1 k.1,co.mul_dvd h.2.1 k.2.1,co.mul_dvd h.2.2 k.2.2⟩

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.dot,V.scale] <;> ring

theorem right_add (A : M) (x y : V) : A.ev (x.add y) = (A.ev x).add (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.dot,V.add] <;> ring

def GramOK (B : M) (d : ℤ) : Bool :=
  decide (Q B.c₁ = d^2) && decide (Q B.c₂=d^2) && decide (Q B.c₃=5*d^2) &&
  decide (pair B.c₁ B.c₂=0) && decide (pair B.c₁ B.c₃=0) && decide (pair B.c₂ B.c₃=0)

theorem iso {B : M} {d : ℤ} (h : GramOK B d = true) (t : V) :
    Q (B.ev t) = d^2*Q t := by
  simp only [GramOK,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩
  rw [expand,a,b,c,e,f,g,Qeq t]
  ring


theorem div_sub {a b : V} {d : ℤ} (ha : a.divides d) (hb : b.divides d) :
    (a.sub b).divides d :=
  ⟨dvd_sub ha.1 hb.1,dvd_sub ha.2.1 hb.2.1,dvd_sub ha.2.2 hb.2.2⟩

theorem div_ev {a : V} {d : ℤ} (ha : a.divides d) (A : M) :
    (A.ev a).divides d :=
  ⟨dot_of_dvd _ ha.1 ha.2.1 ha.2.2,dot_of_dvd _ ha.1 ha.2.1 ha.2.2,
   dot_of_dvd _ ha.1 ha.2.1 ha.2.2⟩

end Coupled
