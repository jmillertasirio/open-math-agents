import OMAReductions.R_oeis_a160325_R1_H2_R1

-- Step oeis-a160325.R1.H2.R1.H1 of the squarefree reduction
-- Credit: @jmillertasirio

/-!
# The squarefree sign problem when −2N splits at 5 or 7

We treat N=6n+1 by working on integral triples t=(a,b,c) with
a²+b²+c²=2N, a and b odd, c even and a+b+c divisible by four.
If the sum is also divisible by three then
x=(a−b)/2, y=(a+b−2c)/6, z=(a+b+c)/12 give F=N with x+3y=a−c.
Hence failure to find the desired sign implies a strict half-space
constraint on every eligible triple. We prove the version for either
sign simultaneously, using δ=1 for the ordinary pentagonal numbers.

The search remembers the oriented residues δt modulo three and
the projective class of t modulo p. A certified integral reflection
of denominator three gives three possible successors. At any node,
an extra reflection of denominator p can provide another half-space.
Every leaf supplies either a positive linear dependence among the
constraints, or a return to the starting class by a fixed rational
orthogonal map. Each of the five return maps forces a bounded integral
orbit onto a short axis by a divisibility recurrence. Squarefreeness
rules this out for n>5.

The file checks all 86 starting states and their 237 inconsistency
certificates in the kernel. Each entry of a dead leaf encodes the path
offset in six bits, a tested matrix index in ten bits, then a positive
integer weight minus one. The verifier uses no external data.

The fixed-axis argument adapts the recurrence used for the odd case
of A287616 in PR 284393, here with powers of three.
-/

namespace PentaOrbit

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

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d,r.y/d,r.z/d⟩

def pair (u v : V) : ℤ := u.dot v

def Q (u : V) : ℤ := pair u u

def V.red (r : V) (m : ℤ) : V := ⟨r.x%m,r.y%m,r.z%m⟩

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

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_difference (A : M) (x y : V) : A.ev (x.sub y) = (A.ev x).sub (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.sub,V.dot] <;> ring

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem ev_row (r : V) (A : M) (t : V) : (r.row A).dot t = r.dot (A.ev t) := by
  simp only [V.row, M.c₁, M.c₂, M.c₃, M.ev, V.dot]; ring

theorem red_dot {t u : V} {m : ℤ} (h : t.red m = u.red m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : t.red m = u.red m) (A : M) :
    (A.ev t).red m = (A.ev u).red m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_scale {t u : V} {m : ℤ} (h : t.red m = u.red m) (k : ℤ) :
    (t.scale k).red m = (u.scale k).red m := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact V.ext (x.mul_right k) (y.mul_right k) (z.mul_right k)

theorem red_self (v : V) (m : ℤ) : (v.red m).red m = v.red m := by
  simp [V.red]

theorem V.scale_scale (v : V) (a b : ℤ) :
    (v.scale a).scale b = v.scale (a*b) := by simp [V.scale,mul_assoc]

theorem V.scale_cancel {x y : V} {k : ℤ} (nz : k ≠ 0)
    (e : x.scale k = y.scale k) : x = y :=
  V.ext (mul_right_cancel₀ nz (congrArg V.x e))
    (mul_right_cancel₀ nz (congrArg V.y e)) (mul_right_cancel₀ nz (congrArg V.z e))

end PentaOrbit

namespace PentaOrbit

def shape (t : V) : Bool := decide (t.x%2=1) && decide (t.y%2=1) &&
  decide (t.z%2=0) && decide ((t.x+t.y+t.z)%4=0)

structure Point (n : ℕ) (t : V) : Prop where
  norm : Q t = 2*(6*(n:ℤ)+1)
  good : shape t = true

def success (n : ℕ) (δ : ℤ) : Prop :=
  ∃ x y z : ℤ, x^2+3*y^2+24*z^2 = 6*(n:ℤ)+1 ∧ x%3=(-δ)%3 ∧ 0<x+3*y

structure Gap (n : ℕ) (δ : ℤ) : Prop where
  unit : δ=1 ∨ δ= -1
  no : ¬ success n δ

theorem coords {a b c : ℤ} (h : shape ⟨a,b,c⟩ = true) :
    a%2=1 ∧ b%2=1 ∧ c%2=0 ∧ (a+b+c)%4=0 := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem positive {n : ℕ} {δ : ℤ} (g : Gap n δ) {a b c : ℤ}
    (h : Point n ⟨a,b,c⟩) (hs : (a+b+c)%3=0) (he : (δ*(a-c))%3=1) :
    0 < a-c := by
  obtain ⟨ha,hb,hc,hu⟩ := coords h.good
  obtain ⟨x,hx⟩ := (show 2 ∣ a-b by omega)
  obtain ⟨z,hz⟩ := (show 12 ∣ a+b+c by omega)
  obtain ⟨y,hy⟩ := (show 6 ∣ a+b-2*c by omega)
  have ht : a-c=x+3*y := by omega
  have hv : (x+3*y)%3=δ%3 ∧ (x+3*y)≠0 := by
    rcases g.unit with hu|hu <;> rw [hu] at he ⊢ <;> omega
  by_contra! hle
  apply g.no
  refine ⟨-x,-y,z,?_,by omega,by omega⟩
  have eq := h.norm
  simp only [Q,pair,V.dot] at eq
  rw [show a=x+y+4*z by omega,show b= -x+y+4*z by omega,
    show c= -2*y+4*z by omega] at eq
  linarith

theorem shape4 {t u : V} (e : t.red 4 = u.red 4) (h : shape u = true) :
    shape t = true := by
  have x := congrArg V.x e
  have y := congrArg V.y e
  have z := congrArg V.z e
  simp only [V.red] at x y z
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  omega

theorem unscale {t : V} {d : ℤ} (hd : d%2=1) (h : shape (t.scale d) = true) :
    shape t = true := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  simp only [V.scale,← add_mul] at h
  rw [Int.mul_emod,Int.mul_emod t.y,Int.mul_emod t.z,Int.mul_emod (_+_+_),hd] at h
  rcases (show d%4=1 ∨ d%4=3 by omega) with e|e <;> rw [e] at h <;> omega

def uniform (A : M) (d : ℤ) : Bool :=
  decide (0<d) && decide (d%2=1) &&
    decide (Q A.c₁ = d*d) && decide (Q A.c₂ = d*d) && decide (Q A.c₃ = d*d) &&
    decide (pair A.c₁ A.c₂ = 0) && decide (pair A.c₁ A.c₃ = 0) &&
    decide (pair A.c₂ A.c₃ = 0) && shape (A.ev ⟨1,1,2⟩) &&
    shape (A.ev ⟨1,3,0⟩) && shape (A.ev ⟨3,1,0⟩) && shape (A.ev ⟨3,3,2⟩)

theorem conserve {t y : V} {n : ℕ} {A : M} {d : ℤ} (h : uniform A d)
    (p : Point n t) (e : A.ev t = y.scale d) : Point n y := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,ho⟩,a⟩,b⟩,c⟩,l⟩,r⟩,s⟩,a₁⟩,a₂⟩,a₃⟩,a₄⟩
  constructor
  · have h1 : Q (A.ev t) = Q t*(d*d) := by
      rw [expand,a,b,c,l,r,s]; simp only [Q,pair,V.dot]; ring
    have h2 : Q (y.scale d) = Q y*(d*d) := by
      simp only [Q,pair,V.dot,V.scale]; ring
    rw [e,h2,p.norm] at h1
    exact mul_right_cancel₀ (mul_ne_zero hd.ne' hd.ne') h1
  · apply unscale ho
    rw [← e]
    have h0 := p.good
    have hh : t.red 4 = (⟨1,1,2⟩ : V).red 4 ∨ t.red 4 = (⟨1,3,0⟩ : V).red 4 ∨
        t.red 4 = (⟨3,1,0⟩ : V).red 4 ∨ t.red 4 = (⟨3,3,2⟩ : V).red 4 := by
      simp only [shape,V.red,Bool.and_eq_true,decide_eq_true_eq,V.mk.injEq] at h0 ⊢
      omega
    rcases hh with hh|hh|hh|hh
    · exact shape4 (red_ev hh A) a₁
    · exact shape4 (red_ev hh A) a₂
    · exact shape4 (red_ev hh A) a₃
    · exact shape4 (red_ev hh A) a₄

end PentaOrbit

namespace PentaOrbit

structure State where
  X : V
  U : V
  B : M
  D : ℤ

def start (X U : V) : State := ⟨X,U,ident,1⟩

def Above (p δ : ℤ) (X U y : V) : Prop :=
  (y.scale δ).red 3 = X.red 3 ∧ ∃ k : ℤ, y.red p = (U.scale k).red p

def At (n : ℕ) (p δ : ℤ) (x : V) (s : State) : Prop :=
  ∃ t, Point n t ∧ Above p δ s.X s.U t ∧ s.B.ev x = t.scale s.D ∧ 0 < s.D

theorem begin_at {n : ℕ} {p δ : ℤ} {X U t : V} (h : Point n t) (e : Above p δ X U t) :
    At n p δ t (start X U) :=
  ⟨t,h,e,by simp [start,ev_id,V.scale],by simp [start]⟩

def axis (i : ℕ) : V :=
  ⟨1,if i<2 then 1 else -1, if i%2=0 then 1 else -1⟩

def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

def R (v : V) : M := (ident.scale 3).sub (outer (v.scale 2) v)

def can (v : V) (s : State) : Bool :=
  uniform (R v) 3 && decide (v.dot s.X % 3 = 0)

def after (s : State) (v : V) (j : ℤ) : State :=
  ⟨s.X.add (v.scale j), (R v).ev s.U, (R v).mul s.B, s.D * 3⟩

theorem reflect {v t : V} {u : ℤ} (hv : v.dot t = 3*u) :
    (R v).ev t = (t.sub (v.scale (2*u))).scale 3 := by
  have e : (outer (v.scale 2) v).ev t = v.scale (2*v.dot t) := by
    apply V.ext <;> simp only [outer,V.scale,M.ev,V.dot] <;> ring
  rw [R,ev_sub,ev_scale,ev_id,e,hv]
  apply V.ext <;> simp only [V.scale,V.sub] <;> ring

theorem lift3 {m : ℤ} {t X v : V} (h : t.red 3 = X.red 3) :
    (t.add (v.scale m)).red 3 = (X.add (v.scale (m%3))).red 3 := by
  have x : t.x ≡ X.x [ZMOD 3] := congrArg V.x h
  have y : t.y ≡ X.y [ZMOD 3] := congrArg V.y h
  have z : t.z ≡ X.z [ZMOD 3] := congrArg V.z h
  have r := (Int.mod_modEq m 3).symm
  exact V.ext (x.add (r.mul_left _)) (y.add (r.mul_left _)) (z.add (r.mul_left _))

theorem liftp {p q : ℤ} {A : M} {t y U : V} (hq : 3*q ≡ 1 [ZMOD p])
    (e : ∃ k, t.red p = (U.scale k).red p) (ey : A.ev t = y.scale 3) :
    ∃ k, y.red p = ((A.ev U).scale k).red p := by
  obtain ⟨k,hk⟩ := e
  have he := red_scale (red_ev hk A) q
  rw [ey,right_scale,V.scale_scale,V.scale_scale] at he
  have eh : (y.scale (3*q)).red p = y.red p := by
    have hz : (y.scale (3*q)).red p = (y.scale 1).red p :=
      V.ext (hq.mul_left _) (hq.mul_left _) (hq.mul_left _)
    simpa [V.scale] using hz
  exact ⟨k*q,eh.symm.trans he⟩

theorem advance {n : ℕ} {p δ q : ℤ} {x v : V} {s : State}
    (g : Gap n δ) (hq : 3*q ≡ 1 [ZMOD p]) (h : At n p δ x s)
    (e : can v s) : ∃ j : ℤ, (j=0 ∨ j=1 ∨ j=2) ∧ At n p δ x (after s v j) := by
  simp only [can,Bool.and_eq_true] at e
  rcases e with ⟨hu,hv⟩
  obtain ⟨t,pt,⟨a,b⟩,he,hd⟩ := h
  have h3 : 3 ∣ v.dot t := by
    have hr := red_dot a v
    have he' := of_decide_eq_true hv
    rw [dot_right] at hr
    unfold Int.ModEq at hr
    rcases g.unit with hδ|hδ <;> rw [hδ] at hr <;> omega
  obtain ⟨u,uh⟩ := h3
  let y := t.sub (v.scale (2*u))
  have hy : (R v).ev t = y.scale 3 := reflect uh
  have hy3 : y.scale δ = (t.scale δ).add (v.scale (-2*u*δ)) := by
    apply V.ext <;> simp only [y,V.sub,V.scale,V.add] <;> ring
  refine ⟨(-2*u*δ)%3,by omega,y,conserve hu pt hy,⟨?_,liftp hq b hy⟩,?_,by simp [after,hd]⟩
  · rw [hy3]
    exact lift3 a
  · simp only [after,ev_mul,he,right_scale,hy,V.scale_scale,mul_comm 3 s.D]

end PentaOrbit

namespace PentaOrbit

structure Lens where
  A : M
  d : ℤ

def allowed (p : ℤ) (l : Lens) (s : State) : Bool :=
  uniform l.A l.d && decide (l.d=1 ∨ l.d=p) && decide (l.d%3≠0) &&
    decide ((l.A.ev s.U).red l.d = V.zero)

def detects (p : ℤ) (l : Lens) (s : State) : Bool :=
  let w := l.A.ev s.X
  allowed p l s && decide ((w.x+w.y+w.z)%3=0) && decide ((w.x-w.z)%3=l.d%3)

theorem divides {d : ℤ} {w : V} (h : w.red d = V.zero) :
    ∃ y : V, w=y.scale d := by
  have hx : d ∣ w.x := Int.dvd_iff_emod_eq_zero.mpr (congrArg V.x h)
  have hy : d ∣ w.y := Int.dvd_iff_emod_eq_zero.mpr (congrArg V.y h)
  have hz : d ∣ w.z := Int.dvd_iff_emod_eq_zero.mpr (congrArg V.z h)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  exact ⟨⟨x,y,z⟩,V.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _))
    (hz.trans (mul_comm _ _))⟩

theorem canSee {p δ : ℤ} {l : Lens} {s : State} {t : V}
    (b : Above p δ s.X s.U t) (ok : allowed p l s) :
    ∃ y : V, l.A.ev t = y.scale l.d := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok.1.1.2 with he|he
  · exact ⟨l.A.ev t,by simp [he,V.scale]⟩
  subst p
  obtain ⟨k,hk⟩ := b.2
  have r := red_ev hk l.A
  have z := red_scale (ok.2.trans (show V.zero = V.zero.red l.d by simp [V.zero,V.red])) k
  rw [right_scale] at r
  apply divides
  simpa [V.zero,V.scale,V.red] using r.trans z

theorem residue {s d : ℤ} (h : d%3≠0) (e : (d*s)%3=d%3) :
    s%3=1 := by
  rw [Int.mul_emod] at e
  rcases (show d%3=1 ∨ d%3=2 by omega) with he|he <;> rw [he] at e <;> omega

theorem zero3 {s d : ℤ} (h : d%3≠0) (e : (d*s)%3=0) :
    s%3=0 := by
  rw [Int.mul_emod] at e
  rcases (show d%3=1 ∨ d%3=2 by omega) with he|he <;> rw [he] at e <;> omega

theorem reading {n : ℕ} {p δ : ℤ} {x : V} {s : State} {l : Lens}
    (g : Gap n δ) (h : At n p δ x s) (ok : detects p l s) :
    0 < ((l.A.u.sub l.A.w).row s.B).dot x := by
  simp only [detects,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨t,ht,b,he,hd⟩ := h
  obtain ⟨y,hy⟩ := canSee b ok.1.1
  have ho := ok.1.1
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ho
  have hp := conserve ho.1.1.1 ht hy
  have h3 := ho.1.2
  have e := red_ev b.1 l.A
  rw [right_scale,hy] at e
  have ha : (y.x*l.d*δ)%3=(l.A.ev s.X).x%3 := congrArg V.x e
  have hb : (y.y*l.d*δ)%3=(l.A.ev s.X).y%3 := congrArg V.y e
  have hc : (y.z*l.d*δ)%3=(l.A.ev s.X).z%3 := congrArg V.z e
  have hz : (y.x+y.y+y.z)%3=0 := by
    have ez : (l.d*(δ*(y.x+y.y+y.z)))%3=0 := by
      rw [show l.d*(δ*(y.x+y.y+y.z))=y.x*l.d*δ+y.y*l.d*δ+y.z*l.d*δ by ring]
      omega
    have ht' := zero3 h3 ez
    rcases g.unit with hδ|hδ <;> rw [hδ] at ht' <;> omega
  have hv : (δ*(y.x-y.z))%3=1 := by
    apply residue h3
    rw [show l.d*(δ*(y.x-y.z))=y.x*l.d*δ-y.z*l.d*δ by ring]
    omega
  have pos := positive g hp hz hv
  have h0 := ho.1.1.1
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h0
  have hd' : 0 < l.d := by omega
  have h1 : l.A.u.dot t=y.x*l.d := congrArg V.x hy
  have h2 : l.A.w.dot t=y.z*l.d := congrArg V.z hy
  rw [ev_row,he,dot_right,dot_sub,h1,h2,← sub_mul]
  exact mul_pos hd (mul_pos pos hd')

end PentaOrbit

namespace PentaOrbit

/-- One coefficient, a projection from the book and a position on the path. -/
def atom (p : ℤ) (book : List Lens) (path : List State) (z : ℕ) : Option V := do
  let s ← path[z%64]?
  let l ← book[(z/64)%1024]?
  if detects p l s then
    return ((l.A.u.sub l.A.w).row s.B).scale (↑(z/65536)+1)
  else none

def total (p : ℤ) (book : List Lens) (path : List State) : List ℕ → Option V
  | [] => some V.zero
  | z::zs => do
    let u ← atom p book path z
    let v ← total p book path zs
    return u.add v

inductive Tree where
  | dead (a : ℕ) (as : List ℕ)
  | jump (i : ℕ) (H : M) (k : ℤ)
  | split (i : ℕ) (a b c : Tree)

structure Route where
  X : V
  U : V
  P : M
  d : ℤ

def returns (p : ℤ) (r : Route) (s : State) (H : M) (k : ℤ) : Bool :=
  uniform H 1 && decide (s.D=r.d) && decide (H.mul s.B=r.P) &&
    decide ((H.ev s.X).red 3 = r.X.red 3) &&
    decide ((H.ev s.U).red p = (r.U.scale k).red p)

def sweep (p : ℤ) (book : List Lens) (r : Route) :
    State → List State → Tree → Bool
  | s, path, .dead a as => decide (total p book (s::path) (a::as) = some V.zero)
  | s, path, .jump i H k =>
    match (s::path)[i]? with
    | some t => returns p r t H k
    | none => false
  | s, path, .split i a b c =>
    let v := axis i
    can v s && sweep p book r (after s v 0) (s::path) a &&
      sweep p book r (after s v 1) (s::path) b &&
      sweep p book r (after s v 2) (s::path) c

theorem atom_pos {n : ℕ} {p δ : ℤ} {x : V} {book : List Lens} {path : List State}
    {w : V} {z : ℕ} (g : Gap n δ) (h : ∀ s ∈ path, At n p δ x s)
    (e : atom p book path z = some w) : 0 < w.dot x := by
  simp only [atom,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨s,hs,l,hl,he⟩ := e
  split at he
  · rename_i ok
    have hp := reading g (h s (List.mem_of_getElem? hs)) ok
    simp only [pure,Option.some.injEq] at he
    rw [← he,dot_scale]
    exact mul_pos (by omega) hp
  · contradiction

theorem total_sign {n : ℕ} {p δ : ℤ} {x : V} {book : List Lens} {path : List State}
    {w : V} {zs : List ℕ} (g : Gap n δ) (h : ∀ s ∈ path, At n p δ x s)
    (e : total p book path zs = some w) :
    0 ≤ w.dot x ∧ (zs ≠ [] → 0 < w.dot x) := by
  induction zs generalizing w with
  | nil =>
    simp only [total,Option.some.injEq] at e
    rw [← e]
    simp [V.zero,V.dot]
  | cons a as ih =>
    simp only [total,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨u,hu,v,hv,hw⟩ := e
    simp only [pure,Option.some.injEq] at hw
    rw [← hw,dot_add]
    have e' := add_pos_of_pos_of_nonneg (atom_pos g h hu) (ih hv).1
    exact ⟨e'.le,fun _ => e'⟩

def Step (n : ℕ) (p δ : ℤ) (r : Route) (x : V) : Prop :=
  0 < r.d ∧ ∃ y, Point n y ∧ Above p δ r.X r.U y ∧ r.P.ev x = y.scale r.d

theorem returning {n : ℕ} {p δ k : ℤ} {x : V} {r : Route} {s : State} {H : M}
    (h : At n p δ x s) (e : returns p r s H k) : Step n p δ r x := by
  simp only [returns,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩
  obtain ⟨t,pt,⟨ht,l,hl⟩,he,hd⟩ := h
  refine ⟨by omega,H.ev t,conserve a pt (by simp [V.scale]),⟨?_,k*l,?_⟩,?_⟩
  · rw [← right_scale]
    exact (red_ev ht H).trans d
  · have ee := red_ev hl H
    have ef := red_scale f l
    rw [right_scale] at ee
    rw [V.scale_scale] at ef
    exact ee.trans ef
  · rw [← c,ev_mul,he,right_scale,b]

theorem sweeping {n : ℕ} {p δ q : ℤ} {x : V} {book : List Lens} {r : Route}
    {s : State} {path : List State} {T : Tree} (g : Gap n δ) (hq : 3*q ≡ 1 [ZMOD p])
    (e : sweep p book r s path T) (h : At n p δ x s) (k : ∀ t ∈ path, At n p δ x t) :
    Step n p δ r x := by
  have add {t : State} {L : List State} (a : At n p δ x t)
      (b : ∀ y ∈ L, At n p δ x y) : ∀ y ∈ t::L, At n p δ x y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact a
    · exact b y hy
  induction T generalizing s path with
  | dead a as =>
    simp only [sweep,decide_eq_true_eq] at e
    have no := (total_sign g (add h k) e).2 (by simp)
    simp [V.zero,V.dot] at no
  | jump i H m =>
    rw [sweep] at e
    split at e
    · rename_i t ht
      exact returning (add h k _ (List.mem_of_getElem? ht)) e
    · contradiction
  | split i a b c ha hb hc =>
    rw [sweep] at e
    simp only [Bool.and_eq_true] at e
    rcases e with ⟨⟨⟨go,ea⟩,eb⟩,ec⟩
    obtain ⟨j,hj,e'⟩ := advance g hq h go
    rcases hj with rfl|rfl|rfl
    · exact ha ea e' (add h k)
    · exact hb eb e' (add h k)
    · exact hc ec e' (add h k)

end PentaOrbit

namespace PentaOrbit

/- The characteristic recurrence makes successive differences in a bounded
integral orbit divisible by larger and larger powers of three. -/

theorem divide_step (D C : ℤ) (hd3 : D%3=0) (hc3 : C%3≠0)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → (3 : ℤ)^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : (3 : ℤ)^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : (3 : ℤ)^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr hd3) f
    rcases (show C%3=1 ∨ C%3=2 by omega) with hc|hc
    · have r : (3 : ℤ)^(k+1) ∣ (C-1)*(a (i+2)-a (i+1)) := by
        rw [pow_succ']
        exact mul_dvd_mul (by omega : (3 : ℤ) ∣ C-1) e₂
      have m := dvd_sub l r
      rw [show C*(a (i+2)-a (i+1)) - (C-1)*(a (i+2)-a (i+1)) =
        a (i+2)-a (i+1) by ring] at m
      exact m
    · have r : (3 : ℤ)^(k+1) ∣ (C+1)*(a (i+2)-a (i+1)) := by
        rw [pow_succ']
        exact mul_dvd_mul (by omega : (3 : ℤ) ∣ C+1) e₂
      have m := dvd_sub r l
      rw [show (C+1)*(a (i+2)-a (i+1)) - C*(a (i+2)-a (i+1)) =
        a (i+2)-a (i+1) by ring] at m
      exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 12*n+2 ∧ x.y.natAbs ≤ 12*n+2 ∧ x.z.natAbs ≤ 12*n+2 := by
  have bound {t : ℤ} (e : t^2 ≤ 12*(n : ℤ)+2) : t.natAbs ≤ 12*n+2 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn := h.norm
  unfold Q pair V.dot at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by nlinarith),bound (by nlinarith),bound (by nlinarith)⟩

def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (hd3 : D%3=0) (hc3 : C%3≠0)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 12*n+2
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C hd3 hc3 (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    apply lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

end PentaOrbit

namespace PentaOrbit

def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl


theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (hs : Squarefree (6*n+1)) (pt : Point n t)
    (e : t = x.scale k) : Q x = 2*(6*(n : ℤ)+1) := by
  subst t
  have sf : Squarefree (2*(6*n+1)) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr ⟨3*n,by omega⟩,Nat.squarefree_two,hs⟩
  have ht := pt.norm
  have u : k*k ∣ 2*(6*(n:ℤ)+1) := by
    refine ⟨Q x,?_⟩
    rw [← ht]
    simp only [Q,pair,V.dot,V.scale]; ring
  have h : k.natAbs*k.natAbs ∣ 2*(6*n+1) := by
    rw [← Int.natAbs_mul]
    have hz : k*k ∣ (↑(2*(6*n+1):ℕ) : ℤ) := by push_cast; exact u
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz
  have hk := Nat.isUnit_iff.mp (sf _ h)
  rcases Int.natAbs_eq_iff.mp hk with rfl|rfl <;>
    simpa [V.scale,Q,pair,V.dot] using ht

structure Rule where
  r : Route
  T : Tree
  x : V
  b : V

def opposed (L : ℕ) (r : Route) (x b : V) : Bool :=
  let P := r.P.mul r.P
  let h := r.d*r.d
  let C := P.u.x+P.v.y+P.w.z
  let J := adjust P h x b
  decide (h%3=0) && decide (C%3≠0) && decide (oscillates P h h C) &&
    decide (J.det ≠ 0) && decide (J.ev x = x) && decide (Q x ≤ 12*(L:ℤ)+2)

def valid (p : ℤ) (book : List Lens) (L : ℕ) (a : Rule) : Bool :=
  sweep p book a.r (start a.r.X a.r.U) [] a.T &&
    (decide (a.r.d = 0) || opposed L a.r a.x a.b)

theorem exclude {p q δ : ℤ} {book : List Lens} {n L : ℕ} {a : Rule} {t : V}
    (hq : 3*q ≡ 1 [ZMOD p]) (hn : L<n) (hs : Squarefree (6*n+1)) (g : Gap n δ)
    (e : valid p book L a) (pt : Point n t) (x : Above p δ a.r.X a.r.U t) : False := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  let S := fun w => Point n w ∧ Above p δ a.r.X a.r.U w
  have step (w) (h : S w) : Step n p δ a.r w :=
    sweeping g hq e.1 (begin_at h.1 h.2) (by simp)
  have hd := (step t ⟨pt,x⟩).1
  rcases e.2 with h|h
  · omega
  simp only [opposed,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h3,hc⟩,osc⟩,det⟩,fix⟩,b⟩
  have next (w) (hw : S w) :
      ∃ v, S v ∧ (a.r.P.mul a.r.P).ev w = v.scale (a.r.d*a.r.d) := by
    obtain ⟨_,u,pu,hu,huw⟩ := step w hw
    obtain ⟨_,v,pv,hv,hvu⟩ := step u ⟨pu,hu⟩
    exact ⟨v,⟨pv,hv⟩,by rw [ev_mul,huw,right_scale,hvu,V.scale_scale]⟩
  obtain ⟨y,py,ey⟩ := fixed_point (mul_ne_zero hd.ne' hd.ne') osc h3 hc
    (S:=S) (fun _ h => h.1) next t ⟨pt,x⟩
  have eq : y = a.x.scale (a.b.dot y) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed _ _ _ _ ey
  have := same_norm hs py eq
  omega

end PentaOrbit

namespace PentaOrbit

def X₁ : V := ⟨0,1,1⟩
def X₂ : V := ⟨1,2,0⟩

def leading (v : V) : ℤ := if v.x≠0 then v.x else if v.y≠0 then v.y else v.z

def holds (p : ℕ) (X v : V) (a : Rule) : Bool :=
  decide (X=a.r.X) && decide (v=(a.r.U.scale (leading v)).red p)

def covers (p : ℕ) (r : List ℤ) (rules : List Rule) : Prop :=
  ∀ a b c : Fin p,
    let v : V := ⟨a.val,b.val,c.val⟩
    Q v % (p:ℤ) ∈ r → rules.any (holds p X₁ v) ∧ rules.any (holds p X₂ v)

instance (p : ℕ) (r : List ℤ) (rules : List Rule) : Decidable (covers p r rules) := by
  unfold covers
  infer_instance

theorem norm_red (t : V) (m : ℤ) : Q (t.red m) ≡ Q t [ZMOD m] := by
  have x := Int.mod_modEq t.x m
  have y := Int.mod_modEq t.y m
  have z := Int.mod_modEq t.z m
  exact ((x.mul x).add (y.mul y)).add (z.mul z)

theorem through {n p L : ℕ} {q δ : ℤ} {book : List Lens} {r : List ℤ} {rules : List Rule}
    {t : V} (hq : 3*q ≡ 1 [ZMOD (p:ℤ)]) (hp : 0<p) (hn : L<n)
    (hs : Squarefree (6*n+1)) (g : Gap n δ) (pt : Point n t)
    (hr : (2*(6*(n:ℤ)+1))%(p:ℤ) ∈ r)
    (ht : (t.scale δ).red 3 = X₁ ∨ (t.scale δ).red 3 = X₂)
    (hc : covers p r rules) (hv : rules.all (valid p book L)) : False := by
  have reduced (z : ℤ) : ∃ a : Fin p, (a.val:ℤ)=z%(p:ℤ) := by
    have h0 := Int.emod_nonneg z (show (p:ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos z (show 0 < (p:ℤ) by omega)
    exact ⟨⟨(z%p).toNat,by omega⟩,Int.toNat_of_nonneg h0⟩
  obtain ⟨a,ha⟩ := reduced t.x
  obtain ⟨b,hb⟩ := reduced t.y
  obtain ⟨c,he⟩ := reduced t.z
  have hh := hc a b c
  dsimp only at hh
  rw [ha,hb,he] at hh
  have hr' : Q (t.red p) % (p:ℤ) ∈ r := by
    rw [show Q (t.red p) % (p:ℤ) = Q t % (p:ℤ) from norm_red _ _,pt.norm]
    exact hr
  have hboth := hh hr'
  have hit : rules.any (holds p ((t.scale δ).red 3) (t.red p)) := by
    rcases ht with ht|ht
    · rw [ht]; exact hboth.1
    · rw [ht]; exact hboth.2
  obtain ⟨w,hw,e⟩ := List.any_eq_true.mp hit
  simp only [holds,Bool.and_eq_true,decide_eq_true_eq] at e
  have eq : (t.scale δ).red 3=w.r.X.red 3 := by
    rw [← e.1,red_self]
  exact exclude hq hn hs g (List.all_eq_true.mp hv w hw) pt ⟨eq,_,e.2⟩

theorem parity (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide

theorem oriented {n : ℕ} {δ x y z : ℤ} (g : Gap n δ)
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3)
    (hy : (δ*(y+z))%3≠1) :
    ∃ t, Point n t ∧ ((t.scale δ).red 3 = X₁ ∨ (t.scale δ).red 3 = X₂) := by
  refine ⟨⟨x+y+4*z,-x+y+4*z,2*y-4*z⟩,⟨?_,?_⟩,?_⟩
  · simp only [Q,pair,V.dot]; linear_combination 2*h
  · simp only [shape,Bool.and_eq_true,decide_eq_true_eq]
    have := parity x
    have := parity y
    omega
  · simp only [V.scale,V.red,X₁,X₂,V.mk.injEq]
    rcases g.unit with hδ|hδ <;> rw [hδ] at hx hy ⊢ <;> omega

theorem solveBy {n p L : ℕ} {q δ x y z : ℤ} {book : List Lens} {r : List ℤ} {rules : List Rule}
    (hq : 3*q ≡ 1 [ZMOD (p:ℤ)]) (hp : 0<p) (hn : L<n)
    (hs : Squarefree (6*n+1)) (hδ : δ=1 ∨ δ= -1)
    (hr : (2*(6*(n:ℤ)+1))%(p:ℤ) ∈ r)
    (hc : covers p r rules) (hv : rules.all (valid p book L))
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3) :
    success n δ := by
  by_contra no
  have g : Gap n δ := ⟨hδ,no⟩
  by_cases hy : (δ*(y+z))%3≠1
  · obtain ⟨t,pt,ht⟩ := oriented g h hx hy
    exact through hq hp hn hs g pt hr ht hc hv
  · have hy' : (δ*(-y+ -z))%3≠1 := by
      rw [← neg_add,mul_neg]
      omega
    obtain ⟨t,pt,ht⟩ := oriented (x:=x) g (by rw [neg_sq,neg_sq];exact h) hx hy'
    exact through hq hp hn hs g pt hr ht hc hv

end PentaOrbit

namespace PentaOrbit

def lenses5 : List Lens := [
  ⟨⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨3,-4,0⟩,⟨4,3,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨-3,4,0⟩,⟨-4,-3,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨3,-4,0⟩,⟨4,3,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨-4,-3,0⟩,⟨-3,4,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨4,3,0⟩,⟨3,-4,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨-4,-3,0⟩,⟨-3,4,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨4,3,0⟩,⟨3,-4,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨-4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨3,0,-4⟩,⟨0,-5,0⟩,⟨4,0,3⟩⟩,5⟩,
  ⟨⟨⟨-3,0,4⟩,⟨0,5,0⟩,⟨4,0,3⟩⟩,5⟩,
  ⟨⟨⟨3,0,-4⟩,⟨0,-5,0⟩,⟨-4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨0,5,0⟩,⟨-3,0,4⟩,⟨-4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨0,-5,0⟩,⟨3,0,-4⟩,⟨4,0,3⟩⟩,5⟩,
  ⟨⟨⟨0,5,0⟩,⟨-3,0,4⟩,⟨4,0,3⟩⟩,5⟩,
  ⟨⟨⟨0,-5,0⟩,⟨3,0,-4⟩,⟨-4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨3,0,4⟩,⟨0,-5,0⟩,⟨-4,0,3⟩⟩,5⟩,
  ⟨⟨⟨-3,0,-4⟩,⟨0,5,0⟩,⟨-4,0,3⟩⟩,5⟩,
  ⟨⟨⟨3,0,4⟩,⟨0,-5,0⟩,⟨4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨0,5,0⟩,⟨-3,0,-4⟩,⟨4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨0,-5,0⟩,⟨3,0,4⟩,⟨-4,0,3⟩⟩,5⟩,
  ⟨⟨⟨0,5,0⟩,⟨-3,0,-4⟩,⟨-4,0,3⟩⟩,5⟩,
  ⟨⟨⟨0,-5,0⟩,⟨3,0,4⟩,⟨4,0,-3⟩⟩,5⟩,
  ⟨⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨3,4,0⟩,⟨-4,3,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨-3,-4,0⟩,⟨4,-3,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨3,4,0⟩,⟨-4,3,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨4,-3,0⟩,⟨-3,-4,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨-4,3,0⟩,⟨3,4,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨4,-3,0⟩,⟨-3,-4,0⟩,⟨0,0,-5⟩⟩,5⟩,
  ⟨⟨⟨-4,3,0⟩,⟨3,4,0⟩,⟨0,0,5⟩⟩,5⟩,
  ⟨⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,-4,-3⟩⟩,5⟩,
  ⟨⟨⟨-5,0,0⟩,⟨0,3,-4⟩,⟨0,4,3⟩⟩,5⟩,
  ⟨⟨⟨5,0,0⟩,⟨0,-3,4⟩,⟨0,4,3⟩⟩,5⟩,
  ⟨⟨⟨-5,0,0⟩,⟨0,3,-4⟩,⟨0,-4,-3⟩⟩,5⟩,
  ⟨⟨⟨0,-3,4⟩,⟨5,0,0⟩,⟨0,-4,-3⟩⟩,5⟩,
  ⟨⟨⟨0,3,-4⟩,⟨-5,0,0⟩,⟨0,4,3⟩⟩,5⟩,
  ⟨⟨⟨0,-3,4⟩,⟨5,0,0⟩,⟨0,4,3⟩⟩,5⟩,
  ⟨⟨⟨0,3,-4⟩,⟨-5,0,0⟩,⟨0,-4,-3⟩⟩,5⟩,
  ⟨⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,4,-3⟩⟩,5⟩,
  ⟨⟨⟨-5,0,0⟩,⟨0,3,4⟩,⟨0,-4,3⟩⟩,5⟩,
  ⟨⟨⟨5,0,0⟩,⟨0,-3,-4⟩,⟨0,-4,3⟩⟩,5⟩,
  ⟨⟨⟨-5,0,0⟩,⟨0,3,4⟩,⟨0,4,-3⟩⟩,5⟩,
  ⟨⟨⟨0,-3,-4⟩,⟨5,0,0⟩,⟨0,4,-3⟩⟩,5⟩,
  ⟨⟨⟨0,3,4⟩,⟨-5,0,0⟩,⟨0,-4,3⟩⟩,5⟩,
  ⟨⟨⟨0,-3,-4⟩,⟨5,0,0⟩,⟨0,-4,3⟩⟩,5⟩,
  ⟨⟨⟨0,3,4⟩,⟨-5,0,0⟩,⟨0,4,-3⟩⟩,5⟩]

def rules5 : List Rule := [
  ⟨⟨⟨0,1,1⟩,⟨0,0,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 1310849 [1311169,131585,3392]) (.dead 196737 [513,0]) (.split 3 (.dead 132929 [459200,1280]) (.dead 1310850 [524738,131586,256]) (.dead 5177474 [917954,459266,2496])),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 1507457 [132161,512]) (.dead 852097 [393665,132481,65536]) (.dead 327809 [704,2752]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,0,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 459200 [2816,3392],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 128 [448,1088,2816],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 2 (.dead 134145 [458880,2624]) (.dead 131201 [393665,3393,64]) (.dead 917633 [5177793,462145,131712]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,1⟩,⟨⟨4,7,-4⟩,⟨-1,-4,-8⟩,⟨-8,4,-1⟩⟩,9⟩,
    .split 1 (.dead 2097281 [721345,328193,2240]) (.dead 196737 [513,0]) (.split 3 (.jump 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩ 4) (.dead 4849794 [198657,1664]) (.dead 5177474 [917954,459266,2496])),
    ⟨-3,-1,2⟩,⟨-1,0,-1⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.split 2 (.dead 1048706 [721346,66050,128]) (.split 0 (.dead 3145859 [1442243,1311555,3072]) (.dead 393347 [1507779,197123,192]) (.dead 13697155 [11731395,2490883,2048])) (.dead 4849794 [721410,2688])) (.dead 196737 [513,0]) (.split 3 (.split 1 (.dead 18022531 [4653507,2097667,1536]) (.split 2 (.dead 134145 [458880,2624]) (.dead 10944644 [4653508,2097668,64]) (.dead 27132036 [7799236,8847876,640])) (.dead 132930 [197057,320])) (.dead 721346 [132354,256]) (.dead 5177474 [917954,459266,2496])),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 1900673 [721345,131585,512]) (.dead 196737 [513,0]) (.split 3 (.split 1 (.split 3 (.dead 11206788 [2490820,1769988,448]) (.split 0 (.dead 1900677 [48890309,2163396,896]) (.dead 171966597 [73662917,19792389,832]) (.dead 18940037 [10355141,66053,384])) (.dead 2295619 [4850114,1472])) (.split 2 (.split 1 (.dead 111018117 [42992069,29622789,3392]) (.dead 134146 [196737,0]) (.split 3 (.dead 132929 [459200,1280]) (.dead 96862342 [64225734,15467014,256]) (.dead 258801798 [319422918,27591174,2496]))) (.dead 7012484 [133698,64]) (.dead 27132036 [7799236,8847876,640])) (.dead 132930 [197057,320])) (.dead 1310850 [524738,131586,256]) (.dead 5177474 [917954,459266,2496])),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [512,2624],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 917632 [264384,330304,199424],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 65984 [1408,2432],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,3⟩,⟨⟨23,2,-14⟩,⟨-14,7,-22⟩,⟨2,26,7⟩⟩,27⟩,
    .split 1 (.dead 2097281 [721345,133313,66048]) (.split 0 (.dead 723138 [393217,1088]) (.dead 526530 [1507329,1152]) (.dead 2490498 [1311170,393217,1792])) (.split 3 (.dead 6815874 [3867074,133314,66624]) (.dead 917634 [328130,133314,65792]) (.split 2 (.dead 19792003 [14483907,133315,67392]) (.dead 5243011 [132225,196608]) (.jump 0 ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩ 2))),
    ⟨-3,1,1⟩,⟨-1,-1,-1⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 327809 [133313,2240]) (.dead 129 [131521,3393,0]) (.split 3 (.dead 4653186 [133121,1088]) (.dead 4849794 [198657,1664]) (.split 2 (.split 3 (.dead 17301636 [6816196,5115204,576]) (.dead 4849796 [8192452,1903940,128]) (.dead 4522116 [2621892,1313156,65600])) (.dead 2293891 [133122,0]) (.dead 4194435 [16646595,3411267,2560]))),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,4,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 2 (.split 1 (.dead 2228354 [917954,656450,3392]) (.dead 134146 [196737,0]) (.split 3 (.dead 132929 [459200,1280]) (.dead 11731075 [7995843,2098563,65792]) (.dead 20381827 [10486211,4392323,2496]))) (.dead 196737 [1089,64]) (.dead 1441921 [1507777,459841,131712]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,4,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.split 2 (.split 1 (.dead 525506 [327809,2240]) (.dead 786563 [786883,264963,0]) (.split 3 (.dead 4653186 [133121,1088]) (.dead 4849794 [198657,1664]) (.split 2 (.split 3 (.dead 871694470 [181404102,50201989,66112]) (.dead 103153798 [25100742,5177861,128]) (.dead 41222278 [37880262,8652165,65600])) (.dead 2293891 [133122,0]) (.dead 131137669 [5439941,18876997,2560])))) (.dead 721026 [133698,64]) (.split 3 (.split 2 (.dead 20578436 [52036036,5112323,133376]) (.dead 8192132 [4850116,590339,448]) (.split 0 (.dead 78578117 [394436,2240]) (.dead 132482 [196865,384]) (.dead 65470597 [6488517,4590341,2368]))) (.dead 2294211 [131906,320]) (.dead 524802 [133185,458944]))) (.split 0 (.dead 527106 [328001,1280]) (.dead 2097282 [2294210,330306,1152]) (.dead 4849794 [723522,640])) (.dead 2883713 [1313345,527105,263040]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,0,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 0 (.dead 3276801 [2293889,787520,985856]) (.dead 327681 [131201,721345,1152]) (.dead 131073 [524417,524609,3008]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,1,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 393216 [132160,198336],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,0,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 393536 [133888,200064],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [327808,197888,264768],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 327680 [131200,198528,265408],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 0 (.dead 393217 [199873,1088]) (.dead 1507329 [134337,1152]) (.dead 851969 [327809,393537,1792]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 0 (.dead 328001 [132353,1280]) (.dead 327681 [131201,721345,1152]) (.dead 720897 [524417,640]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 328129 [132993,1920]) (.dead 131073 [327809,721217,1536]) (.dead 524289 [721025,512]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 393345 [199233,1728]) (.dead 1507457 [133697,1536]) (.dead 786433 [393345,393537,1408]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 0 (.dead 327681 [133697,2624]) (.dead 721217 [524737,2496]) (.dead 131073 [524417,524609,3008]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 393665 [197889,3456]) (.dead 393217 [786753,393665,2752]) (.dead 1507777 [132353,3392]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 0 (.dead 393537 [198529,2816]) (.dead 393217 [852289,328129,3136]) (.dead 1507649 [132993,3008]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 327809 [134337,3264]) (.dead 524609 [721345,2368]) (.dead 524289 [131201,524737,3392]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,4,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 2883584 [525376,984320,1248448],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,4,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 917504 [329408,198528,264768],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cert5 : rules5.all (valid 5 lenses5 5) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cover5 : covers 5 [1, 4] rules5 := by
  decide +kernel

theorem solve5 {n : ℕ} {δ x y z : ℤ} (hn : 5<n)
    (hs : Squarefree (6*n+1)) (hδ : δ=1 ∨ δ= -1)
    (hr : (2*(6*(n:ℤ)+1))%5 ∈ ([1, 4] : List ℤ))
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3) :
    success n δ :=
  solveBy (q:=2) (by decide) (by decide) hn hs hδ hr cover5 cert5 h hx

end PentaOrbit

namespace PentaOrbit

def lenses7 : List Lens := [
  ⟨⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,1⟩,
  ⟨⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩⟩,1⟩,
  ⟨⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨-2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨3,2,-6⟩,⟨-6,3,-2⟩,⟨2,6,3⟩⟩,7⟩,
  ⟨⟨⟨-3,-2,6⟩,⟨6,-3,2⟩,⟨2,6,3⟩⟩,7⟩,
  ⟨⟨⟨3,2,-6⟩,⟨-6,3,-2⟩,⟨-2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨6,-3,2⟩,⟨-3,-2,6⟩,⟨-2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨-6,3,-2⟩,⟨3,2,-6⟩,⟨2,6,3⟩⟩,7⟩,
  ⟨⟨⟨6,-3,2⟩,⟨-3,-2,6⟩,⟨2,6,3⟩⟩,7⟩,
  ⟨⟨⟨-6,3,-2⟩,⟨3,2,-6⟩,⟨-2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨3,2,6⟩,⟨-6,3,2⟩,⟨-2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨-3,-2,-6⟩,⟨6,-3,-2⟩,⟨-2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨3,2,6⟩,⟨-6,3,2⟩,⟨2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨6,-3,-2⟩,⟨-3,-2,-6⟩,⟨2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨-6,3,2⟩,⟨3,2,6⟩,⟨-2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨6,-3,-2⟩,⟨-3,-2,-6⟩,⟨-2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨-6,3,2⟩,⟨3,2,6⟩,⟨2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨3,-6,2⟩,⟨2,3,6⟩,⟨-6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨-3,6,-2⟩,⟨-2,-3,-6⟩,⟨-6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨3,-6,2⟩,⟨2,3,6⟩,⟨6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨-2,-3,-6⟩,⟨-3,6,-2⟩,⟨6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨2,3,6⟩,⟨3,-6,2⟩,⟨-6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨-2,-3,-6⟩,⟨-3,6,-2⟩,⟨-6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨2,3,6⟩,⟨3,-6,2⟩,⟨6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨-6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨3,-6,-2⟩,⟨2,3,-6⟩,⟨6,2,3⟩⟩,7⟩,
  ⟨⟨⟨-3,6,2⟩,⟨-2,-3,6⟩,⟨6,2,3⟩⟩,7⟩,
  ⟨⟨⟨3,-6,-2⟩,⟨2,3,-6⟩,⟨-6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨-2,-3,6⟩,⟨-3,6,2⟩,⟨-6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨2,3,-6⟩,⟨3,-6,-2⟩,⟨6,2,3⟩⟩,7⟩,
  ⟨⟨⟨-2,-3,6⟩,⟨-3,6,2⟩,⟨6,2,3⟩⟩,7⟩,
  ⟨⟨⟨2,3,-6⟩,⟨3,-6,-2⟩,⟨-6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨3,6,2⟩,⟨-2,3,-6⟩,⟨-6,2,3⟩⟩,7⟩,
  ⟨⟨⟨-3,-6,-2⟩,⟨2,-3,6⟩,⟨-6,2,3⟩⟩,7⟩,
  ⟨⟨⟨3,6,2⟩,⟨-2,3,-6⟩,⟨6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨2,-3,6⟩,⟨-3,-6,-2⟩,⟨6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨-2,3,-6⟩,⟨3,6,2⟩,⟨-6,2,3⟩⟩,7⟩,
  ⟨⟨⟨2,-3,6⟩,⟨-3,-6,-2⟩,⟨-6,2,3⟩⟩,7⟩,
  ⟨⟨⟨-2,3,-6⟩,⟨3,6,2⟩,⟨6,-2,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨-6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨3,6,-2⟩,⟨-2,3,6⟩,⟨6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨-3,-6,2⟩,⟨2,-3,-6⟩,⟨6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨3,6,-2⟩,⟨-2,3,6⟩,⟨-6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨2,-3,-6⟩,⟨-3,-6,2⟩,⟨-6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨-2,3,6⟩,⟨3,6,-2⟩,⟨6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨2,-3,-6⟩,⟨-3,-6,2⟩,⟨6,-2,3⟩⟩,7⟩,
  ⟨⟨⟨-2,3,6⟩,⟨3,6,-2⟩,⟨-6,2,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨-2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨3,-2,-6⟩,⟨6,3,2⟩,⟨2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨-3,2,6⟩,⟨-6,-3,-2⟩,⟨2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨3,-2,-6⟩,⟨6,3,2⟩,⟨-2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨-6,-3,-2⟩,⟨-3,2,6⟩,⟨-2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨6,3,2⟩,⟨3,-2,-6⟩,⟨2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨-6,-3,-2⟩,⟨-3,2,6⟩,⟨2,-6,3⟩⟩,7⟩,
  ⟨⟨⟨6,3,2⟩,⟨3,-2,-6⟩,⟨-2,6,-3⟩⟩,7⟩,
  ⟨⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨3,-2,6⟩,⟨6,3,-2⟩,⟨-2,6,3⟩⟩,7⟩,
  ⟨⟨⟨-3,2,-6⟩,⟨-6,-3,2⟩,⟨-2,6,3⟩⟩,7⟩,
  ⟨⟨⟨3,-2,6⟩,⟨6,3,-2⟩,⟨2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨-6,-3,2⟩,⟨-3,2,-6⟩,⟨2,-6,-3⟩⟩,7⟩,
  ⟨⟨⟨6,3,-2⟩,⟨3,-2,6⟩,⟨-2,6,3⟩⟩,7⟩,
  ⟨⟨⟨-6,-3,2⟩,⟨-3,2,-6⟩,⟨-2,6,3⟩⟩,7⟩,
  ⟨⟨⟨6,3,-2⟩,⟨3,-2,6⟩,⟨2,-6,-3⟩⟩,7⟩]

def rules7 : List Rule := [
  ⟨⟨⟨0,1,1⟩,⟨0,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨0,1,3⟩,⟨⟨-1,-4,-8⟩,⟨4,7,-4⟩,⟨8,-4,1⟩⟩,9⟩,
    .split 1 (.split 2 (.dead 4653506 [131200,2752]) (.dead 1704386 [458816,1408]) (.dead 36176002 [10095746,3870146,854528])) (.dead 525889 [3145728,463104]) (.split 3 (.dead 1704066 [459200,2752]) (.jump 0 ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩ 2) (.split 2 (.dead 80347267 [39256515,9373443,266368]) (.dead 525570 [458752,131392]) (.dead 197698 [266370,131264]))),
    ⟨0,-2,1⟩,⟨-1,-1,-1⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨0,1,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨0,1,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 852096 [2228672,66048,132032],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,0,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,0,3⟩,⟨⟨28,-1,76⟩,⟨-41,68,16⟩,⟨-64,-44,23⟩⟩,81⟩,
    .split 2 (.dead 1507777 [131200,2752]) (.dead 524737 [458816,1408]) (.split 3 (.split 2 (.dead 209322115 [32768451,7865346,918848]) (.split 1 (.dead 45351044 [162333124,2427715,265344]) (.dead 131072 [459072,3136]) (.jump 0 ⟨⟨0,-1,0⟩,⟨-1,0,0⟩,⟨0,0,-1⟩⟩ 4)) (.dead 525634 [458816,131328])) (.dead 132417 [133953,590144]) (.dead 131264 [459136,2688])),
    ⟨3,-7,2⟩,⟨1,0,-1⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,0,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,0,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [721344,67584,3200],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 10485889 [1576065,1904065,853760]) (.dead 1769601 [393665,199809,1472]) (.split 3 (.dead 1704066 [459200,2752]) (.dead 1704066 [459008,1728]) (.split 2 (.dead 15073411 [10944963,1510531,4224]) (.dead 525570 [458752,131392]) (.dead 458944 [131456,4032]))),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 852096 [2228672,66048,132032],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 2 (.dead 524737 [458880,3968]) (.dead 524737 [458816,1408]) (.split 3 (.dead 32964738 [6816194,3081986,265664]) (.dead 525890 [131072,459072]) (.dead 131264 [459136,2688])),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,1,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 852096 [2228672,66048,132032],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,2,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 2 (.dead 1507777 [131200,2752]) (.dead 459201 [2049,64]) (.dead 5243009 [264384,199168]),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,3,4⟩,⟨⟨-2,-7,-26⟩,⟨-23,14,-2⟩,⟨14,22,-7⟩⟩,27⟩,
    .split 2 (.dead 1507777 [131200,2752]) (.split 0 (.dead 9568386 [11469250,198210,131712]) (.dead 26083458 [11403714,3409666,264256]) (.split 3 (.dead 1704194 [458816,4416]) (.split 2 (.dead 31195268 [38666692,13762627,2816]) (.dead 131072 [459072,3136]) (.dead 526466 [131264,459136])) (.dead 1704194 [458880,832]))) (.split 3 (.dead 32964738 [6816194,3081986,265664]) (.dead 525890 [131072,459072]) (.split 1 (.jump 0 ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩ 6) (.dead 1706818 [3145984,461824]) (.dead 78381187 [31392195,1509123,265408]))),
    ⟨-3,5,2⟩,⟨-1,0,-1⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,4,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 524416 [1573312,132864,264192],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,4,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 590272 [960,3520],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,4,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,5,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,5,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,5,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 1900673 [134273,3200]) (.dead 131072 [459072,3136]) (.split 3 (.dead 1704066 [459200,2752]) (.split 0 (.dead 34537603 [28836291,197890,133568]) (.split 2 (.dead 1704002 [459008,3072]) (.split 3 (.dead 273809541 [104530373,41421957,69184]) (.dead 458752 [131392,4352]) (.dead 525250 [458944,131456])) (.dead 1704002 [459200,2048])) (.dead 38011011 [11862467,3411075,66304])) (.split 2 (.dead 15073411 [10944963,1510531,4224]) (.dead 525570 [458752,131392]) (.dead 1245315 [459203,265347,192]))),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,6,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .split 1 (.dead 1900993 [960,3520]) (.dead 131072 [459072,3136]) (.split 3 (.dead 4653186 [131520,3968]) (.dead 1507458 [133442,256]) (.dead 9568386 [1509698,704])),
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,6,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,6,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨0,1,1⟩,⟨1,6,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 852096 [2228672,66048,132032],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,1,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,1,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨0,1,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,0,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,0,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,0,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,0,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 1310720 [852096,131584,197440],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 851968 [1310848,132224,198080],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,1,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 1310720 [852096,131584,197440],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,2,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458880 [131520,3968],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,3,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,4,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 720896 [131392,67520,2368],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,4,3⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,4,4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,5,0⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,5,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131200 [459200,2752],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,5,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,6,1⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 3538944 [460224,133120],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,6,2⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 131072 [459072,3136],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,6,5⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 458752 [131392,4352],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨⟨1,2,0⟩,⟨1,6,6⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩,0⟩,
    .dead 3539072 [459584,132736],
    ⟨0,0,0⟩,⟨0,0,0⟩⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cert7 : rules7.all (valid 7 lenses7 5) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem cover7 : covers 7 [3, 5, 6] rules7 := by
  decide +kernel

theorem solve7 {n : ℕ} {δ x y z : ℤ} (hn : 5<n)
    (hs : Squarefree (6*n+1)) (hδ : δ=1 ∨ δ= -1)
    (hr : (2*(6*(n:ℤ)+1))%7 ∈ ([3, 5, 6] : List ℤ))
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3) :
    success n δ :=
  solveBy (q:=5) (by decide) (by decide) hn hs hδ hr cover7 cert7 h hx

end PentaOrbit

namespace PentaOrbit

theorem orientedSplit {n : ℕ} {δ x y z : ℤ} (hn : 5<n)
    (hs : Squarefree (6*n+1)) (hδ : δ=1 ∨ δ= -1)
    (hp : (6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨ (6*n+1)%7 = 3 ∨
      (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6)
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=δ%3) :
    success n δ := by
  have f : (6*(n:ℤ)+1)%5 = 2 ∨ (6*(n:ℤ)+1)%5 = 3 ∨
      (6*(n:ℤ)+1)%7 = 3 ∨ (6*(n:ℤ)+1)%7 = 5 ∨ (6*(n:ℤ)+1)%7 = 6 := by
    exact_mod_cast hp
  rcases f with hf|hf|hf|hf|hf
  · apply solve5 hn hs hδ _ h hx
    rw [Int.mul_emod,hf]; decide
  · apply solve5 hn hs hδ _ h hx
    rw [Int.mul_emod,hf]; decide
  · apply solve7 hn hs hδ _ h hx
    rw [Int.mul_emod,hf]; decide
  · apply solve7 hn hs hδ _ h hx
    rw [Int.mul_emod,hf]; decide
  · apply solve7 hn hs hδ _ h hx
    rw [Int.mul_emod,hf]; decide

end PentaOrbit

theorem OMA.solution : OMA.R_oeis_a160325_R1_H2_R1.H1 := by
  intro n hn hs hp x y z h hx _ _ _
  obtain ⟨u,v,w,hq,hr,hb⟩ := PentaOrbit.orientedSplit
    (by omega) hs (δ:=1) (by decide) hp h hx
  exact ⟨u,v,w,hq,by omega,by omega⟩
