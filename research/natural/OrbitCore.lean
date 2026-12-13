import Original

/-!
# Projective certificates for further primes

Standalone version of the geometric part of the reduction, reusing the
three-square theorem in that file. All definitions used to replay the
tables are public. The verifier uses canonical projective representatives,
blocks of 32 states and expanded slots for axes and ranks. It needs the
outgoing maps only in directions actually used by a nonempty cell.
-/

/- Integer vector calculations for the square, pentagonal and hexagonal problem. -/
namespace Projective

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

def M.tr (A : M) : M := ⟨A.c₁, A.c₂, A.c₃⟩

def red (v : V) (p : ℤ) : V := ⟨v.x%p,v.y%p,v.z%p⟩

def norm (v : V) : ℤ := v.dot v

def Primitive (t : V) : Prop := ∃ u : V, u.dot t = 1

theorem V.ext {x y : V} (a : x.x=y.x) (b : x.y=y.y) (c : x.z=y.z) : x=y := by
  cases x
  cases y
  simp_all

theorem sqs (v : V) : norm v=v.x^2+v.y^2+v.z^2 := by simp [norm,V.dot,sq]

theorem ev_mul (A B : M) (x : V) : (A.mul B).ev x=A.ev (B.ev x) := by
  apply V.ext <;> simp only [M.mul,M.ev,V.row,V.dot,M.c₁,M.c₂,M.c₃] <;> ring

theorem dot_row (r x : V) (A : M) : (r.row A).dot x=r.dot (A.ev x) := by
  simp only [V.dot,V.row,M.ev,M.c₁,M.c₂,M.c₃]
  ring

theorem transpose (A : M) (x v : V) : (A.ev x).dot v=x.dot (A.tr.ev v) := by
  simp only [M.ev,V.dot,M.tr,M.c₁,M.c₂,M.c₃]
  ring

theorem dot_scale (t u : V) (s : ℤ) : (t.scale s).dot u=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem right_scale (t u : V) (s : ℤ) : t.dot (u.scale s)=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem dot_add (u v t : V) : (u.add v).dot t=u.dot t+v.dot t := by
  simp only [V.dot,V.add]
  ring

theorem norm_scale (x : V) (s : ℤ) : norm (x.scale s)=s^2*norm x := by
  rw [norm,dot_scale,right_scale,norm,sq,mul_assoc]

theorem ev_scale (A : M) (d : ℤ) (x : V) : (A.scale d).ev x=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, M.scale, V.dot, V.scale] <;> ring

theorem scale_ev (A : M) (x : V) (d : ℤ) : A.ev (x.scale d)=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, V.dot, V.scale] <;> ring

theorem ev_id (x : V) : ident.ev x=x := by
  simp [ident,M.ev,V.dot]

theorem similar {A : M} {k : ℤ} (h : A.tr.mul A=ident.scale k) (x : V) :
    norm (A.ev x)=k*norm x := by
  rw [norm,transpose,←ev_mul,h,ev_scale,ev_id,right_scale,norm]

end Projective

/-
A primitive integral point on every sphere of norm 12n+2.
Lift a squarefree norm by conjugation with prime-norm quaternions.
Choosing the sign of a unit coordinate keeps the point primitive.
-/
namespace Projective

theorem of_sf {v : V} {m : ℕ} (e : norm v=m) (sf : Squarefree m) :
    Primitive v := by
  let d : ℤ := Int.gcd v.y v.z
  let g := Int.gcd v.x d
  have gx : (g:ℤ) ∣ v.x := Int.gcd_dvd_left _ _
  have gd : (g:ℤ) ∣ d := Int.gcd_dvd_right _ _
  have gy : (g:ℤ) ∣ v.y := gd.trans (Int.gcd_dvd_left _ _)
  have gz : (g:ℤ) ∣ v.z := gd.trans (Int.gcd_dvd_right _ _)
  have dv : (g:ℤ)*(g:ℤ) ∣ (m:ℤ) := by
    rw [←e,sqs,sq,sq,sq]
    exact dvd_add (dvd_add (mul_dvd_mul gx gx) (mul_dvd_mul gy gy)) (mul_dvd_mul gz gz)
  have one : g=1 := Nat.isUnit_iff.mp (sf g (by exact_mod_cast dv))
  let s := Int.gcdB v.x d
  refine ⟨⟨v.x.gcdA d, s*v.y.gcdA v.z, s*v.y.gcdB v.z⟩,?_⟩
  have h : (1:ℤ)=v.x*(v.x.gcdA d)+d*s := by
    rw [←Int.gcd_eq_gcd_ab]
    exact_mod_cast one.symm
  have hh : d=v.y*v.y.gcdA v.z+v.z*v.y.gcdB v.z := Int.gcd_eq_gcd_ab _ _
  simp only [V.dot]
  linear_combination -h-s*hh

theorem permute {v : V} (h : Primitive v) {p : ℤ} (hp : Prime p) :
    ∃ t, Primitive t ∧ norm t=norm v ∧ ¬p ∣ t.x := by
  obtain ⟨u,hu⟩ := h
  by_cases x : p ∣ v.x
  · by_cases y : p ∣ v.y
    · have z : ¬p ∣ v.z := by
        intro hz
        apply hp.not_dvd_one
        rw [←hu]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
          (dvd_mul_of_dvd_right hz _)
      refine ⟨⟨v.z,v.y,v.x⟩,⟨⟨u.z,u.y,u.x⟩,?_⟩,?_,z⟩
      · simp only [V.dot] at hu ⊢
        linear_combination hu
      · rw [sqs,sqs]
        ring
    refine ⟨⟨v.y,v.x,v.z⟩,⟨⟨u.y,u.x,u.z⟩,?_⟩,?_,y⟩
    · simpa only [V.dot,add_comm (u.x*v.x)] using hu
    · rw [sqs,sqs]
      ring
  exact ⟨v,⟨u,hu⟩,rfl,x⟩

theorem split_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ 0<a^2+b^2 ∧ a^2+b^2<p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have no (w : ℕ) : p ≠ w^2 := fun e => hp.prime.not_isSquare ⟨w,by rwa [←sq]⟩
  by_cases u : a^2+b^2=0
  · exact ⟨a,c,b,d,by omega,by have := no d;omega,by have := no c;omega⟩
  by_cases v : c^2+d^2=0
  · exact ⟨a,c,b,d,by omega,by have := no b;omega,by have := no a;omega⟩
  exact ⟨a,b,c,d,h,by omega,by omega⟩

def quat (a b c d : ℤ) : M :=
  ⟨⟨a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c)⟩,
   ⟨2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b)⟩,
   ⟨2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2⟩⟩

set_option maxHeartbeats 2400000 in
theorem quat_mul (a b c d : ℤ) :
    (quat a b c d).tr.mul (quat a b c d) = ident.scale ((a^2+b^2+c^2+d^2)^2) := by
  simp only [quat,M.tr,M.mul,ident,M.scale,V.row,V.dot,M.c₁,M.c₂,M.c₃,V.scale,M.mk.injEq,V.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> ring

theorem choose_quat {p : ℕ} (hp : p.Prime) (hp2 : ¬(p:ℤ) ∣ 2) :
    ∃ A : M, A.tr.mul A=ident.scale ((p:ℤ)^2) ∧ ¬(p:ℤ) ∣ A.u.x := by
  obtain ⟨a,b,c,d,h,lo,hi⟩ := split_prime p hp
  have e : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast h
  refine ⟨quat a b c d,by rw [quat_mul,e],?_⟩
  intro hd
  have dv : (p:ℤ) ∣ 2*((a:ℤ)^2+b^2) := by
    rw [show 2*((a:ℤ)^2+b^2)=p+(quat a b c d).u.x by rw [←e]; dsimp [quat]; ring]
    exact dvd_add (dvd_refl _) hd
  have d' := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).resolve_left hp2
  exact (not_le_of_gt hi) (Nat.le_of_dvd lo (by exact_mod_cast d'))

theorem primitive_image {A : M} {v : V} {p : ℤ} (hp : Prime p)
    (id : A.tr.mul A=ident.scale (p^2)) (h : Primitive v) (nd : ¬p ∣ (A.ev v).x) :
    Primitive (A.ev v) := by
  obtain ⟨w,hw⟩ := h
  have gcd : IsCoprime (p^2) (A.ev v).x := (hp.coprime_iff_not_dvd.mpr nd).pow_left
  obtain ⟨s,t,e⟩ := gcd
  have dot : (A.ev w).dot (A.ev v)=p^2 := by
    rw [transpose,←ev_mul,id,ev_scale,ev_id,right_scale,hw,mul_one]
  refine ⟨((A.ev w).scale s).add ⟨t,0,0⟩,?_⟩
  rw [dot_add,dot_scale,dot]
  simpa [V.dot] using e

theorem primitive_mul {v : V} {p : ℕ} (hp : p.Prime) (hp2 : ¬(p:ℤ) ∣ 2)
    (h : Primitive v) : ∃ t, Primitive t ∧ norm t=(p:ℤ)^2*norm v := by
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x,px,ex,nx⟩ := permute h prime
  obtain ⟨A,id,nd⟩ := choose_quat hp hp2
  by_cases u : (p:ℤ) ∣ (A.ev x).x
  · let y : V := ⟨-x.x,x.y,x.z⟩
    have py : Primitive y := by
      obtain ⟨w,hw⟩ := px
      exact ⟨⟨-w.x,w.y,w.z⟩,by simpa [V.dot,y] using hw⟩
    have ey : norm y=norm x := by simp [sqs,y]
    refine ⟨A.ev y,primitive_image prime id py ?_,by rw [similar id,ey,ex]⟩
    intro f
    have e : (A.ev x).x-(A.ev y).x=2*(A.u.x*x.x) := by dsimp [y,M.ev,V.dot];ring
    have g := dvd_sub u f
    rw [e] at g
    exact nx ((prime.dvd_or_dvd ((prime.dvd_or_dvd g).resolve_left hp2)).resolve_left nd)
  exact ⟨A.ev x,primitive_image prime id px u,by rw [similar id,ex]⟩

theorem lift_all {v : V} (h : Primitive v) (s : ℕ) (hs : s%2=1) :
    ∃ t, Primitive t ∧ norm t=(s:ℤ)^2*norm v := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases f : s=1
    · exact ⟨v,h,by simp [f]⟩
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd f
    have hp2 : ¬(p:ℤ) ∣ 2 := by
      intro d
      have u := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp d)
      rw [u] at hps
      omega
    let k := s/p
    have e : s=p*k := (Nat.mul_div_cancel' hps).symm
    have hk : k%2=1 := by
      have : (p%2)*(k%2)%2=1 := (Nat.mul_mod p k 2).symm.trans (e ▸ hs)
      by_contra h0
      simp [show k%2=0 by omega] at this
    obtain ⟨w,pw,ew⟩ := ih k (Nat.div_lt_self (by omega) hp.one_lt) hk
    obtain ⟨t,pt,et⟩ := primitive_mul hp hp2 pw
    refine ⟨t,pt,?_⟩
    rw [et,ew,e,Nat.cast_mul]
    ring

theorem primitive_sphere (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 := by
  obtain ⟨m,s,e,sf⟩ := Nat.sq_mul_squarefree (12*n+2)
  have hs : s%2=1 := by
    by_contra h
    obtain ⟨t, rfl⟩ : ∃ t, s=2*t := ⟨s/2,by omega⟩
    have : 4*(t^2*m)=12*n+2 := by rw [←e];ring
    omega
  have hm : m%4=2 := by
    have g : s^2%4=1 := by
      rw [Nat.pow_mod]
      rcases (show s%4=1 ∨ s%4=3 by omega) with h|h <;> rw [h]
    have k := Nat.mul_mod (s^2) m 4
    rw [e,g] at k
    omega
  obtain ⟨x,y,z,h⟩ := OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.Legendre.three_squares_squarefree m sf (by omega)
  let v : V := ⟨x,y,z⟩
  have hv : norm v=m := by rw [sqs];dsimp [v];exact_mod_cast h
  obtain ⟨t,pt,et⟩ := lift_all (of_sf hv sf) s hs
  refine ⟨t,pt,?_⟩
  rw [et,hv]
  exact_mod_cast e

end Projective

/-
# Three-square coordinates and normalization

Odd coordinates come first. We may orient them so their residues modulo
four are both one higher than the third coordinate. Only two residue
vectors are then possible. We still have the two symmetries given by
interchanging the odd coordinates or negating the even coordinate.
-/

namespace Projective
open OeisA160324

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z=n

theorem poly (k t : ℕ) :
    2*(polygonalNumber k t:ℤ)=((k-2:ℕ):ℤ)*t*((t:ℤ)-1)+2*t := by
  have h : 2*((t*(t-1)/2:ℕ):ℤ)=(t:ℤ)*((t:ℤ)-1) := by
    have f : 2*(t*(t-1)/2)=t*(t-1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
    have g : 2*((t*(t-1)/2:ℕ):ℤ)=((t*(t-1):ℕ):ℤ) := by exact_mod_cast f
    cases t with
    | zero => simp
    | succ t =>
      rw [g,Nat.add_sub_cancel]
      push_cast
      ring
  simp only [polygonalNumber,Nat.cast_add,Nat.cast_mul]
  linear_combination ((k-2:ℕ):ℤ)*h

-- Bounding the three indices adapts the merged finite proof by @Williamnowak.
theorem counted {n : ℕ} (h : Good n) : 0<OeisA160324.a n := by
  obtain ⟨x,y,z,e⟩ := h
  have p := poly 5 y
  have q := poly 6 z
  change 2*(OeisA160324.pentagonal y:ℤ)=3*(y:ℤ)*(y-1)+2*y at p
  change 2*(hexagonal z:ℤ)=4*(z:ℤ)*(z-1)+2*z at q
  have hy : y^2 ≤ OeisA160324.pentagonal y := by
    have l : (y:ℤ)≤(y:ℤ)^2 := by exact_mod_cast (by simpa [sq] using Nat.le_mul_self y : y≤y^2)
    exact_mod_cast (show (y:ℤ)^2≤(OeisA160324.pentagonal y:ℤ) by nlinarith only [p,l])
  have hz : z^2 ≤ hexagonal z := by
    have l : (z:ℤ)≤(z:ℤ)^2 := by exact_mod_cast (by simpa [sq] using Nat.le_mul_self z : z≤z^2)
    exact_mod_cast (show (z:ℤ)^2≤(hexagonal z:ℤ) by nlinarith only [q,l])
  have ux := Nat.le_sqrt'.mpr (show x^2≤n by omega)
  have uy := Nat.le_sqrt'.mpr (show y^2≤n by omega)
  have uz := Nat.le_sqrt'.mpr (show z^2≤n by omega)
  by_contra! no
  have h0 := Nat.eq_zero_of_le_zero no
  unfold OeisA160324.a at h0
  simp only [Finset.sum_eq_zero_iff,Finset.mem_range] at h0
  have g := h0 x (by omega) y (by omega) z (by omega)
  rw [if_pos e] at g
  omega

theorem squares {n : ℕ} {x u v : ℤ} (eq : 24*(n:ℤ)+4=24*x^2+u^2+3*v^2)
    (hu : u%6=5) (hv : v%4=3) (lu : -1≤u) (lv : -1≤v) : Good n := by
  let y := ((u+1)/6).toNat
  let z := ((v+1)/4).toNat
  have a : u=6*(y:ℤ)-1 := by dsimp [y];omega
  have b : v=4*(z:ℤ)-1 := by dsimp [z];omega
  rw [a,b] at eq
  have p := poly 5 y
  have q := poly 6 z
  change 2*(OeisA160324.pentagonal y:ℤ)=3*(y:ℤ)*(y-1)+2*y at p
  change 2*(hexagonal z:ℤ)=4*(z:ℤ)*(z-1)+2*z at q
  refine ⟨x.natAbs,y,z,?_⟩
  have g : (x.natAbs:ℤ)^2+(OeisA160324.pentagonal y:ℤ)+(hexagonal z:ℤ)=n := by
    rw [Int.natCast_natAbs,sq_abs]
    apply mul_left_cancel₀ (by decide : (24:ℤ)≠0)
    linear_combination -eq+12*p+12*q
  exact_mod_cast g

def J : V := ⟨1,1,0⟩
def K : V := ⟨3,3,2⟩

structure Pt (n : ℕ) (t : V) : Prop where
  eqn : norm t=12*(n:ℤ)+2
  par : red t 4=J ∨ red t 4=K

theorem even_sq (t : ℤ) : t^2%4=t%2 := by
  rw [sq,Int.mul_emod]
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with e|e|e|e <;> rw [e] <;> omega

theorem sort_seed (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 ∧
    t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=0 := by
  obtain ⟨t,ht,e⟩ := primitive_sphere n
  have g := congrArg (·%4) e
  rw [sqs,Int.add_emod (t.x^2+t.y^2),Int.add_emod (t.x^2),even_sq,even_sq,even_sq] at g
  obtain ⟨w,hw⟩ := ht
  by_cases a : t.x%2=0
  · refine ⟨⟨t.z,t.y,t.x⟩,⟨⟨w.z,w.y,w.x⟩,?_⟩,?_,?_,?_,a⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  by_cases b : t.y%2=0
  · refine ⟨⟨t.x,t.z,t.y⟩,⟨⟨w.x,w.z,w.y⟩,?_⟩,?_,?_,?_,b⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  exact ⟨t,⟨w,hw⟩,e,by omega,by omega,by omega⟩

theorem turn {a c : ℤ} (ha : a%2=1) (hc : c%2=0) :
    ∃ b : ℤ, (b=a ∨ b= -a) ∧ b%4=c%4+1 := by
  by_cases h : a%4=c%4+1
  · exact ⟨a,Or.inl rfl,h⟩
  exact ⟨-a,Or.inr rfl,by omega⟩

theorem start (n : ℕ) : ∃ t, Pt n t ∧ Primitive t := by
  obtain ⟨t,⟨w,hw⟩,e,ha,hb,hc⟩ := sort_seed n
  obtain ⟨a,sa,pa⟩ := turn ha hc
  obtain ⟨b,sb,pb⟩ := turn hb hc
  refine ⟨⟨a,b,t.z⟩,⟨?_,?_⟩,?_⟩
  · rw [sqs]
    rw [sqs] at e
    rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> simpa using e
  · simp only [red,J,K,V.mk.injEq]
    omega
  · rcases sa with rfl|rfl <;> rcases sb with rfl|rfl
    · exact ⟨w,hw⟩
    · exact ⟨⟨w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩

end Projective

/- Integral similarities acting on the two residue classes modulo four. -/
namespace Projective

theorem red_dot {t u : V} {m : ℤ} (h : red t m = red u m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : red t m = red u m) (A : M) :
    red (A.ev t) m = red (A.ev u) m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_self (v : V) (m : ℤ) : red (red v m) m = red v m := by
  simp [red]

theorem scale2 (t : V) (s k : ℤ) : (t.scale s).scale k=t.scale (s*k) := by
  simp [V.scale,mul_assoc]

theorem red_right {t u : V} {p : ℤ} (e : red t p=red u p) (c : ℤ) :
    red (t.scale c) p=red (u.scale c) p := by
  have h : t.x ≡ u.x [ZMOD p] := congrArg V.x e
  have i : t.y ≡ u.y [ZMOD p] := congrArg V.y e
  have j : t.z ≡ u.z [ZMOD p] := congrArg V.z e
  exact V.ext (h.mul_right c) (i.mul_right c) (j.mul_right c)

theorem red_factor (t : V) {p k : ℤ} (h : k%p=1%p) : red (t.scale k) p=red t p := by
  have f : k ≡ 1 [ZMOD p] := h
  apply V.ext <;> simp only [red,V.scale]
  · simpa [Int.ModEq] using f.mul_left t.x
  · simpa [Int.ModEq] using f.mul_left t.y
  · simpa [Int.ModEq] using f.mul_left t.z

theorem red_zero (d : ℤ) (t : V) : red (t.scale d) d=V.zero := by
  simp [red,V.scale,V.zero]

theorem get_scale {d : ℤ} {t : V} (e : red t d=V.zero) :
    ∃ y : V, t=y.scale d := by
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.x%d=0 from congrArg V.x e)
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.y%d=0 from congrArg V.y e)
  obtain ⟨c,hc⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.z%d=0 from congrArg V.z e)
  exact ⟨⟨a,b,c⟩,V.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _)) (hc.trans (mul_comm _ _))⟩

theorem left_red {a b p : ℤ} (f : a ≡ b [ZMOD p]) (t : V) :
    red (t.scale a) p=red (t.scale b) p :=
  V.ext (f.mul_left _) (f.mul_left _) (f.mul_left _)

theorem red_norm {t u : V} {m : ℤ} (h : red t m=red u m) :
    norm t ≡ norm u [ZMOD m] := by
  have comm : u.dot t=t.dot u := by dsimp [V.dot];ring
  have g := red_dot h u
  rw [comm] at g
  exact (red_dot h t).trans g

theorem add_red {t u v w : V} {m : ℤ} (h : red t m=red u m) (g : red v m=red w m) :
    red (t.add v) m=red (u.add w) m := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact V.ext (x.add (congrArg V.x g)) (y.add (congrArg V.y g)) (z.add (congrArg V.z g))

theorem cancel_scale {t u : V} {d : ℤ} (h : t.scale d=u.scale d) (hd : d≠0) : t=u :=
  V.ext (mul_right_cancel₀ hd (congrArg V.x h)) (mul_right_cancel₀ hd (congrArg V.y h))
    (mul_right_cancel₀ hd (congrArg V.z h))

def form (d : ℤ) (A : M) : Bool :=
  decide (A.tr.mul A=ident.scale (d^2)) && decide (d%2=1) &&
    (decide (red (A.ev J) 4=red (J.scale d) 4) || decide (red (A.ev J) 4=red (K.scale d) 4)) &&
    (decide (red (A.ev K) 4=red (J.scale d) 4) || decide (red (A.ev K) 4=red (K.scale d) 4))

theorem back {A : M} {d : ℤ} {t y : V} (f : form d A) (e : A.ev t=y.scale d) :
    A.tr.ev y=t.scale d := by
  simp only [form,Bool.and_eq_true,decide_eq_true_eq] at f
  apply cancel_scale (d:=d) _ (by have := f.1.1.2;omega)
  rw [←scale_ev,←e,←ev_mul,f.1.1.1,ev_scale,ev_id,scale2,sq]

theorem forward {A : M} {d : ℤ} {t y : V} {n : ℕ} (f : form d A)
    (h : Pt n t) (e : A.ev t=y.scale d) : Pt n y := by
  simp only [form,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨fa,odd⟩,fj⟩,fk⟩ := f
  have hd : d≠0 := by omega
  constructor
  · have g := similar fa t
    rw [e,norm_scale,h.eqn] at g
    exact mul_left_cancel₀ (pow_ne_zero _ hd) g
  have h4 : (d*d)%4=(1:ℤ)%4 := by
    rw [Int.mul_emod]
    rcases (show d%4=1 ∨ d%4=3 by omega) with g|g <;> rw [g] <;> decide
  have ok {a b : V} (ha : red t 4=a) (hb : red (A.ev a) 4=red (b.scale d) 4) :
      red y 4=red b 4 := by
    have l := red_ev (red_self t 4) A
    rw [ha,e,hb] at l
    have r := red_right l d
    rw [scale2,scale2,red_factor _ h4,red_factor _ h4] at r
    exact r.symm
  rcases h.par with q|q
  · rcases fj with g|g
    · exact Or.inl (ok q g)
    · exact Or.inr (ok q g)
  rcases fk with g|g
  · exact Or.inl (ok q g)
  · exact Or.inr (ok q g)

theorem unit_move {t : V} {n : ℕ} {A : M} (h : Pt n t) (f : form 1 A) : Pt n (A.ev t) :=
  forward f h (by simp [V.scale])

theorem unit_primitive {t : V} {A : M} (h : Primitive t) (f : form 1 A) : Primitive (A.ev t) := by
  obtain ⟨w,hw⟩ := h
  have b := back (t:=t) (y:=A.ev t) f (by simp [V.scale])
  exact ⟨A.ev w,by rw [transpose,b,right_scale,hw,one_mul]⟩

def Line (p : ℤ) (t r : V) : Prop := ∃ k : ℤ, red t p=red (r.scale k) p

theorem Line.symm_map {p : ℤ} {t r : V} (h : Line p t r) (A : M) :
    Line p (A.ev t) (A.ev r) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,by rw [←scale_ev];exact red_ev h A⟩

theorem Line.trans {p : ℤ} {t r x : V} (h : Line p t r) (g : Line p r x) : Line p t x := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨l*k,?_⟩
  rw [h,red_right g,scale2]

theorem Line.divisible {p : ℤ} {t r : V} (h : Line p t r) (e : red r p=V.zero) :
    red t p=V.zero := by
  obtain ⟨k,h⟩ := h
  have f := red_right (e.trans (show V.zero=red V.zero p by simp [V.zero,red])) k
  rw [h,f]
  simp [red,V.zero,V.scale]

theorem Line.unscale {p d a : ℤ} {t r : V} (g : (d*a)%p=1%p)
    (h : Line p (t.scale d) r) : Line p t r := by
  apply Line.trans _ h
  exact ⟨a,by rw [scale2,red_factor _ g]⟩

def Tag (p : ℤ) (t w r : V) : Prop := red t 3=w ∧ Line p t r

theorem move_p {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t) (e : Tag p t w r)
    (g : (p*b)%3=1) {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    ∃ y, Pt n y ∧ A.ev t=y.scale p ∧ red (A.tr.ev y) p=V.zero ∧
      red y 3=red ((A.ev w).scale b) 3 := by
  obtain ⟨y,eq⟩ := get_scale ((e.2.symm_map A).divisible d)
  refine ⟨y,forward f h eq,eq,by rw [back f eq,red_zero],?_⟩
  have l := red_ev (red_self t 3) A
  rw [e.1,eq] at l
  rw [red_right l b,scale2,red_factor _ (show (p*b)%3=1%3 from g)]

end Projective

/-
# The two sign conditions

A test has rows r,s,h with 3r(t)^2+s(t)^2+2h(t)^2=6‖t‖².
Use u = -r(t), v = -s(t)/3 and x = h(t)/6. If n is missed,
at least one of r(t),s(t) must be strictly positive.
-/
namespace Projective

def tests : List M := [
  ⟨⟨-1,0,-1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨-1,0,-1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,1,1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩]

def testShape (A : M) : Bool :=
  decide (A.tr.mul ⟨A.u.scale 3,A.v,A.w.scale 2⟩=ident.scale 6) &&
    [J,K].all fun x => decide (A.u.dot x%2=1) && decide (A.v.dot x%4=3) &&
                      decide (A.w.dot x%2=0)

theorem shapes : tests.all testShape := by decide +kernel

def pass (w : V) (A : M) : Bool := decide (red (A.ev w) 3=⟨1,0,0⟩)

def clauses (w : V) : List (V × V) :=
  (tests.filter (pass w)).map fun A => (A.u,A.v)

def Forces (L : List (V × V)) (t : V) : Prop :=
  ∀ q ∈ L, 0<q.1.dot t ∨ 0<q.2.dot t

theorem sign_eq {A : M} (ok : testShape A) (t : V) :
    3*(A.u.dot t)^2+(A.v.dot t)^2+2*(A.w.dot t)^2=6*norm t := by
  let S : M := ⟨A.u.scale 3,A.v,A.w.scale 2⟩
  have g : A.tr.mul S=ident.scale 6 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  have e : (A.ev t).dot (S.ev t)=6*norm t := by
    rw [transpose,←ev_mul,g,ev_scale,ev_id,right_scale,norm]
  rw [←e]
  simp only [S,M.ev,V.dot,V.scale]
  ring

theorem sign_res {n : ℕ} {t : V} (pt : Pt n t) {A : M} (ok : testShape A) :
    A.u.dot t%2=1 ∧ A.v.dot t%4=3 ∧ A.w.dot t%2=0 := by
  have mem : red t 4 ∈ [J,K] := by simpa using pt.par
  have j := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  have v : A.v.dot (red t 4)%4=A.v.dot t%4 := red_dot (red_self t 4) _
  have u : A.u.dot (red t 4)%4=A.u.dot t%4 := red_dot (red_self t 4) _
  have w : A.w.dot (red t 4)%4=A.w.dot t%4 := red_dot (red_self t 4) _
  omega

theorem signs {n : ℕ} {t w : V} (pt : Pt n t) (e : red t 3=w)
    (bad : ¬Good n) : Forces (clauses w) t := by
  rintro q hq
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ha,hg⟩ := List.mem_filter.mp ha
  have ok := List.all_eq_true.mp shapes A ha
  have eq := sign_eq ok t
  rw [pt.eqn] at eq
  have r := sign_res pt ok
  have f : red (A.ev t) 3=⟨1,0,0⟩ := by
    rw [←red_ev (red_self t 3) A,e]
    exact of_decide_eq_true hg
  simp only [red,M.ev,V.mk.injEq] at f
  change 0<A.u.dot t ∨ 0<A.v.dot t
  by_contra! h
  let x := A.w.dot t/6
  let v := -(A.v.dot t/3)
  have k : A.w.dot t=6*x := by dsimp [x];omega
  have l : A.v.dot t= -3*v := by dsimp [v];omega
  apply bad
  refine squares (x:=x) (u:= -A.u.dot t) (v:=v) ?_ (by omega) (by omega) (by omega) (by omega)
  rw [k,l] at eq
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination -eq

def pull (A : M) (q : V × V) := (q.1.row A,q.2.row A)

theorem pulled {x y : V} {L : List (V × V)} {d : ℤ} {A : M}
    (e : A.ev x=y.scale d) (hd : 0<d) (h : Forces L y) : Forces (L.map (pull A)) x := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  simp only [pull,dot_row,e,right_scale]
  exact (h z hz).imp (mul_pos hd) (mul_pos hd)

def remote (w : V) (A : M) (b : ℤ) :=
  (clauses (red ((A.ev w).scale b) 3)).map (pull A)

theorem foreign {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t)
    (e : Tag p t w r) (bad : ¬ Good n) (g : (p*b)%3=1) (hp : 0<p)
    {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    Forces (remote w A b) t := by
  obtain ⟨y,py,eq,_,wy⟩ := move_p h e g f d
  exact pulled eq hp (signs py wy bad)

theorem Forces.join {L R : List (V × V)} {x : V} (h : Forces L x) (g : Forces R x) :
    Forces (L++R) x := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (g q)

end Projective

/- Linear certificates for sign obstructions. -/
namespace Projective

def Positive (v : V) (C : List V) : Prop := ∀ r ∈ C, 0 < r.dot v

def witness (a b c d : V) (w x y z : ℤ) : Bool :=
  decide (0 < w) && decide (0 ≤ x) && decide (0 ≤ y) && decide (0 ≤ z) &&
  decide ((((a.scale w).add (b.scale x)).add (c.scale y)).add (d.scale z) = V.zero)

theorem witness_false {a b c d : V} {w x y z : ℤ} {t : V}
    (ha : 0 < a.dot t) (hb : 0 < b.dot t) (hc : 0 < c.dot t) (hd : 0 < d.dot t)
    (h : witness a b c d w x y z) : False := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hw,hx⟩,hy⟩,hz⟩,e⟩
  have g := congrArg (fun i : V => i.dot t) e
  rw [dot_add,dot_add,dot_add,dot_scale,dot_scale,dot_scale,dot_scale] at g
  have q := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hw ha) (mul_nonneg hx hb.le))
      (mul_nonneg hy hc.le)) (mul_nonneg hz hd.le)
  rw [g] at q
  simp [V.zero,V.dot] at q

/-- Up to four indices. Use the minors or the Gram
identity to recover the integer weights, then verify them directly. -/
def circuit (C : List V) (E : V) (w : ℕ) : Bool :=
  let a := C[w%64]?.getD E
  let b := C[(w >>> 6)%64]?.getD E
  let c := C[(w >>> 12)%64]?.getD E
  let d := C[(w >>> 18)%64]?.getD E
  if (w >>> 12)%64 = 63 then
    witness a b c d (b.dot b) (-(a.dot b)) 0 0
  else if (w >>> 18)%64 = 63 then
    let f := a.cross b
    witness a b c d ((b.cross c).dot f) ((c.cross a).dot f) (f.dot f) 0
  else
    let f := a.cross b
    let g := c.cross d
    witness a b c d |b.dot g| |a.dot g| |d.dot f| |c.dot f|

def conflict (C : List V) (w : ℕ) : Bool :=
  match C with
  | [] => false
  | a::as => circuit (a::as) a w

theorem conflict_false {C : List V} {v : V} {w : ℕ}
    (h : Positive v C) (g : conflict C w) : False := by
  cases C with
  | nil => contradiction
  | cons E D =>
  let C := E::D
  change circuit C E w = true at g
  have ok (i : ℕ) : 0 < (C[i]?.getD E).dot v := by
    cases e : C[i]? with
    | none => exact h E (List.mem_cons_self ..)
    | some r => exact h r (List.mem_of_getElem? e)
  unfold circuit at g
  dsimp only at g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  exact witness_false (ok _) (ok _) (ok _) (ok _) g

/-- The two data fields store homogeneous inequalities and the leaf certificate. -/
structure Cell where
  rows : List V
  code : ℕ

def Cell.rank (c : Cell) : ℕ := c.code%256
def Cell.lane (c : Cell) : ℕ := (c.code >>> 8)%4
def Cell.axis (c : Cell) : V :=
  ⟨((c.code >>> 10)%262144 : ℕ)-(131072:ℤ),
   ((c.code >>> 28)%262144 : ℕ)-(131072:ℤ),
   ((c.code >>> 46)%262144 : ℕ)-(131072:ℤ)⟩

structure Tree where
  nodes : ℕ
  cuts : List V
  leaves : List ℕ

def branch (q : V × V) (i : ℕ) :=
  if i%2=0 then (q.1, some q.2) else (q.2, some q.1)

def splitAt (F : List (V × V)) (cuts : List V) (i : ℕ) : V × Option V :=
  let q := if i<24 then
    match F[i/2]? with
    | some z => branch z i
    | none => (V.zero,none)
  else (cuts[i-24]?.getD V.zero, none)
  if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)

def reject (q : V × Option V) (L : List V) : List V :=
  (q.1.scale (-1)) :: (q.2.toList ++ L)

theorem odd_row {n : ℕ} {t a : V} (pt : Pt n t) (e : (a.x+a.y)%2=1) :
    a.dot t≠0 := by
  have g : red t 2=red J 2 := by
    have f := pt.par
    simp only [red,J,K,V.mk.injEq] at f ⊢
    omega
  have r : a.dot t%2=a.dot J%2 := red_dot g _
  rw [show a.dot J=a.x+a.y by simp [V.dot,J],e] at r
  intro k
  rw [k] at r
  contradiction

theorem branch_forced {t : V} {F : List (V × V)} (h : Forces F t)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    (q.1.x+q.1.y)%2=1 ∧ (0<q.1.dot t ∨ Positive t q.2.toList) := by
  have aux (q : V × Option V) (g : 0<q.1.dot t ∨ Positive t q.2.toList) :
      let u := if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)
      (u.1.x+u.1.y)%2=1 ∧ (0<u.1.dot t ∨ Positive t u.2.toList) := by
    dsimp only
    split
    · exact ⟨by assumption,g⟩
    simp [Positive]
  unfold splitAt
  apply aux
  split
  · split
    next z hz =>
      have k := h z (List.mem_of_getElem? hz)
      unfold branch
      split
      · simpa [Positive] using k
      · simpa [Positive] using k.symm
    · simp [Positive]
  · simp [Positive]

theorem alternatives {n : ℕ} {t : V} {F : List (V × V)} {L : List V}
    (pt : Pt n t) (h : Forces F t) (g : Positive t L)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    Positive t (q.1::L) ∨ Positive t (reject q L) := by
  let q := splitAt F cuts i
  obtain ⟨f,b⟩ := branch_forced h cuts i
  by_cases e : 0 < q.1.dot t
  · exact Or.inl (by simpa only [Positive,List.forall_mem_cons] using And.intro e g)
  have z : 0 < (q.1.scale (-1)).dot t := by
    rw [dot_scale]
    have := odd_row pt f
    change q.1.dot t≠0 at this
    omega
  right
  have k : Positive t q.2.toList := b.resolve_left e
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact z
  exact (List.mem_append.mp hr).elim (k r) (g r)

/-- Preorder with 32-bit words. A fork holds its row selector and the
offset to the right subtree. A leaf holds a contradiction or a table index. -/
def readCells (F : List (V × V)) (T : Tree) : ℕ → ℕ → List V → List Cell
  | 0, _, L => [⟨L,0⟩]
  | d+1, i, L =>
    let j := (T.nodes >>> (i*32))%4294967296
    if j%2=0 then
      [⟨L,if j%4=0 then (j >>> 2)*1024 else T.leaves[j >>> 2]?.getD 0⟩]
    else
      let q := splitAt F T.cuts ((j >>> 1)%256)
      readCells F T d (i+1) (q.1::L) ++ readCells F T d (i+(j >>> 9)) (reject q L)

theorem covered {n : ℕ} {t : V} {F : List (V × V)}
    (pt : Pt n t) (h : Forces F t) (T : Tree) (d i : ℕ) {L : List V}
    (g : Positive t L) : ∃ c ∈ readCells F T d i L, Positive t c.rows := by
  induction d generalizing i L with
  | zero => exact ⟨_,List.mem_singleton_self _,g⟩
  | succ d ih =>
    rw [readCells]
    dsimp only
    split
    · exact ⟨_,List.mem_singleton_self _,g⟩
    let j := (T.nodes >>> (i*32))%4294967296
    rcases alternatives pt h g T.cuts ((j >>> 1)%256) with a|a
    · obtain ⟨c,hc,e⟩ := ih (i+1) a
      exact ⟨c,List.mem_append_left _ hc,e⟩
    obtain ⟨c,hc,e⟩ := ih (i+(j >>> 9)) a
    exact ⟨c,List.mem_append_right _ hc,e⟩

end Projective

/-
# Rigidity along the two reflections

At each surviving cell the certificate proposes a short axis. Both
3-reflections transport the axis (up to sign) into the next axis.
Induct on the exponent to show that the cross product is divisible by
every power of 3. The two mirrors and the axis are independent modulo 3.
-/
namespace Projective

def co (A : M) : M := ⟨A.v.cross A.w, A.w.cross A.u, A.u.cross A.v⟩

theorem cross_ev (A : M) (t a : V) :
    (A.ev t).cross (A.ev a)=(co A).ev (t.cross a) := by
  apply V.ext <;> simp only [co,M.ev,V.dot,V.cross] <;> ring

theorem cross_scale (t a : V) (d e : ℤ) :
    (t.scale d).cross (a.scale e)=(t.cross a).scale (d*e) := by
  apply V.ext <;> simp only [V.scale,V.cross] <;> ring

def mirror (g : V) : M :=
  (ident.scale 3).sub ⟨g.scale (2*g.x), g.scale (2*g.y), g.scale (2*g.z)⟩

theorem mirror_ev (g v : V) :
    (mirror g).ev v=(v.scale 3).add (g.scale (-2*g.dot v)) := by
  apply V.ext <;> simp only [mirror,M.ev,V.dot,V.scale,V.add,M.sub,V.sub,M.scale,ident] <;> ring

def coTest (A : M) : Bool := decide (co A=A.scale 3) || decide (co A=A.scale (-3))

def aligned (A : M) (a b : V) : Bool :=
  decide (A.ev a=b.scale 3) || decide (A.ev a=b.scale (-3))

theorem cross_step {t a y b u v : V} {A : M} {m : ℤ} (hm : m≠0)
    (ha : coTest A) (hb : aligned A a b) (e : A.ev t=y.scale 3)
    (h : t.cross a=u.scale m) (g : y.cross b=v.scale m) :
    red (A.ev u) 3=V.zero := by
  simp only [coTest,aligned,Bool.or_eq_true,decide_eq_true_eq] at ha hb
  obtain ⟨i,hi,f⟩ : ∃ i : ℤ, i*i=1 ∧ co A=A.scale (3*i) := by
    rcases ha with h|h
    · exact ⟨1,by decide,h⟩
    exact ⟨-1,by decide,by simpa using h⟩
  obtain ⟨j,k⟩ : ∃ j : ℤ, A.ev a=b.scale (3*j) := by
    rcases hb with h|h
    · exact ⟨1,h⟩
    exact ⟨-1,by simpa using h⟩
  have w := cross_ev A t a
  rw [e,k,cross_scale,g,h,f,ev_scale,scale_ev,scale2,scale2] at w
  have hv : (A.ev u).scale i=(v.scale j).scale 3 := by
    apply cancel_scale (d:=m*3) _ (by exact mul_ne_zero hm (by decide))
    rw [scale2,scale2,scale2,show i*(m*3)=m*(3*i) by ring,show j*(3*(m*3))=m*(3*(3*j)) by ring]
    exact w.symm
  have r := congrArg (fun t : V => t.scale i) hv
  simp only [scale2] at r
  rw [hi,show j*3*i=j*i*3 by ring,←scale2] at r
  simpa [V.scale] using (show red ((A.ev u).scale 1) 3=V.zero by rw [r,red_zero])

theorem mirror_zero {g v : V} (hx : g.x=1) {P : M} (f : form 1 P)
    (h : red ((P.mul (mirror g)).ev v) 3=V.zero) : g.dot v%3=0 := by
  rw [ev_mul] at h
  let w := (mirror g).ev v
  obtain ⟨y,ey⟩ := get_scale h
  have e : w=(P.tr.ev y).scale 3 := by
    have k := back (t:=w) (y:=P.ev w) f (by simp [V.scale])
    rw [ey,scale_ev] at k
    rw [show w.scale 1=w by simp [V.scale]] at k
    exact k.symm
  have hx3 := congrArg V.x e
  dsimp [w] at hx3
  rw [mirror_ev] at hx3
  simp only [V.add,V.scale,hx] at hx3
  omega

theorem orth_axis {t a u : V} {m : ℤ} (hm : m≠0) (e : t.cross a=u.scale m) :
    a.dot u=0 := by
  apply mul_left_cancel₀ hm
  rw [mul_zero,←right_scale,←e]
  simp only [V.cross,V.dot]
  ring

def independent (g h a : V) : Bool :=
  decide (g.dot (h.cross a)%3≠0)

theorem dual_sum (g h a u : V) :
    u.scale (g.dot (h.cross a)) =
      (((h.cross a).scale (g.dot u)).add ((a.cross g).scale (h.dot u))).add
        ((g.cross h).scale (a.dot u)) := by
  apply V.ext <;> simp only [V.cross,V.scale,V.dot,V.add] <;> ring

theorem pin {g h a u : V} (ok : independent g h a)
    (e : g.dot u%3=0) (f : h.dot u%3=0) (k : a.dot u=0) :
    ∃ v : V, u=v.scale 3 := by
  obtain ⟨i,hi⟩ := Int.dvd_iff_emod_eq_zero.mpr e
  obtain ⟨j,hj⟩ := Int.dvd_iff_emod_eq_zero.mpr f
  let v := ((h.cross a).scale i).add ((a.cross g).scale j)
  have eq : u.scale (g.dot (h.cross a))=v.scale 3 := by
    rw [dual_sum,hi,hj,k]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  apply get_scale
  have d : g.dot (h.cross a)%3≠0 := of_decide_eq_true ok
  have d2 : (g.dot (h.cross a)*g.dot (h.cross a))%3=1%3 := by
    rw [Int.mul_emod]
    rcases (show g.dot (h.cross a)%3=1 ∨ g.dot (h.cross a)%3=2 by omega) with r|r <;>
      rw [r] <;> decide
  rw [←red_factor u d2,←scale2,eq,scale2,mul_comm,←scale2,red_zero]

theorem pow_vanish {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x=0 := by
  by_contra hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x.natAbs (show 1 < (3:ℕ) by decide)
  have g := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr (h k))
  rw [Int.natAbs_pow] at g
  exact Nat.not_le.mpr hk g

theorem parallel {t a : V} (h : ∀ k : ℕ, ∃ v : V, t.cross a=v.scale (3^k)) :
    t.cross a=V.zero := by
  apply V.ext <;> apply pow_vanish <;> intro k <;> obtain ⟨v,e⟩ := h k <;>
    rw [e] <;> simp only [V.scale] <;> exact dvd_mul_left _ _

theorem short {t a : V} {n : ℕ} (pt : Pt n t) (pr : Primitive t)
    (h : t.cross a=V.zero) (lo : 0<norm a) (hi : norm a≤12000000002) : n≤1000000000 := by
  obtain ⟨u,e⟩ := pr
  have l : t.scale (u.dot a)=(a.scale (u.dot t)).add (u.cross (t.cross a)) := by
    apply V.ext <;> simp only [V.scale,V.dot,V.add,V.cross] <;> ring
  rw [e,h,show (a.scale 1).add (u.cross V.zero)=a by simp [V.scale,V.add,V.cross,V.zero]] at l
  rw [←l,norm_scale,pt.eqn] at lo hi
  have g : 1≤(u.dot a)^2 := by
    have pos := sq_nonneg (u.dot a)
    by_contra! k
    rw [show (u.dot a)^2=0 by omega,zero_mul] at lo
    omega
  have z := mul_le_mul_of_nonneg_right g (show 0≤12*(n:ℤ)+2 by omega)
  omega

end Projective

/- Tables of projective residues and instructions for normalizing a point. -/
namespace Projective

structure State where
  w : V
  r : V
  g : V
  h : V
  A : M
  B : M
  T : Tree
  l₀ : ℕ
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ

structure Book where
  p : ℕ
  b : ℤ
  f : ℤ
  residues : List ℤ
  lines : List V
  inv : ℕ
  blocks : List (List State)
  roots : List ℕ

def Book.states (B : Book) := B.blocks.flatten

def State.cells (s : State) (b : ℤ) : List Cell :=
  readCells (clauses s.w ++ remote s.w s.A b ++ remote s.w s.B b) s.T 32 0 []

def Hit (B : Book) (n : ℕ) : Prop := (12*(n:ℤ)+2)%B.p∈B.residues

def rounds (p : ℕ) : List V :=
  (List.range p).flatMap fun (x : ℕ) => (List.range p).flatMap fun (y : ℕ) =>
    (List.range p).map fun (z : ℕ) => ⟨x,y,z⟩

theorem rounds_mem (t : V) {p : ℕ} (hp : 0<(p:ℤ)) : red t p∈rounds p := by
  have aux (z : ℤ) : (z%p).toNat∈List.range p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos z hp;omega)
  refine List.mem_flatMap.mpr ⟨_,aux t.x,List.mem_flatMap.mpr ⟨_,aux t.y,
    List.mem_map.mpr ⟨_,aux t.z,?_⟩⟩⟩
  simp only [red,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]

def residues3 : List V := (rounds 3).filter fun v => decide (norm v%3=2)

theorem mod3 {n : ℕ} {t : V} (pt : Pt n t) : red t 3∈residues3 := by
  refine List.mem_filter.mpr ⟨rounds_mem t (by decide),decide_eq_true ?_⟩
  have g : norm (red t 3)%3=norm t%3 := red_norm (red_self t 3)
  rw [g,pt.eqn]
  omega

def chart (p : ℕ) : List V :=
  [⟨0,0,1⟩] ++ ((List.range p).map fun (i : ℕ) => (⟨0,1,i⟩ : V)) ++
    ((List.range p).flatMap fun (i : ℕ) => (List.range p).map fun (j : ℕ) => (⟨1,i,j⟩ : V))

def invAt (B : Book) (i : ℕ) : ℤ := ((B.inv >>> (6*i))%64 : ℕ)

def projects (B : Book) : Bool :=
  decide ((0:ℤ)∉B.residues) &&
  decide (B.lines=(chart B.p).filter (fun v => decide (norm v%B.p∈B.residues))) &&
  (List.range B.p).all (fun i => decide (i=0) ||
    (decide ((i*invAt B i)%B.p=1) &&
      B.residues.all fun r => decide ((invAt B i^2*r)%B.p∈B.residues)))

theorem chart_mem {p : ℕ} (hp : 0<(p:ℤ)) (v : V) {a : ℤ}
    (first : a=v.x ∨ (a=v.y ∧ v.x%p=0) ∨ (a=v.z ∧ v.x%p=0 ∧ v.y%p=0))
    {c : ℤ} (e : (a*c)%p=1) : red (v.scale c) p∈chart p := by
  have zero {z : ℤ} (h : z%p=0) : (z*c)%p=0 := by rw [Int.mul_emod,h];simp
  have bound (z : ℤ) : ((z*c)%p).toNat∈List.range p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos (z*c) hp;omega)
  simp only [chart,List.mem_append,List.mem_singleton,red,V.scale]
  rcases first with rfl|⟨rfl,x⟩|⟨rfl,x,y⟩
  · right
    refine List.mem_flatMap.mpr ⟨_,bound v.y,List.mem_map.mpr ⟨_,bound v.z,?_⟩⟩
    simp only [e,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  · left;right
    refine List.mem_map.mpr ⟨_,bound v.z,?_⟩
    simp only [e,zero x,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  · exact Or.inl (Or.inl (by rw [e,zero x,zero y]))

theorem project {B : Book} {n : ℕ} {t : V} (ok : projects B)
    (hp : 0<(B.p:ℤ)) (hit : Hit B n) (pt : Pt n t) :
    ∃ r ∈ B.lines, Line B.p t r ∧ Line B.p r t := by
  simp only [projects,Bool.and_eq_true,decide_eq_true_eq] at ok
  have known : norm t%B.p∈B.residues := by rw [pt.eqn];exact hit
  have nz : red t B.p≠V.zero := by
    intro eq
    have hn : norm (red t B.p)%B.p=norm t%B.p := red_norm (red_self t B.p)
    rw [eq] at hn
    simp [norm,V.zero,V.dot] at hn
    exact ok.1.1 (hn.symm ▸ known)
  obtain ⟨a,ha,first⟩ : ∃ a : ℤ, a%B.p≠0 ∧
      (a=t.x ∨ (a=t.y ∧ t.x%B.p=0) ∨ (a=t.z ∧ t.x%B.p=0 ∧ t.y%B.p=0)) := by
    by_cases x : t.x%B.p=0
    · by_cases y : t.y%B.p=0
      · exact ⟨t.z,fun z => nz (V.ext x y z),Or.inr (Or.inr ⟨rfl,x,y⟩)⟩
      exact ⟨t.y,y,Or.inr (Or.inl ⟨rfl,x⟩)⟩
    exact ⟨t.x,x,Or.inl rfl⟩
  let i := (a%B.p).toNat
  have ie : (i:ℤ)=a%B.p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have im : i∈List.range B.p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos a hp;omega)
  have aux := List.all_eq_true.mp ok.2 _ im
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at aux
  obtain ⟨k,l⟩ := aux.resolve_left (by omega)
  let c := invAt B i
  have ac : (a*c)%B.p=1 := by
    rw [ie] at k
    exact Eq.trans (show a*c ≡ (a%B.p)*c [ZMOD B.p] from
      (show a ≡ a%B.p [ZMOD B.p] from (Int.emod_emod ..).symm).mul_right _) k
  have r := List.all_eq_true.mp l _ known
  rw [decide_eq_true_eq] at r
  refine ⟨red (t.scale c) B.p,?_,⟨a,?_⟩,⟨c,?_⟩⟩
  · rw [ok.1.2]
    refine List.mem_filter.mpr ⟨chart_mem hp t first ac,decide_eq_true ?_⟩
    have val : norm (red (t.scale c) B.p)%B.p=norm (t.scale c)%B.p :=
      red_norm (red_self _ _)
    rw [val,norm_scale,Int.mul_emod]
    rw [Int.mul_emod,Int.emod_emod] at r
    exact r
  · have e : (c*a)%B.p=1%B.p := by
      have lt : 1<(B.p:ℤ) := by
        by_contra! h
        have t1 : (B.p:ℤ)=1 := by omega
        rw [t1,Int.emod_one] at ac
        omega
      rw [mul_comm,ac,Int.emod_eq_of_lt (by decide) lt]
    rw [red_right (red_self _ _) a,scale2,red_factor _ e]
  rw [red_self]

def symmetries : List M :=
  [ident, ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩,
   ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩, ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩]

structure Link where
  src : V × V
  code : ℕ

def Link.P (l : Link) := symmetries[l.code%4]?.getD ident
def Link.toState (l : Link) (B : Book) : Option State :=
  (B.blocks[(l.code >>> 7)%2048]?).bind fun v => v[(l.code >>> 2)%32]?

theorem link_mem {l : Link} {s : State} {B : Book} (e : l.toState B=some s) :
    s∈B.states := by
  unfold Link.toState at e
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp e
  exact List.mem_flatten.mpr ⟨v,List.mem_of_getElem? hv,List.mem_of_getElem? h⟩
def Link.coeff (l : Link) := (l.code >>> 18)%64

def links : List (V × V) → ℕ → List Link
  | [], _ => []
  | x::xs, k => ⟨x,k%16777216⟩ :: links xs (k >>> 24)

theorem has_link {x : V × V} {S : List (V × V)} (h : x∈S) (k : ℕ) :
    ∃ l ∈ links S k, l.src=x := by
  induction S generalizing k with
  | nil => contradiction
  | cons a s ih =>
    rw [links]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,List.mem_cons_self ..,rfl⟩
    obtain ⟨l,g,f⟩ := ih h (k >>> 24)
    exact ⟨l,List.mem_cons_of_mem _ g,f⟩

def checkLink (B : Book) (l : Link) : Bool :=
  match l.toState B with
  | none => false
  | some s =>
    form 1 l.P && decide (red (l.P.ev l.src.1) 3=s.w) &&
    decide (red (l.P.ev l.src.2) B.p=red (s.r.scale l.coeff) B.p)

structure Here (B : Book) (n : ℕ) (s : State) (t : V) : Prop where
  mem : s∈B.states
  pt : Pt n t
  tag : Tag B.p t s.w s.r

theorem link_sound {B : Book} {n : ℕ} {x : V × V} {L : List (V × V)} {k : ℕ}
    (ok : (links L k).all (checkLink B)) (hx : x∈L)
    {t : V} (h : Pt n t) (tag : Tag B.p t x.1 x.2) :
    ∃ l ∈ links L k, ∃ s, l.toState B=some s ∧ form 1 l.P ∧ Here B n s (l.P.ev t) := by
  obtain ⟨l,hl,rfl⟩ := has_link hx k
  have g := List.all_eq_true.mp ok _ hl
  unfold checkLink at g
  split at g
  · contradiction
  next s hs =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    refine ⟨l,hl,s,hs,g.1.1,link_mem hs,unit_move h g.1.1,?_,
      (tag.2.symm_map l.P).trans ⟨_,g.2⟩⟩
    rw [←red_ev (red_self t 3) l.P,tag.1,g.1.2]

def entries (B : Book) (w : V) := B.lines.map fun v => (w,v)

def rootsAt (B : Book) (w : V) : Bool :=
  let idx := 9*w.x.toNat+3*w.y.toNat+w.z.toNat
  (links (entries B w) (B.roots[idx]?.getD 0)).all (checkLink B)

def ready (B : Book) : Bool := decide (0<(B.p:ℤ)) && decide ((B.p*B.b)%3=1) &&
  decide ((3*B.f)%B.p=1%B.p) && projects B && residues3.all (rootsAt B)

theorem initial {B : Book} {n : ℕ} (ok : ready B) (hit : Hit B n) :
    ∃ s t, Here B n s t ∧ Primitive t := by
  obtain ⟨t,h,p⟩ := start n
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,hr,f,_⟩ := project ok.1.2 ok.1.1.1.1 hit h
  obtain ⟨l,_,s,_,u,k⟩ := link_sound (x:=(red t 3,r)) (List.all_eq_true.mp ok.2 _ (mod3 h))
    (List.mem_map.mpr ⟨r,hr,rfl⟩) h ⟨rfl,f⟩
  exact ⟨s,l.P.ev t,k,unit_primitive p u⟩

end Projective

/- Transport of points between projective states. -/
namespace Projective

def targets3 (s : State) (g : V) :=
  ([0,1,2] : List ℤ).map fun k => (red (s.w.add (g.scale k)) 3,(mirror g).ev s.r)

def targetsp (B : Book) (s : State) (A : M) :=
  (B.lines.filter fun v => decide (red (A.tr.ev v) B.p=V.zero)).map fun v =>
    (red ((A.ev s.w).scale B.b) 3,v)

def valid3 (B : Book) (s : State) (g : V) (k : ℕ) : Bool :=
  let L := links (targets3 s g) k
  decide (g.x=1) && decide (g.dot s.w%3=0) && form 3 (mirror g) &&
    L.all (checkLink B) && L.all (fun l => coTest (l.P.mul (mirror g)))

def validp (B : Book) (s : State) (A : M) (k : ℕ) : Bool :=
  form B.p A && decide (red (A.ev s.r) B.p=V.zero) &&
    (links (targetsp B s A) k).all (checkLink B)

def valid (B : Book) (s : State) : Bool :=
  (form B.p s.A && decide (red (s.A.ev s.r) B.p=V.zero)) &&
  (form B.p s.B && decide (red (s.B.ev s.r) B.p=V.zero))

def verifyLane (B : Book) (s : State) (i : ℕ) : Bool :=
  if i=0 then valid3 B s s.g s.l₀
  else if i=1 then valid3 B s s.h s.l₁
  else if i=2 then validp B s s.A s.l₂
  else validp B s s.B s.l₃

def goals (B : Book) (A : M) (L : List Link) : List (M × Cell) :=
  L.flatMap fun l =>
    match l.toState B with
    | none => []
    | some s => (s.cells B.b).map fun c => (l.P.mul A,c)

def reach3 (B : Book) (s : State) (g : V) (k : ℕ) :=
  goals B (mirror g) (links (targets3 s g) k)

def reachp (B : Book) (s : State) (A : M) (k : ℕ) :=
  goals B A (links (targetsp B s A) k)

def reach (B : Book) (s : State) (i : ℕ) : List (M × Cell) :=
  if i=0 then reach3 B s s.g s.l₀
  else if i=1 then reach3 B s s.h s.l₁
  else if i=2 then reachp B s s.A s.l₂
  else reachp B s s.B s.l₃

structure Live (B : Book) (n : ℕ) (s : State) (c : Cell) (t : V) : Prop where
  loc : Here B n s t
  mem : c∈s.cells B.b
  pos : Positive t c.rows

structure Setup (B : Book) (n : ℕ) : Prop where
  ok : ready B
  hit : Hit B n
  paths : B.states.all (valid B)
  bad : ¬Good n

theorem land {B : Book} {s : State} {t : V} {n : ℕ} (cfg : Setup B n)
    (h : Here B n s t) : ∃ c, Live B n s c t := by
  have a := cfg.ok
  have b := List.all_eq_true.mp cfg.paths _ h.mem
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at a
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at b
  have j := signs h.pt h.tag.1 cfg.bad
  have k := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.1.1 b.1.2
  have l := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.2.1 b.2.2
  obtain ⟨c,e,f⟩ := covered h.pt ((j.join k).join l) s.T 32 0 (L:=[]) (by simp [Positive])
  exact ⟨c,h,e,f⟩

theorem on_road {B : Book} {n : ℕ} {s : State} {v : V} {L : List Link} {l : Link}
    (cfg : Setup B n) (hl : l∈L) (hs : l.toState B=some s)
    (loc : Here B n s (l.P.ev v)) {A : M} {t : V} {d : ℤ}
    (e : A.ev t=v.scale d) :
    ∃ c, Live B n s c (l.P.ev v) ∧ (l.P.mul A,c)∈goals B A L ∧
      (l.P.mul A).ev t=(l.P.ev v).scale d := by
  obtain ⟨c,m⟩ := land cfg loc
  refine ⟨c,m,List.mem_flatMap.mpr ⟨l,hl,?_⟩,by rw [ev_mul,e,scale_ev]⟩
  rw [hs]
  exact List.mem_map.mpr ⟨c,m.mem,rfl⟩

theorem go3 {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {g : V} {k : ℕ} (check : valid3 B s g k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P (mirror g),c)∈reach3 B s g k ∧
      (P.mul (mirror g)).ev t=y.scale 3 ∧ g.x=1 ∧ form 1 P ∧ coTest (P.mul (mirror g)) := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [valid3,Bool.and_eq_true,decide_eq_true_eq] at check
  have f := red_dot (red_self t 3) g
  rw [loc.tag.1] at f
  have h3 : g.dot t%3=0 := (show g.dot t%3=g.dot s.w%3 from f.symm).trans check.1.1.1.2
  obtain ⟨z,hz⟩ := Int.dvd_iff_emod_eq_zero.mpr h3
  let v := t.add (g.scale (-2*z))
  have eq : (mirror g).ev t=v.scale 3 := by
    rw [mirror_ev,hz]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  have pv := forward check.1.1.2 loc.pt eq
  let a := (-2*z)%3
  have ha : a∈([0,1,2] : List ℤ) := by simp only [List.mem_cons,List.not_mem_nil];dsimp [a];omega
  have e : red v 3=red (s.w.add (g.scale a)) 3 := by
    exact add_red (by rw [←loc.tag.1,red_self])
      (left_red (show -2*z ≡ a [ZMOD 3] from (Int.emod_emod ..).symm) _)
  have m := loc.tag.2.symm_map (mirror g)
  rw [eq] at m
  have vr := Line.unscale r.1.1.2 m
  obtain ⟨l,hl,s',hs,fp,hy⟩ := link_sound (x:=(_, _)) check.1.2
    (List.mem_map.mpr ⟨a,ha,rfl⟩) pv ⟨e,vr⟩
  obtain ⟨c,hc,he,w⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,w,check.1.1.1.1,fp,List.all_eq_true.mp check.2 _ hl⟩

theorem gop {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {A : M} {k : ℕ} (check : validp B s A k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P A,c)∈reachp B s A k ∧
      (P.mul A).ev t=y.scale B.p := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [validp,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨v,pv,eq,f,w⟩ := move_p loc.pt loc.tag r.1.1.1.2 check.1.1 check.1.2
  obtain ⟨u,hu,a,b⟩ := project r.1.2 r.1.1.1.1 cfg.hit pv
  have hg : red (A.tr.ev u) B.p=V.zero := (b.symm_map A.tr).divisible f
  obtain ⟨l,hl,s',hs,_,hy⟩ := link_sound (x:=(red ((A.ev s.w).scale B.b) 3,u)) check.2
    (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true hg⟩,rfl⟩) pv ⟨w,a⟩
  obtain ⟨c,hc,he,e⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,e⟩

theorem go {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) (i : ℕ) (h : verifyLane B s i) :
    ∃ s' c y, ∃ (A : M) (d : ℤ), Live B n s' c y ∧ (A,c)∈reach B s i ∧
      A.ev t=y.scale d ∧ 0<d := by
  have hp : 0<(B.p:ℤ) := by
    have r := cfg.ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1.1.1.1
  unfold reach
  unfold verifyLane at h
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split <;> split at h <;> try contradiction
  · obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h
    exact ⟨u,c,y,_,_,g,w,f,hp⟩
  obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h
  exact ⟨u,c,y,_,_,g,w,f,hp⟩

end Projective

/-
# The finite verification

Ranks 1 to 254 specify a direction in which the next point must have
strictly lower rank. Rank zero gives a local contradiction. At rank 255
both mirrors must carry the proposed axis into the next axis, up to sign.
-/
namespace Projective

def combination (L R : List V) (A : M) := L ++ R.map (fun v => v.row A)

def contact (c : Cell) : List (M × Cell) → ℕ → Bool
  | [], _ => true
  | (A,e)::L, w =>
    if e.rank < c.rank then contact c L w
    else ((decide (c.rank=255) && aligned A c.axis e.axis) ||
      conflict (combination c.rows e.rows A) (w%16777216)) &&
      contact c L (w >>> 24)

def both (B : Book) (s : State) :=
  reach3 B s s.g s.l₀ ++ reach3 B s s.h s.l₁

def checkCell (B : Book) (s : State) (c : Cell) : Bool :=
  if c.rank=0 then conflict c.rows (c.code >>> 10)
  else if c.rank=255 then
    (valid3 B s s.g s.l₀ && valid3 B s s.h s.l₁) &&
    (decide (0<norm c.axis) && decide (norm c.axis≤12000000002) && independent s.g s.h c.axis &&
    contact c (both B s) (c.code >>> 64))
  else verifyLane B s c.lane && contact c (reach B s c.lane) (c.code >>> 10)

def checkState (B : Book) (s : State) : Bool :=
  (s.cells B.b).all (checkCell B s)

def checked (B : Book) : Bool := B.states.all (checkState B)

end Projective

/- Soundness of the orbit certificate. -/
namespace Projective

theorem compatible {t y : V} {L R : List V} {A : M} {d : ℤ}
    (a : Positive t L) (b : Positive y R) (e : A.ev t=y.scale d) (hd : 0<d) :
    Positive t (combination L R A) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact a _ h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [dot_row,e,right_scale]
  exact mul_pos hd (b _ hv)

theorem inspect {L : List (M × Cell)} {c e : Cell} {A : M} {w : ℕ}
    (h : contact c L w) (ha : (A,e)∈L)
    {t : V} (ok : Positive t (combination c.rows e.rows A)) :
    e.rank < c.rank ∨ (c.rank=255 ∧ aligned A c.axis e.axis) := by
  induction L generalizing w with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨M,f⟩ := a
    rw [contact] at h
    split at h
    next p =>
      rcases List.mem_cons.mp ha with g|g
      · cases g
        exact Or.inl p
      exact ih h g
    next p =>
      obtain ⟨z,r⟩ := (Bool.and_eq_true ..).mp h
      rcases List.mem_cons.mp ha with g|g
      · cases g
        rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
        exact Or.inr (z.resolve_right (conflict_false ok))
      exact ih r g

theorem cell_ok {n : ℕ} {B : Book} {s : State} {t : V} {c : Cell}
    (ok : checked B) (live : Live B n s c t) : checkCell B s c :=
  List.all_eq_true.mp (List.all_eq_true.mp ok _ live.loc.mem) _ live.mem

theorem surviving {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) : c.rank=255 := by
  suffices aux : ∀ r : ℕ, ∀ {s t c}, Live B n s c t → c.rank=r → c.rank=255 from
    aux _ live rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s t c v e
    have h := cell_ok ok v
    unfold checkCell at h
    split at h
    · exact (conflict_false v.pos h).elim
    split at h
    · assumption
    obtain ⟨lane,h⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨s',f,y,A,d,w,z,p,q⟩ := go cfg v.loc c.lane lane
    rcases inspect h z (compatible v.pos w.pos p q) with l|l
    · rw [←e] at ih
      have g := ih f.rank l w rfl
      unfold Cell.rank at l g
      omega
    exact l.1

theorem active {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    (valid3 B s s.g s.l₀ ∧ valid3 B s s.h s.l₁) ∧
    ((0<norm c.axis ∧ norm c.axis≤12000000002) ∧ independent s.g s.h c.axis) ∧
      contact c (both B s) (c.code >>> 64) := by
  have h := cell_ok ok live
  simp only [checkCell,surviving cfg ok live,show (255:ℕ)≠0 by decide,if_false,if_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem powers {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    (k : ℕ) {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    ∃ u : V, t.cross c.axis=u.scale (3^k) := by
  induction k generalizing s t c with
  | zero => exact ⟨t.cross c.axis,by simp [V.scale]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih live
    have ne : (3:ℤ)^k≠0 := pow_ne_zero _ (by decide)
    obtain ⟨flag,⟨_,det⟩,h⟩ := active cfg ok live
    have side {g : V} {j : ℕ} (f : valid3 B s g j)
        (sub : ∀ a∈reach3 B s g j, a∈both B s) : g.dot u%3=0 := by
      obtain ⟨v,b,y,P,w,m,e,hx,fp,co⟩ := go3 cfg live.loc f
      obtain ⟨z,hz⟩ := ih w
      have a := inspect h (sub _ m) (compatible live.pos w.pos e (by decide))
      have eq : b.rank=c.rank := (surviving cfg ok w).trans (surviving cfg ok live).symm
      have f := a.resolve_left (not_lt.mpr eq.ge)
      exact mirror_zero hx fp (cross_step ne co f.2 e hu hz)
    obtain ⟨v,hv⟩ := pin det
      (side flag.1 (fun _ h => List.mem_append_left _ h))
      (side flag.2 (fun _ h => List.mem_append_right _ h)) (orth_axis ne hu)
    exact ⟨v,by rw [hu,hv,scale2,pow_succ,mul_comm]⟩

theorem fromBook {B : Book} (r : ready B) (p : B.states.all (valid B)) (h : checked B)
    {n : ℕ} (a : Hit B n) (l : 1000000000<n) : Good n := by
  by_contra bad
  have cfg : Setup B n := ⟨r,a,p,bad⟩
  obtain ⟨s,t,loc,pr⟩ := initial r a
  obtain ⟨c,hc⟩ := land cfg loc
  obtain ⟨lo,hi⟩ := (active cfg h hc).2.1.1
  exact Nat.not_le.mpr l (short loc.pt pr (parallel (fun k => powers cfg h k hc)) lo hi)

end Projective

/- Small independent batches for kernel checking. -/
namespace Projective

def checkGroup (B : Book) (L : List State) : Bool :=
  L.all fun s => valid B s && checkState B s

theorem combine {α : Type} {x : α} {xs : List α} {P : α → Bool}
    (h : P x) (g : xs.all P) : (x::xs).all P := by rw [List.all_cons,h,g];rfl

theorem allGroups {B : Book} (g : B.blocks.all (checkGroup B)) :
    B.states.all (valid B) ∧ checked B := by
  have h {s : State} (hs : s∈B.states) : valid B s ∧ checkState B s := by
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hs
    exact (Bool.and_eq_true ..).mp (List.all_eq_true.mp (List.all_eq_true.mp g l hl) s h)
  exact ⟨List.all_eq_true.mpr (fun _ h' => (h h').1),List.all_eq_true.mpr (fun _ h' => (h h').2)⟩

theorem certify {B : Book} (r : ready B) (g : B.blocks.all (checkGroup B))
    {n : ℕ} (hit : Hit B n) : 0<OeisA160324.a n := by
  by_cases l : 1000000000<n
  · exact counted (fromBook r (allGroups g).1 (allGroups g).2 hit l)
  exact NaturalIndices.initial (by omega)

theorem groupReady {B : Book} (x : 0<(B.p:ℤ) ∧ (B.p*B.b)%3=1 ∧ (3*B.f)%B.p=1%B.p)
    (q : projects B) (h : residues3.all (rootsAt B)) : ready B := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨x.1,x.2.1⟩,x.2.2⟩,q⟩,h⟩

theorem verifySplit {L : List State} {B : Book} {k : ℕ}
    (x : checkGroup B (L.take k)) (y : checkGroup B (L.drop k)) : checkGroup B L := by
  unfold checkGroup at *
  rw [←List.take_append_drop k L,List.all_append,x,y]
  rfl

end Projective
