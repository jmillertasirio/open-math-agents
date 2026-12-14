import Reduction

/-!
# Full square restoration

Use the four unbounded cofactor results of the submitted reduction.
We convert the seeds into public structures for the larger tables,
which use 16-bit signed entries. The conditions and polynomials
remain the same.
-/

/-
# A finite sign argument for square factors

Every tested transformation maps the ternary norm of the seed to the
desired scaled norm. In a counterexample, at least one of two indicated
rows has strictly positive dot product with the seed at each matrix.
Each leaf in the binary certificate is a nonzero nonnegative linear
combination of those rows equal to zero. All checks are over integers.

The sign-tree argument is adapted from research/sporadic/Signs.lean.
-/

namespace Lifts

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

def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

def V.zero : V := ⟨0,0,0⟩

def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

def combine (w : ℕ) : List V → ℕ → V
  | [], _ => V.zero
  | h::t, a => (h.scale (a%(2^w) : ℕ)).add (combine w t (a >>> w))

def choosePair (pairs : List M) (path : List V) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, data =>
    if data%32 = 0 then
      let w := (data >>> 5)%64+1
      let a := data >>> 11
      if path.length > 0 ∧ a%(2^w) > 0 ∧ combine w path a = V.zero then
        some (a >>> (w*path.length))
      else none
    else
      match pairs[data%32-1]? with
      | none => none
      | some B =>
        match choosePair pairs (B.v::path) f (data >>> 5) with
        | none => none
        | some next => choosePair pairs (B.w::path) f next

def Negative (t : V) (P : List V) : Prop := ∀ u ∈ P, u.dot t < 0

theorem nonpos (t : V) (w : ℕ) {P : List V} (h : Negative t P) (a : ℕ) :
    (combine w P a).dot t ≤ 0 := by
  induction P generalizing a with
  | nil => simp [combine,V.zero,V.dot]
  | cons b P ih =>
    have e : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [combine, dot_add, dot_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega)
      (h b (by simp)).le) (ih e _)

theorem no_zero {t : V} {w a : ℕ} {P : List V} (h : Negative t P)
    (e : P.length > 0 ∧ a % 2^w > 0 ∧ combine w P a = V.zero) : False := by
  cases P with
  | nil => simp at e
  | cons r P =>
    have g : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have neg : (combine w (r::P) a).dot t < 0 := by
      rw [combine,dot_add,dot_scale]
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (by have := e.2.1; omega) (h r (by simp))) (nonpos t w g _)
    rw [e.2.2] at neg
    simp [V.zero,V.dot] at neg

theorem impossible_tree {P : List M} {t : V}
    (h : ∀ B ∈ P, B.v.dot t < 0 ∨ B.w.dot t < 0)
    {f : ℕ} {L : List V} {data output : ℕ}
    (e : choosePair P L f data = some output) (k : Negative t L) : False := by
  induction f generalizing L data output with
  | zero => simp [choosePair] at e
  | succ f ih =>
    rw [choosePair] at e
    split at e
    · dsimp only at e
      split at e
      · exact no_zero k (by assumption)
      · contradiction
    · split at e
      · contradiction
      · rename_i B hB
        split at e
        · contradiction
        · rename_i tail left
          rcases h B (List.mem_of_getElem? hB) with r|r
          · apply ih left
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s
          · apply ih e
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s

def PairAt (t : V) (A : M) : Prop := 0<A.v.dot t ∨ 0<A.w.dot t

theorem rejects {P : List M} {t : V} (h : ∀ B ∈ P, PairAt t B)
    {data : ℕ} (e : choosePair P [] 32 data = some 0) : False := by
  apply impossible_tree (t:=t.scale (-1)) _ e (by simp [Negative])
  intro A ha
  rw [dot_right,dot_right]
  have u := h _ ha
  unfold PairAt at u
  omega

def digit (a : ℕ) : ℤ := ↑(a%65536 : ℕ) - 32768

def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 16), digit (a >>> 32)⟩

def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 48), readV (a >>> 96)⟩

def select (book i : ℕ) := readM (book >>> (144*i))

theorem dot_dvd {d : ℤ} (u : V) {v : V} (x : d ∣ v.x) (y : d ∣ v.y) (z : d ∣ v.z) :
    d ∣ u.dot v := dvd_add
  (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _)) (dvd_mul_of_dvd_right z _)

theorem all_get {α : Type} {L : List α} {f : α → Bool} (h : L.all f=true)
    {a : α} (ha : a ∈ L) : f a=true := List.all_eq_true.mp h a ha

end Lifts

/-
# A seed for the hexagonal and second heptagonal terms

Write 40 n + 23 = p² m. The odd square factor leaves m congruent to
7 modulo 8. In a representation of 5 m by three squares, a coordinate
is divisible by 5. Divide the other two as a Gaussian integer by a
prime over 5. Orient the three coordinates after multiplication by p.
-/

namespace Lifts.Six

def m (n : ℕ) : ℤ := 40*n+23

def Q (u : V) := u.x^2+u.y^2+5*u.z^2

structure Point (n : ℕ) (u : V) : Prop where
  norm : Q u=m n
  first : u.x%10=3
  second : u.y%10=3
  last : u.z%4=1

def Goal (n : ℕ) := ∃ u, Point n u ∧ u.z≤1 ∧ (u.x≤3 ∨ u.y≤3)

def Seed (n p : ℕ) (t : V) := Point n (t.scale p)

theorem residues {n : ℕ} {t : V} (h : Q t=m n) :
    (t.x%10=3 ∨ t.x%10=7) ∧ (t.y%10=3 ∨ t.y%10=7) ∧ t.z%2=1 := by
  have e := h
  unfold m Q at e
  have f := congrArg (Int.castRingHom (ZMod 8)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 8)=0 by decide,zero_mul,zero_add] at f
  have g := congrArg (Int.castRingHom (ZMod 5)) e
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,
    show (40:ZMod 5)=0 by decide,show (5:ZMod 5)=0 by decide,zero_mul,zero_add,add_zero] at g
  have t8 : ∀ a b c : ZMod 8, a^2+b^2+5*c^2=23 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide +kernel
  have t5 : ∀ a b : ZMod 5, a^2+b^2=23 →
      (a.val=2 ∨ a.val=3) ∧ (b.val=2 ∨ b.val=3) := by decide +kernel
  obtain ⟨ax,ay,az⟩ := t8 _ _ _ f
  obtain ⟨bx,by'⟩ := t5 _ _ g
  have := ZMod.val_intCast t.x (n:=8)
  have := ZMod.val_intCast t.y (n:=8)
  have := ZMod.val_intCast t.z (n:=8)
  have := ZMod.val_intCast t.x (n:=5)
  have := ZMod.val_intCast t.y (n:=5)
  omega

theorem Qscale (t : V) (v : ℤ) : Q (t.scale v)=v^2*Q t := by
  simp only [Q,V.scale];ring

theorem initial {n p : ℕ} (div : p^2 ∣ 40*n+23) : ∃ v, Seed n p v := by
  obtain ⟨⟨x,y,z⟩,⟨e,a,b,c⟩⟩ :=
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.Lifts.Six.initial div
  exact ⟨⟨x,y,z⟩,⟨e,a,b,c⟩⟩

end Lifts.Six

/-
# A seed for the octagonal and nonagonal row after removing a square

Let m = 210 n + 211 = p² M. We can take p = 1. For M > 1 obtain
a primitive representation by K. Moving off the axis and preparing
at 3 gives one with 3 dividing the first coordinate. The change of
variables (x,y,z) = (3(r+s),r,t) then gives the integral form below.
-/

namespace Lifts.Eight

def m (n : ℕ) : ℤ := 210*n+211

def F (v : V) := 21*v.x^2+21*v.x*v.y+9*v.y^2+70*v.z^2

def Q (v : V) := 21*v.x^2+15*v.y^2+280*v.z^2

def Target (n : ℕ) (v : V) : Prop :=
  Q v=4*m n ∧ v.y%14=5 ∧ v.z%3=1

def Goal (n : ℕ) : Prop := ∃ v, Target n v ∧ v.y≤5 ∧ v.z≤1

structure Seed (n p : ℕ) (v : V) : Prop where
  norm : (p:ℤ)^2*F v=m n
  second : ((p:ℤ)*v.y)%7=5
  third : ((p:ℤ)*v.z)%3=1
  parity : v.x%2+v.y%2=1

theorem initial {n p : ℕ} (div : p^2 ∣ 210*n+211) (lt : p^2<210*n+211) :
    ∃ v, Seed n p v := by
  obtain ⟨⟨x,y,z⟩,⟨e,a,b,c⟩⟩ :=
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.Lifts.Eight.initial div lt
  exact ⟨⟨x,y,z⟩,⟨e,a,b,c⟩⟩

end Lifts.Eight

/-
# Restoring square divisors for two heptagonal terms

The input is already oriented after scaling by p. Each certificate
uses integral matrices of multiplier p². The tests modulo 5 and 4 on
their rows retain the three orientations on the new triple.
-/

namespace Lifts.Six

def pair (v w : V) := v.x*w.x+v.y*w.y+5*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

def scales (A : M) (p : ℤ) : Bool :=
  decide (Q A.c₁=p^2) && decide (Q A.c₂=p^2) && decide (Q A.c₃=5*p^2) &&
    decide (pair A.c₁ A.c₂=0) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {p : ℤ} (e : scales A p=true) (t : V) :
    Q (A.ev t)=Q (t.scale p) := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,Qscale,Q]
  ring

def tag (k : ℕ) : V :=
  ⟨1+2*↑(k%2 : ℕ),1+2*↑(k/2 : ℕ),1⟩

def At (p : ℕ) (t : V) (k : ℕ) : Prop :=
  t.x*p%4=(tag k).x ∧ t.y*p%4=(tag k).y

theorem locate {p n : ℕ} {t : V} (h : Seed n p t) : ∃ k ∈ List.range 4, At p t k := by
  have a : t.x*p%10=3 := h.first
  have b : t.y*p%10=3 := h.second
  rcases (show t.x*p%4=1 ∨ t.x*p%4=3 by omega) with f|f <;>
    rcases (show t.y*p%4=1 ∨ t.y*p%4=3 by omega) with g|g
  · exact ⟨0,by decide,f,g⟩
  · exact ⟨2,by decide,f,g⟩
  · exact ⟨1,by decide,f,g⟩
  · exact ⟨3,by decide,f,g⟩

def correct5 (v : V) (p : ℤ) : Bool :=
  decide ((v.x+v.y-p)%5=0) && decide (v.z%5=0)

def legal (p k : ℕ) (A : M) : Bool :=
  scales A p && decide ((p:ℤ)%5≠0) && decide ((p:ℤ)%2=1) &&
    correct5 A.u p && correct5 A.v p && decide ((A.w.dot (tag k)-p)%4=0)

theorem row5 {p n : ℕ} {t u : V} (s : Seed n p t) (nz : (p:ℤ)%5≠0)
    (h : correct5 u p=true) (o : u.dot t%10=3 ∨ u.dot t%10=7) : u.dot t%10=3 := by
  simp only [correct5,Bool.and_eq_true,decide_eq_true_eq] at h
  have x : (t.scale p).x%10=3 := s.first
  have y : (t.scale p).y%10=3 := s.second
  have a : 5 ∣ (u.dot t-3)*p := by
    rw [show (u.dot t-3)*p = u.x*((t.scale p).x-3)+u.y*((t.scale p).y-3)+
      u.z*(t.scale p).z+(u.x+u.y-p)*3 by simp only [V.dot,V.scale];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_left (by omega) _)
  have pr : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases pr.dvd_or_dvd a with g|g <;> omega

theorem row4 {p k n : ℕ} {t u : V} (s : Seed n p t) (atCell : At p t k)
    (odd : (p:ℤ)%2=1) (h : (u.dot (tag k)-p)%4=0) : u.dot t%4=1 := by
  have z : t.z*p%4=1 := s.last
  have x := atCell.1
  have y := atCell.2
  have a : 4 ∣ (u.dot t-1)*p := by
    rw [show (u.dot t-1)*p = u.x*(t.x*p-(tag k).x)+u.y*(t.y*p-(tag k).y)+
      u.z*(t.z*p-1)+(u.dot (tag k)-p) by simp only [V.dot,tag];ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_right (by omega) _))
      (Int.dvd_iff_emod_eq_zero.mpr h)
  have pr : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have cp : IsCoprime 4 (p:ℤ) := by
    rw [show (4:ℤ)=2^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ (p:ℤ))).pow_left
  have := cp.dvd_of_dvd_mul_right a
  omega

theorem apply_map {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (e : legal p k A=true) : Point n (A.ev t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨g,nz⟩,odd⟩,u⟩,v⟩,w⟩
  have r := (scales_norm g t).trans s.norm
  obtain ⟨x,y,_⟩ := residues r
  exact ⟨r,row5 s nz u x,row5 s nz v y,row4 s a odd w⟩

def clause (A : M) (side : ℕ) : M := ⟨V.zero,if side=0 then A.u else A.v,A.w⟩

theorem inequality {p k n : ℕ} {t : V} {A : M} (s : Seed n p t) (a : At p t k)
    (fail : ¬Goal n) (e : legal p k A=true) (side : ℕ) : PairAt t (clause A side) := by
  have h : 1<(A.ev t).z ∨ 3<(A.ev t).x ∧ 3<(A.ev t).y := by
    by_contra! h
    exact fail ⟨_,apply_map s a e,h.1,by omega⟩
  simp only [M.ev] at h
  unfold PairAt
  simp only [clause]
  split <;> omega

end Lifts.Six

/-
# Returning the removed square while orienting both coordinates

An input t has norm F. A checked matrix A of denominator d sends it to
the diagonal form Q with multiplier 4 p². Congruences are tested on
a cell of the normalized pair (t.x/t.z,t.y/t.z) modulo q. The last
coordinate of the output must be 1 modulo 3, even when 3 divides d.
-/

namespace Lifts.Eight

def pair (v w : V) := 21*v.x*w.x+15*v.y*w.y+280*v.z*w.z

theorem expansion (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2*(pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

def scales (A : M) (h : ℤ) : Bool :=
  decide (Q A.c₁=84*h^2) && decide (Q A.c₂=36*h^2) && decide (Q A.c₃=280*h^2) &&
    decide (pair A.c₁ A.c₂=42*h^2) && decide (pair A.c₁ A.c₃=0) && decide (pair A.c₂ A.c₃=0)

theorem scales_norm {A : M} {h : ℤ} (e : scales A h=true) (t : V) :
    Q (A.ev t)=4*h^2*F t := by
  simp only [scales,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,b⟩,c⟩
  rw [expansion,u,v,w,a,b,c,F]
  ring

structure Region where
  q : ℤ
  i : ℤ
  j : ℤ
  k : ℤ

def Region.dir (r : Region) : V := ⟨r.i,r.j,1⟩

structure At (t : V) (r : Region) : Prop where
  x : r.q ∣ t.x-r.i*t.z
  y : r.q ∣ t.y-r.j*t.z
  k : t.y%2=r.k

theorem divide {d : ℤ} {r : Region} {t u : V} (h : At t r) (l : d ∣ r.q)
    (e : d ∣ u.dot r.dir) : d ∣ u.dot t := by
  rw [show u.dot t = u.dot r.dir*t.z+u.x*(t.x-r.i*t.z)+u.y*(t.y-r.j*t.z) by
    simp only [Region.dir,V.dot]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right (l.trans h.x) _))
    (dvd_mul_of_dvd_right (l.trans h.y) _)

def checkB (b : V) (k h : ℤ) : Bool :=
  decide (b.x%7=0) && decide (b.z%7=0) && decide ((b.y-h)%7=0) &&
    decide (b.z%2=0) && decide ((b.x*(1-k)+b.y*k)%2=1)

def checkC (c : V) (r : Region) (d h : ℤ) : Bool :=
  decide (c.x%3=0) && decide (c.y%3=0) && decide ((c.dot r.dir-h)%(3*d)=0)

def legal (p : ℕ) (r : Region) (d : ℤ) (A : M) : Bool :=
  decide (0<d) && decide (d%2=1) && decide (d%7≠0) && decide (r.q%d=0) &&
    scales A (d*p) && checkB A.v r.k (d*p) && checkC A.w r d (d*p) &&
    decide (A.u.dot r.dir%d=0) && decide (A.v.dot r.dir%d=0)

theorem middle {d : ℤ} {p n : ℕ} {t b : V} {r : Region} {y : ℤ} (h : At t r)
    (s : Seed n p t) (odd : d%2=1) (nz : d%7≠0)
    (l : checkB b r.k (d*p)=true) (e : b.dot t=y*d) : y%14=5 := by
  simp only [checkB,Bool.and_eq_true,decide_eq_true_eq] at l
  rcases l with ⟨⟨⟨⟨a,c⟩,f⟩,g⟩,w⟩
  have v := s.second
  have s7 : (7:ℤ) ∣ (y-5)*d := by
    rw [show (y-5)*d=b.x*t.x+(b.y-d*p)*t.y+b.z*t.z+d*((p:ℤ)*t.y-5) by
      unfold V.dot at e;linear_combination -e]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (by omega) _)
      (dvd_mul_of_dvd_left (by omega) _)) (dvd_mul_of_dvd_left (by omega) _))
      (dvd_mul_of_dvd_right (by omega) _)
  have pr : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have uy : 7 ∣ y-5 := (pr.dvd_or_dvd s7).resolve_right (by omega)
  have k := h.k
  have m := s.parity
  have z : (2:ℤ) ∣ y*d-(b.x*(1-r.k)+b.y*r.k) := by
    rw [← e,show b.dot t-(b.x*(1-r.k)+b.y*r.k) =
      b.x*(t.x-(1-r.k))+b.y*(t.y-r.k)+b.z*t.z by unfold V.dot;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_left (by omega) _)
  have : y*d%2=y%2 := by rw [Int.mul_emod,odd]; simp
  omega

theorem last {d : ℤ} {p n : ℕ} {t c : V} {r : Region} (h : At t r)
    (s : Seed n p t) (l : d ∣ r.q) (e : checkC c r d (d*p)=true) :
    ∃ z : ℤ, c.dot t=z*d ∧ z%3=1 := by
  simp only [checkC,Bool.and_eq_true,decide_eq_true_eq] at e
  have v := s.third
  have u : 3*d ∣ c.dot t-d := by
    rw [show c.dot t-d=(c.dot r.dir-d*p)*t.z+
      c.x*(t.x-r.i*t.z)+c.y*(t.y-r.j*t.z)+((p:ℤ)*t.z-1)*d by
        simp only [V.dot,Region.dir]; ring]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr e.2) _)
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.1) (l.trans h.x)))
      (mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr e.1.2) (l.trans h.y)))
      (mul_dvd_mul (by omega) (dvd_refl _))
  obtain ⟨k,hk⟩ := u
  exact ⟨3*k+1,by linear_combination hk,by omega⟩

theorem inequality {n p : ℕ} {t : V} {r : Region} {d : ℤ} {A : M}
    (s : Seed n p t) (h : At t r) (fail : ¬ Goal n)
    (ok : legal p r d A = true) : PairAt t A := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨pos,odd⟩,nz⟩,dv⟩,eq⟩,b⟩,c⟩,u⟩,v⟩
  obtain ⟨x,ex⟩ := divide h dv u
  obtain ⟨y,ey⟩ := divide h dv v
  rw [mul_comm d] at ex ey
  have my := middle h s odd nz b ey
  obtain ⟨z,ez,mz⟩ := last h s dv c
  have e := scales_norm eq t
  simp only [Q,M.ev,ex,ey,ez] at e
  have norm : Q ⟨x,y,z⟩=4*m n := by
    rw [← s.norm]
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    simp only [Q]
    linear_combination e
  unfold PairAt
  rw [ey,ez]
  by_contra! w
  have l : y ≤ 5 := by
    by_contra! f
    exact (not_lt.mpr w.1) (mul_pos (by omega) pos)
  have z' : z ≤ 1 := by
    by_contra! f
    exact (not_lt.mpr w.2) (mul_pos (by omega) pos)
  exact fail ⟨⟨x,y,z⟩,⟨norm,my,mz⟩,l,z'⟩

end Lifts.Eight

/-
# Checking the sign certificates for the hexagonal row

There are four residue tags. Each record starts with a five-bit
length, then the matrices and one bit per clause for which of the
two heptagonal coordinates is being used. A sign tree follows.
-/

namespace Lifts.Six

structure Record where
  r : ℕ
  data : ℕ

def read (p r : ℕ) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 1)
    legal p r A && read p r k (data >>> 145) (clause A (data%2)::L)

def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) && (List.range 4).all fun i => L.any (fun e => decide (i=e.r))

theorem read_false {n p r k data : ℕ} {t : V} {L : List M} (s : Seed n p t)
    (h : At p t r) (fail : ¬Goal n) (ok : read p r k data L=true)
    (w : ∀ A ∈ L, PairAt t A) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro A ha
    rcases List.mem_cons.mp ha with rfl|g
    · exact inequality s h fail ok.1 _
    · exact w _ g

theorem restore {n p : ℕ} {L : List Record} (div : p^2 ∣ 40*n+23)
    (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div
  obtain ⟨k,hk,h⟩ := locate s
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get ok.2 hk)
  rw [of_decide_eq_true e] at h
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

structure Entry where
  p : ℕ
  records : List Record

def ok (E : Entry) : Bool :=
  certified E.p E.records

def covers (L : List Entry) : Bool :=
  (List.range 1001).all fun a =>
    if (a=11 ∨ 17≤a) ∧ a.Coprime 40 then L.any (fun e => decide (a%e.p=0)) else true

theorem criterion {n a : ℕ} {L : List Entry} (okAll : L.all ok=true)
    (cov : covers L=true) (lo : a=11 ∨ 17≤a) (hi : a≤1000) (div : a^2 ∣ 40*n+23) :
    Goal n := by
  have cop : (40*n+23).Coprime 40 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show (40*n+23)%40=23 by omega]
    decide
  have cp : a.Coprime 40 :=
    Nat.Coprime.of_dvd_left ((dvd_pow_self a (by decide : 2≠0)).trans div) cop
  have h := List.all_eq_true.mp cov a (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro lo cp)] at h
  obtain ⟨e,u,v⟩ := List.any_eq_true.mp h
  have w := all_get okAll u
  have d : e.p ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true v)
  exact restore ((pow_dvd_pow_of_dvd d 2).trans div) w

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Lifts.Six

/-
# Checking the sign certificates for the octagonal and nonagonal row

Each entry covers a region of modulus dividing 9. Store the number of
matrices in five bits, their denominators in four bits, and their nine
signed coefficients in 16 bits each. The remaining data is the tree.
-/

namespace Lifts.Eight

structure Record where
  r : Region
  data : ℕ

def read (p : ℕ) (r : Region) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 4)
    legal p r (↑(data%16 : ℕ)) A && read p r k (data >>> 148) (A::L)

def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

def includes (i j k : ℕ) (u : Record) : Bool :=
  decide ((9:ℤ)%u.r.q=0) && decide (u.r.k=(k:ℤ)) &&
    decide (((i:ℤ)-u.r.i)%u.r.q=0) && decide (((j:ℤ)-u.r.j)%u.r.q=0)

def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) &&
  [0,1].all fun k => (List.range 9).all fun i => (List.range 9).all fun j =>
    L.any (includes i j k)

theorem read_false {n p k data : ℕ} {t : V} {r : Region} {L : List M} (s : Seed n p t)
    (h : At t r) (fail : ¬Goal n) (ok : read p r k data L=true)
    (w : ∀ A ∈ L, PairAt t A) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro A ha
    rcases List.mem_cons.mp ha with rfl|g
    · exact inequality s h fail ok.1
    · exact w _ g

theorem normalize {t : V} {n p : ℕ} (s : Seed n p t) (x : ℤ) :
    ∃ i ∈ List.range 9, (9:ℤ) ∣ x-(i:ℤ)*t.z := by
  have pr : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have n : ¬3 ∣ t.z := by
    intro l
    have := dvd_mul_of_dvd_right l (p:ℤ)
    have := s.third
    omega
  have cp : IsCoprime t.z 9 := by
    rw [show (9:ℤ)=3^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr n).symm.pow_right
  obtain ⟨a,b,h⟩ := cp
  refine ⟨(x*a%9).toNat,List.mem_range.mpr (by omega),b*x+(x*a/9)*t.z,?_⟩
  rw [Int.toNat_of_nonneg (by omega),Int.emod_def]
  linear_combination -x*h

theorem checked {n p : ℕ} {L : List Record} (div : p^2 ∣ 210*n+211)
    (big : p^2<210*n+211) (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div big
  obtain ⟨i,hi,x⟩ := normalize s t.x
  obtain ⟨j,hj,y⟩ := normalize s t.y
  let k := (t.y%2).toNat
  have hk : k ∈ [0,1] := by simp only [List.mem_cons,List.not_mem_nil,or_false];dsimp [k];omega
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get (all_get (all_get ok.2 hk) hi) hj)
  simp only [includes,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at e
  have a := e.1.1.1
  have h : At t r.r := by
    constructor
    · rw [show t.x-r.r.i*t.z=t.x-i*t.z+((i:ℤ)-r.r.i)*t.z by ring]
      exact dvd_add (a.trans x) (dvd_mul_of_dvd_left e.1.2 _)
    · rw [show t.y-r.r.j*t.z=t.y-j*t.z+((j:ℤ)-r.r.j)*t.z by ring]
      exact dvd_add (a.trans y) (dvd_mul_of_dvd_left e.2 _)
    · rw [e.1.1.2]
      exact (Int.toNat_of_nonneg (by omega : 0≤t.y%2)).symm
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

def small (p : ℕ) (v : V) : Bool :=
  decide (p^2%210≠1) ||
    (decide (Q v=4*(p:ℤ)^2) && decide (v.y%14=5) && decide (v.z%3=1) &&
      decide (v.y≤5) && decide (v.z≤1))

theorem restore {n p : ℕ} {L : List Record} {v : V} (div : p^2 ∣ 210*n+211)
    (ok : certified p L=true) (one : small p v=true) : Goal n := by
  have a : p^2≤210*n+211 := Nat.le_of_dvd (by omega) div
  rcases a.eq_or_lt with a|a
  · simp only [small,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at one
    rcases one with z|⟨⟨⟨⟨e,y⟩,z⟩,b⟩,c⟩
    · omega
    have d : (p:ℤ)^2=m n := by unfold m;exact_mod_cast a
    rw [d] at e
    exact ⟨v,⟨e,y,z⟩,b,c⟩
  · exact checked div a ok

structure Entry where
  p : ℕ
  records : List Record
  witness : V

def ok (E : Entry) : Bool :=
  certified E.p E.records && small E.p E.witness

def covers (L : List Entry) : Bool :=
  (List.range 1001).all fun a =>
    if 29≤a ∧ a.Coprime 210 then L.any (fun e => decide (a%e.p=0)) else true

theorem criterion {n a : ℕ} {L : List Entry} (okAll : L.all ok=true)
    (cov : covers L=true) (lo : 29≤a) (hi : a≤1000) (div : a^2 ∣ 210*n+211) :
    Goal n := by
  have cop : (210*n+211).Coprime 210 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show (210*n+211)%210=1 by omega]
    decide
  have cp : a.Coprime 210 :=
    Nat.Coprime.of_dvd_left ((dvd_pow_self a (by decide : 2≠0)).trans div) cop
  have h := List.all_eq_true.mp cov a (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro lo cp)] at h
  obtain ⟨e,u,v⟩ := List.any_eq_true.mp h
  have w := all_get okAll u
  rw [ok,Bool.and_eq_true] at w
  have d : e.p ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true v)
  exact restore ((pow_dvd_pow_of_dvd d 2).trans div) w.1 w.2

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Lifts.Eight

/-
# Recovering the polygonal indices

The generalized heptagonal index is unrestricted. Both other indices
are nonnegative, including in the interpretation of the OEIS count.
-/

namespace Lifts

-- Adapted from @zipzagster's doubled polynomial identity in
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem twice (k y : ℕ) :
    2 * Nat.polygonalNumber k y = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_twice (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (twice k y)
  cases y with
  | zero => simp [Nat.polygonalNumber]
  | succ b => push_cast at h ⊢; simpa using h

theorem six {c : ℤ} (h : c%4=1) (l : c≤1) :
    ∃ t : ℕ, 8*(Nat.polygonalNumber 6 t:ℤ)+1=c^2 ∧ 1-4*(t:ℤ)=c := by
  let t := ((1-c)/4).toNat
  have e : 1-4*(t:ℤ)=c := by dsimp [t]; omega
  have f : (1-4*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 6 t
  norm_num at g
  linear_combination 4*g+f

theorem seven {a : ℤ} (h : a%10=3) :
    ∃ t : ℤ, 40*(Nat.generalizedPolygonalNumber 7 t:ℤ)+9=a^2 ∧ 3-10*t=a := by
  let t := (3-a)/10
  have e : 3-10*t=a := by dsimp [t]; omega
  have sq : (3-10*t)^2=a^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have pos : 0≤5*t^2-3*t := by nlinarith [Int.le_self_sq t]
  have ev : 2 ∣ 5*t^2-3*t := by
    have g : 2 ∣ t*(t+1) := by
      rcases (by omega : 2 ∣ t ∨ 2 ∣ t+1) with u|u
      · exact dvd_mul_of_dvd_left u _
      · exact dvd_mul_of_dvd_right u _
    rw [show 5*t^2-3*t=5*(t*(t+1))-2*(4*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_right _ _)
  have r : 2*(Nat.generalizedPolygonalNumber 7 t:ℤ)=5*t^2-3*t := by
    change 2*((((5:ℤ)*t^2-3*t)/2).toNat:ℤ)=_
    rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' ev]
  linear_combination 20*r + sq

theorem other {b : ℤ} (h : b%10=3) (l : b≤3) :
    ∃ t : ℕ, 40*(Nat.polygonalNumber 7 t:ℤ)+9=b^2 ∧ 3-10*(t:ℤ)=b := by
  let t := ((3-b)/10).toNat
  have e : 3-10*(t:ℤ)=b := by dsimp [t]; omega
  have f : (3-10*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 7 t
  norm_num at g
  linear_combination 20*g+f

theorem octagon {c : ℤ} (h : c%3=1) (l : c≤1) :
    ∃ t : ℕ, 3*(Nat.polygonalNumber 8 t:ℤ)+1=c^2 := by
  let t := ((1-c)/3).toNat
  have e : 1-3*(t:ℤ)=c := by dsimp [t];omega
  have f : (1-3*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 8 t
  norm_num at g
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination 3*g+2*f

theorem nonagon {b : ℤ} (h : b%14=5) (l : b≤5) :
    ∃ t : ℕ, 56*(Nat.polygonalNumber 9 t:ℤ)+25=b^2 := by
  let t := ((5-b)/14).toNat
  have e : 5-14*(t:ℤ)=b := by dsimp [t];omega
  have f : (5-14*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 9 t
  norm_num at g
  linear_combination 28*g+f

theorem Six.convert {n : ℕ} (h : Six.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨v,p,c,b⟩ := h
  obtain ⟨x,y,norm,u,w,l⟩ : ∃ x y : ℤ, x^2+y^2+5*v.z^2=40*(n:ℤ)+23 ∧
      x%10=3 ∧ y%10=3 ∧ y≤3 := by
    rcases b with b|b
    · exact ⟨v.y,v.x,by rw [add_comm (v.y^2)];exact p.norm,p.second,p.first,b⟩
    · exact ⟨v.x,v.y,p.norm,p.first,p.second,b⟩
  obtain ⟨a,ha,_⟩ := seven u
  obtain ⟨d,hd,_⟩ := six p.last c
  obtain ⟨e,he,_⟩ := other w l
  exact ⟨a,d,e,by omega⟩

theorem xmod {x : ℤ} (h : x^2%10=9) : x%10=3 ∨ (-x)%10=3 := by
  suffices x%10=3 ∨ x%10=7 by omega
  have a := Int.modEq_iff_dvd.mp ((Int.mod_modEq x 10).pow 2)
  have b : 0≤x%10 := by omega
  have c : x%10<10 := by omega
  interval_cases x%10 <;> norm_num at a ⊢ <;> omega

theorem Eight.odd {n : ℕ} {v : V} (h : Eight.Target n v) :
    v.x%10=3 ∨ (-v.x)%10=3 := by
  obtain ⟨e,a,b⟩ := h
  unfold Eight.Q Eight.m at e
  have z := Int.modEq_iff_dvd.mp ((Int.mod_modEq v.y 2).pow 2)
  rw [show v.y%2=1 by omega] at z
  norm_num at z
  apply xmod
  omega

theorem Eight.convert {n : ℕ} (h : Eight.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 8 9 := by
  obtain ⟨v,t,b,c⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 40*(Nat.generalizedPolygonalNumber 7 k:ℤ)+9=v.x^2 := by
    rcases Eight.odd t with l|l
    · obtain ⟨k,d,_⟩ := seven l
      exact ⟨_,d⟩
    · obtain ⟨k,d,_⟩ := seven l
      rw [neg_sq] at d
      exact ⟨_,d⟩
  obtain ⟨x,hx⟩ := octagon t.2.2 c
  obtain ⟨y,hy⟩ := nonagon t.2.1 b
  have e := t.1
  unfold Eight.Q Eight.m at e
  exact ⟨k,x,y,by omega⟩

end Lifts

/-
# A common pointed form for the two pentagonal rows

The Boolean parameter b distinguishes the nonagonal row (true)
from the hexagonal row (false).
-/

namespace Lifts.Pent

def r (b : Bool) : ℤ := if b then 21 else 3
def s (b : Bool) : ℤ := if b then 35 else 5
def l (b : Bool) : ℤ := if b then 14 else 4
def c (b : Bool) : ℤ := if b then 5 else 1
def N (b : Bool) (n : ℕ) := if b then 840*n+599 else 120*n+47

def Q (b : Bool) (v : V) := r b*v.x^2+s b*v.y^2+15*v.z^2

structure Point (b : Bool) (n : ℕ) (v : V) : Prop where
  norm : Q b v = N b n
  odd : v.x%2=1
  mid : v.y%6=1
  last : v.z%(l b)=c b

def Goal (b : Bool) (n : ℕ) := ∃ v, Point b n v ∧ v.y≤1 ∧ v.z≤c b

def Prim (t : V) : Prop := ∀ d : ℤ, d ∣ t.x → d ∣ t.y → d ∣ t.z → d ∣ 1

structure Seed (b : Bool) (n p : ℕ) (t : V) : Prop where
  scaled : Point b n (t.scale p)
  normed : t.x%4=t.y%4
  primitive : Prim t

theorem Qscale (b : Bool) (t : V) (p : ℤ) : Q b (t.scale p)=p^2*Q b t := by
  simp only [Q,V.scale]; ring

theorem odd_left {p x : ℤ} (h : x*p%2=1) : x%2=1 := by
  rw [Int.mul_emod] at h
  by_contra! b
  rw [show x%2=0 by omega] at h
  norm_num at h

theorem odd_times {p x : ℤ} (hp : p%2=1) (h : x%2=1) : x*p%2=1 := by
  rw [Int.mul_emod,hp,h]
  decide

theorem Seed.odd {b : Bool} {n p : ℕ} {t : V} (h : Seed b n p t) :
    t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=1 ∧ t.y%3≠0 := by
  have m : t.y*(p:ℤ)%6=1 := h.scaled.mid
  have v : t.z*(p:ℤ)%(l b)=c b := h.scaled.last
  refine ⟨odd_left h.scaled.odd, odd_left (p:=p) (by omega), odd_left (p:=p) ?_, ?_⟩
  · cases b <;> norm_num [l,c] at v <;> omega
  intro h3
  have e := dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr h3) (p:ℤ)
  omega

theorem root {b : Bool} {n : ℕ} {v : V} (h : Q b v=N b n) (hx : v.x%2=1)
    (hy : v.y%2=1) (hz : v.z%2=1) :
    (v.x%10=3 ∨ (-v.x)%10=3) ∧ (v.y%6=1 ∨ (-v.y)%6=1) ∧
      (v.z%l b=c b ∨ (-v.z)%l b=c b) := by
  have m : v.x^2%5=4 ∧ v.y^2%3=1 := by
    cases b <;> norm_num [Q,r,s,N] at h <;> omega
  obtain ⟨x,y⟩ := m
  refine ⟨?_,?_,?_⟩
  · rw [sq,Int.mul_emod] at x
    have hl : 0 ≤ v.x%5 := by omega
    have hu : v.x%5 < 5 := by omega
    interval_cases w : (v.x%5) <;> omega
  · rw [sq,Int.mul_emod] at y
    have hl : 0 ≤ v.y%3 := by omega
    have hu : v.y%3 < 3 := by omega
    interval_cases w : (v.y%3) <;> omega
  cases b
  · change v.z%4=1 ∨ (-v.z)%4=1
    omega
  change v.z%14=5 ∨ (-v.z)%14=5
  norm_num [Q,r,s,N] at h
  have m : v.z^2%7=4 := by omega
  rw [sq,Int.mul_emod] at m
  have hl : 0 ≤ v.z%7 := by omega
  have hu : v.z%7 < 7 := by omega
  interval_cases w : (v.z%7) <;> omega

theorem initial {b : Bool} {p n : ℕ} (div : p^2 ∣ N b n) : ∃ t, Seed b n p t := by
  cases b
  · obtain ⟨⟨x,y,z⟩,⟨⟨e,l,a,c⟩,u,v⟩⟩ :=
      OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.Lifts.Pent.initial
        (b:=false) (p:=p) (n:=n) div
    exact ⟨⟨x,y,z⟩,⟨⟨e,l,a,c⟩,u,v⟩⟩
  obtain ⟨⟨x,y,z⟩,⟨⟨e,l,a,c⟩,u,v⟩⟩ :=
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.Lifts.Pent.initial
      (b:=true) (p:=p) (n:=n) div
  exact ⟨⟨x,y,z⟩,⟨⟨e,l,a,c⟩,u,v⟩⟩

theorem pentagon {y : ℤ} (hy : y%6=1) (le : y≤1) :
    ∃ u : ℕ, 24*(Nat.polygonalNumber 5 u:ℤ)+1=y^2 := by
  let u := ((1-y)/6).toNat
  have a : 1-6*(u:ℤ)=y := by dsimp [u];omega
  have s : (1-6*(u:ℤ))^2=y^2 := by rw [a]
  have e := cast_twice 5 u
  norm_num at e
  exact ⟨u,by linear_combination 12*e+s⟩

theorem convert {b : Bool} {n : ℕ} (g : Goal b n) :
    OeisA255916.IsSumOfGmPjPk 7 n 5 (if b then 9 else 6) := by
  obtain ⟨v,p,y,z⟩ := g
  have odd : v.z%2=1 := by
    have w := p.last
    cases b <;> norm_num [l,c] at w <;> omega
  obtain ⟨a,ha⟩ : ∃ a : ℤ, 40*(Nat.generalizedPolygonalNumber 7 a:ℤ)+9=v.x^2 := by
    rcases (root p.norm p.odd (by have := p.mid; omega) odd).1 with h|h
    · obtain ⟨a,u,_⟩ := seven h
      exact ⟨a,u⟩
    · obtain ⟨a,u,_⟩ := seven h
      rw [neg_sq] at u
      exact ⟨a,u⟩
  obtain ⟨i,hi⟩ := pentagon p.mid y
  have h := p.norm
  cases b
  · change OeisA255916.IsSumOfGmPjPk 7 n 5 6
    obtain ⟨j,hj,_⟩ := six p.last z
    norm_num [Q,N,r,s] at h
    exact ⟨a,i,j,by omega⟩
  change OeisA255916.IsSumOfGmPjPk 7 n 5 9
  obtain ⟨j,hj⟩ := nonagon p.last z
  norm_num [Q,N,r,s] at h
  exact ⟨a,i,j,by omega⟩

end Lifts.Pent

/-
# Projective cells for lifting square factors

The two denominators of the ratio coordinates both equal the middle
coordinate, which is coprime to 6. The modulus divides 6^6.
-/

namespace Lifts.Pent

def frame (q i j : ℕ) : M := ⟨⟨i,q,0⟩,⟨1,0,0⟩,⟨j,0,q⟩⟩

def At (v : V) (q i j : ℕ) : Prop :=
  v.x ≡ i*v.y [ZMOD (q:ℤ)] ∧ v.z ≡ j*v.y [ZMOD (q:ℤ)]

theorem asFrame {q i j : ℕ} {x : V} (e : At x q i j) :
    ∃ t, x = (frame q i j).ev t := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp e.2.symm
  refine ⟨⟨x.y,a,b⟩, ?_⟩
  apply V.ext <;> simp [frame,M.ev,V.dot] <;> omega

theorem unit_six {q : ℕ} {v : ℤ} (d : (q : ℤ) ∣ 46656) (h : v%6 = 1) :
    ∃ r : ℤ, v*r ≡ 1 [ZMOD (q : ℤ)] := by
  let a := v/6
  have e : v = 1 + 6*a := by dsimp [a]; omega
  refine ⟨1 - 6*a + (6*a)^2 - (6*a)^3 + (6*a)^4 - (6*a)^5, Int.modEq_iff_dvd.mpr ?_⟩
  apply dvd_trans d
  exact ⟨a^6, by rw [e]; ring⟩

theorem reduced (z : ℤ) {q : ℕ} (h : 0 < (q : ℤ)) :
    (z % (q : ℤ)).toNat < q ∧ z ≡ ↑(z % (q : ℤ)).toNat [ZMOD (q : ℤ)] := by
  have r := Int.emod_nonneg z h.ne'
  refine ⟨by have := Int.emod_lt_of_pos z h; omega, ?_⟩
  rw [Int.toNat_of_nonneg r]
  exact (Int.mod_modEq _ _).symm

theorem locate {n p q : ℕ} {t : V} {b : Bool}
    (h : Seed b n p t) (hd : 0<q) (unit : q ∣ 46656) (four : 4 ∣ q) :
    ∃ i j, i<q/4 ∧ j<q/2 ∧ At t q (4*i+1) (2*j+1) := by
  have f : (4:ℤ) ∣ q := by exact_mod_cast four
  obtain ⟨u,hu⟩ := unit_six (v:=t.y*p) (q:=q) (by exact_mod_cast unit) h.scaled.mid
  have un : t.y*((p:ℤ)*u) ≡ 1 [ZMOD (q:ℤ)] := by rw [← mul_assoc];exact hu
  have res (x : ℤ) : ∃ i : ℕ, i<q ∧ x ≡ i*t.y [ZMOD (q:ℤ)] := by
    obtain ⟨l,e⟩ := reduced ((p:ℤ)*u*x) (q:=q) (by omega)
    refine ⟨_,l,?_⟩
    apply Int.ModEq.trans _ (e.mul_right t.y)
    convert (un.symm.mul_right x) using 1 <;> ring
  obtain ⟨i,a,e⟩ := res t.x
  obtain ⟨j,d,g⟩ := res t.z
  have u4 : (i:ℤ) ≡ 1 [ZMOD 4] := by
    have hy : t.y ≡ (i:ℤ)*t.y [ZMOD 4] :=
      Int.ModEq.trans (show t.y ≡ t.x [ZMOD 4] from h.normed.symm) (e.of_dvd f)
    have hz := (hy.mul_right ((p:ℤ)*u)).symm
    rw [mul_assoc] at hz
    exact (show (i:ℤ) ≡ i*1 [ZMOD 4] by rw [mul_one]).trans
      (((un.of_dvd f).symm.mul_left _).trans (hz.trans (un.of_dvd f)))
  have dz : (2:ℤ) ∣ q := dvd_trans (by decide : (2:ℤ) ∣ 4) f
  have r := (g.of_dvd dz).trans
    ((show t.y ≡ 1 [ZMOD 2] from h.odd.2.1).mul_left _)
  rw [mul_one] at r
  have z := h.odd.2.2.1
  unfold Int.ModEq at r u4
  refine ⟨i/4,j/2,by omega,by omega,?_⟩
  rw [show 4*(i/4)+1=i by omega, show 2*(j/2)+1=j by omega]
  exact ⟨e,g⟩

theorem At.reduce {r q i j u v : ℕ} {t : V}
    (e : At t q u v) (a : r ∣ q) (x : u%r=i) (z : v%r=j) :
    At t r i j := by
  subst i
  subst j
  have h : (r:ℤ) ∣ q := by exact_mod_cast a
  unfold At
  push_cast
  exact ⟨(e.1.of_dvd h).trans ((Int.mod_modEq _ _).symm.mul_right _),
    (e.2.of_dvd h).trans ((Int.mod_modEq _ _).symm.mul_right _)⟩

end Lifts.Pent

namespace Lifts.Pent

def pair (b : Bool) (t u : V) := r b*t.x*u.x+s b*t.y*u.y+15*t.z*u.z

def congruent (u v : V) (m : ℤ) : Bool :=
  decide ((u.x-v.x)%m=0) && decide ((u.y-v.y)%m=0) && decide ((u.z-v.z)%m=0)

def times (A : M) (p : ℤ) : M := ⟨A.u.scale p,A.v.scale p,A.w.scale p⟩

def legal (b : Bool) (A B : M) : Bool :=
  decide (Q b A.c₁=Q b B.c₁) && decide (Q b A.c₂=Q b B.c₂) &&
  decide (Q b A.c₃=Q b B.c₃) && decide (pair b A.c₁ A.c₂=pair b B.c₁ B.c₂) &&
  decide (pair b A.c₁ A.c₃=pair b B.c₁ B.c₃) &&
  decide (pair b A.c₂ A.c₃=pair b B.c₂ B.c₃) &&
  congruent B.u A.u 2 && congruent B.v A.v 6 && congruent B.w A.w (l b)

theorem times_ev (A : M) (p : ℤ) (t : V) : (times A p).ev t=(A.ev t).scale p := by
  apply V.ext <;> simp only [M.ev,times,V.scale,V.dot] <;> ring

theorem matches_dot {u v : V} {m : ℤ} (t : V) (h : congruent u v m=true) :
    u.dot t % m = v.dot t % m := by
  simp only [congruent, Bool.and_eq_true, decide_eq_true_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have e : m ∣ u.dot t - v.dot t := by
    rw [show u.dot t - v.dot t =
      (u.x-v.x)*t.x+(u.y-v.y)*t.y+(u.z-v.z)*t.z by unfold V.dot;ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _) (dvd_mul_of_dvd_left h.1.2 _))
      (dvd_mul_of_dvd_left h.2 _)
  exact (Int.modEq_iff_dvd.mpr e).symm

theorem expansion (b : Bool) (A : M) (t : V) :
    Q b (A.ev t) =
      Q b A.c₁ * t.x^2 + Q b A.c₂ * t.y^2 + Q b A.c₃ * t.z^2 +
      2 * (pair b A.c₁ A.c₂ * t.x*t.y + pair b A.c₁ A.c₃ * t.x*t.z + pair b A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q,pair,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

theorem move {b : Bool} {n : ℕ} {A B : M} {t : V} (e : legal b A B=true)
    (h : Point b n (A.ev t)) : Point b n (B.ev t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,a⟩,d⟩,f⟩
  have hn := h.norm
  rw [expansion,e1,e2,e3,e4,e5,e6,← expansion] at hn
  exact ⟨hn,(matches_dot t a).trans h.odd,(matches_dot t d).trans h.mid,
    (matches_dot t f).trans h.last⟩

def read (b : Bool) (A : M) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let B := readM data
    legal b A B && read b A k (data >>> 144) (B::L)

theorem read_false {n k data : ℕ} {b : Bool} {A : M} {t : V} {L : List M}
    (h : Point b n (A.ev t)) (bad : ¬ Goal b n) (ok : read b A k data L=true)
    (w : ∀ B ∈ L, PairAt t B) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro B hB
    rcases List.mem_cons.mp hB with rfl|hB
    · have pt := move ok.1 h
      have le : 0≤c b := by cases b <;> decide
      by_contra! g
      unfold PairAt at g
      push Not at g
      exact bad ⟨_,pt,show ((readM data).ev t).y≤1 from le_trans g.1 (by decide),
        le_trans g.2 le⟩
    exact w B hB

end Lifts.Pent

/-
# Checking the sign tables

For each listed factor the certificates are grouped by the least
modulus at which a sign contradiction is available. The lookup index
assigns a record to every finer cell. Its zero entries are the
explicitly listed exceptional cells.
-/

namespace Lifts.Pent

structure Record where
  q : ℕ
  x : ℕ
  z : ℕ
  data : ℕ

structure Entry where
  p : ℕ
  q : ℕ
  records : List Record
  residual : List (ℕ × ℕ)
  index : ℕ

def valid (b : Bool) (p : ℕ) (o : Record) : Bool :=
  read b (times (frame o.q o.x o.z) p) (o.data%32) (o.data >>> 5) []

def hit (e : Entry) (x z : ℕ) : Bool :=
  let k := (e.index >>> (10*(x/4*(e.q/2)+z/2)))%1024
  if k=0 then decide ((x,z) ∈ e.residual)
  else match e.records[k-1]? with
    | none => false
    | some u => decide (u.q ∣ e.q) && decide (x%u.q=u.x) && decide (z%u.q=u.z)

def ok (b : Bool) (e : Entry) : Bool :=
  decide (0<e.q) && decide (e.q ∣ 46656) && decide (4 ∣ e.q) &&
  e.records.all (valid b e.p) &&
    (List.range (e.q/4)).all fun i => (List.range (e.q/2)).all fun j =>
      hit e (4*i+1) (2*j+1)

theorem exclude {b : Bool} {n : ℕ} {t : V} {e : Entry} (h : Seed b n e.p t)
    (bad : ¬ Goal b n) (test : ok b e=true) :
    ∃ u ∈ e.residual, At t e.q u.1 u.2 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with ⟨⟨⟨⟨a,d⟩,f⟩,v⟩,all⟩
  obtain ⟨i,j,hi,hj,atCell⟩ := locate h a d f
  have w := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  unfold hit at w
  dsimp only at w
  split at w
  · exact ⟨(_, _),of_decide_eq_true w,atCell⟩
  split at w
  · contradiction
  rename_i o ho
  have mem : o ∈ e.records := List.mem_of_getElem? ho
  have valid := List.all_eq_true.mp v o mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at w
  have red := atCell.reduce w.1.1 w.1.2 w.2
  obtain ⟨x,rfl⟩ := asFrame red
  have p := h.scaled
  rw [← times_ev] at p
  exact (read_false p bad valid (by simp)).elim

def pass (b : Bool) (e : Entry) : Bool := ok b e && e.residual.isEmpty

theorem solve {b : Bool} {n : ℕ} {t : V} {e : Entry} (h : Seed b n e.p t)
    (test : pass b e=true) : Goal b n := by
  by_contra bad
  simp only [pass,Bool.and_eq_true,List.isEmpty_iff] at test
  obtain ⟨u,hu,_⟩ := exclude h bad test.1
  rw [test.2] at hu
  contradiction

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Lifts.Pent

/-
# Reflections in the last few nonagonal cells
-/

namespace Lifts.Pent

structure Zone where
  q : ℕ
  i : ℕ
  j : ℕ
  deriving DecidableEq

def Zone.base (z : Zone) := frame z.q z.i z.j
def Zone.has (z : Zone) (t : V) := At t z.q z.i z.j

def row (v : V) (A : M) : V := ⟨v.dot A.c₁,v.dot A.c₂,v.dot A.c₃⟩
def mult (A B : M) : M := ⟨row A.u B,row A.v B,row A.w B⟩
def idM : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

theorem ev_comp (A B : M) (t : V) : (mult A B).ev t=A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev,mult,row,V.dot,M.c₁,M.c₂,M.c₃] <;> ring

theorem ev_scale (A : M) (d : ℤ) (t : V) : A.ev (t.scale d)=(A.ev t).scale d := by
  apply V.ext <;> simp only [M.ev,V.dot,V.scale] <;> ring

theorem ev_ident (t : V) : idM.ev t=t := by
  apply V.ext <;> simp [idM,M.ev,V.dot]

structure Turn where
  d : ℤ
  A : M
  B : M
  k : ℕ

def multiple (k : ℕ) (v : V) : Bool :=
  decide ((k:ℤ) ∣ v.x) && decide ((k:ℤ) ∣ v.y) && decide ((k:ℤ) ∣ v.z)

def Turn.valid (z : Zone) (f : Turn) : Bool :=
  decide (f.d ∣ 120^2) && decide (mult f.A f.A=times idM (f.d^2)) &&
  decide (mult f.A z.base=times f.B f.d) && legal true z.base f.B &&
  decide (f.k ∣ 46656) && multiple f.k f.B.c₂ && multiple f.k f.B.c₃

def Free (n p : ℕ) (t : V) : Prop := Point true n (t.scale p) ∧ Prim t

theorem dot_dvd {m : ℤ} {t : V} (v : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ v.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

theorem free {f : Turn} {c : Zone} {n p : ℕ} {t : V}
    (v : f.valid c=true) (h : Seed true n p (c.base.ev t)) :
    Free n p (f.B.ev t) ∧ f.A.ev (c.base.ev t)=(f.B.ev t).scale f.d := by
  simp only [Turn.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  rcases v with ⟨⟨⟨⟨⟨⟨a,b⟩,l⟩,w⟩,_⟩,_⟩,_⟩
  have d : f.d≠0 := by intro g;rw [g] at a;norm_num at a
  have e : f.A.ev (c.base.ev t)=(f.B.ev t).scale f.d := by
    rw [← ev_comp,l,times_ev]
  have u := h.scaled
  rw [← ev_scale] at u
  have r := move w u
  rw [ev_scale] at r
  refine ⟨⟨r,?_⟩,e⟩
  have back : f.A.ev (f.B.ev t)=(c.base.ev t).scale f.d := by
    have g := congrArg (fun M => M.ev (c.base.ev t)) b
    rw [ev_comp,e,ev_scale,times_ev,ev_ident] at g
    have a (i : V → ℤ) := congrArg i g
    apply V.ext <;> apply mul_right_cancel₀ d
    · simpa only [V.scale,pow_two,mul_assoc] using a V.x
    · simpa only [V.scale,pow_two,mul_assoc] using a V.y
    · simpa only [V.scale,pow_two,mul_assoc] using a V.z
  intro m x y z
  have hm : m ∣ 840*(n:ℤ)+599 := by
    have q : Q true ((f.B.ev t).scale p)=840*(n:ℤ)+599 := by simpa [N] using r.norm
    rw [← q,Qscale,Q]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_add
      (dvd_mul_of_dvd_right (dvd_pow x (by decide : 2≠0)) _)
      (dvd_mul_of_dvd_right (dvd_pow y (by decide : 2≠0)) _))
      (dvd_mul_of_dvd_right (dvd_pow z (by decide : 2≠0)) _)) _
  have drop {j : ℤ} (k : m ∣ j*f.d) : m ∣ j :=
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.Nona.remove_factors hm 2 (k.trans (mul_dvd_mul_left j a))
  apply h.primitive m
  · apply drop
    change m ∣ ((c.base.ev t).scale f.d).x
    rw [← back]
    exact dot_dvd f.A.u x y z
  · apply drop
    change m ∣ ((c.base.ev t).scale f.d).y
    rw [← back]
    exact dot_dvd f.A.v x y z
  · apply drop
    change m ∣ ((c.base.ev t).scale f.d).z
    rw [← back]
    exact dot_dvd f.A.w x y z

theorem orient {n p : ℕ} {t : V} (h : Free n p t) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ Seed true n p ⟨s*t.x,t.y,t.z⟩ := by
  have a : t.x%2=1 := odd_left h.1.odd
  have m : t.y*p%6=1 := h.1.mid
  have b : t.y%2=1 := odd_left (p:=p) (by omega)
  by_cases e : t.x%4=t.y%4
  · exact ⟨1,Or.inl rfl,by rw [one_mul]; exact ⟨h.1,e,h.2⟩⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [neg_one_mul]
  refine ⟨⟨?_,?_,h.1.mid,h.1.last⟩,by dsimp;omega,?_⟩
  · simpa only [Q,V.scale,neg_mul,neg_sq] using h.1.norm
  · have hx : t.x*p%2=1 := h.1.odd
    simp only [V.scale,neg_mul];omega
  intro d x y z
  exact h.2 d (dvd_neg.mp x) y z

end Lifts.Pent

namespace Lifts.Pent

def Family (n p : ℕ) (zones : List Zone) :=
  ∀ t, Seed true n p t → ∃ w ∈ zones, w.has t

def Here (n p : ℕ) (z : Zone) (t : V) := Seed true n p t ∧ z.has t

def admits (f : Turn) (w : Zone) (sign : ℤ) : Bool :=
  decide ((sign*f.B.u.x - w.i*f.B.v.x) % (f.k:ℤ) = 0) &&
    decide ((f.B.w.x - w.j*f.B.v.x) % (f.k:ℤ) = 0)

def directs (f : Turn) (z : Zone) (L : List Zone) (kill : Bool) : Bool :=
  f.valid z && L.all fun w =>
    decide (f.k ∣ w.q) && !(admits f w (-1)) &&
    (!(admits f w 1) || (!kill && decide (w=z)))

theorem linear {k : ℕ} {r : V} {u : V} (h : (k:ℤ) ∣ u.y) (g : (k:ℤ) ∣ u.z) :
    u.dot r ≡ u.x*r.x [ZMOD (k:ℤ)] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [show u.dot r - u.x*r.x=u.y*r.y+u.z*r.z by unfold V.dot;ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left g _)

theorem consistent {n p : ℕ} {t : V} {z w : Zone} {f : Turn} {s : ℤ}
    (h : Seed true n p (z.base.ev t)) (test : f.valid z=true) (d : f.k ∣ w.q)
    (fit : w.has ⟨s*(f.B.ev t).x,(f.B.ev t).y,(f.B.ev t).z⟩) :
    admits f w s=true := by
  simp only [Turn.valid,multiple,M.c₂,M.c₃,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with ⟨⟨⟨_,k⟩,⟨⟨xa,ya⟩,za⟩⟩,⟨⟨xb,yb⟩,zb⟩⟩
  have mid : t.x*p%6=1 := by
    have a := h.scaled.mid
    simpa [Zone.base,frame,V.scale,M.ev,V.dot] using a
  obtain ⟨l,hl⟩ := unit_six (q:=f.k) (by exact_mod_cast k) mid
  have dl : (f.k:ℤ) ∣ w.q := by exact_mod_cast d
  have cancel {a b : ℤ} (v : a*t.x ≡ b*t.x [ZMOD (f.k:ℤ)]) :
      (a-b)%(f.k:ℤ)=0 := by
    have x := v.mul_right ((p:ℤ)*l)
    rw [mul_assoc, mul_assoc b,← mul_assoc t.x] at x
    have y := ((hl.symm.mul_left a).trans x).trans (hl.mul_left b)
    rw [mul_one,mul_one] at y
    exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_iff_dvd.mp y.symm)
  have u := (fit.1.of_dvd dl).trans ((linear (r:=t) (u:=f.B.v) (k:=f.k) (of_decide_eq_true ya) (of_decide_eq_true yb)).mul_left (w.i:ℤ))
  have v := (fit.2.of_dvd dl).trans ((linear (r:=t) (u:=f.B.v) (k:=f.k) (of_decide_eq_true ya) (of_decide_eq_true yb)).mul_left (w.j:ℤ))
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · apply cancel
    rw [mul_assoc,mul_assoc (w.i:ℤ)]
    exact ((linear (r:=t) (u:=f.B.u) (k:=f.k) (of_decide_eq_true xa) (of_decide_eq_true xb)).symm.mul_left s).trans u
  · apply cancel
    rw [mul_assoc (w.j:ℤ)]
    exact (linear (r:=t) (u:=f.B.w) (k:=f.k) (of_decide_eq_true za) (of_decide_eq_true zb)).symm.trans v

theorem reflect {z : Zone} {L : List Zone} {n p : ℕ}
    (f : Turn) {kill : Bool} (plan : directs f z L kill=true)
    (restricted : Family n p L) {x : V} (hx : Here n p z x) :
    kill=false ∧ ∃ y, Here n p z y ∧ f.A.ev x=y.scale f.d := by
  obtain ⟨t,rfl⟩ := asFrame hx.2
  rw [directs,Bool.and_eq_true] at plan
  obtain ⟨g,k⟩ := plan
  obtain ⟨hu,e⟩ := free g hx.1
  obtain ⟨s,hs,pt⟩ := orient hu
  obtain ⟨w,hw,iw⟩ := restricted _ pt
  have v := List.all_eq_true.mp k w hw
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_true] at v
  have y := consistent hx.1 g v.1.1 iw
  rcases hs with rfl|rfl
  · have a : kill=false ∧ w=z := v.2.resolve_left (by simp [y])
    rw [a.2] at iw
    rw [one_mul] at pt iw
    exact ⟨a.1,_,⟨pt,iw⟩,e⟩
  rw [y] at v
  simp at v

end Lifts.Pent

/-
# Two reflections force a line

Let A,B denote the two integral matrices, with joint denominator D.
The checked identity for a row L is L(AB+BA) = C L, with C odd and D even.
On a closed family all values of L are then divisible by arbitrarily
high powers of two. Two such rows force the claimed line.
-/

namespace Lifts.Pent

def Relation (f g : Turn) (u : V) (C : ℤ) :=
  (row u (mult f.A g.A)).add (row u (mult g.A f.A)) = u.scale C

instance (f g : Turn) (u : V) (C : ℤ) : Decidable (Relation f g u C) := by
  unfold Relation
  infer_instance

theorem row_dot (u t : V) (A : M) : (row u A).dot t=u.dot (A.ev t) := by
  simp only [row,M.ev,V.dot,M.c₁,M.c₂,M.c₃]
  ring

theorem vanishes {f g : Turn} {n p : ℕ} {z : Zone} {L : List Zone}
    (sf : directs f z L false=true) (sg : directs g z L false=true)
    (fam : Family n p L) {C : ℤ} (odd : C%2=1) (even : (f.d*g.d)%2=0)
    {u : V} (rel : Relation f g u C) {t : V} (h : Here n p z t) : u.dot t=0 := by
  have forced (k : ℕ) : ∀ t, Here n p z t → (2:ℤ)^k ∣ u.dot t := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a ha
      obtain ⟨b,hb,x⟩ := (reflect f sf fam ha).2
      obtain ⟨c,hc,y⟩ := (reflect g sg fam ha).2
      obtain ⟨d,hd,w⟩ := (reflect f sf fam hc).2
      obtain ⟨e,he,r⟩ := (reflect g sg fam hb).2
      have eq : f.d*g.d*(u.dot d+u.dot e)=C*u.dot a := by
        have m := congrArg (fun v => v.dot a) rel
        simp only [dot_add,dot_scale,row_dot,ev_comp,y,x,ev_scale,w,r,dot_right] at m
        linear_combination m
      have big : (2:ℤ)^(k+1) ∣ C*u.dot a := by
        rw [← eq,pow_succ']
        exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr even) (dvd_add (ih d hd) (ih e he))
      have small : (2:ℤ)^(k+1) ∣ (C-1)*u.dot a := by
        rw [pow_succ']
        exact mul_dvd_mul (by omega) (ih a ha)
      simpa only [sub_mul,one_mul,sub_sub_cancel] using dvd_sub big small
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (forced (u.dot t).natAbs t h)
    (by rw [Int.natAbs_pow];exact Nat.lt_two_pow_self)

def Lock (f g : Turn) (C i j : ℤ) :=
  C%2=1 ∧ (f.d*g.d)%2=0 ∧
  Relation f g ⟨1,-i,0⟩ C ∧ Relation f g ⟨0,-j,1⟩ C

instance (f g : Turn) (C i j : ℤ) : Decidable (Lock f g C i j) := by
  unfold Lock
  infer_instance

theorem fixed {z : Zone} {n p : ℕ} {L : List Zone} (f g : Turn) (C i j : ℤ)
    (sf : directs f z L false=true) (sg : directs g z L false=true) (fam : Family n p L)
    (laws : Lock f g C i j) {t : V} (h : Here n p z t) :
    (p:ℤ)^2*(21*i^2+35+15*j^2)=840*(n:ℤ)+599 := by
  obtain ⟨a,b,c,d⟩ := laws
  have x := vanishes sf sg fam a b c h
  have y := vanishes sf sg fam a b d h
  simp only [V.dot,one_mul,zero_mul,add_zero,zero_add,neg_mul] at x y
  have rx : t.x=i*t.y := by omega
  have rz : t.z=j*t.y := by omega
  have m := h.1.primitive t.y (by rw [rx];exact dvd_mul_left _ _)
    (dvd_refl _) (by rw [rz];exact dvd_mul_left _ _)
  have g : t.y^2=1 := by
    have ht : t.y.natAbs=1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr m)
    rcases Int.natAbs_eq_iff.mp ht with v|v <;> rw [v] <;> decide
  have w := h.1.scaled.norm
  rw [Qscale,Q,rx,rz,mul_pow,mul_pow,g] at w
  simpa [r,s,N] using w

end Lifts.Pent
