import Steps

/-!
# Possible endpoints of a p-move

At the first level a row of the inverse forces a linear condition
on the endpoint. Later the starting point determines the endpoint
modulo one lower power. All buckets are checked for completeness.
-/

namespace Oct.Shift.Lattice

theorem low_unit {i : ℕ} (h : i<3) : normal 3 3 (lo i)=true := by
  interval_cases i <;> decide

theorem low_unique {x : V} {i j : ℕ} (a : i<3) (b : j<3)
    (u : Ray 3 x (lo i)) (v : Ray 3 x (lo j)) : i=j := by
  have l : Level 3 3 := by exact firstLevel (p:=3) (by decide)
  have z := same l (low_unit a) (low_unit b) u v
  exact Int.ofNat_inj.mp (congrArg V.z z)

theorem lower_ray {x v : V} {p h : ℤ} (a : Ray (p*h) x v) :
    Ray h x (v.red h) := by
  obtain ⟨u,g,r,e⟩ := a
  refine ⟨u,g.of_isCoprime_of_dvd_right (dvd_mul_left h p),
    (r.scale p).sub (v.quot h),?_⟩
  rw [e]
  apply V.ext <;> simp only [V.sub,V.scale,V.quot,V.red,V.add,Int.emod_def] <;> ring

theorem next_ray {x y v : V} {A : M} {p h : ℤ} (nz : p≠0)
    (a : Ray (p*h) x v) (e : A.ev x=y.scale p) :
    Ray h y ((A.ev v).quot p) := by
  obtain ⟨u,g,r,rfl⟩ := a
  refine ⟨u,g.of_isCoprime_of_dvd_right (dvd_mul_left h p),A.ev r,?_⟩
  rw [right_add,right_scale,right_scale,e]
  have key (i j : ℤ) : (i*p*u+j*(p*h))/p=i*u+j*h := by
    rw [show i*p*u+j*(p*h)=(i*u+j*h)*p by ring,Int.mul_ediv_cancel _ nz]
  apply V.ext <;> simp only [V.scale,V.quot,V.add,key]

theorem normalize_ray {x v : V} {q j : ℤ} (a : Ray q x v) (u : IsCoprime j q) :
    Ray q x ((v.scale j).red q) := by
  have cp : IsCoprime (1:ℤ) q := isCoprime_one_left
  simpa only [ev_id] using project a (A:=ident) (h:=1) (y:=x)
    (by rw [ev_id];simp [V.scale]) cp u

theorem row_eval (A : M) (x r : V) : (r.row A).dot x = r.dot (A.ev x) := by
  simp only [M.ev,V.dot,V.row,M.c₁,M.c₂,M.c₃]
  ring

theorem inverse_row {r x y v : V} {p : ℤ} {A : M}
    (nz : p≠0) (e : A.ev x=y.scale p) (h : Ray p y v) (z : (r.row A).divides (p^2)) :
    p∣r.dot v := by
  have a := dot_of_dvd x z.1 z.2.1 z.2.2
  rw [show x.dot (r.row A)=(r.row A).dot x by simp only [V.dot]; ring,
    row_eval,e,dot_right,pow_two] at a
  obtain ⟨m,w⟩ : p∣r.dot y := (mul_dvd_mul_iff_left nz).mp a
  obtain ⟨k,_,t,rfl⟩ := h
  exact ⟨k*m+r.dot t,by simp only [V.dot,V.add,V.scale] at *;linear_combination k*w⟩

structure Fiber where
  i : ℕ
  r : V
  slots : List ℕ

def Fiber.complete (p : ℤ) (T : Table) (f : Fiber) : Bool :=
  (List.range T.n).all fun a =>
    let c := T.get a
    if c.i=f.i ∧ f.r.dot c.v%p=0 then f.slots.contains a else true

structure Guide where
  n : ℕ
  get : ℕ → Fiber
  bin : Site → List ℕ

def key (h : ℤ) (c : Site) : Site := ⟨c.i,c.v.red h⟩

def indexOK (p h : ℤ) (T : Table) (g : Guide) (j : ℕ) : Bool :=
  let c := T.get j
  decide (c.i<3) &&
  if h=1 then true else normal p h (c.v.red h) && (g.bin (key h c)).contains j

def prepared (p h : ℤ) (T : Table) (g : Guide) : Bool :=
  (List.range g.n).all (fun i => (g.get i).complete p T) &&
  (List.range T.n).all (indexOK p h T g)

theorem undo {A R : M} {x y : V} {p : ℤ} (nz : p≠0)
    (m : R.mul A=ident.scale (p^2)) (v : A.ev x=y.scale p) : R.ev y=x.scale p := by
  have e := congrArg (fun B => M.ev B x) m
  simp only [ev_mul,ev_scale,v,ev_id,right_scale] at e
  apply V.ext
  · have k := congrArg V.x e
    simp only [V.scale] at k ⊢
    apply mul_right_cancel₀ nz
    linear_combination k
  · have k := congrArg V.y e
    simp only [V.scale] at k ⊢
    apply mul_right_cancel₀ nz
    linear_combination k
  · have k := congrArg V.z e
    simp only [V.scale] at k ⊢
    apply mul_right_cancel₀ nz
    linear_combination k

structure Arm where
  A : M
  R : M
  i : ℕ
  a : ℤ
  j : ℕ

def top (p h : ℤ) (c : Site) (s : Arm) : V :=
  (((s.A.ev c.v).quot p).scale s.a).red h

def choices (p h : ℤ) (T : Table) (g : Guide) (c : Site) (s : Arm) : List ℕ :=
  if h=1 then (g.get s.j).slots else
    (g.bin ⟨s.i,top p h c s⟩).filter fun j =>
      ((s.R.ev (T.get j).v).cross c.v).vanish (p*h)

def compatible (p h : ℤ) (g : Guide) (c : Site) (s : Arm) : Bool :=
  let v := s.A.ev (lo c.i)
  good s.A p && (s.A.ev c.v).vanish p && decide (s.i<3) &&
  decide (v.x%3≠0) && decide ((v.scale v.x).red 3=lo s.i) &&
  if h=1 then
    decide (s.j<g.n) && decide ((g.get s.j).i=s.i) && ((g.get s.j).r.row s.A).vanish (p^2)
  else
    decide (s.R.mul s.A=ident.scale (p^2)) && decide (s.a%p≠0) && normal p h (top p h c s)

theorem hits {d p : ℕ} {h : ℤ} {T : Table} {g : Guide} {c : Site} {s : Arm} {x : V}
    (b : Bad d p) (l : h=1 ∨ Level p h)
    (cov : Cover d (p*h) T) (prep : prepared p h T g=true)
    (r : Ready d x) (a : c.atPoint (p*h) x)
    (ok : compatible p h g c s=true) :
    ∃ j ∈ choices p h T g c s, ∃ y, s.A.ev x=V.scale y p ∧ Ray (p*h) y (T.get j).v := by
  simp only [compatible,Bool.and_eq_true,vanish_iff,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨t,m⟩,i⟩,u⟩,z⟩,w⟩
  have dv : (s.A.ev x).divides p := (a.2.drop (dvd_mul_right _ _)).div m
  have odd : (p:ℤ)%2=1 := by have := b.odd;omega
  obtain ⟨_,y,ry,e⟩ := send b r odd t dv
  obtain ⟨j,hj,v⟩ := cov y ry
  simp only [prepared,Bool.and_eq_true,List.all_eq_true,List.mem_range] at prep
  have yj := prep.2 _ hj
  simp only [indexOK,Bool.and_eq_true,decide_eq_true_eq] at yj
  have co := (b.cp3 (firstLevel b.prime)).symm
  have lu : Level 3 3 := by exact firstLevel (p:=3) (by decide)
  have inv := lu.cp (mt Int.dvd_iff_emod_eq_zero.mp u)
  have je : (T.get j).i=s.i := low_unique yj.1 i v.1 (z ▸ project a.1 e co inv)
  refine ⟨j,?_,y,e,v.2⟩
  have nz : (p:ℤ)≠0 := by omega
  unfold choices
  by_cases eh : h=1
  · rw [if_pos eh]
    rw [if_pos eh] at w
    simp only [Bool.and_eq_true,decide_eq_true_eq,vanish_iff] at w
    have arr := List.all_eq_true.mp (prep.1 _ w.1.1) j (List.mem_range.mpr hj)
    have pr := v.2
    rw [eh,mul_one] at pr
    have f := inverse_row nz e pr w.2
    simp only [if_pos (And.intro (je.trans w.1.2.symm) (Int.dvd_iff_emod_eq_zero.mp f)),
      List.contains_iff_mem] at arr
    exact arr
  · rw [if_neg eh]
    rw [if_neg eh] at w
    simp only [Bool.and_eq_true,decide_eq_true_eq] at w
    have yy := yj.2
    rw [if_neg eh,Bool.and_eq_true,List.contains_iff_mem] at yy
    have lh := l.resolve_left eh
    have th := normalize_ray (next_ray nz a.2 e) (lh.cp (mt Int.dvd_iff_emod_eq_zero.mp w.1.2))
    have eq := same lh yy.1 w.2 (lower_ray v.2) th
    have ke : key h (T.get j)=⟨s.i,top p h c s⟩ := by unfold key;rw [je,eq]
    rw [←ke]
    exact List.mem_filter.mpr ⟨yy.2,vanish_iff.mpr (v.2.cross a.2 (undo nz w.1.1 e))⟩

end Oct.Shift.Lattice
