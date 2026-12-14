import Packed

/-!
# Pruning single edges before joining the two endpoints

Think of a point x, a p-move A and its endpoint y as an edge. A
3-move B takes x to x'. At the new point we prescribe another p-move
A'. The matrix identity A'B = D A then forces D y = 3 y' at the
other end. This is enough to transport a projective direction for y.

Each edge receives a natural number. An edge of positive rank would
force a second edge of smaller positive rank. We can therefore drop
all positive ranks before taking the product of the two endpoint
lists. The move on a given side is a total function of the direction
of x alone. In particular the choice is independent of the tag at 3.
-/

namespace Oct.Shift.Lattice

structure ShiftEdge where
  step : Three
  D : M
  side : Bool

structure EdgeBook where
  atRay : V → Bool → M
  grade : V → Bool → V → ℕ → ℕ

structure Ways where
  path : Bool → ShiftEdge
  hint : ℕ → Bool × ℤ

def Pairing.side (z : Pairing) (s : Bool) := if s then z.b else z.a

def cost (E : EdgeBook) (c : Site) (s : Bool) (v : V) :=
  E.grade c.v s v c.i

def shifts (p q : ℤ) (E : EdgeBook) (c : Site) (s : Bool) (a : ShiftEdge) : Bool :=
  step3 p q c a.step &&
    decide ((E.atRay (target q c a.step) a.side).mul a.step.A=a.D.mul (E.atRay c.v s))

def lowerCost (E : EdgeBook) (k : ℕ) (x : V) (s : Bool) (y : V) (i : ℕ) : Bool :=
  let l := E.grade x s y i
  decide (0<l) && decide (l<k)

def mapped (q : ℤ) (a : ShiftEdge) (v : V) (u : ℤ) :=
  ((a.D.ev v).scale u).red q

def gradeOK (p q : ℤ) (E : EdgeBook) (c : Site) (s : Bool) (w : Ways)
    (v : V) (j : ℕ) : Bool :=
  let k := cost E c s v
  if k=0 then true else
    let r := w.hint j
    let a := w.path r.1
    let x := target q c a.step
    let y := mapped q a v r.2
    decide (r.2%p≠0) && normal p q y &&
      lowerCost E k x a.side y 0 && lowerCost E k x a.side y 1 &&
      lowerCost E k x a.side y 2

def armOK (p h : ℤ) (T : Table) (g : Guide) (E : EdgeBook) (c : Site)
    (s : Bool) (a : Arm) (w : Ways) : Bool :=
  compatible p h g c a && decide (a.A=E.atRay c.v s) &&
    shifts p (p*h) E c s (w.path false) && shifts p (p*h) E c s (w.path true) &&
    (choices p h T g c a).all (fun j =>
      normal p (p*h) (T.get j).v && gradeOK p (p*h) E c s w (T.get j).v j)

def edgeOK (p h : ℤ) (T : Table) (g : Guide) (E : EdgeBook) (f : ℕ → Pairing)
    (w : ℕ → Bool → Ways) (i : ℕ) : Bool :=
  let c := T.get i
  decide (c.i<3) && normal p (p*h) c.v &&
  armOK p h T g E c false (f i).a (w i false) &&
  armOK p h T g E c true (f i).b (w i true)

theorem crossEdge {p : ℤ} {A B D F : M} {x y u v : V} (nz : p≠0)
    (eq : F.mul B=D.mul A) (e : A.ev x=y.scale p)
    (f : B.ev x=u.scale 3) (g : F.ev u=v.scale p) :
    D.ev y=v.scale 3 := by
  have k := congrArg (fun H => M.ev H x) eq
  simp only [ev_mul,e,f,right_scale,g] at k
  apply V.ext
  · have a := congrArg V.x k
    simp only [V.scale] at a ⊢
    apply mul_right_cancel₀ nz
    linear_combination -a
  · have a := congrArg V.y k
    simp only [V.scale] at a ⊢
    apply mul_right_cancel₀ nz
    linear_combination -a
  · have a := congrArg V.z k
    simp only [V.scale] at a ⊢
    apply mul_right_cancel₀ nz
    linear_combination -a

structure EdgeAt (d p : ℕ) (q : ℤ) (E : EdgeBook)
    (c : Site) (s : Bool) (v : V) (w : Ways) (j : ℕ) (x y : V) : Prop where
  ready : Ready d x
  point : c.atPoint q x
  tag : c.i<3
  src : normal p q c.v=true
  dst : normal p q v=true
  eq : (E.atRay c.v s).ev x=y.scale p
  ray : Ray q y v
  valid : ∀ i, shifts p q E c s (w.path i)=true
  grade : gradeOK p q E c s w v j=true

def Edges (d p : ℕ) (q : ℤ) (E : EdgeBook) :=
  ∀ x, Ready d x → ∀ s, ∃ c v w j y, EdgeAt d p q E c s v w j x y

theorem cost_zero {d p : ℕ} {q : ℤ} {E : EdgeBook} {c : Site} {s : Bool}
    {v : V} {w : Ways} {j : ℕ} {x y : V}
    (b : Bad d p) (l : Level p q) (all : Edges d p q E)
    (r : EdgeAt d p q E c s v w j x y) : cost E c s v=0 := by
  suffices aux : ∀ k, ∀ {c : Site} {s v w j x y}, EdgeAt d p q E c s v w j x y →
      cost E c s v=k → k=0 from aux _ r rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c s v w j x y z hk
    by_contra ne
    have a := z.grade
    simp only [gradeOK,hk,if_neg ne,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases a with ⟨⟨⟨⟨unit,n⟩,g₀⟩,g₁⟩,g₂⟩
    let u := w.path (w.hint j).1
    have h : shifts p q E c s u=true := z.valid _
    simp only [shifts,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨t,x',hx',e,t'⟩ := act3 b l z.ready z.point h.1
    obtain ⟨a',v',w',i',y',z'⟩ := all x' hx' u.side
    have he := same l t z'.src t' z'.point.2
    have e' := h.2
    rw [he] at e'
    have nz : (p:ℤ)≠0 := by have := b.other; omega
    have ev := crossEdge nz e' z.eq e z'.eq
    have f := project z.ray ev (b.cp3 l) (l.cp (mt Int.dvd_iff_emod_eq_zero.mp unit))
    have hv : mapped q u v (w.hint j).2=v' := same l n z'.dst f z'.ray
    have t : lowerCost E k (target q c u.step) u.side (mapped q u v (w.hint j).2) a'.i=true := by
      rcases (show a'.i=0 ∨ a'.i=1 ∨ a'.i=2 by have := z'.tag;omega) with r|r|r
      · exact r.symm ▸ g₀
      · exact r.symm ▸ g₁
      · exact r.symm ▸ g₂
    rw [he,hv] at t
    simp only [lowerCost,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.1.ne' (ih _ t.2 z' rfl)

theorem from_arm {d p : ℕ} {h : ℤ} {T : Table} {g : Guide} {E : EdgeBook}
    {f : ℕ → Pairing} {w : ℕ → Bool → Ways} {x : V} {i : ℕ}
    (b : Bad d p) (l : h=1 ∨ Level p h)
    (cov : Cover d (p*h) T) (prep : prepared p h T g=true)
    (r : Ready d x) (a : (T.get i).atPoint (p*h) x)
    (ok : edgeOK p h T g E f w i=true) (s : Bool) :
    ∃ j ∈ choices p h T g (T.get i) ((f i).side s), ∃ y,
      ((f i).side s).A.ev x=y.scale p ∧
      EdgeAt d p (p*h) E (T.get i) s (T.get j).v (w i s) j x y := by
  simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h' : armOK p h T g E (T.get i) s ((f i).side s) (w i s)=true := by
    cases s
    · exact ok.1.2
    · exact ok.2
  simp only [armOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h'
  obtain ⟨j,k,y,e,u⟩ := hits b l cov prep r a h'.1.1.1.1
  refine ⟨j,k,y,e,r,a,ok.1.1.1,ok.1.1.2,(h'.2 j k).1,?_,u,?_,(h'.2 j k).2⟩
  · rwa [← h'.1.1.1.2]
  · rintro (_|_)
    · exact h'.1.1.2
    · exact h'.1.2

def trimmed (p h : ℤ) (T : Table) (g : Guide) (E : EdgeBook) (c : Site)
    (z : Pairing) (s : Bool) : List ℕ :=
  (choices p h T g c (z.side s)).filter fun j => cost E c s (T.get j).v == 0

def joinOK (p h : ℤ) (T : Table) (g : Guide) (E : EdgeBook) (sk : Stage)
    (c : Site) (z : Pairing) : Bool :=
  (trimmed p h T g E c z false).all fun i =>
    (trimmed p h T g E c z true).all fun j =>
      let r := z.pick i j
      offer p (p*(p*h)) sk ⟨c.i,hint p (p*h) T z.a z.b i j r⟩ r.data

theorem edge_lift {d p : ℕ} {h : ℤ} {T : Table} {g : Guide} {E : EdgeBook}
    {f : ℕ → Pairing} {w : ℕ → Bool → Ways} {sk : Stage}
    (b : Bad d p) (l : h=1 ∨ Level p h)
    (cov : Cover d (p*h) T) (prep : prepared p h T g=true)
    (a : (List.range T.n).all (edgeOK p h T g E f w)=true)
    (k : (List.range T.n).all (fun i => joinOK p h T g E sk (T.get i) (f i))=true) :
    Cover d (p*(p*h)) sk.T := by
  have hl : Level p (p*h) := by
    rcases l with e|t
    · rw [e,mul_one]; exact firstLevel b.prime
    · exact t.up
  simp only [List.all_eq_true,List.mem_range] at a
  have routes : Edges d p (p*h) E := by
    intro x r s
    obtain ⟨i,m,u⟩ := cov x r
    obtain ⟨j,_,y,_,v⟩ := from_arm b l cov prep r u (a i m) s
    exact ⟨_,_,_,_,_,v⟩
  apply winners b hl.up
  intro x r
  obtain ⟨i,m,u⟩ := cov x r
  have pick (s : Bool) :
      ∃ j ∈ trimmed p h T g E (T.get i) (f i) s, ∃ y,
      ((f i).side s).A.ev x=y.scale p ∧ Ray (p*h) y (T.get j).v := by
    obtain ⟨j,t,y,e,v⟩ := from_arm b l cov prep r u (a i m) s
    exact ⟨j,List.mem_filter.mpr ⟨t,beq_iff_eq.mpr (cost_zero b hl routes v)⟩,y,e,v.ray⟩
  obtain ⟨j,hj,y,ey,ry⟩ := pick false
  obtain ⟨v,hv,z,ez,rz⟩ := pick true
  simp only [joinOK,List.all_eq_true,List.mem_range] at k
  have o := k i m j hj v hv
  let c := T.get i
  let a' := f i
  refine ⟨⟨c.i,hint p (p*h) T a'.a a'.b j v (a'.pick j v)⟩,⟨u.1,?_⟩,_,o⟩
  simp only [offer,Bool.and_eq_true] at o
  exact from_cross hl.up (not_zero b r) o.1.2
    (reduced _ (two_rows (pulled ey ry _) (pulled ez rz _)))

/-- A fixed-width encoding of matrix and rank suggestions. -/
def decodeBook (q b : ℕ) (moves : ℕ → M) (lookup marks : ℕ → ℕ) : EdgeBook :=
  ⟨fun x s => moves (lookup (number q x*2+s.toNat)),
   fun x s v i => (marks ((number q x*2+s.toNat)*q^3+number q v) >>> (i*b))%(2^b)⟩

def decodeWays (q n : ℕ) (three extras : ℕ → M) (paths advice : ℕ → ℕ)
    (i : ℕ) (s : Bool) : Ways :=
  let t := 2*i+s.toNat
  ⟨fun j =>
    let a := paths (2*t+j.toNat)
    ⟨⟨three (a%4),(a/4%q:ℕ)⟩,extras (a/4/q/2),decide (a/4/q%2=1)⟩,
    fun j =>
      let a := advice (t*n+j)
      ⟨decide (a%2=1),(a/2:ℕ)⟩⟩

end Oct.Shift.Lattice
