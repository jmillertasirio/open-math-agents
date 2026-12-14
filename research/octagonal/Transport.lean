import Ramified

/-!
# Combining primes that divide the norm

In addition to covering the conic, record a move of denominator p
at every remaining site. We verify its target using the inverse
matrix at p and a forward move at 3. No choice of a lift at p is
required. The same table can then be used for many different pairs.
-/

namespace Oct.Shift.Lattice.Joint

structure Index where
  sites : Table
  find : Site → ℕ
  move : ℕ → M
  next : ℕ → ℕ

abbrev Index.get (F : Index) := F.sites.get
abbrev Index.n (F : Index) := F.sites.n

def entry (p : ℕ) (F : Index) (inverse : M) (i : ℕ) :=
  let s := F.get i
  let A := F.move i
  decide (s.i<3) && normal p p s.v && decide (F.find s=i) &&
  good A p && (A.ev s.v).vanish p && decide (inverse.mul A=ident.scale ((p:ℤ)^2)) &&
  (List.range F.n).all (fun j =>
    let t := F.get j
    if (inverse.ev t.v).vanish p && ((A.ev (lo s.i)).cross (lo t.i)).vanish 3
    then decide (j=F.next i) else true)

def Has (p : ℕ) (F : Index) (x : V) (i : ℕ) :=
  i<F.n ∧ (F.get i).atPoint p x

structure Sound (p d : ℕ) (F : Index) : Prop where
  ram : Ram d p
  covers : Cover d p F.sites
  low : ∀ i, i<F.n → (F.get i).i<3
  unit : ∀ i, i<F.n → normal p p (F.get i).v=true
  search : ∀ i, i<F.n → F.find (F.get i)=i
  step : ∀ x i, Ready d x → Has p F x i →
    ∃ y, Ready d y ∧ (F.move i).ev x=y.scale p ∧ Has p F y (F.next i)

variable {d p q i j : ℕ} {F G : Index} {x y v w : V}

theorem sound {B : ℕ → M} (b : Ram d p) (c : Cover d p F.sites)
    (all : (List.range F.n).all (fun i => entry p F (B i) i)=true) :
    Sound p d F := by
  simp only [List.all_eq_true,List.mem_range,entry,Bool.and_eq_true,decide_eq_true_eq,
    vanish_iff] at all
  refine ⟨b,c,fun i h => (all i h).1.1.1.1.1.1,fun i h => (all i h).1.1.1.1.1.2,
    fun i h => (all i h).1.1.1.1.2,?_⟩
  intro t i r a
  obtain ⟨⟨⟨⟨_,g⟩,k⟩,z⟩,h⟩ := all i a.1
  have odd : (p:ℤ)%2=1 := by have := b.odd;omega
  obtain ⟨_,s,u,e⟩ := send b r odd g (a.2.2.div k)
  obtain ⟨j,l,f⟩ := c s u
  have w := h j l
  have backMove := undo (show (p:ℤ)≠0 by omega) z e
  have rev : ((B i).ev (F.get j).v).divides p :=
    (back f.2).div (by rw [backMove];exact div_scale _ _)
  have cross := a.2.1.cross f.1 e
  have o : j=F.next i := by
    simpa [rev,cross,vanish_iff] using w
  exact ⟨s,u,e,by rw [←o];exact ⟨l,f⟩⟩

theorem agree (a : Sound p d F) (c : Sound q d G)
    (i₀ : Has p F x i) (j₀ : Has q G x j) : (F.get i).i=(G.get j).i :=
  low_unique (a.low i i₀.1) (c.low j j₀.1) i₀.2.1 j₀.2.1

theorem seek (a : Sound p d F) (i₀ : Has p F x i)
    (r : Ray p x v) (n : normal p p v=true) :
    F.find ⟨(F.get i).i,v⟩=i := by
  rw [same (firstLevel a.ram.prime) n (a.unit i i₀.1) r i₀.2.2]
  exact a.search _ i₀.1

def image (p : ℕ) (A : M) (v : V) (u : ℤ) := ((A.ev v).scale u).red p

def sends (p : ℕ) (A : M) (v : V) (u : ℤ) :=
  decide (u%(p:ℤ)≠0) && normal p p (image p A v u)

theorem locate {A : M} {h u : ℤ} (a : Sound p d F) (c : IsCoprime h (p:ℤ))
    (l : Has p F x i) (m : Has p F y j) (e : A.ev x=y.scale h)
    (g : sends p A (F.get i).v u=true) :
    (F.get j).v=image p A (F.get i).v u := by
  have r := firstLevel a.ram.prime
  simp only [sends,Bool.and_eq_true,decide_eq_true_eq] at g
  exact same r (a.unit _ m.1) g.2 m.2.2
    (project l.2.2 e c (r.cp (mt Int.dvd_iff_emod_eq_zero.mp g.1)))

def offset (p : ℕ) (s : Site) : ℕ := s.i+3*(s.v.y.toNat+p*s.v.z.toNat)

def makeIndex (p n : ℕ) (sites find : ℕ → ℕ) (L : V → M) (dest : ℕ → ℕ) : Index :=
  let T := readTable p n sites
  ⟨T,fun s => find (offset p s),fun i => L (T.get i).v,dest⟩

end Oct.Shift.Lattice.Joint
