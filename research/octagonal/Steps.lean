import Rays

/-!
# Finite covers of all remaining points

A cover lists a direction modulo 3 together with a normalized projective
direction modulo a power of p. To shorten a cover we give positive
ranks to the rejected cells. A legal move at 3 from a rejected cell
forces another rejected cell of smaller rank. The rank map can be any
total function, including a hash table with collisions.
-/

namespace Oct.Shift.Lattice

structure Site where
  i : ℕ
  v : V
  deriving DecidableEq

def Site.atPoint (c : Site) (q : ℤ) (t : V) := Ray 3 t (lo c.i) ∧ Ray q t c.v

structure Table where
  n : ℕ
  get : ℕ → Site

def Cover (d : ℕ) (q : ℤ) (T : Table) :=
  ∀ x, Ready d x → ∃ j, j<T.n ∧ (T.get j).atPoint q x

theorem project {q h u : ℤ} {t x y : V} {A : M}
    (s : Ray q t x) (e : A.ev t=y.scale h)
    (c : IsCoprime h q) (cu : IsCoprime u q) :
    Ray q y (((A.ev x).scale u).red q) := by
  obtain ⟨a,ca,r,rfl⟩ := s
  rw [right_add,right_scale,right_scale,e]
  let z := ((y.scale h).scale a).add ((A.ev r).scale q)
  obtain ⟨_,_,b,w⟩ := (show ∃ a, IsCoprime a q ∧ ∃ r,
    (z.scale u).red q=(z.scale a).add (V.scale r q) from Ray.red z cu)
  refine ⟨h*a*u,(c.mul_left ca).mul_left cu,
    ((A.ev r).scale u).sub ((z.scale u).quot q),?_⟩
  apply V.ext <;> simp only [z,V.sub,V.scale,V.quot,V.red,V.add,Int.emod_def] <;> ring

theorem Frame.cp3 {d p : ℕ} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) {q : ℤ} (l : Level p q) :
    IsCoprime (3:ℤ) q := by
  apply l.cp
  intro h
  have e := Int.le_of_dvd (by decide : (0:ℤ)<3) h
  have := b.other
  omega

structure Three where
  A : M
  u : ℤ

def step3 (p q : ℤ) (c : Site) (j : Three) : Bool :=
  good j.A 3 && (j.A.ev (lo c.i)).vanish 3 && decide (j.u%p≠0) &&
    normal p q (((j.A.ev c.v).scale j.u).red q)

def target (q : ℤ) (c : Site) (j : Three) : V :=
  ((j.A.ev c.v).scale j.u).red q

theorem act3 {d p : ℕ} {q : ℤ} {c : Site} {j : Three} {t : V}
    {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (l : Level p q) (r : Ready d t) (s : c.atPoint q t)
    (ok : step3 p q c j=true) :
    normal p q (target q c j)=true ∧
    ∃ y, Ready d y ∧ j.A.ev t=y.scale 3 ∧ Ray q y (target q c j) := by
  simp only [step3,Bool.and_eq_true,decide_eq_true_eq,vanish_iff] at ok
  rcases ok with ⟨⟨⟨g,v⟩,u⟩,a⟩
  obtain ⟨_,y,hy,e⟩ := send b r (by decide) g (s.1.div v)
  exact ⟨a,y,hy,e,project s.2 e (b.cp3 l) (l.cp (mt Int.dvd_iff_emod_eq_zero.mp u))⟩

structure Stage where
  T : Table
  rate : Site → ℕ
  move : ℕ → Three

def smallRate (sk : Stage) (k : ℕ) (v : V) (i : ℕ) : Bool :=
  let j := sk.rate ⟨i,v⟩
  decide (0<j) && decide (j<k)

def offer (p q : ℤ) (sk : Stage) (c : Site) (data : ℕ) : Bool :=
  decide (c.i<3) && normal p q c.v &&
  if sk.rate c=0 then
    decide (data<sk.T.n) && decide (sk.T.get data=c)
  else
    let j := sk.move data
    let v := target q c j
    step3 p q c j && smallRate sk (sk.rate c) v 0 &&
      smallRate sk (sk.rate c) v 1 && smallRate sk (sk.rate c) v 2

def Listed (d : ℕ) (p q : ℤ) (sk : Stage) :=
  ∀ t, Ready d t → ∃ c : Site, c.atPoint q t ∧ ∃ data, offer p q sk c data=true

theorem winners {d p : ℕ} {q : ℤ} {sk : Stage} {rule : ℕ → ℕ → Prop} (b : Frame d p rule)
    (l : Level p q) (all : Listed d p q sk) : Cover d q sk.T := by
  have win (c : Site) (t : V) (r : Ready d t) (a : c.atPoint q t)
      (v : ∃ data, offer p q sk c data=true) : sk.rate c=0 := by
    induction c using (measure fun s => sk.rate s).wf.induction generalizing t with
    | h c ih =>
      obtain ⟨data,h⟩ := v
      simp only [offer,Bool.and_eq_true,decide_eq_true_eq] at h
      by_contra ne
      rw [if_neg ne] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨_,⟨⟨⟨z,m₀⟩,m₁⟩,m₂⟩⟩
      obtain ⟨u,y,hy,_,f⟩ := act3 b l r a z
      obtain ⟨w,hw,k,v⟩ := all y hy
      have j := v
      simp only [offer,Bool.and_eq_true,decide_eq_true_eq] at j
      have eq := same l j.1.2 u hw.2 f
      have m : smallRate sk (sk.rate c) (target q c (sk.move data)) w.i=true := by
        rcases (show w.i=0 ∨ w.i=1 ∨ w.i=2 by have := j.1.1;omega) with h|h|h
        · exact h.symm ▸ m₀
        · exact h.symm ▸ m₁
        · exact h.symm ▸ m₂
      have eq' : (⟨w.i,target q c (sk.move data)⟩ : Site)=w := by rw [←eq]
      simp only [smallRate,eq',Bool.and_eq_true,decide_eq_true_eq] at m
      exact m.1.ne' (ih w m.2 y hy hw ⟨k,v⟩)
  intro t r
  obtain ⟨c,a,i,f⟩ := all t r
  have e := win c t r a ⟨i,f⟩
  simp only [offer,e,if_true,Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨i,f.2.1,by rw [f.2.2]; exact a⟩

end Oct.Shift.Lattice
