import Motion
import Orbit

/-!
# Checking all images without enumerating all lifts

Write d = ef, with e dividing q and f coprime to q. For a source
direction s, assume As = e w and A ≡ v rᵀ modulo e. Then every image
has direction w + (q/e) j v for some 0 ≤ j < e. Thus two local
tests require only d target checks, even when q is a prime power.
-/

namespace Coupled

structure Factor where
  v : V
  r : V

def factors (A : M) (e : ℕ) (g : Factor) : Bool :=
  if e=1 then true else
    let B := A.sub (outer g.v g.r)
    B.u.vanish e && B.v.vanish e && B.w.vanish e

theorem factor_at {A : M} {e : ℕ} {g : Factor} (h : factors A e g=true) (u : V) :
    ∃ b : V, A.ev u=(g.v.scale (g.r.dot u)).add (b.scale e) := by
  have z : ((A.ev u).sub (g.v.scale (g.r.dot u))).divides e := by
    by_cases a : e=1
    · simp [a,V.divides]
    have f := h
    simp only [factors,if_neg a,Bool.and_eq_true,vanish_iff] at f
    rw [show g.v.scale (g.r.dot u) = (outer g.v g.r).ev u by
      apply V.ext <;> simp only [outer,V.scale,M.ev,V.dot] <;> ring,← ev_sub]
    have k (v : V) (d : v.divides e) : (e:ℤ) ∣ v.dot u := by
      rw [show v.dot u=u.dot v by simp only [V.dot]; ring]
      exact dot_of_dvd _ d.1 d.2.1 d.2.2
    exact ⟨k _ f.1.1,k _ f.1.2,k _ f.2⟩
  obtain ⟨b,k⟩ := z.out
  refine ⟨b,?_⟩
  rw [← k]
  apply V.ext <;> simp [V.add,V.sub]

theorem quotient {e : ℤ} (a : e≠0) {v : V} (h : v.divides e) :
    v=(v.quot e).scale e := by
  obtain ⟨u,rfl⟩ := h.out
  apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ a]

theorem digits_hit {e : ℕ} (pos : 0<e) {a : ℤ} (co : IsCoprime a (e:ℤ))
    (x : ℤ) : ∃ i < e, ∃ b : ℤ, x=(i:ℤ)*a+b*e := by
  obtain ⟨u,v,r⟩ := co
  have n := Int.emod_nonneg (u*x) (by omega : (e:ℤ)≠0)
  have l := Int.emod_lt_of_pos (u*x) (by omega : 0<(e:ℤ))
  refine ⟨(u*x%e).toNat,by omega,(u*x/e)*a+v*x,?_⟩
  rw [Int.toNat_of_nonneg n,Int.emod_def]
  linear_combination -x*r

theorem divide_image {A : M} {s u w y : V} {a e f q : ℤ} (nz : e≠0)
    (eq : A.ev ((s.scale a).add (u.scale (e*q)))=y.scale (e*f)) (step : A.ev s=w.scale e) :
    y.scale f=(w.scale a).add ((A.ev u).scale q) := by
  rw [right_add,right_scale,right_scale,step] at eq
  apply V.ext
  · apply mul_right_cancel₀ nz
    have h := congrArg V.x eq
    simp only [V.add,V.scale] at h ⊢
    linear_combination -h
  · apply mul_right_cancel₀ nz
    have h := congrArg V.y eq
    simp only [V.add,V.scale] at h ⊢
    linear_combination -h
  · apply mul_right_cancel₀ nz
    have h := congrArg V.z eq
    simp only [V.add,V.scale] at h ⊢
    linear_combination -h

theorem direction {A : M} {e : ℕ} {f q : ℤ} {s t y : V} {g : Factor}
    (pos : 0<e) (dv : (e:ℤ) ∣ q) (co : IsCoprime f q)
    (a : (A.ev s).divides e) (fa : factors A e g=true)
    (p : Ray q s t) (eq : A.ev t=y.scale ((e:ℤ)*f)) :
    ∃ i < e, Ray q (((A.ev s).quot e).add (g.v.scale (q/e*i))) y := by
  obtain ⟨u,cu,x,rfl⟩ := p
  obtain ⟨b,hb⟩ := factor_at fa x
  obtain ⟨i,hi,c,hc⟩ := digits_hit pos (cu.of_isCoprime_of_dvd_right dv) (g.r.dot x)
  have nz : (e:ℤ)≠0 := by omega
  obtain ⟨l,rfl⟩ := dv
  have z := divide_image nz eq (quotient nz a)
  rw [hb,hc] at z
  have h : Ray ((e:ℤ)*l) y (y.scale f) := by
    refine ⟨f,co,V.zero,?_⟩
    simp [V.add,V.scale,V.zero]
  refine ⟨i,hi,Ray.trans ?_ h.symm⟩
  rw [Int.mul_ediv_cancel_left _ nz]
  refine ⟨u,cu,b.add (g.v.scale c),?_⟩
  rw [z]
  apply V.ext <;> simp only [V.add,V.scale] <;> ring

def project (D : Book) (A : M) (i e : ℕ) (g : Factor) (allow : ℕ → Bool) : Bool :=
  factors A e g &&
    let w := (A.ev (D.vec i)).quot e
    every (fun j =>
      let k := D.locate (w.add (g.v.scale ((D.q:ℤ)/e*j)))
      k.2 && allow k.1) e

theorem projected {D : Book} {A : M} {e i : ℕ} {f : ℤ} {t y : V} {g : Factor}
    {allow : ℕ → Bool} (pos : 0<e) (dv : (e:ℤ) ∣ (D.q:ℤ)) (co : IsCoprime f (D.q:ℤ))
    (a : (A.ev (D.vec i)).divides e) (p : Ray D.q (D.vec i) t)
    (eq : A.ev t=y.scale ((e:ℤ)*f)) (z : project D A i e g allow = true) :
    ∃ k < D.count, Ray D.q (D.vec k) y ∧ allow k = true := by
  simp only [project,Bool.and_eq_true] at z
  obtain ⟨j,hj,r⟩ := direction pos dv co a z.1 p eq
  have u := every_get z.2 j hj
  simp only [Bool.and_eq_true] at u
  have v := located u.1
  exact ⟨_,v.1,v.2.trans r,u.2⟩

structure PathStep where
  j : Move
  l : Factor
  r : Factor

def allowed (R : Book) (bits : ℕ) (target c : Cell) : Bool :=
  bits.testBit (index R c) || decide (target=c)

def check (F : Grid) (bits : ℕ) (c target : Cell) (p : PathStep) : Bool :=
  legal F c p.j &&
  project F.L p.j.A c.i p.j.e p.l fun i =>
    project F.R p.j.A c.j p.j.f p.r fun j =>
      allowed F.R bits target ⟨i,j,p.j.k⟩

theorem checked {n bits : ℕ} {F : Grid} {c target : Cell} {p : PathStep} {t : V}
    (data : Data n F) (v : Valid n F bits) (pt : Point n t) (s : Holds F c t)
    (ok : check F bits c target p = true) :
    ∃ y : V, Point n y ∧ p.j.A.ev t=y.scale p.j.d ∧ Inside F target ∧ Holds F target y := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨pos,hk,d,f,y,py,eq,z⟩ := transport data pt s ok.1
  have step := ok.1
  simp only [legal,Bool.and_eq_true,vanish_iff] at step
  have cp := (data.cop.of_isCoprime_of_dvd_right f).symm
  have cq := data.cop.of_isCoprime_of_dvd_left d
  have nz : 0<p.j.e ∧ 0<p.j.f := by
    unfold Move.d at pos
    constructor
    · by_contra! h
      rw [show p.j.e=0 by omega] at pos
      simp at pos
    · by_contra! h
      rw [show p.j.f=0 by omega] at pos
      simp at pos
  obtain ⟨i,a,b,k⟩ := projected nz.1 d cp step.1.2 s.l eq ok.2
  have eq' : p.j.A.ev t=y.scale ((p.j.f:ℤ)*p.j.e) := by rw [mul_comm]; exact eq
  obtain ⟨j,g,h,w⟩ := projected nz.2 f cq step.2 s.r eq' k
  have ins : Inside F ⟨i,j,p.j.k⟩ := ⟨a,g,hk⟩
  have holds : Holds F ⟨i,j,p.j.k⟩ y := ⟨b,h,z⟩
  simp only [allowed,Bool.or_eq_true,decide_eq_true_eq] at w
  rcases w with w|eqt
  · exact (v _ ins w y py holds).elim
  · rw [eqt]
    exact ⟨y,py,eq,ins,holds⟩

end Coupled
