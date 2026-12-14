import Rows

/-!
# Rational isometries on the oriented points

The two parts e and f of the denominator divide the chart moduli.
These are coprime and each is coprime to the norm. The adjugate
identity then shows that the output is again primitive.
-/

namespace Coupled

structure Move where
  e : ℕ
  f : ℕ
  A : M
  k : ℕ

def Move.d (j : Move) : ℤ := (j.e:ℤ)*j.f

def correct5 (u : V) (d : ℤ) : Bool :=
  decide ((u.x+u.y-d)%5=0) && decide (u.z%5=0)

def legal (F : Grid) (c : Cell) (j : Move) : Bool :=
  decide (0 < j.d) && decide ((F.L.q:ℤ)%j.e=0) && decide ((F.R.q:ℤ)%j.f=0) &&
    decide (j.d%2=1) && decide (j.d%5≠0) &&
    GramOK j.A j.d && decide (j.d^3%j.A.det=0) &&
    correct5 j.A.u j.d && correct5 j.A.v j.d &&
    decide (j.k<4) && ((j.A.ev (tag c.k)).sub ((tag j.k).scale j.d)).vanish 4 &&
    (j.A.ev (F.L.vec c.i)).vanish j.e && (j.A.ev (F.R.vec c.j)).vanish j.f

theorem row5 {u : V} {d : ℤ} (h : correct5 u d = true) (nz : d%5≠0)
    {n : ℕ} {t : V} (p : Point n t) {y : ℤ} (e : u.dot t=y*d) :
    y%5=3 := by
  simp only [correct5,Bool.and_eq_true,decide_eq_true_eq] at h
  have a : 5 ∣ t.x-3 := by have := p.first; omega
  have b : 5 ∣ t.y-3 := by have := p.second; omega
  have c : (5:ℤ) ∣ u.x+u.y-d := Int.dvd_iff_emod_eq_zero.mpr h.1
  have z : (5:ℤ) ∣ u.z := Int.dvd_iff_emod_eq_zero.mpr h.2
  have r : (5:ℤ) ∣ (y-3)*d := by
    rw [show (y-3)*d=u.x*(t.x-3)+u.y*(t.y-3)+u.z*t.z+(u.x+u.y-d)*3 by
      unfold V.dot at e; linear_combination -e]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _))
      (dvd_mul_of_dvd_left z _)) (dvd_mul_of_dvd_left c _)
  have pr : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases pr.dvd_or_dvd r with f|f <;> omega

theorem row4 {j : Move} {c : Cell} {t y : V} {F : Grid}
    (s : Holds F c t) (e : j.A.ev t=y.scale j.d)
    (g : ((j.A.ev (tag c.k)).sub ((tag j.k).scale j.d)).divides 4)
    (a : j.d%2=1) : (y.sub (tag j.k)).divides 4 := by
  have pr : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have co : IsCoprime j.d (4:ℤ) := by
    rw [show (4:ℤ)=2^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ j.d)).symm.pow_right
  apply div_cancel co
  have r := div_ev s.tag4 j.A
  rw [show j.A.ev (t.sub (tag c.k)) = (j.A.ev t).sub (j.A.ev (tag c.k)) by
    apply V.ext <;> simp only [M.ev,V.dot,V.sub] <;> ring,e] at r
  convert div_add r g using 1
  apply V.ext <;> simp only [V.scale,V.add,V.sub] <;> ring

theorem preservation {n : ℕ} {j : Move} {t y : V}
    (co : IsCoprime j.d (m n)) (det : j.A.det ∣ j.d^3)
    (hn : Q y=m n) (p : Point n t) (e : j.A.ev t=y.scale j.d) : Indep y := by
  intro a x v z
  have h : a ∣ m n := by
    rw [← hn]
    exact dot_of_dvd ⟨y.x,y.y,5*y.z⟩ x v z
  have cp := (co.pow_left.of_isCoprime_of_dvd_left det).of_isCoprime_of_dvd_right h
  have r : (t.scale j.A.det).divides a := by
    rw [← adjugate,e]
    exact div_ev (div_mul ⟨x,v,z⟩ _) _
  have s := div_cancel cp r
  exact p.prim a s.1 s.2.1 s.2.2

theorem transport {n : ℕ} {F : Grid} {c : Cell} {j : Move} {t : V}
    (data : Data n F) (p : Point n t) (s : Holds F c t) (ok : legal F c j = true) :
    0 < j.d ∧ j.k < 4 ∧ (j.e:ℤ) ∣ (F.L.q:ℤ) ∧ (j.f:ℤ) ∣ (F.R.q:ℤ) ∧
    ∃ y : V, Point n y ∧ j.A.ev t=y.scale j.d ∧ (y.sub (tag j.k)).divides 4 := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,vanish_iff] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,l⟩,r⟩,odd⟩,nz⟩,g⟩,det⟩,u⟩,v⟩,k⟩,a⟩,b⟩,w⟩
  have ed := Int.dvd_iff_emod_eq_zero.mpr l
  have fd := Int.dvd_iff_emod_eq_zero.mpr r
  have co := (data.cop.of_isCoprime_of_dvd_left ed).of_isCoprime_of_dvd_right fd
  obtain ⟨y,e⟩ := (div_pair co ((s.l.drop ed).div b) ((s.r.drop fd).div w)).out
  change j.A.ev t = y.scale j.d at e
  have tag4 := row4 s e a odd
  have hn := iso g t
  rw [p.norm,e,Qscale] at hn
  have norm : Q y=m n := mul_left_cancel₀ (pow_ne_zero 2 pos.ne') hn
  have cp : IsCoprime j.d (m n) :=
    ((data.left.cop data.a).of_isCoprime_of_dvd_left ed).mul_left
      ((data.right.cop data.b).of_isCoprime_of_dvd_left fd)
  have prim := preservation (j:=j) cp (Int.dvd_iff_emod_eq_zero.mpr det) norm p e
  have i : y.x%5=3 := row5 u nz p (congrArg V.x e)
  have m : y.y%5=3 := row5 v nz p (congrArg V.y e)
  refine ⟨pos,k,ed,fd,y,⟨norm,prim,?_,?_,?_⟩,e,tag4⟩ <;>
    simp only [V.divides,V.sub,tag] at tag4 <;> omega

end Coupled
