import Bridge

/-!
# Primitive congruences on the class-number-one auxiliary form

Use K = x² + xy + 9y² + 70z². Under the assumption of a
counterexample we can keep x even, y odd, and x a unit at three.
A matrix with the indicated Gram identity transports a point if its
numerator is divisible by its denominator. The parity constraints
then give either another such point or a contradiction.
-/

namespace Oct.Shift.Lattice
open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal

theorem square_case {d : ℕ} (h : Eligible d) (a : ℤ) (sq : a^2=d) :
    Equation d := by
  by_cases e : 17∣a
  · obtain ⟨b,rfl⟩ := e
    have p : Eligible 289 := ⟨by decide,37,by decide⟩
    obtain ⟨x,y,z,w,o⟩ := small p (by decide)
    have u := (residues h.2.choose_spec).1.units.1
    have odd : b%2=1 := by
      by_contra f
      have even : (2:ℤ)∣b := Int.dvd_of_emod_eq_zero (by omega)
      have dk : (2:ℤ) ∣ d := sq ▸ dvd_pow (dvd_mul_of_dvd_right even 17) (by decide)
      omega
    refine ⟨x*b,y*b,z*b,?_,?_⟩
    · norm_num at w
      linear_combination b^2*w + 4*sq
    · rw [Int.mul_emod,odd,o]
      decide
  · apply oldPrime (p:=17) (by simp [Old]) h
    apply root_of_hit (by decide) (by decide)
    constructor
    · change ¬(17:ℤ)∣d
      rw [←sq]
      exact fun k => e ((show Prime (17:ℤ) by norm_num).dvd_of_dvd_pow k)
    · refine ⟨7*a,3*a^2,?_⟩
      unfold m
      linear_combination -2*sq

def K (t : V) : ℤ := t.x^2+t.x*t.y+9*t.y^2+70*t.z^2

structure Frame (d p : ℕ) (test : ℕ → ℕ → Prop) : Prop where
  eligible : Eligible d
  fail : ¬Equation d
  prime : p.Prime
  odd : p%2=1
  other : 3<p
  hit : test p d

abbrev Bad (d p : ℕ) := Frame d p Hit

structure Ready (d : ℕ) (t : V) : Prop where
  norm : K t=d
  even : t.x%2=0
  odd : t.y%2=1
  unit : ¬3∣t.x

theorem Frame.low {d p : ℕ} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) : (d:ℤ)%6=1 :=
  (residues b.eligible.2.choose_spec).1.units.1

theorem Frame.start {d p : ℕ} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) : ∃ t, Ready d t := by
  obtain ⟨h,k,u⟩ := b.eligible
  obtain ⟨cl,cop,sq⟩ := residues u
  have l := b.low
  obtain ⟨x,y,z,e,hn⟩ := nonaxis h (Nat.odd_iff.mpr (by omega)) cop sq
  obtain ⟨_,i,j,r,w,a,c,f,_⟩ := orient e (by omega) (by omega) b.fail hn
  exact ⟨⟨i,j,r⟩,w,a,c,f⟩

theorem Frame.orient {d p : ℕ} {t : V} {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (e : K t=d) :
    t.y%2=1 ∧ (t.x%2=0 → ¬3∣t.x) := by
  have l := b.low
  have hn : t.y≠0 ∨ t.z≠0 := by
    by_contra! h
    exact b.fail (square_case b.eligible t.x (by simpa [K,h.1,h.2] using e))
  have u := (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.orient
    (x:=t.x) (y:=t.y) (z:=t.z) e (by omega) (by omega) b.fail hn).1
  exact ⟨u,fun _ h => b.fail (direct (x:=t.x) (y:=t.y) (z:=t.z) e h (by omega))⟩

def polar (x y : V) : ℤ := K (x.add y)-K x-K y

def gram (A : M) (h : ℤ) : Bool :=
  decide (K A.c₁=h^2) && decide (K A.c₂=9*h^2) && decide (K A.c₃=70*h^2) &&
  decide (polar A.c₁ A.c₂=h^2) && decide (polar A.c₁ A.c₃=0) &&
  decide (polar A.c₂ A.c₃=0)

set_option maxHeartbeats 800000 in
theorem preserve {A : M} {h : ℤ} (i : gram A h=true) (t : V) :
    K (A.ev t) = h^2*K t := by
  simp only [gram,Bool.and_eq_true,decide_eq_true_eq] at i
  rcases i with ⟨⟨⟨⟨⟨a,b⟩,c⟩,f⟩,g⟩,k⟩
  simp only [polar,K,V.add,M.c₁,M.c₂,M.c₃,M.ev,V.dot] at *
  linear_combination t.x^2*a + t.y^2*b + t.z^2*c + t.x*t.y*f + t.x*t.z*g + t.y*t.z*k

theorem scale (x : V) (s : ℤ) : K (x.scale s)=s^2*K x := by
  simp only [K,V.scale]
  ring

def good (A : M) (h : ℤ) :=
  gram A h && decide (A.v.z%2=0) && decide (A.u.z%2=0) &&
    decide (A.v.y%2=0 ∨ A.u.y%2=0)

theorem row_parity {t : V} {d : ℕ} (r : Ready d t) {v : V} (z : v.z%2=0) :
    v.dot t%2=v.y%2 := by
  have ha : 2∣v.x*t.x := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero r.even) _
  have hc : 2∣v.z*t.z := dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero z) _
  have e : v.y*t.y%2=v.y%2 := by rw [Int.mul_emod,r.odd];simp
  unfold V.dot
  omega

theorem send {d p : ℕ} {t : V} {h : ℤ} {A : M}
    {rule : ℕ → ℕ → Prop} (b : Frame d p rule) (r : Ready d t) (odd : h%2=1) (i : good A h=true)
    (dv : (A.ev t).divides h) :
    A.v.y%2=1 ∧ ∃ y : V, Ready d y ∧ A.ev t=y.scale h := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at i
  obtain ⟨⟨⟨g,l⟩,u⟩,a⟩ := i
  obtain ⟨y,e⟩ := dv.out
  have k := preserve g t
  rw [e,scale,r.norm] at k
  have f : K y=d := mul_left_cancel₀ (pow_ne_zero 2 (by omega : h≠0)) k
  have o := b.orient f
  have ex : A.u.dot t=y.x*h := congrArg V.x e
  have ey : A.v.dot t=y.y*h := congrArg V.y e
  have ix := row_parity r u
  have iy := row_parity r l
  rw [ex,Int.mul_emod,odd,mul_one,Int.emod_emod] at ix
  rw [ey,Int.mul_emod,odd,mul_one,Int.emod_emod] at iy
  have even : y.x%2=0 := by omega
  exact ⟨iy.symm.trans o.1,y,⟨f,even,o.1,o.2 even⟩,e⟩

end Oct.Shift.Lattice
