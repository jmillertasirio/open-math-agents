import Mathlib

/-!
Part of the primitive representation proof for 840n+599.
Adapted from my research/ordinary/Seed.lean and the A287616 proofs
listed there, under Apache-2.0. See README.md for credits.
-/

namespace Nona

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

def pair (u v : V) : ℤ := 21*u.x*v.x + 35*u.y*v.y + 15*u.z*v.z

def Q (u : V) : ℤ := pair u u

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

def Indep (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1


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

theorem remove_factors {m t : ℤ} {n : ℕ} (h : m ∣ 840*(n : ℤ)+599) (k : ℕ) :
    m ∣ t*120^k → m ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    apply ih
    rw [show t * 120^k = t * 120^(k+1) * (7*(n : ℤ)+5) - (840*(n : ℤ)+599) * (t*120^k) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left h _)

theorem primitive_abs {x : V} : Indep x ↔ x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs) = 1 := by
  constructor
  · intro h
    let m := x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs)
    have e : m ∣ x.y.natAbs.gcd x.z.natAbs := Nat.gcd_dvd_right _ _
    have d := h m (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_right _ _)))
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp d)
  · intro h m a b c
    have t := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr b) (Int.natAbs_dvd_natAbs.mpr c))
    rw [h] at t
    exact Int.natAbs_dvd_natAbs.mp t

def eval (w t : V) : ℤ := w.x*t.x^2 + w.y*t.y^2 + w.z*t.z^2

def first : V := ⟨7,7,1⟩

def target : V := ⟨21,35,15⟩

theorem eval_target (t : V) : eval target t = Q t := by
  simp only [eval, target, Q, pair]
  ring

/-- The target points need not have the required parities yet. -/
structure Rep (n : ℕ) (x : V) : Prop where
  norm : Q x = 840*(n : ℤ)+599
  prim : Indep x

def gramOK (w : V) (A : M) : Bool :=
  decide (Q A.c₁ = w.x*120^2) && decide (Q A.c₂ = w.y*120^2) &&
  decide (Q A.c₃ = w.z*120^2) && decide (pair A.c₁ A.c₂ = 0) &&
  decide (pair A.c₁ A.c₃ = 0) && decide (pair A.c₂ A.c₃ = 0) &&
  decide ((120^3 : ℤ) % A.det = 0)

theorem transfer {w t u : V} {A : M} {n : ℕ} (g : gramOK w A = true)
    (norm : eval w t = 840*(n : ℤ)+599) (prim : Indep t) (map : A.ev t = u.scale 120) :
    Rep n u := by
  simp only [gramOK, Bool.and_eq_true, decide_eq_true_eq] at g
  rcases g with ⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,d⟩
  have hn : Q u = 840*(n : ℤ)+599 := by
    have he := expand A t
    rw [map,e1,e2,e3,e4,e5,e6] at he
    simp only [Q,pair,V.scale] at he ⊢
    unfold eval at norm
    linarith only [he, norm]
  refine ⟨hn,?_⟩
  intro m x y z
  have hm : m ∣ 840*(n : ℤ)+599 := by
    rw [← hn]
    exact dot_of_dvd ⟨21*u.x,35*u.y,15*u.z⟩ x y z
  have hx : m ∣ (A.ev t).x := by rw [map]; exact dvd_mul_of_dvd_left x _
  have hy : m ∣ (A.ev t).y := by rw [map]; exact dvd_mul_of_dvd_left y _
  have hz : m ∣ (A.ev t).z := by rw [map]; exact dvd_mul_of_dvd_left z _
  have hd := Int.dvd_iff_emod_eq_zero.mpr d
  have ex : m ∣ (t.scale A.det).x := by
    rw [← adjugate]; exact dot_of_dvd A.adj.u hx hy hz
  have ey : m ∣ (t.scale A.det).y := by
    rw [← adjugate]; exact dot_of_dvd A.adj.v hx hy hz
  have ez : m ∣ (t.scale A.det).z := by
    rw [← adjugate]; exact dot_of_dvd A.adj.w hx hy hz
  exact prim m
    (remove_factors (t := t.x) hm 3 (dvd_trans ex (mul_dvd_mul_left t.x hd)))
    (remove_factors (t := t.y) hm 3 (dvd_trans ey (mul_dvd_mul_left t.y hd)))
    (remove_factors (t := t.z) hm 3 (dvd_trans ez (mul_dvd_mul_left t.z hd)))

theorem rotate {t u : V} {A : M} {n : ℕ} (g : gramOK target A = true)
    (h : Rep n t) (map : A.ev t = u.scale 120) : Rep n u :=
  transfer g ((eval_target _).trans h.norm) h.prim map

end Nona
