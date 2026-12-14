import Mate

/-!
# A necessary character test at all prime factors

The factor d of a reflection has the square class of 42. At an endpoint
the tag on the conic therefore becomes an ordinary square test at p.
The choice between the two lines on the conic contributes a factor of 2.
-/

namespace Oct.Shift.Pairing

open scoped NumberTheorySymbols

variable {m p q : ℕ} {t u : V}

def weight (t u : V) : ℤ := if u.x%7=t.x%7 then 1 else 42

theorem Code.root (k : Code p) : k.r^2= -35 := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 k.two)
  linear_combination (1+k.r)*k.one-6*k.other

theorem Code.squared (k : Code p) : ∃ w : ZMod p, k.d*w^2=42 := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  have e := k.nz
  refine ⟨2*(7-k.r)/k.d,?_⟩
  field_simp
  linear_combination 4*k.root-7*k.one

theorem Code.adjust (k : Code p) (z : u.z=0) :
    ∃ w : ZMod p, k.factor t u*w^2=2*t.x*weight t u := by
  unfold factor mark weight
  rw [z,if_pos (by decide : (0:ℤ)%2=0)]
  by_cases a : u.x%7=t.x%7
  · exact ⟨1,by simp [a]⟩
  obtain ⟨w,h⟩ := k.squared
  refine ⟨w,?_⟩
  rw [if_neg a,if_neg a]
  push_cast
  linear_combination 2*t.x*h

theorem Code.local_test (k : Code p) (h : k.follows t u) (z : u.z=0) (j : ZMod p)
    (e : (j=1 ∧ (u.x:ZMod p)=k.r*u.y) ∨ (j=2 ∧ (u.x:ZMod p)= -(k.r*u.y))) :
    IsSquare (j*weight t u*t.x*u.x) := by
  let _ : Fact p.Prime := ⟨k.prime⟩
  obtain ⟨a,b,f,g,_⟩ := h
  obtain ⟨w,c⟩ := k.adjust (t:=t) z
  rcases e with ⟨rfl,e⟩|⟨rfl,e⟩
  · have two := k.two
    refine ⟨w*a/2,?_⟩
    rw [←sq]
    field_simp
    linear_combination w^2*f-2*u.x*c+k.factor t u*w^2*e
  refine ⟨2*w*b,?_⟩
  apply mul_left_cancel₀ k.two
  linear_combination w^2*g-2*u.x*c+k.factor t u*w^2*e

theorem units (h : Eligible m) (hp : p.Prime) (d : p∣m) :
    (2:ZMod p)≠0 ∧ (3:ZMod p)≠0 := by
  obtain ⟨s,r⟩ := h.2
  have g : m.Coprime 210 := Nat.coprime_of_mul_modEq_one (s^2) (by rw [mul_comm];exact r)
  have j := hp.coprime_iff_not_dvd.mp (g.of_dvd_left d)
  have w : ∀ a : ℕ, a∣210 → (a:ZMod p)≠0 :=
    fun _ f z => j (((ZMod.natCast_eq_zero_iff _ _).mp z).trans f)
  exact ⟨by simpa using w 2 (by decide),by simpa using w 3 (by decide)⟩

theorem encode (h : Eligible m) (hp : p.Prime) (d : p∣m) (r : ZMod p)
    (sq : r^2= -35) : ∃ k : Code p, k.r=r := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨two,three⟩ := units h hp d
  have six : (6:ZMod p)≠0 := by
    rw [show (6:ZMod p)=2*3 by ring]
    exact mul_ne_zero two three
  refine ⟨⟨hp,two,three,r,8*(1-r)/6,?_,?_⟩,rfl⟩
  · field_simp
  field_simp
  linear_combination -8*sq

def Agrees (p : ℕ) (t u : V) : Prop :=
  ((p:ℤ)∣det t u → IsSquare ((weight t u*t.x*u.x:ℤ):ZMod p)) ∧
  ((p:ℤ)∣sum t u → IsSquare ((2*weight t u*t.x*u.x:ℤ):ZMod p))

theorem test (h : Eligible m) (a : End m t) (c : End m u) (l : Linked t u)
    (hp : p.Prime) (d : p∣m) : Agrees p t u := by
  let _ : Fact p.Prime := ⟨hp⟩
  have f : (t.x:ZMod p)^2+35*t.y^2=0 := by
    have e := congrArg (Int.castRingHom (ZMod p)) a.eqn
    simpa [(ZMod.natCast_eq_zero_iff _ _).mpr d] using e
  by_cases j : (t.y:ZMod p)=0
  · have x : (t.x:ZMod p)=0 := by simpa [j] using f
    simp [Agrees,x]
  obtain ⟨k,e⟩ := encode h hp d ((t.x:ZMod p)/t.y)
    (by field_simp;linear_combination f)
  have r : (t.x:ZMod p)=k.r*t.y := by rw [e,div_mul_cancel₀ _ j]
  have s := l.2.2 p k r
  constructor
  · intro b
    have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr b
    unfold det at y
    push_cast at y ⊢
    simpa only [one_mul] using k.local_test s c.zero 1
      (Or.inl ⟨rfl,by rw [e];field_simp;linear_combination -y⟩)
  intro b
  have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr b
  unfold sum at y
  push_cast at y ⊢
  exact k.local_test s c.zero 2
    (Or.inr ⟨rfl,by rw [e];field_simp;linear_combination y⟩)

def Compatible (m : ℕ) (t u : V) : Prop :=
  ∀ p : ℕ, p.Prime → p∣m → Agrees p t u

def Paired (m : ℕ) : Prop :=
  (∃ t, End m t) ∧ ∀ t, End m t → ∃ u, End m u ∧ u.x%5=t.x%5 ∧ u≠t ∧ Compatible m t u

theorem all_tests (b : Bad m) (s : Products.Split m) : Paired m := by
  obtain ⟨v,f,g⟩ := endpoints b s
  refine ⟨⟨v,f.toBase,g⟩,?_⟩
  intro t a
  obtain ⟨u,j,z,l,i⟩ := companion b (point b a) a.zero
  exact ⟨u,⟨j.toBase,z⟩,l.1,i,fun _ => test b.eligible a ⟨j.toBase,z⟩ l⟩

theorem pair_tests (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (f : u.x%5=t.x%5) (i : u≠t) :
    Agrees p t u ∧ Agrees q t u := by
  have r := forced b hp hq n a c f i
  exact ⟨test b.eligible a c r hp (dvd_mul_right _ _),
    test b.eligible a c r hq (dvd_mul_left _ _)⟩

end Oct.Shift.Pairing
