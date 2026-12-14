import Character

/-!
# Removing the square factors in the character test

For a semiprime with distinct factors neither coordinate of a binary
point can vanish at either prime. This permits cancellation of the
squares which occur when multiplying two binary representations.
-/

namespace Oct.Shift.Pairing

open scoped NumberTheorySymbols

variable {m p q : ℕ} {t u : V}

theorem distinct_exp (hp : p.Prime) (hq : q.Prime) (n : p≠q) :
    ¬ p^2∣p*q := by
  rw [sq]
  exact fun k => hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr n)
    ((Nat.mul_dvd_mul_iff_left hp.pos).mp k)

theorem no_divisor (h : Eligible m) (hp : p.Prime) (d : p∣m) :
    (35:ZMod p)≠0 := by
  obtain ⟨s,r⟩ := h.2
  have g : m.Coprime 210 := Nat.coprime_of_mul_modEq_one (s^2) (by rw [mul_comm];exact r)
  have j := hp.coprime_iff_not_dvd.mp (g.of_dvd_left d)
  have e : ¬ p ∣ 35 := fun w => j (w.trans (by decide))
  simpa using mt (ZMod.natCast_eq_zero_iff 35 p).mp e

theorem regular (h : Eligible m) (a : End m t) (hp : p.Prime) (d : p∣m)
    (w : ¬p^2∣m) : (t.x:ZMod p)≠0 ∧ (t.y:ZMod p)≠0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have f : (t.x:ZMod p)^2+35*t.y^2=0 := by
    have e := congrArg (Int.castRingHom (ZMod p)) a.eqn
    simpa [(ZMod.natCast_eq_zero_iff _ _).mpr d] using e
  have l : (t.y:ZMod p)≠0 := by
    intro z
    have x : (t.x:ZMod p)=0 := by simpa [z] using f
    obtain ⟨r,g⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp x
    obtain ⟨s,k⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp z
    have v : (p:ℤ)^2∣4*(m:ℤ) := ⟨r^2+35*s^2,by rw [←a.eqn,g,k];ring⟩
    have two := (units h hp d).1
    have u : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (mt (ZMod.natCast_eq_zero_iff 2 p).mpr (by simpa using two))
    exact w ((u.pow 2 2).dvd_of_dvd_mul_left (by norm_num;exact_mod_cast v))
  exact ⟨fun v => l (by simpa [v,no_divisor h hp d] using f),l⟩

theorem different (h : Eligible m) (a : End m t) (hq : q.Prime) (d : q∣m)
    (w : ¬q^2∣m) (s : (q:ℤ)∣sum t u) : u≠t := by
  let _ : Fact q.Prime := ⟨hq⟩
  rintro rfl
  obtain ⟨x,y⟩ := regular h a hq d w
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr s
  unfold sum at z
  push_cast at z
  exact mul_ne_zero (mul_ne_zero (units h hq d).1 x) y (by rw [←z];ring)

theorem cancel_test (hp : p.Prime) (z : ℤ) (c : ZMod p)
    (s : IsSquare ((z:ZMod p)*c^2)) (f : (z:ZMod p)*c^2≠0) : J(z | p)≠ -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have g : c≠0 := fun e => f (by simp [e])
  intro k
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp k
  obtain ⟨x,e⟩ := s
  refine ⟨x/c,?_⟩
  field_simp
  simpa only [sq] using e

def Both (p q : ℕ) (s t : ℤ) := J(s | p)≠ -1 ∧ J(t | q)≠ -1

theorem necessary {x y : ℤ} (b : Bad (p*q)) (hp : p.Prime) (hq : q.Prime) (n : p≠q)
    (a : End (p*q) t) (c : End (p*q) u) (f : u.x%5=t.x%5)
    (r : (p:ℤ)∣det t u) (s : (q:ℤ)∣sum t u)
    (l : ∃ v : ZMod p, ((weight t u*t.x*u.x:ℤ):ZMod p)=x*v^2)
    (k : ∃ v : ZMod q, ((2*weight t u*t.x*u.x:ℤ):ZMod q)=y*v^2) :
    Both p q x y := by
  have h := b.eligible
  have dp : p ∣ p*q := dvd_mul_right _ _
  have dq : q ∣ p*q := dvd_mul_left _ _
  have j := distinct_exp hp hq n
  have w : ¬q^2∣p*q := by rw [mul_comm];exact distinct_exp hq hp n.symm
  have i := different h a hq dq w s
  obtain ⟨g,v⟩ := pair_tests b hp hq n a c f i
  have wt : ∀ l : ℕ, l.Prime → l∣p*q → (weight t u:ZMod l)≠0 := by
    intro m hm d
    let _ : Fact m.Prime := ⟨hm⟩
    unfold weight
    split
    · simp
    have z := no_divisor h hm d
    obtain ⟨r₁,r₂⟩ := units h hm d
    intro o
    apply mul_ne_zero (mul_ne_zero r₁ r₂) z
    push_cast at o
    linear_combination 5*o
  constructor
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨z,l⟩ := l
    apply cancel_test hp x z
    · rw [←l];exact g.1 r
    rw [←l]
    push_cast
    exact mul_ne_zero (mul_ne_zero (wt p hp dp) (regular h a hp dp j).1)
      (regular h c hp dp j).1
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨z,k⟩ := k
  apply cancel_test hq y z
  · rw [←k];exact v.2 s
  rw [←k]
  push_cast
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (units h hq dq).1 (wt q hq dq))
    (regular h a hq dq w).1) (regular h c hq dq w).1

end Oct.Shift.Pairing
