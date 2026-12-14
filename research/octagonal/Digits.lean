import Pairing

/-!
# Two necessary ternary digits

If the equation fails, each odd representative on the auxiliary
ellipsoid obeys a restriction modulo 9. Rotating the last two coordinates
lets us apply it after removing any common power of 3.
-/

namespace Oct.Shift.Pairing

variable {m : ℕ} {t : V}

theorem Bad.nine (b : Bad m) (p : Base m t) : ¬9∣t.x+t.y := by
  have j := b.residue p
  have q := aligned b p
  have x : (align t).x=t.x := by unfold align;split <;> rfl
  have y : (align t).y=t.y := by unfold align;split <;> rfl
  intro h
  have u : ¬3∣(align t).y := by omega
  have e := (step_eq b q u).2
  have a := (stepped b q).line
  have c := q.line
  omega

theorem turns (k : ℕ) (u v : ℤ) :
    ∃ y z : ℤ, y^2+8*z^2=(3^(k+1)*u)^2+8*(3^(k+1)*v)^2 ∧
      y%4=(3^(k+1)*u)%4 ∧ 9∣y+(-2)^k*(u+v) := by
  induction k generalizing u v with
  | zero =>
    exact ⟨-u+8*v,-u-v,by ring,by norm_num;omega,⟨v,by ring⟩⟩
  | succ k ih =>
    obtain ⟨y,z,e,h,w,g⟩ := ih (-u+8*v) (-u-v)
    refine ⟨y,z,?_,?_,⟨w-(-2)^k*v,?_⟩⟩
    · rw [e]
      ring
    · rw [h]
      have r : (3:ℤ)^(k+1)*(-u+8*v)=3^(k+1+1)*u+4*(3^(k+1)*(-u+2*v)) := by ring
      rw [r]
      omega
    · linear_combination g

theorem scale3 (k : ℕ) : (-2:ℤ)^k%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Int.mul_emod,ih]
    decide

/-- Keep both digits. The non-equality modulo 9 is needed even if
the test modulo 3 by itself gives no information. -/
theorem digits (b : Bad m) (p : Base m t) {k : ℕ} {u v : ℤ}
    (e : t.y=3^(k+1)*u) (f : t.z=3^(k+1)*v) :
    ((u+v)%3=0 ∨ t.x%3=(u+v)%3) ∧ ¬9∣t.x-(-2)^k*(u+v) := by
  obtain ⟨y,z,h,g,j⟩ := turns k u v
  have i := p.odd
  have s := p.same
  have r : Base m ⟨t.x,y,z⟩ := by
    rw [←e,←f] at h
    refine ⟨?_,by dsimp;omega,by dsimp;omega⟩
    have c := p.value
    unfold norm at *
    dsimp
    linear_combination c+35*h
  have a := b.residue r
  have c := b.nine r
  have l : ((-2)^k*(u+v))%3=(u+v)%3 := by rw [Int.mul_emod,scale3];simp
  dsimp at a c
  omega

theorem lead (b : Bad m) (p : Base m t) (z : t.z=0)
    {k : ℕ} {u : ℤ} (e : t.y=3^(k+1)*u) (h : ¬3∣u) :
    t.x%3=u%3 ∧ t.x%9≠((-2)^k*u)%9 := by
  have j := digits b p e (v:=0) (by simp [z])
  rw [add_zero] at j
  omega

theorem valuation {x : ℤ} (nz : x≠0) (h : 3∣x) :
    ∃ k : ℕ, ∃ u : ℤ, x=3^(k+1)*u ∧ ¬3∣u := by
  generalize l : x.natAbs=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨y,rfl⟩ := h
    by_cases d : 3∣y
    · have p : y≠0 := fun a => nz (by rw [a,mul_zero])
      have q : 0<y.natAbs := Int.natAbs_pos.mpr p
      rw [Int.natAbs_mul] at l
      have e : y.natAbs<n := by norm_num at l;omega
      obtain ⟨k,u,f,g⟩ := ih _ e p d rfl
      exact ⟨k+1,u,by rw [f];ring,g⟩
    exact ⟨0,y,by ring,d⟩

end Oct.Shift.Pairing
