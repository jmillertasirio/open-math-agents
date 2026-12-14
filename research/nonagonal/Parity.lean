import Force

/-!
# Forcing all coordinates odd

If z is odd, x and y have the same parity. In the even case both
binary rotations with denominator four are integral. Adding the two
possible first coordinates gains one power of two.
-/

namespace Nona

theorem odd_eight {x : ℤ} (h : x%2=1) : x^2%8=1 := by
  have hl : 0 ≤ x%8 := by omega
  have hu : x%8 < 8 := by omega
  rw [sq, Int.mul_emod]
  interval_cases r : (x%8) <;> omega

theorem even_eight {x : ℤ} (h : x%2=0) : x^2%8=2*(x%4) := by
  have hl : 0 ≤ x%8 := by omega
  have hu : x%8 < 8 := by omega
  rw [sq, Int.mul_emod]
  interval_cases r : (x%8) <;> omega

def OddRep (n : ℕ) := ∃ t : V, Rep n t ∧ t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=1

theorem parity {n : ℕ} (fail : ¬ OddRep n) {t : V} (p : Rep n t) (z : t.z%2=1) :
    t.x%2=0 ∧ t.y%2=0 ∧ t.x%4=t.y%4 := by
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=840*(n:ℤ)+599 :=
    (eval_target t).trans p.norm
  have hx := square_four t.x
  have hy := square_four t.y
  have hz := odd_eight z
  have x : t.x%2=0 := by
    by_contra h
    exact fail ⟨t,p,by omega,by omega,z⟩
  have y : t.y%2=0 := by omega
  have a := even_eight x
  have b := even_eight y
  exact ⟨x,y,by omega⟩

def stepTwo : M := ⟨⟨30,150,0⟩,⟨90,-30,0⟩,⟨0,0,120⟩⟩

theorem step_two {n : ℕ} (fail : ¬ OddRep n) {x y z : ℤ}
    (p : Rep n ⟨x,y,z⟩) (odd : z%2=1) :
    ∃ s : V, Rep n s ∧ s.z%2=1 ∧ 4*s.x = x+5*y := by
  obtain ⟨a,b,c⟩ := parity fail p odd
  change x%2=0 at a
  change y%2=0 at b
  change x%4=y%4 at c
  let s : V := ⟨(x+5*y)/4,(3*x-y)/4,z⟩
  refine ⟨s,rotate (A:=stepTwo) (by decide) p ?_,odd,?_⟩
  · apply V.ext <;> simp only [stepTwo,M.ev,V.scale,V.dot,s] <;> omega
  · dsimp [s]; omega

theorem two_power {n : ℕ} (fail : ¬ OddRep n) (j : ℕ) :
    ∀ t : V, Rep n t → t.z%2=1 → (2 : ℤ)^j ∣ t.x := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro t p odd
    obtain ⟨u,hu,ou,eu⟩ := step_two fail (x:=t.x) (y:=t.y) (z:=t.z) p odd
    obtain ⟨v,hv,ov,ev⟩ := step_two fail (x:=t.x) (y:= -t.y) (z:=t.z)
      (p.change (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)) odd
    rw [show t.x = (u.x+v.x)*2 by omega,pow_succ]
    exact mul_dvd_mul (dvd_add (ih u hu ou) (ih v hv ov)) (dvd_refl _)

theorem odd_rep (n : ℕ) : OddRep n := by
  obtain ⟨t,p,odd⟩ := oddLast n
  by_contra fail
  have hx := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (two_power fail t.x.natAbs t p odd)
    (by rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=840*(n:ℤ)+599 :=
    (eval_target t).trans p.norm
  rw [hx] at norm
  norm_num at norm
  omega

theorem seed (n : ℕ) :
    ∃ x y z : ℤ, 21*x^2+35*y^2+15*z^2=840*(n:ℤ)+599 ∧
      Int.gcd x (Int.gcd y z) = 1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨t,p,a,b,c⟩ := odd_rep n
  exact ⟨t.x,t.y,t.z,(eval_target t).trans p.norm, primitive_abs.mp p.prim,a,b,c⟩

end Nona
