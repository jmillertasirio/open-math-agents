import Apply

/-!
# Forcing an odd last coordinate

If every z were even, every represented triple would have z divisible
by 12 and, after choosing a sign, x ≡ 2y modulo 12. Apply the same
rotation with both choices of z sign. The difference of the new last
coordinates gains a factor of three at each step.
-/

namespace Nona

theorem Rep.change {n : ℕ} {t s : V} (p : Rep n t)
    (a : Signed s.x t.x) (b : Signed s.y t.y) (c : Signed s.z t.z) : Rep n s := by
  refine ⟨?_, fun d x y z => p.prim d (a.dvd x) (b.dvd y) (c.dvd z)⟩
  rw [← eval_target]
  simp only [eval,a.sq,b.sq,c.sq]
  exact (eval_target t).trans p.norm

def stepThree : M := ⟨⟨70,100,50⟩,⟨60,0,-60⟩,⟨-70,140,-50⟩⟩

theorem step_three {n : ℕ} {x y z : ℤ} (p : Rep n ⟨x,y,z⟩)
    (h : (x-2*y)%12=0) (g : z%12=0) :
    ∃ s : V, Rep n s ∧ 12*s.z = -7*x+14*y-5*z := by
  let s : V := ⟨(7*x+10*y+5*z)/12,(6*x-6*z)/12,(-7*x+14*y-5*z)/12⟩
  refine ⟨s,rotate (A:=stepThree) (by decide) p ?_,?_⟩
  · apply V.ext <;> simp only [stepThree,M.ev,V.scale,V.dot,s] <;> omega
  · dsimp [s]; omega

theorem three_power {n : ℕ} (fail : ¬ OddLast n) (j : ℕ) :
    ∀ t : V, Rep n t → (3 : ℤ)^j ∣ t.z := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro t p
    have e := even_case fail t p
    obtain ⟨x,hx,sx⟩ : ∃ x : ℤ, (x-2*t.y)%12=0 ∧ Signed x t.x := by
      rcases e.2 with h|h
      · exact ⟨t.x,h,Or.inl rfl⟩
      · exact ⟨-t.x,by omega,Or.inr rfl⟩
    obtain ⟨u,hu,eu⟩ := step_three (z:=t.z)
      (p.change sx (Or.inl rfl) (Or.inl rfl)) hx e.1
    obtain ⟨v,hv,ev⟩ := step_three (z:= -t.z)
      (p.change sx (Or.inl rfl) (Or.inr rfl)) hx (by omega)
    have cp : IsCoprime (3:ℤ) 10 := ⟨-3,1,by norm_num⟩
    apply cp.pow_left.dvd_of_dvd_mul_left
    rw [show 10*t.z=12*(v.z-u.z) by omega]
    rw [pow_succ, mul_comm (12:ℤ)]
    exact mul_dvd_mul (dvd_sub (ih v hv) (ih u hu)) (by decide)

theorem oddLast (n : ℕ) : OddLast n := by
  obtain ⟨t,p⟩ := representation n
  by_contra fail
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (three_power fail t.z.natAbs t p)
    (by rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by decide))
  have norm : 21*t.x^2+35*t.y^2+15*t.z^2=840*(n:ℤ)+599 :=
    (eval_target t).trans p.norm
  rw [hz] at norm
  norm_num at norm
  omega

end Nona
