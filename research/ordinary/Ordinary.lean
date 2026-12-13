import Seed
import Tables

/-!
# Ordinary triangular, pentagonal and heptagonal numbers

Every natural number, including zero, has a representation
with nonnegative indices and primitive shifted coordinates.
This module depends only on Lean, Mathlib and the local proof files.
-/

namespace Ordinary

open SevenMix

def value (m x : ℕ) : ℕ := (m-2)*x*(x-1)/2+x

/-- The arithmetic progression variables have no common prime divisor. -/
def PrimitiveIndices (x y z : ℕ) : Prop :=
  ∀ d : ℤ, d ∣ 2*(x:ℤ)+1 → d ∣ 6*(y:ℤ)-1 → d ∣ 10*(z:ℤ)-3 → d ∣ 1

theorem primitive_signs (n : ℕ) :
    ∃ u v w : ℤ, 15*u^2+5*v^2+3*w^2=120*(n:ℤ)+47 ∧
      u%2=1 ∧ v%6=1 ∧ v≤1 ∧ w%10=3 ∧ w≤3 ∧ Both.Primitive ⟨u,v,w⟩ := by
  obtain ⟨u,v,w,e,p,a,b,c⟩ := FortySeven.Parity.odd_seed n
  obtain ⟨x,h⟩ := Both.orient e p a b c
  obtain ⟨y,r,s,t⟩ : ∃ y, Both.Point n y ∧ y.y ≤ 1 ∧ y.z ≤ 3 := by
    by_contra! g
    apply Both.certified n _ x h
    intro y p
    by_cases l : y.y ≤ 1
    · exact Or.inr (g y p l)
    · exact Or.inl (by omega)
  refine ⟨y.x,y.y,y.z,?_,r.odd,r.mid,s,r.last,t,r.prim⟩
  simpa [Both.Q,Both.pair,sq,mul_assoc] using r.norm

-- The doubled polynomial formula is adapted from @zipzagster,
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem two_mul_polygonal (k y : ℕ) :
    2*(value k y) = (k-2)*y*(y-1)+2*y := by
  unfold value
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_two_mul_polygonal (k y : ℕ) :
    2*(value k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (two_mul_polygonal k y)
  cases y with
  | zero => simp [value]
  | succ b => push_cast at h ⊢; simpa using h

theorem triangle {b : ℤ} (h : b%2=1) :
    ∃ x : ℕ, 8*(value 3 x:ℤ)+1=b^2 ∧ (2*(x:ℤ)+1=b ∨ 2*(x:ℤ)+1= -b) := by
  let x := b.natAbs/2
  have e : 2*(x:ℤ)+1=b ∨ 2*(x:ℤ)+1= -b := by dsimp [x];omega
  have f : (2*(x:ℤ)+1)^2=b^2 := by rcases e with e|e <;> simp [e]
  refine ⟨x,?_,e⟩
  have g := cast_two_mul_polygonal 3 x
  norm_num at g
  linear_combination 4*g+f

theorem pentagon {b : ℤ} (h : b%6=1) (hb : b≤1) :
    ∃ y : ℕ, 24*(value 5 y:ℤ)+1=b^2 ∧ 1-6*(y:ℤ)=b := by
  let y := ((1-b)/6).toNat
  have e : 1-6*(y:ℤ)=b := by dsimp [y];omega
  have f : (1-6*(y:ℤ))^2=b^2 := by rw [e]
  refine ⟨y,?_,e⟩
  have g := cast_two_mul_polygonal 5 y
  norm_num at g
  linear_combination 12*g+f

theorem heptagon {c : ℤ} (h : c%10=3) (hc : c≤3) :
    ∃ z : ℕ, 40*(value 7 z:ℤ)+9=c^2 ∧ 3-10*(z:ℤ)=c := by
  let z := ((3-c)/10).toNat
  have e : 3-10*(z:ℤ)=c := by dsimp [z];omega
  have f : (3-10*(z:ℤ))^2=c^2 := by rw [e]
  refine ⟨z,?_,e⟩
  have g := cast_two_mul_polygonal 7 z
  norm_num at g
  linear_combination 20*g+f

theorem primitive (n : ℕ) :
    ∃ x y z : ℕ, value 3 x + value 5 y +
      value 7 z = n ∧ PrimitiveIndices x y z := by
  obtain ⟨a,b,c,h,ha,hb,lb,hc,lc,r⟩ := primitive_signs n
  obtain ⟨x,hx,ex⟩ := triangle ha
  obtain ⟨y,hy,ey⟩ := pentagon hb lb
  obtain ⟨z,hz,ez⟩ := heptagon hc lc
  refine ⟨x,y,z,by omega,?_⟩
  intro d h1 h2 h3
  apply r d
  · change d ∣ a
    rcases ex with h|h <;> rw [h] at h1 <;> simpa using h1
  · change d ∣ b
    rw [←ey, ← neg_sub]
    exact dvd_neg.mpr h2
  · change d ∣ c
    rw [←ez, ← neg_sub]
    exact dvd_neg.mpr h3

theorem primitive_sum (n : ℕ) :
    ∃ x y z : ℕ, x*(x+1)/2 + y*(3*y-1)/2 + z*(5*z-3)/2 = n ∧ PrimitiveIndices x y z := by
  obtain ⟨x,y,z,e,p⟩ := primitive n
  have h3 : value 3 x = x*(x+1)/2 := by
    apply Nat.eq_div_of_mul_eq_right (by decide)
    rw [two_mul_polygonal]
    cases x with
    | zero => simp
    | succ t => rw [Nat.add_one_sub_one]; norm_num; ring
  have h5 : value 5 y = y*(3*y-1)/2 := by
    apply Nat.eq_div_of_mul_eq_right (by decide)
    rw [two_mul_polygonal]
    cases y with
    | zero => simp
    | succ t =>
      rw [Nat.add_one_sub_one,show 3*(t+1)-1 = 3*t+2 by omega]
      norm_num
      ring
  have h7 : value 7 z = z*(5*z-3)/2 := by
    apply Nat.eq_div_of_mul_eq_right (by decide)
    rw [two_mul_polygonal]
    cases z with
    | zero => simp
    | succ t =>
      rw [Nat.add_one_sub_one,show 5*(t+1)-3 = 5*t+2 by omega]
      norm_num
      ring
  exact ⟨x,y,z,by rwa [←h3,←h5,←h7],p⟩

theorem explicit_sum (n : ℕ) :
    ∃ x y z : ℕ, x*(x+1)/2 + y*(3*y-1)/2 + z*(5*z-3)/2 = n := by
  obtain ⟨x,y,z,h,_⟩ := primitive_sum n
  exact ⟨x,y,z,h⟩

end Ordinary
