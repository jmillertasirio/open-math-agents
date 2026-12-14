import Signs

/-!
# Returning from the ternary form to polygonal numbers

This module gives the implication for a single n. The two inputs
are an odd primitive point and the sign certificate.
-/
namespace HexMix

def ordinary (m t : ℕ) := (m-2)*t*(t-1)/2+t

def generalized (m : ℕ) (t : ℤ) : ℕ :=
  if 3 ≤ m then ((((m:ℤ)-2)*t^2-((m:ℤ)-4)*t)/2).toNat else 0

def PrimitiveIndices (a : ℤ) (b c : ℕ) : Prop :=
  ∀ d : ℤ, d ∣ 10*a-3 → d ∣ 6*(b:ℤ)-1 → d ∣ 4*(c:ℤ)-1 → d ∣ 1

def OddSeed (n : ℕ) : Prop :=
  ∃ u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+47 ∧
    u.gcd (v.gcd w)=1 ∧ u%2=1 ∧ v%2=1 ∧ w%2=1

theorem signed_point {n : ℕ} (seed : OddSeed n) (rules : Signs.Impossible) :
    ∃ a b c : ℤ, 3*a^2+5*b^2+15*c^2=120*(n:ℤ)+47 ∧ a%10=3 ∧
      b%6=1 ∧ b≤1 ∧ c%4=1 ∧ c≤1 ∧ Signs.Primitive ⟨a,b,c⟩ := by
  obtain ⟨u,v,w,e,p,h₁,h₂,h₃⟩ := seed
  obtain ⟨x,hx⟩ := Signs.orient e p h₁ h₂ h₃
  obtain ⟨y,h,yb,yc⟩ : ∃ y, Signs.Point n y ∧ y.y ≤ 1 ∧ y.z ≤ 1 := by
    by_contra! f
    apply rules n _ x hx
    intro y hy
    by_cases l : y.y ≤ 1
    · exact Or.inr (f y hy l)
    · exact Or.inl (by omega)
  have hn : 3*y.x^2+5*y.y^2+15*y.z^2=120*(n:ℤ)+47 := by
    simpa [Signs.Q,Signs.pair,sq,mul_assoc] using h.norm
  have a : (y.x%5)^2%5=4 := by
    have e : (y.x%5)^2%5 = y.x^2%5 := (Int.mod_modEq y.x 5).pow 2
    omega
  have t : y.x%5=2 ∨ y.x%5=3 := by
    have r : y.x%5=0 ∨ y.x%5=1 ∨ y.x%5=2 ∨ y.x%5=3 ∨ y.x%5=4 := by omega
    rcases r with t|t|t|t|t <;> rw [t] at a ⊢ <;> first | decide | contradiction
  have l := h.odd
  by_cases r : y.x%10 = 3
  · exact ⟨y.x,y.y,y.z,hn,r,h.mid,yb,h.last,yc,h.prim⟩
  · exact ⟨-y.x,y.y,y.z,by simpa using hn,by omega,h.mid,yb,h.last,yc,(Signs.flip h).prim⟩

-- Adapted from @zipzagster's doubled polynomial identity in
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem twice (k y : ℕ) :
    2 * ordinary k y = (k-2)*y*(y-1)+2*y := by
  unfold ordinary
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_twice (k y : ℕ) :
    2*(ordinary k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (twice k y)
  cases y with
  | zero => simp [ordinary]
  | succ b => push_cast at h ⊢; simpa using h

theorem five {b : ℤ} (h : b%6=1) (l : b≤1) :
    ∃ t : ℕ, 24*(ordinary 5 t:ℤ)+1=b^2 ∧ 1-6*(t:ℤ)=b := by
  let t := ((1-b)/6).toNat
  have e : 1-6*(t:ℤ)=b := by dsimp [t]; omega
  have f : (1-6*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 5 t
  norm_num at g
  linear_combination 12*g+f

theorem six {c : ℤ} (h : c%4=1) (l : c≤1) :
    ∃ t : ℕ, 8*(ordinary 6 t:ℤ)+1=c^2 ∧ 1-4*(t:ℤ)=c := by
  let t := ((1-c)/4).toNat
  have e : 1-4*(t:ℤ)=c := by dsimp [t]; omega
  have f : (1-4*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 6 t
  norm_num at g
  linear_combination 4*g+f

theorem seven {a : ℤ} (h : a%10=3) :
    ∃ t : ℤ, 40*(generalized 7 t:ℤ)+9=a^2 ∧ 3-10*t=a := by
  let t := (3-a)/10
  have e : 3-10*t=a := by dsimp [t]; omega
  have sq : (3-10*t)^2=a^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have pos : 0≤5*t^2-3*t := by nlinarith [Int.le_self_sq t]
  have ev : 2 ∣ 5*t^2-3*t := by
    have g : 2 ∣ t*(t+1) := by
      rcases (by omega : 2 ∣ t ∨ 2 ∣ t+1) with u|u
      · exact dvd_mul_of_dvd_left u _
      · exact dvd_mul_of_dvd_right u _
    rw [show 5*t^2-3*t=5*(t*(t+1))-2*(4*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_right _ _)
  have r : 2*(generalized 7 t:ℤ)=5*t^2-3*t := by
    change 2*((((5:ℤ)*t^2-3*t)/2).toNat:ℤ)=_
    rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' ev]
  linear_combination 20*r + sq

theorem assemble {n : ℕ} (seed : OddSeed n) (rules : Signs.Impossible) :
    ∃ (x : ℤ) (y z : ℕ), generalized 7 x + ordinary 5 y + ordinary 6 z = n ∧
      PrimitiveIndices x y z := by
  obtain ⟨a,b,c,e,ha,hb,lb,hc,lc,p⟩ := signed_point seed rules
  obtain ⟨x,hx,ex⟩ := seven ha
  obtain ⟨y,hy,ey⟩ := five hb lb
  obtain ⟨z,hz,ez⟩ := six hc lc
  refine ⟨x,y,z,by omega,?_⟩
  intro d x₁ x₂ x₃
  apply p d
  · change d ∣ a
    rw [←ex, ←neg_sub]
    exact dvd_neg.mpr x₁
  · change d ∣ b
    rw [←ey, ←neg_sub]
    exact dvd_neg.mpr x₂
  · change d ∣ c
    rw [←ez, ←neg_sub]
    exact dvd_neg.mpr x₃

end HexMix
