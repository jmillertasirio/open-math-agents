import Labels

/-! Bounds on all three coordinates and separation along a large coordinate. -/
namespace Peaks
open SunRatio

structure Box (t : ℕ) (s : Triple ℕ) : Prop where
  x : s.1 < 4*t
  y : s.2.1 < 4*t
  z : s.2.2 < 4*t
  big : t≤4*s.1 ∨ t≤4*s.2.1 ∨ t≤4*s.2.2

theorem in_box {s : Triple ℕ} {t : ℕ} (ht : 8≤t)
    (lo : t^2 < value s+t) (hi : value s<(4*t)^2) : Box t s := by
  obtain ⟨x,y,z⟩ := s
  have h := clear_value x y z
  have yo := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have zo := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only
  · by_contra! l
    have := Nat.pow_le_pow_left l 2
    omega
  · by_contra! l
    have := Nat.pow_le_pow_left l 2
    omega
  · by_contra! l
    have := Nat.pow_le_pow_left l 2
    omega
  by_contra! l
  nlinarith only [lo,h,Nat.zero_le y,Nat.zero_le z,Nat.mul_le_mul_left t ht,ht,
    Nat.pow_le_pow_left l.1.le 2,Nat.pow_le_pow_left l.2.1.le 2,Nat.pow_le_pow_left l.2.2.le 2]

theorem distance {t x y w : ℕ} (hw : 0<w) (l : t≤4*x) (gap : x+64*w≤y) :
    16*w*t+2*y+2*x^2 ≤ 2*y^2+2*x := by
  have g := Nat.mul_le_mul_left x gap
  have r := Nat.le_self_pow (by decide : (2:ℕ)≠0) (y-x)
  have a : (y-x)+x=y := by omega
  rw [← a] at g ⊢
  nlinarith only [g,r,Nat.mul_le_mul_left w l,Nat.zero_le (w*x)]

theorem same_coordinate {M x y : ℕ} (r : (x:ZMod M)=y) (d : x/M=y/M) : x=y := by
  have e : x%M=y%M := (ZMod.natCast_eq_natCast_iff _ _ _).mp r
  simpa only [e,d,Nat.mod_add_div] using (Nat.mod_add_div x M).symm

theorem same_large {M Q t x y : ℕ} (hw : 0<Q*M)
    (r : (x:ZMod M)=y) (d : x/M%(64*Q)=y/M%(64*Q))
    (lx : t≤4*x) (ly : t≤4*y)
    (a : y≤x → 2*x^2+2*y<2*y^2+2*x+16*(Q*M)*t)
    (b : x≤y → 2*y^2+2*x<2*x^2+2*y+16*(Q*M)*t) : x=y := by
  have e : x%M=y%M := (ZMod.natCast_eq_natCast_iff _ _ _).mp r
  have h : x ≡ y [MOD 64*(Q*M)] := by
    rw [show 64*(Q*M)=M*(64*Q) by ring]
    change x%(M*(64*Q))=y%(M*(64*Q))
    rw [Nat.mod_mul,Nat.mod_mul (x:=y),e,d]
  apply le_antisymm
  · apply h.le_of_lt_add
    by_contra! g
    have := distance hw ly g
    specialize a (by omega)
    omega
  apply h.symm.le_of_lt_add
  by_contra! g
  have := distance hw lx g
  specialize b (by omega)
  omega

variable {q M : ℕ} (B : Band q M)

theorem min_width : 2*(4*q*M) ≤ B.X.sqrt := by
  have h := Nat.mul_le_mul_left (4*q*M) (show 1≤B.k from B.kpos)
  rw [mul_one] at h
  exact (Nat.mul_le_mul_left _ h).trans B.lo

variable {j : ℤ} (hj : j.natAbs ≤ B.X.sqrt)

include hj in
theorem unshift (a : Records B j) : (value a.2.val:ℤ) = (a.1.val.2:ℤ)+j := by
  rw [a.2.property,shifted]
  have z := a.1.property.1
  have w : B.X.sqrt ≤ B.X := Nat.sqrt_le_self _
  omega

include hj in
theorem sized (ht : 8≤B.X.sqrt) (a : Records B j) : Box B.X.sqrt a.2.val := by
  have h := unshift B hj a
  obtain ⟨lo,hi,_⟩ := a.1.property
  apply in_box ht
  · have := Nat.sqrt_le' B.X
    omega
  have e : value a.2.val < B.X + 8*(4*q*M)*B.X.sqrt + B.X.sqrt := by omega
  have g := Nat.lt_succ_sqrt' B.X
  rw [Nat.succ_eq_add_one] at g
  nlinarith only [e,g,Nat.mul_le_mul_right B.X.sqrt (min_width B),
    Nat.mul_le_mul_left B.X.sqrt ht,ht]

include hj in
theorem nearby (a b : Records B j) :
    value a.2.val < value b.2.val+8*(4*q*M)*B.X.sqrt := by
  have h := unshift B hj a
  have g := unshift B hj b
  have u := a.1.property.2.1
  have l := b.1.property.1
  omega

end Peaks
