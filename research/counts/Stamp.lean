import Geometry

/-! The two small coordinates can vary freely. A residue with a fixed
number of possibilities suffices for the remaining coordinate. -/
namespace Peaks
open SunRatio

def stamp (Q M t : ℕ) (s : Triple ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if t≤4*s.1 then (0,s.2.1/M,s.2.2/M,s.1/M%(64*Q))
  else if t≤4*s.2.1 then (1,s.1/M,s.2.2/M,s.2.1/M%(64*Q))
  else (2,s.1/M,s.2.1/M,s.2.2/M%(64*Q))

variable {Q M t k : ℕ} {u v : Triple ℕ}

theorem stamp_bounds (hw : 0<Q*M) (hi : t≤4*(Q*M)*k) (h : Box t u) :
    let z := stamp Q M t u
    z.1<3 ∧ z.2.1<16*Q*k ∧ z.2.2.1<16*Q*k ∧ z.2.2.2<64*Q := by
  have m := Nat.pos_of_mul_pos_left hw
  have m' := Nat.pos_of_mul_pos_right hw
  have g {x : ℕ} (hx : x<4*t) : x/M<16*Q*k := by
    rw [Nat.div_lt_iff_lt_mul m,show 16*Q*k*M=4*(4*(Q*M)*k) by ring]
    exact hx.trans_le (Nat.mul_le_mul_left 4 hi)
  have d (x : ℕ) : x/M%(64*Q)<64*Q := Nat.mod_lt _ (by positivity)
  unfold stamp
  split_ifs
  · exact ⟨by simp,g h.y,g h.z,d _⟩
  · exact ⟨by simp,g h.x,g h.z,d _⟩
  exact ⟨by simp,g h.x,g h.y,d _⟩

theorem stamp_unique (hw : 0<Q*M) (a : Box t u) (b : Box t v)
    (c : cast3 M u=cast3 M v) (e : stamp Q M t u=stamp Q M t v)
    (f : value u<value v+8*(Q*M)*t) (g : value v<value u+8*(Q*M)*t) : u=v := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨l,m,n⟩ := v
  simp only [cast3,Prod.mk.injEq] at c
  obtain ⟨cx,cy,cz⟩ := c
  have ca := a.big
  have cb := b.big
  dsimp only at ca cb
  unfold stamp at e
  dsimp only at e
  have units : 16*(Q*M)*t=2*(8*(Q*M)*t) := by ring
  split_ifs at e <;> simp at e
  · have y0 := same_coordinate cy e.1
    have z0 := same_coordinate cz e.2.1
    subst m n
    have i := clear_value x y z
    have j := clear_value l y z
    have := same_large hw cx e.2.2 (show t≤4*x by assumption) (show t≤4*l by assumption)
      (by intro;omega) (by intro;omega)
    exact Prod.ext this rfl
  · have x0 := same_coordinate cx e.1
    have z0 := same_coordinate cz e.2.1
    subst l n
    have i := clear_value x y z
    have j := clear_value x m z
    have := same_large hw cy e.2.2 (show t≤4*y by assumption) (show t≤4*m by assumption)
      (by intro l;have := Nat.pow_le_pow_left l 2;omega)
      (by intro l;have := Nat.pow_le_pow_left l 2;omega)
    exact Prod.ext rfl (Prod.ext this rfl)
  have x0 := same_coordinate cx e.1
  have y0 := same_coordinate cy e.2.1
  subst l m
  have i := clear_value x y z
  have j := clear_value x y n
  have := same_large hw cz e.2.2 (show t≤4*z by omega) (show t≤4*n by omega)
    (by intro l;have := Nat.pow_le_pow_left l 2;omega)
    (by intro l;have := Nat.pow_le_pow_left l 2;omega)
  exact Prod.ext rfl (Prod.ext rfl this)

abbrev Token (Q k : ℕ) := Fin 3 × Fin (16*Q*k) × Fin (16*Q*k) × Fin (64*Q)

def compress (hw : 0<Q*M) (hi : t≤4*(Q*M)*k) (h : Box t u) : Token Q k :=
  let g := stamp_bounds hw hi h
  (⟨_,g.1⟩,⟨_,g.2.1⟩,⟨_,g.2.2.1⟩,⟨_,g.2.2.2⟩)

def expand (c : Token Q k) : ℕ × ℕ × ℕ × ℕ := (c.1,c.2.1,c.2.2.1,c.2.2.2)

end Peaks
