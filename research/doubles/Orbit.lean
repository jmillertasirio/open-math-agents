import Standard

/-!
# Finite orbits under a rational rotation

The recurrence argument is adapted from research/sporadic/Signs.lean.
Primitivity removes all but two possible fixed points. If their
norm has the right residue, provide another vector of that norm
with all the right signs.
-/

namespace Coupled

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem divide_step (D C b : ℤ) (inv : (b*C-1)%D=0)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → D^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : D^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : D^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (dvd_refl D) f
    have r : D^(k+1) ∣ (b*C-1)*(a (i+2)-a (i+1)) := by
      rw [pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr inv) e₂
    have m := dvd_sub (dvd_mul_of_dvd_right l b) r
    rw [show b*(C*(a (i+2)-a (i+1))) - (b*C-1)*(a (i+2)-a (i+1)) =
      a (i+2)-a (i+1) by ring] at m
    exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 40*n+23 ∧ x.y.natAbs ≤ 40*n+23 ∧ x.z.natAbs ≤ 40*n+23 := by
  have bound {t : ℤ} (e : t^2 ≤ 40*(n : ℤ)+23) : t.natAbs ≤ 40*n+23 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn : Q x = 40*(n:ℤ)+23 := h.norm
  rw [Qeq] at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by linarith),bound (by linarith),bound (by linarith)⟩

def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (size : 2 ≤ D) {u : ℤ} (inv : (u*C-1)%D=0)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 40*n+23
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C u inv (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
      ((show m < 2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) m))
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

/-
## Fixed lines

For the numerator P and denominator h, check that J = P - hI + x rᵀ
is invertible and fixes x. Every fixed point t of P/h then satisfies
Jt = (rᵀt)x, hence t = (rᵀt)x. This supplies the integral multiple
needed to use primitivity.
-/

def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl

theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (p : Point n t) (e : t = x.scale k) :
    Q x = 40*(n : ℤ)+23 := by
  subst t
  have d := p.prim k (dvd_mul_left _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
  have k1 := Nat.eq_one_of_dvd_one (show k.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr d)
  have hn := p.norm
  unfold m at hn
  rcases Int.natAbs_eq_iff.mp k1 with rfl|rfl <;> simpa [V.scale,Q,pair] using hn

def represents (x y b : V) : Bool :=
  decide (Q x % 40 ≠ 23) ||
    (decide (Q y = Q x) && decide (b.dot y = 1) &&
     decide (y.x % 10 = 3) && decide (y.y % 10 = 3) && decide (y.z % 4 = 1) &&
     decide (y.y ≤ 3) && decide (y.z ≤ 1))

theorem represents_false {n : ℕ} {x y b : V} (bad : Failure n) (e : represents x y b = true)
    (q : Q x = 40*(n : ℤ)+23) : False := by
  simp only [represents,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with no|⟨⟨⟨⟨⟨⟨r,z⟩,u⟩,v⟩,w⟩,j⟩,k⟩
  · exact no (by omega)
  · have prim : Indep y := by
      intro m g h i
      rw [← z]; exact dot_of_dvd b g h i
    have f := bad y ⟨r.trans q,prim,u,v,w⟩
    omega

structure Axis where
  u : ℤ
  D : ℤ
  C : ℤ
  x : V
  r : V
  y : V
  b : V

def axisTest (P : M) (h : ℤ) (a : Axis) : Bool :=
  let J := adjust P h a.x a.r
  decide (h ≠ 0) && decide (2 ≤ a.D) && decide ((a.u*a.C-1)%a.D=0) &&
  decide (oscillates P h a.D a.C) && decide (J.det ≠ 0) &&
  decide (J.ev a.x = a.x) && represents a.x a.y a.b

theorem no_cycle {n : ℕ} {P : M} {h : ℤ} {a : Axis} {S : V → Prop}
    (bad : Failure n) (check : axisTest P h a = true)
    (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) : False := by
  simp only [axisTest,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with ⟨⟨⟨⟨⟨⟨nz,size⟩,inv⟩,osc⟩,det⟩,fix⟩,good⟩
  obtain ⟨t,pt,e⟩ := fixed_point nz osc size inv points next x start
  have eq : t = a.x.scale (a.r.dot t) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed P h a.x a.r e
  exact represents_false bad good (same_norm pt eq)

end Coupled
