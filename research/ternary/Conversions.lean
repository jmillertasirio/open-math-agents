import Band513
import Band510

/-! Convert the finite results to the count in A253187 and to the diagonal equation. -/

namespace PolygonCheck

theorem twice {m : ℕ} (h : 4 ≤ m) (x : ℤ) :
    2*(Nat.generalizedPolygonalNumber m x : ℤ)=
    ((m:ℤ)-2)*x^2-((m:ℤ)-4)*x := by
  let f := ((m:ℤ)-2)*x^2-((m:ℤ)-4)*x
  have h₁ : x≤x^2 := by
    rcases (show x≤0 ∨ 1≤x by omega) with hh|hh <;> nlinarith [sq_nonneg x]
  have h₀ : 0≤f := by
    unfold f
    nlinarith [mul_nonneg (show 0≤(m:ℤ)-4 by omega) (sub_nonneg.mpr h₁),sq_nonneg x]
  have hd : 2 ∣ f := by
    rw [show f=((m:ℤ)-2)*(x*(x-1))+2*x by unfold f;ring]
    exact dvd_add (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self x)) _)
      (dvd_mul_right _ _)
  rw [Nat.generalizedPolygonalNumber,if_pos (by omega : 3 ≤ m)]
  change 2*((f/2).toNat:ℤ)=f
  rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' hd]

theorem first (x : ℕ) : 2*(Nat.polygonalNumber 5 x:ℤ)=3*(x:ℤ)^2-x := by
  have hd : 2 ∣ 3*x*(x-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self x)) _
  have hw := congrArg (fun a : ℕ => (a:ℤ)) (Nat.mul_div_cancel' hd)
  cases x with
  | zero => norm_num [Nat.polygonalNumber]
  | succ n =>
    rw [Nat.polygonalNumber]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      show 5-2=(3:ℕ) by decide] at hw ⊢
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hw
    linear_combination hw

theorem finiteDiagonal (n : ℕ) (hn : n≤1000000000) :
    ∃ x y z : ℤ, 11*(x^2+y^2)+3*z^2=264*(n:ℤ)+265 := by
  obtain ⟨x,y,z,he⟩ := pair513 n hn
  have hy := twice (m:=5) (by decide) (-(y:ℤ))
  have hz := twice (m:=13) (by decide) z
  rw [←he]
  push_cast
  exact ⟨6*x-1,6*y+1,22*z-9,by linear_combination -132*(first x) - 132*hy - 132*hz⟩

theorem decagonal (z : ℤ) : OeisA253187.countGeneralizedDecagonalIndex
    (Nat.generalizedPolygonalNumber 10 z)=1 := by
  have hx := twice (m:=10) (by decide) z
  have h : (8*z-3).natAbs^2=16*Nat.generalizedPolygonalNumber 10 z+9 := by
    have h' : ((8*z-3).natAbs:ℤ)^2=16*(Nat.generalizedPolygonalNumber 10 z:ℤ)+9 := by
      rw [Int.natCast_natAbs,sq_abs]
      linear_combination -8*hx
    exact_mod_cast h'
  unfold OeisA253187.countGeneralizedDecagonalIndex
  rw [←h,Nat.sqrt_eq',←sq,if_pos rfl]

theorem countPositive (n : ℕ) (hn : n≤1000000000) : 0 < OeisA253187.a n := by
  obtain ⟨x,y,z,he⟩ := pair510 n hn
  have hx : x≤Nat.polygonalNumber 5 x := Nat.le_add_left _ _
  have hy : y≤Nat.generalizedPolygonalNumber 5 (-(y:ℤ)) := by
    have h := twice (m:=5) (by decide) (-(y:ℤ))
    have : (y:ℤ)≤(Nat.generalizedPolygonalNumber 5 (-(y:ℤ)):ℤ) := by
      have ht : (y:ℤ)≤(y:ℤ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ)≠0) y
      norm_num only [Nat.cast_ofNat] at h
      nlinarith [sq_nonneg (y:ℤ)]
    exact_mod_cast this
  unfold OeisA253187.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,Finset.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [if_pos (by omega),show n-(Nat.polygonalNumber 5 x+
      Nat.generalizedPolygonalNumber 5 (-(y:ℤ)))=Nat.generalizedPolygonalNumber 10 z by omega,decagonal]
  decide

end PolygonCheck
