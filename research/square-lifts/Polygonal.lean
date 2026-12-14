import MapsSix
import MapsEight
import FormalConjectures.OEIS.«255916»

/-!
# Recovering the polygonal indices

The generalized heptagonal index is unrestricted. Both other indices
are nonnegative, including in the interpretation of the OEIS count.
-/

namespace Lifts

-- Adapted from @zipzagster's doubled polynomial identity in
-- reductions/OeisA255916.conjecture_2.R1.H1.R1.H2.R1.lean.
theorem twice (k y : ℕ) :
    2 * Nat.polygonalNumber k y = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_twice (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (twice k y)
  cases y with
  | zero => simp [Nat.polygonalNumber]
  | succ b => push_cast at h ⊢; simpa using h

theorem six {c : ℤ} (h : c%4=1) (l : c≤1) :
    ∃ t : ℕ, 8*(Nat.polygonalNumber 6 t:ℤ)+1=c^2 ∧ 1-4*(t:ℤ)=c := by
  let t := ((1-c)/4).toNat
  have e : 1-4*(t:ℤ)=c := by dsimp [t]; omega
  have f : (1-4*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 6 t
  norm_num at g
  linear_combination 4*g+f

theorem seven {a : ℤ} (h : a%10=3) :
    ∃ t : ℤ, 40*(Nat.generalizedPolygonalNumber 7 t:ℤ)+9=a^2 ∧ 3-10*t=a := by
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
  have r : 2*(Nat.generalizedPolygonalNumber 7 t:ℤ)=5*t^2-3*t := by
    change 2*((((5:ℤ)*t^2-3*t)/2).toNat:ℤ)=_
    rw [Int.toNat_of_nonneg (by omega),Int.mul_ediv_cancel' ev]
  linear_combination 20*r + sq


theorem other {b : ℤ} (h : b%10=3) (l : b≤3) :
    ∃ t : ℕ, 40*(Nat.polygonalNumber 7 t:ℤ)+9=b^2 ∧ 3-10*(t:ℤ)=b := by
  let t := ((3-b)/10).toNat
  have e : 3-10*(t:ℤ)=b := by dsimp [t]; omega
  have f : (3-10*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_,e⟩
  have g := cast_twice 7 t
  norm_num at g
  linear_combination 20*g+f


theorem octagon {c : ℤ} (h : c%3=1) (l : c≤1) :
    ∃ t : ℕ, 3*(Nat.polygonalNumber 8 t:ℤ)+1=c^2 := by
  let t := ((1-c)/3).toNat
  have e : 1-3*(t:ℤ)=c := by dsimp [t];omega
  have f : (1-3*(t:ℤ))^2=c^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 8 t
  norm_num at g
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination 3*g+2*f

theorem nonagon {b : ℤ} (h : b%14=5) (l : b≤5) :
    ∃ t : ℕ, 56*(Nat.polygonalNumber 9 t:ℤ)+25=b^2 := by
  let t := ((5-b)/14).toNat
  have e : 5-14*(t:ℤ)=b := by dsimp [t];omega
  have f : (5-14*(t:ℤ))^2=b^2 := by rw [e]
  refine ⟨t,?_⟩
  have g := cast_twice 9 t
  norm_num at g
  linear_combination 28*g+f

theorem Six.convert {n : ℕ} (h : Six.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 6 7 := by
  obtain ⟨v,p,c,b⟩ := h
  obtain ⟨x,y,norm,u,w,l⟩ : ∃ x y : ℤ, x^2+y^2+5*v.z^2=40*(n:ℤ)+23 ∧
      x%10=3 ∧ y%10=3 ∧ y≤3 := by
    rcases b with b|b
    · exact ⟨v.y,v.x,by rw [add_comm (v.y^2)];exact p.norm,p.second,p.first,b⟩
    · exact ⟨v.x,v.y,p.norm,p.first,p.second,b⟩
  obtain ⟨a,ha,_⟩ := seven u
  obtain ⟨d,hd,_⟩ := six p.last c
  obtain ⟨e,he,_⟩ := other w l
  exact ⟨a,d,e,by omega⟩

theorem xmod {x : ℤ} (h : x^2%10=9) : x%10=3 ∨ (-x)%10=3 := by
  suffices x%10=3 ∨ x%10=7 by omega
  have a := Int.modEq_iff_dvd.mp ((Int.mod_modEq x 10).pow 2)
  have b : 0≤x%10 := by omega
  have c : x%10<10 := by omega
  interval_cases x%10 <;> norm_num at a ⊢ <;> omega

theorem Eight.odd {n : ℕ} {v : V} (h : Eight.Target n v) :
    v.x%10=3 ∨ (-v.x)%10=3 := by
  obtain ⟨e,a,b⟩ := h
  unfold Eight.Q Eight.m at e
  have z := Int.modEq_iff_dvd.mp ((Int.mod_modEq v.y 2).pow 2)
  rw [show v.y%2=1 by omega] at z
  norm_num at z
  apply xmod
  omega

theorem Eight.convert {n : ℕ} (h : Eight.Goal n) :
    OeisA255916.IsSumOfGmPjPk 7 n 8 9 := by
  obtain ⟨v,t,b,c⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℤ, 40*(Nat.generalizedPolygonalNumber 7 k:ℤ)+9=v.x^2 := by
    rcases Eight.odd t with l|l
    · obtain ⟨k,d,_⟩ := seven l
      exact ⟨_,d⟩
    · obtain ⟨k,d,_⟩ := seven l
      rw [neg_sq] at d
      exact ⟨_,d⟩
  obtain ⟨x,hx⟩ := octagon t.2.2 c
  obtain ⟨y,hy⟩ := nonagon t.2.1 b
  have e := t.1
  unfold Eight.Q Eight.m at e
  exact ⟨k,x,y,by omega⟩

theorem positive {n : ℕ} (s : OeisA255916.IsSumOfGmPjPk 7 n 8 9) :
    0<OeisA255916.a n := by
  obtain ⟨z,x,y,he⟩ := s
  have hx : x<n+1 := by unfold Nat.polygonalNumber at he;omega
  have hy : y<n+1 := by unfold Nat.polygonalNumber at he;omega
  have hz : -(n:ℤ)≤z ∧ z≤n := by
    have v : 2*(n:ℤ)+1 ≥ 5*z^2-3*z := by
      have hx : Nat.generalizedPolygonalNumber 7 z ≤ n := by omega
      change (((5:ℤ)*z^2-3*z)/2).toNat ≤ n at hx
      omega
    have u : 0 ≤ z*(z-1) := by
      by_cases hg : z≤0
      · exact mul_nonneg_of_nonpos_of_nonpos hg (by omega)
      exact mul_nonneg (by omega) (by omega)
    have r := Int.le_self_sq (-z)
    rw [neg_sq] at r
    have := Int.le_self_sq z
    omega
  let i := (z+(n:ℤ)+1).toNat
  have hi : (i:ℤ)=z+n+1 := by unfold i;omega
  unfold OeisA255916.a
  dsimp only
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,Finset.mem_range.mpr hx,?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,Finset.mem_range.mpr hy,?_⟩
  rw [show (i:ℤ)-(n+1:ℤ)=z by omega,if_pos he]
  decide

end Lifts
