import Tree
import K

/-!
# A seed for the octagonal and nonagonal row after removing a square

Let m = 210 n + 211 = p² M. We can take p = 1. For M > 1 obtain
a primitive representation by K. Moving off the axis and preparing
at 3 gives one with 3 dividing the first coordinate. The change of
variables (x,y,z) = (3(r+s),r,t) then gives the integral form below.
-/

namespace Lifts.Eight

def m (n : ℕ) : ℤ := 210*n+211

def F (v : V) := 21*v.x^2+21*v.x*v.y+9*v.y^2+70*v.z^2

def Q (v : V) := 21*v.x^2+15*v.y^2+280*v.z^2

def Target (n : ℕ) (v : V) : Prop :=
  Q v=4*m n ∧ v.y%14=5 ∧ v.z%3=1

def Goal (n : ℕ) : Prop := ∃ v, Target n v ∧ v.y≤5 ∧ v.z≤1

structure Seed (n p : ℕ) (v : V) : Prop where
  norm : (p:ℤ)^2*F v=m n
  second : ((p:ℤ)*v.y)%7=5
  third : ((p:ℤ)*v.z)%3=1
  parity : v.x%2+v.y%2=1

theorem unscaled {a p n : ℕ} (h : p^2*a=210*n+211) (big : 1<a) : ∃ v, F v=a := by
  have o : Odd a := by
    rw [Nat.odd_iff]
    have e := congrArg (fun s : ℕ => s%2) h
    change (p^2*a)%2=(210*n+211)%2 at e
    rw [Nat.mul_mod] at e
    by_contra! w
    rw [show a%2=0 by omega] at e
    simp at e
    omega
  have mod35 : p^2*a ≡ 1 [MOD 35] := by rw [h]; unfold Nat.ModEq; omega
  have cop : a.Coprime 35 := by
    have t := (Nat.modEq_iff_dvd' (show 1 ≤ p^2*a by omega)).mp (show 1 ≡ p^2*a [MOD 35] from mod35.symm)
    exact Nat.coprime_of_dvd' (by
      intro d _ hda hd35
      have s : d ∣ p^2*a := dvd_mul_of_dvd_right hda _
      have w : d ∣ p^2*a-1 := hd35.trans t
      have dv := Nat.dvd_sub s w
      rw [show p^2*a-(p^2*a-1)=1 by omega] at dv
      exact dv)
  have sq : a ≡ (p*a)^2 [MOD 35] := by
    rw [show (p*a)^2=p^2*a*a by ring]
    simpa using (mod35.mul_right a).symm
  obtain ⟨x,y,z,e,r,s,t,u⟩ := Hep.seed o cop sq
  have hn : y≠0 ∨ z≠0 := by
    by_contra! l
    rw [l.1,l.2] at e u
    simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0)] at e u
    have g : x ∣ 1 := ⟨r,by rw [mul_comm,u]⟩
    have k := Nat.eq_one_of_dvd_one (show x.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr g)
    rcases Int.natAbs_eq_iff.mp k with rfl|rfl <;> norm_num at e <;> omega
  obtain ⟨a',b,c,e',_,good⟩ := Hep.prepare (x:=x) (y:=y) (z:=z) (m:=(a:ℤ)) e hn
  have ha : (a:ℤ)%3=1 := by
    have w := congrArg (fun i : ℕ => i%3) h
    change (p^2*a)%3=(210*n+211)%3 at w
    rw [Nat.mul_mod,Nat.pow_mod] at w
    have t : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases t with t|t|t <;> rw [t] at w <;> norm_num at w <;> omega
  have z := (Hep.modThree e' ha good).2
  change a'^2+a'*b+9*b^2+70*c^2=(a:ℤ) at e'
  rcases z with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk] at e'
    exact ⟨⟨b,k-b,c⟩,by simp only [F];linear_combination e'⟩
  · rw [show a'=3*k-b by omega] at e'
    exact ⟨⟨-b,k+b,c⟩,by simp only [F];linear_combination e'⟩

theorem choose_seed {p n : ℕ} {x y z : ℤ}
    (e : (p:ℤ)^2*(21*x^2+21*x*y+9*y^2+70*z^2)=m n)
    (b : ((p:ℤ)*y)%7=5) (c : ((p:ℤ)*z)%3=1) :
    ∃ t, Seed n p t := by
  have a : x%2=1 ∨ y%2=1 := by
    by_contra! w
    obtain ⟨u,hu⟩ : 2 ∣ x := by omega
    obtain ⟨v,hv⟩ : 2 ∣ y := by omega
    rw [hu,hv,m] at e
    have : 2 ∣ 210*(n:ℤ)+211 := ⟨(p:ℤ)^2*(42*u^2+42*u*v+18*v^2+35*z^2),
      by linear_combination -e⟩
    omega
  by_cases r : x%2+y%2=1
  · exact ⟨⟨x,y,z⟩,e,b,c,r⟩
  · exact ⟨⟨-x-y,y,z⟩,by simp only [F];linear_combination e,b,c,by dsimp;omega⟩

theorem initial {n p : ℕ} (div : p^2 ∣ 210*n+211) (lt : p^2<210*n+211) :
    ∃ t, Seed n p t := by
  obtain ⟨a,h⟩ := div
  have gt : 1<a := by
    by_contra! w
    have := Nat.mul_le_mul_left (p^2) w
    omega
  obtain ⟨t,eq⟩ := unscaled h.symm gt
  have e : (p:ℤ)^2*F t=m n := by rw [eq,m]; exact_mod_cast h.symm
  have z7 : ((p:ℤ)*t.y)%7=2 ∨ ((p:ℤ)*t.y)%7=5 := by
    have d : 7 ∣ ((p:ℤ)*t.y)^2-4 := by
      refine ⟨-12*(p:ℤ)^2*t.x^2-12*(p:ℤ)^2*t.x*t.y-
        5*(p:ℤ)^2*t.y^2-40*(p:ℤ)^2*t.z^2+120*n+120,?_⟩
      unfold m F at e
      linear_combination 4*e
    have w := (Int.mod_modEq ((p:ℤ)*t.y) 7).pow 2
    have w' := Int.modEq_iff_dvd.mp w
    set u := ((p:ℤ)*t.y)%7
    have ru : 0≤u ∧ u<7 := by unfold u; omega
    obtain ⟨lo,hi⟩ := ru
    interval_cases u <;> norm_num at w' ⊢ <;> omega
  have z3 : ((p:ℤ)*t.z)%3=1 ∨ ((p:ℤ)*t.z)%3=2 := by
    have d : 3 ∣ ((p:ℤ)*t.z)^2-1 := by
      refine ⟨-7*(p:ℤ)^2*t.x^2-7*(p:ℤ)^2*t.x*t.y-
        3*(p:ℤ)^2*t.y^2-23*(p:ℤ)^2*t.z^2+70*n+70,?_⟩
      unfold m F at e
      linear_combination e
    have w := Int.modEq_iff_dvd.mp ((Int.mod_modEq ((p:ℤ)*t.z) 3).pow 2)
    set u := ((p:ℤ)*t.z)%3
    have ru : 0≤u ∧ u<3 := by unfold u; omega
    obtain ⟨lo,hi⟩ := ru
    interval_cases u <;> norm_num at w ⊢ ; omega
  unfold F at e
  rcases z7 with b|b <;> rcases z3 with c|c
  · exact choose_seed (x:= -t.x) (y:= -t.y) (z:=t.z) (by linear_combination e)
      (by rw [mul_neg];omega) c
  · exact choose_seed (x:= -t.x) (y:= -t.y) (z:= -t.z) (by linear_combination e)
      (by rw [mul_neg];omega) (by rw [mul_neg];omega)
  · exact choose_seed e b c
  · exact choose_seed (x:=t.x) (y:=t.y) (z:= -t.z) (by linear_combination e)
      b (by rw [mul_neg];omega)

end Lifts.Eight
