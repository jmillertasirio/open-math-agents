import Lattice

/-!
# Three binary sublattices of the parity problem

Each root of -70, -105 or -210 modulo an eligible number suffices.
Their product is -35 times a square. Reciprocity always supplies
one of the three roots at a prime.

The binary reduction here strengthens the one used in the
decagonal case. We retain the discriminant of the reduced form.
-/

namespace Oct.Shift.Binary

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal
open scoped NumberTheorySymbols
open ZMod

def Choice (g : ℤ) : Prop := g=70 ∨ g=105 ∨ g=210

theorem diagonal {d : ℕ} (h : Eligible d) {g a b : ℤ} (hg : Choice g)
    (e : (d:ℤ)=a^2+g*b^2) : Equation d := by
  by_cases hb : b=0
  · exact Lattice.square_case h a (by simpa [hb] using e.symm)
  obtain ⟨t,ht⟩ : ∃ t : ℤ, g=70+35*t^2 := by
    rcases hg with rfl|rfl|rfl
    · exact ⟨0,by decide⟩
    · exact ⟨1,by decide⟩
    · exact ⟨2,by decide⟩
  have p : (a-t*b)^2+(a-t*b)*(2*(t*b))+9*(2*(t*b))^2+70*b^2=d := by
    rw [e,ht]
    ring
  by_contra f
  have u := (residues h.2.choose_spec).1.units.1
  have o := (orient (x:=a-t*b) (y:=2*(t*b)) (z:=b) p (by omega) (by omega) f (Or.inr hb)).1
  omega

private def Models (m d a b c : ℤ) : Prop :=
  ∀ x y : ℤ, ∃ u v : ℤ, m*(a*x^2 + 2*b*x*y + c*y^2) = u^2+d*v^2

theorem reduce_binary {m d a b c : ℤ} (hd : 0<d) (ha : 0<a)
    (e : b^2+d=a*c) (f : Models m d a b c) :
    ∃ k u v : ℤ, 0<k ∧ 3*k^2≤4*d ∧ m*k=u^2+d*v^2 ∧ ∃ r : ℤ, k ∣ r^2+d := by
  generalize hr : a.toNat=r
  induction r using Nat.strong_induction_on generalizing a b c with
  | h r ih =>
    by_cases hc : 3*a^2≤4*d
    · obtain ⟨u,v,h⟩ := f 1 0
      exact ⟨a,u,v,ha,hc,by simpa using h,b,c,e⟩
    let t := (b+a/2)/a
    let z := b-a*t
    let w := a*t^2-2*b*t+c
    have h : z^2+d=a*w := by unfold z w;linear_combination e
    have hw : 0<w := pos_of_mul_pos_right (h ▸ (by positivity : 0<z^2+d)) ha.le
    have hz : -a≤2*z ∧ 2*z≤a := by
      have eu := Int.emod_add_mul_ediv (b+a/2) a
      have low := Int.emod_nonneg (b+a/2) ha.ne'
      have high := Int.emod_lt_of_pos (b+a/2) ha
      unfold z t;omega
    have lt : w<a := by
      by_contra! hn
      nlinarith only [hc,h,mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤a+2*z by omega),
        mul_le_mul_of_nonneg_left hn ha.le]
    refine ih w.toNat (by omega) hw (by rw [mul_comm w];exact h) ?_ rfl
    intro x y
    obtain ⟨u,v,hv⟩ := f (y-t*x) x
    exact ⟨u,v,by unfold w z;linear_combination hv⟩


theorem factor_square {d s : ℕ} {k g u v : ℤ} (t : s^2*d ≡ 1 [MOD 210])
    (e : (d:ℤ)*k=u^2+g*v^2) {p : ℤ} (hp : p∣210) (hg : p∣g) :
    ((s:ℤ)*u)^2 ≡ k [ZMOD p] := by
  have h : (s:ℤ)^2*d ≡ 1 [ZMOD 210] := by exact_mod_cast t
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp (h.of_dvd hp)
  obtain ⟨b,hb⟩ := hg
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k*a+s^2*b*v^2,?_⟩
  linear_combination k*ha + (s:ℤ)^2*e + (s:ℤ)^2*v^2*hb

theorem squares3 (u : ℤ) : u^2%3=0 ∨ u^2%3=1 := by
  rw [sq,Int.mul_emod]
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega)
    with h|h|h <;> rw [h] <;> decide

theorem squares4 (u : ℤ) : u^2%4=0 ∨ u^2%4=1 := by
  rw [sq,Int.mul_emod]
  rcases (show u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 by omega)
    with h|h|h|h <;> rw [h] <;> decide

theorem squares5 (u : ℤ) : u^2%5=0 ∨ u^2%5=1 ∨ u^2%5=4 := by
  rw [sq,Int.mul_emod]
  rcases (show u%5=0 ∨ u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 by omega)
    with h|h|h|h|h <;> rw [h] <;> decide

theorem squares7 (u : ℤ) : u^2%7=0 ∨ u^2%7=1 ∨ u^2%7=2 ∨ u^2%7=4 := by
  rw [sq,Int.mul_emod]
  rcases (show u%7=0 ∨ u%7=1 ∨ u%7=2 ∨ u%7=3 ∨ u%7=4 ∨ u%7=5 ∨ u%7=6 by omega)
    with h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem squares9 (u : ℤ) : u^2%9=0 ∨ u^2%9=1 ∨ u^2%9=4 ∨ u^2%9=7 := by
  rw [sq,Int.mul_emod]
  rcases (show u%9=0 ∨ u%9=1 ∨ u%9=2 ∨ u%9=3 ∨ u%9=4 ∨ u%9=5 ∨ u%9=6 ∨ u%9=7 ∨ u%9=8 by omega)
    with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem small_factor {d : ℕ} (h : Eligible d) {k g u v r : ℤ} (hg : Choice g)
    (hk : 0<k) (l : 3*k^2≤4*g) (e : (d:ℤ)*k=u^2+g*v^2) (a : k∣r^2+g) : k=1 := by
  have z := (residues h.2.choose_spec).1.units.1
  obtain ⟨s,t⟩ := h.2
  unfold Choice at hg
  have k4 : ¬4∣k := by
    intro b
    have := b.trans a
    have := squares4 r
    omega
  have k9 : ¬9∣k := by
    intro b
    have := b.trans a
    have := squares9 r
    omega
  have k5 := squares5 ((s:ℤ)*u)
  rw [(factor_square t e (by decide : (5:ℤ)∣210) (by omega)).eq] at k5
  have k7 := squares7 ((s:ℤ)*u)
  rw [(factor_square t e (by decide : (7:ℤ)∣210) (by omega)).eq] at k7
  have bound : k≤16 := by
    by_contra! b
    nlinarith only [b,l,show g≤210 by omega]
  have k3 : k≤9 ∨ k%3=0 ∨ k%3=1 := by
    by_cases b : g=70
    · left
      by_contra! c
      nlinarith only [b,l,c]
    have m := squares3 ((s:ℤ)*u)
    rw [(factor_square t e (by decide : (3:ℤ)∣210) (by omega)).eq] at m
    exact Or.inr m
  have q : k=1 ∨ k=15 := by
    clear * - k3 k4 k9 k5 k7 bound hk
    interval_cases k <;> omega
  rcases q with q|rfl
  · exact q
  have val : g=210 := by norm_num at l;omega
  rw [val] at e
  have m := squares9 u
  have n := squares3 v
  omega

theorem character {d : ℕ} (h : Eligible d) : J(-35 | d)=1 := by
  obtain ⟨_,s,t⟩ := h
  have z := (residues t).1.units.1
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hc : (s*d).Coprime 210 := Nat.coprime_of_mul_modEq_one s (by
    rw [show s*d*s=s^2*d by ring];exact t)
  have hc' : ((s*d:ℕ):ℤ).gcd (35:ℕ)=1 := by
    exact (hc.of_dvd_right (by decide : 35∣210)).gcd_eq_one
  have hj : J((d:ℤ) | 35)=1 := by
    rw [← jacobiSym.sq_one' hc']
    apply jacobiSym.mod_left'
    exact_mod_cast (residues t).2.2
  rw [show (-35:ℤ) = -((35:ℕ):ℤ) by decide,jacobiSym.neg _ ho]
  rcases (show d%4=1 ∨ d%4=3 by omega) with r|r
  · rw [χ₄_nat_one_mod_four r,one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) r,hj]
  · rw [χ₄_nat_three_mod_four r,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) r,hj]
    decide

theorem one_character {d : ℕ} (h : Eligible d) :
    J(-70 | d)=1 ∨ J(-105 | d)=1 ∨ J(-210 | d)=1 := by
  have co : d.Coprime 210 := by
    obtain ⟨s,hs⟩ := h.2
    exact Nat.coprime_of_mul_modEq_one (s^2) (by rw [mul_comm];exact hs)
  have hc : (210:ℤ).gcd (d:ℤ)=1 := by
    exact co.symm.gcd_eq_one
  have hp : J(-70 | d)*J(-105 | d)*J(-210 | d)=1 := by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left,
      show (-70:ℤ)*(-105)*(-210)=-35*210^2 by decide,jacobiSym.mul_left,
      character h,jacobiSym.sq_one' hc,one_mul]
  by_contra! f
  rcases (jacobiSym.trichotomy (-70) d) with h1|h1|h1 <;> first
    | exact f.1 h1
    | rw [h1] at hp; simp at hp
  rcases (jacobiSym.trichotomy (-105) d) with h2|h2|h2 <;> first
    | exact f.2.1 h2
    | rw [h2] at hp; simp at hp
  exact f.2.2 hp

def Rooted (d : ℕ) : Prop :=
  ∃ g : ℤ, Choice g ∧ ∃ b : ℤ, (d:ℤ) ∣ b^2+g

theorem from_root {d : ℕ} (h : Eligible d) (r : Rooted d) : Equation d := by
  obtain ⟨g,hg,b,c,he⟩ := r
  have hd := (residues h.2.choose_spec).1.units.1
  have hp : 0<g := by unfold Choice at hg;omega
  have f : Models d g d b c := by
    intro x y
    exact ⟨d*x+b*y,y,by linear_combination -y^2*he⟩
  obtain ⟨k,u,v,hk,l,e,r,hr⟩ := reduce_binary hp (by omega) he f
  rw [small_factor h hg hk l e hr,mul_one] at e
  exact diagonal h hg e

theorem prime_root {d : ℕ} (h : Eligible d) (p : d.Prime) : Rooted d := by
  rcases one_character h with c|c|c
  · exact ⟨70,Or.inl rfl,sqrt_of_jac 70 d p c⟩
  · exact ⟨105,Or.inr (Or.inl rfl),sqrt_of_jac 105 d p c⟩
  · exact ⟨210,Or.inr (Or.inr rfl),sqrt_of_jac 210 d p c⟩

theorem prime {d : ℕ} (h : Eligible d) (p : d.Prime) : Equation d :=
  from_root h (prime_root h p)

end Oct.Shift.Binary
