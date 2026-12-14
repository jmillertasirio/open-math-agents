import AllSigns

/-!
# Strengthening each of the four sign steps

The compact version is the reduction sent upstream. We prove that
restricting its four sign hypotheses by the larger square tables gives
four equivalent problems, separately. No upper bound on the cofactor
occurs in these equivalences.
-/

namespace FourRows

/-- Pentagonal and hexagonal signs at a primitive odd point. -/
def Sign1 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, 2≤d → d≤1000 → ¬d^2 ∣ 120*n+47) →
    ∀ x y z : ℤ, 3*x^2+5*y^2+15*z^2=120*(n:ℤ)+47 →
      x%4=y%4 → y%6=1 → z%4=1 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, 3*u^2+5*v^2+15*w^2=120*(n:ℤ)+47 ∧
      u%2=1 ∧ v%6=1 ∧ w%4=1 ∧ v≤1 ∧ w≤1

/-- Pentagonal and nonagonal signs at a primitive odd point. -/
def Sign2 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, 2≤d → d≤1000 → ¬d^2 ∣ 840*n+599) →
    ∀ x y z : ℤ, 21*x^2+35*y^2+15*z^2=840*(n:ℤ)+599 →
      x%4=y%4 → y%6=1 → z%14=5 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, 21*u^2+35*v^2+15*w^2=840*(n:ℤ)+599 ∧
      u%2=1 ∧ v%6=1 ∧ w%14=5 ∧ v≤1 ∧ w≤5

/-- Hexagonal and heptagonal signs. The first two coordinates
can be interchanged. -/
def Sign3 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, d=11 ∨ 17≤d → d≤1000 → ¬d^2 ∣ 40*n+23) →
    ∀ x y z : ℤ, x^2+y^2+5*z^2=40*(n:ℤ)+23 →
      x%10=3 → y%10=3 → z%4=1 →
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) →
    ∃ u v w : ℤ, u^2+v^2+5*w^2=40*(n:ℤ)+23 ∧
      u%10=3 ∧ v%10=3 ∧ w%4=1 ∧ w≤1 ∧ (u≤3 ∨ v≤3)

/-- Move from the oriented form with a cross term to an oriented
diagonal point with both inequalities. -/
def Sign4 : Prop := ∀ n : ℕ, 1000000000<n →
    (∀ d : ℕ, 29≤d → d≤1000 → ¬d^2 ∣ 210*n+211) →
    ∀ x y z : ℤ, 21*x^2+21*x*y+9*y^2+70*z^2=210*(n:ℤ)+211 →
      y%7=5 → z%3=1 → x%2+y%2=1 →
    ∃ u v w : ℤ, 21*u^2+15*v^2+280*w^2=840*(n:ℤ)+844 ∧
      v%14=5 ∧ w%3=1 ∧ v≤5 ∧ w≤1

open OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1 (H1 H2 H3 H4)

theorem one : Sign1 ↔ H1 := by
  constructor
  · intro h n hn _ x y z e a b c d
    by_cases m : ∃ q : ℕ, 2≤q ∧ q≤1000 ∧ q^2 ∣ 120*n+47
    · obtain ⟨q,l,u,t⟩ := m
      obtain ⟨v,p,g,k⟩ := Lifts.Pent.lifts (n:=n) Lifts.Pent.Sixth.tests
        Lifts.Pent.coverage6 l u t
      refine ⟨v.x,v.y,v.z,?_,p.odd,p.mid,p.last,g,k⟩
      simpa [Lifts.Pent.N,Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s] using p.norm
    push Not at m
    exact h n hn m x y z e a b c d
  · intro h n hn sq
    exact h n hn (fun q hq => sq q (by omega) (by omega))

theorem two : Sign2 ↔ H2 := by
  constructor
  · intro h n hn _ x y z e a b c d
    by_cases m : ∃ q : ℕ, 2≤q ∧ q≤1000 ∧ q^2 ∣ 840*n+599
    · obtain ⟨q,l,u,t⟩ := m
      obtain ⟨v,p,g,k⟩ := Lifts.Pent.lifts (n:=n) Lifts.Pent.Ninth.tests
        Lifts.Pent.coverage9 l u t
      refine ⟨v.x,v.y,v.z,?_,p.odd,p.mid,p.last,g,k⟩
      simpa [Lifts.Pent.N,Lifts.Pent.Q,Lifts.Pent.r,Lifts.Pent.s] using p.norm
    push Not at m
    exact h n hn m x y z e a b c d
  · intro h n hn sq
    exact h n hn (fun q hq => sq q (by omega) (by omega))

theorem three : Sign3 ↔ H3 := by
  constructor
  · intro h n hn _ x y z e a b c d
    by_cases m : ∃ q : ℕ, (q=11 ∨ 17≤q) ∧ q≤1000 ∧ q^2 ∣ 40*n+23
    · obtain ⟨q,l,u,t⟩ := m
      obtain ⟨v,p,g,k⟩ := Lifts.Six.criterion Lifts.Six.tests Lifts.Six.coverage l u t
      exact ⟨v.x,v.y,v.z,p.norm,p.first,p.second,p.last,g,k⟩
    push Not at m
    exact h n hn m x y z e a b c d
  · intro h n hn sq
    exact h n hn (fun q hq => sq q (by omega) (by omega))

theorem four : Sign4 ↔ H4 := by
  constructor
  · intro h n hn _ x y z e a b c
    by_cases m : ∃ q : ℕ, 29≤q ∧ q≤1000 ∧ q^2 ∣ 210*n+211
    · obtain ⟨q,l,u,t⟩ := m
      obtain ⟨v,⟨f,i,j⟩,g,k⟩ := Lifts.Eight.criterion Lifts.Eight.tests Lifts.Eight.coverage l u t
      refine ⟨v.x,v.y,v.z,?_,i,j,g,k⟩
      unfold Lifts.Eight.Q Lifts.Eight.m at f
      omega
    push Not at m
    exact h n hn m x y z e a b c
  · intro h n hn sq
    exact h n hn (fun q hq => sq q (by omega) (by omega))

theorem main (a : Sign1) (b : Sign2) (c : Sign3) (d : Sign4) :
    OMA.R_OeisA255916_conjecture_2_R1_H1_R1.H3 :=
  OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H3_R1.main
    (one.mp a) (two.mp b) (three.mp c) (four.mp d)

end FourRows
