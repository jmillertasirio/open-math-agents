import Squarefree
import Vector

/-! The equation and the earlier eleven-prime result. -/

namespace Oct.Shift

open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1
open OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal

def Equation (d : ℕ) : Prop :=
  ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=4*d ∧ u%2=1

def Eligible (d : ℕ) : Prop :=
  d≠1 ∧ ∃ k : ℕ, k^2*d ≡ 1 [MOD 210]

theorem small {d : ℕ} (h : Eligible d) (l : d≤210000000000) : Equation d := by
  obtain ⟨a,k,b⟩ := h
  exact early (residues b).1 a l

def Old : List ℕ := [13,17,19,23,29,37,47,83,101,107,109]

def Root (p d : ℕ) := ∃ b : ZMod p, b≠0 ∧ b^2 = -2*(d:ℤ)

theorem oldPrime {p d : ℕ} (hp : p ∈ Old) (hd : Eligible d)
    (hit : Root p d) : Equation d := by
  obtain ⟨a,k,b⟩ := hd
  obtain ⟨cl,cop,sq⟩ := residues b
  obtain ⟨u,v,w⟩ := cl.units
  obtain ⟨x,y,z,e,hn⟩ := nonaxis a (Nat.odd_iff.mpr (by omega)) cop sq
  exact singlePrime hp u v w e hn hit

theorem hit_of_root {p d : ℕ} (hp : p.Prime) (h : Root p d) : Hit p d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,u,v⟩ := h
  constructor
  · intro e
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (m d) p).mpr e
    unfold m at z
    rw [z,mul_zero] at v
    exact pow_ne_zero 2 u v
  · refine ⟨b.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    unfold m
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at v
    linear_combination v

theorem root_of_hit {p d : ℕ} (hp : p.Prime) (odd : p%2=1)
    (h : Hit p d) : Root p d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hb⟩ := h
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  push_cast at e
  refine ⟨b,?_,?_⟩
  · intro z
    rw [z,zero_pow (by decide : 2≠0),zero_add] at e
    have n : (2:ZMod p)≠0 := by
      have g : ¬ p∣2 := by
        intro t
        have l := Nat.le_of_dvd (by decide : 0<2) t
        have := hp.two_le
        omega
      simpa using (show ((2:ℕ):ZMod p)≠0 from mt (ZMod.natCast_eq_zero_iff _ _).mp g)
    exact a ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp e).resolve_left n))
  · unfold m at e
    push_cast at e ⊢
    linear_combination e

end Oct.Shift
