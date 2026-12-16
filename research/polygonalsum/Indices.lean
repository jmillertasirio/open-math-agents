import OMAReductions.R_oeis_a373421_R1_H2_R2
import Mathlib

namespace PentagonalTail
open OMA.S_oeis_a373421
open OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

/-- K is the first index whose pentagonal number reaches n. -/
def Boundary (n K : ℕ) : Prop :=
  0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n

/-- The offset X yields the target residue at every smooth modulus needed below. -/
def Supply (n K X : ℕ) : Prop :=
  ∀ a b : ℕ, 2^a * 3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2^a * 3^b]

-- The elementary pentagonal identity is from @William7743 in the parent reduction.
theorem twice_add (x : ℕ) : 2*polygonal x+x=3*x*x := by
  by_cases hx : x=0
  · subst x; decide
  unfold polygonal
  have A : (x*(3*x-1))%2=0 := by
    rw [Nat.mul_mod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · simp [h]
    · have B : (3*x-1)%2=0 := by omega
      simp [B]
  have B := Nat.mod_add_div (x*(3*x-1)) 2
  rw [A,zero_add] at B
  rw [B]
  have C : 3*x-1+1=3*x := by omega
  nlinarith only [congrArg (fun y : ℕ => x*y) C]


theorem boundary_exists (n : ℕ) (hn : 0 < n) : ∃ K, Boundary n K := by
  have hr : ∃ k, n ≤ polygonal k := by
    have h := twice_add n
    have hnn : n ≤ n*n := Nat.le_mul_of_pos_right n hn
    exact ⟨n, by nlinarith only [h, hnn]⟩
  refine ⟨Nat.find hr, ?_, Nat.find_spec hr, fun k hk => Nat.lt_of_not_ge (Nat.find_min hr hk)⟩
  have h := Nat.find_spec hr
  by_contra! he
  rw [show Nat.find hr = 0 by omega] at h
  change n ≤ 0 at h
  omega

theorem pentagonal_monotone : Monotone polygonal := by
  intro a b h
  unfold polygonal
  exact Nat.div_le_div_right (Nat.mul_le_mul h
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))

theorem twice_congr {x y m : ℕ}
    (h : x ≡ y [MOD m] ∨ 3*(x+y) ≡ 1 [MOD m]) :
    2*polygonal x ≡ 2*polygonal y [MOD m] := by
  have hx := congrArg (fun z : ℕ => (z : ZMod m)) (twice_add x)
  have hy := congrArg (fun z : ℕ => (z : ZMod m)) (twice_add y)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast at hx hy ⊢
  rcases h with h | h
  · have hz := (ZMod.natCast_eq_natCast_iff ..).mpr h
    rw [hz] at hx
    exact add_right_cancel (hx.trans hy.symm)
  · have hz := (ZMod.natCast_eq_natCast_iff ..).mpr h
    push_cast at hz
    linear_combination hx - hy + ((x : ZMod m) - y) * hz

theorem poly_mod {x y m : ℕ} (h : x ≡ y [MOD 2*m]) :
    polygonal x ≡ polygonal y [MOD m] :=
  Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) (twice_congr (Or.inl h))

/-- The companion root has the other parity and agrees at the full ternary modulus. -/
theorem companion (x A B : ℕ) :
    ∃ y : ℕ, polygonal y ≡ polygonal x [MOD 2^A*3^B] ∧
      y ≡ x [MOD 3^B] ∧ y%2 ≠ x%2 := by
  let q := 2*2^A
  have hq : 0 < q := by dsimp [q]; positivity
  have hcop : q.Coprime (3^B) := by
    rw [show q=2^(A+1) by rw [pow_succ']]
    exact Nat.Coprime.pow _ _ (by decide)
  have hi : Nat.Coprime 3 q := by
    rw [show q=2^(A+1) by rw [pow_succ']]
    exact Nat.Coprime.pow_right _ (by decide)
  obtain ⟨z,hz,h₁⟩ := Nat.chineseRemainder hi 0 1
  have hd : 3 ∣ z := Nat.dvd_of_mod_eq_zero hz
  obtain ⟨t,rfl⟩ := hd
  have hx : x ≤ t+x*q := (Nat.le_mul_of_pos_right x hq).trans (Nat.le_add_left _ _)
  obtain ⟨y,hy,hs⟩ := Nat.chineseRemainder hcop (t+x*q-x) x
  have hadd : y+x ≡ t [MOD q] := by
    have h := hy.add_right x
    rw [Nat.sub_add_cancel hx] at h
    exact h.trans (show t+x*q ≡ t [MOD q] from Nat.add_mul_mod_self_right _ _ _)
  have ht : 3*(y+x) ≡ 1 [MOD q] := (hadd.mul_left 3).trans h₁
  refine ⟨y,?_,hs,?_⟩
  · apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
    rw [← Nat.mul_assoc]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨twice_congr (Or.inr ht),twice_congr (Or.inl hs)⟩
  · have hv : 3*(y+x) ≡ 1 [MOD 2] := ht.of_dvd (dvd_mul_right _ _)
    unfold Nat.ModEq at hv
    omega

theorem supply_of_root {n K u : ℕ} (h : polygonal u ≡ n [MOD 2^(4*K) * 3^(4*K)]) :
    ∃ X, Supply n K X ∧ K+X ≡ u [MOD 2*(2^(4*K)*3^(4*K))] := by
  let M := 2^(4*K)*3^(4*K)
  have hk : K ≤ u + K*(2*M) :=
    (Nat.le_mul_of_pos_right K (show 0 < 2*M by dsimp [M]; positivity)).trans (Nat.le_add_left _ _)
  let X := u + K*(2*M) - K
  have hx : K+X ≡ u [MOD 2*M] := by
    dsimp [X]
    rw [Nat.add_sub_of_le hk]
    exact Nat.add_mul_mod_self_right _ _ _
  refine ⟨X,?_,hx⟩
  intro a b limit
  have ha := (Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)).trans limit
  have hb := (Nat.le_mul_of_pos_left (3^b) (show 0 < 2^a by positivity)).trans limit
  have va : a ≤ 4*K := ((Nat.lt_two_pow_self (n:=a)).le.trans ha)
  have vb : b ≤ 4*K := ((Nat.lt_pow_self (n:=b) (by decide : 1 < 3)).le.trans hb)
  exact ((poly_mod hx).trans h).of_dvd
    (Nat.mul_dvd_mul (pow_dvd_pow 2 va) (pow_dvd_pow 3 vb))

theorem supplies (n K : ℕ) :
    ∃ X Y, Supply n K X ∧ Supply n K Y ∧ X ≡ Y [MOD 3^(4*K)] ∧ X%2 ≠ Y%2 := by
  obtain ⟨u,_,hu⟩ := even_index_surjective (4*K) (4*K) n
  obtain ⟨v,hv,he,hne⟩ := companion (2*u) (4*K) (4*K)
  obtain ⟨X,hX,hx⟩ := supply_of_root hu
  obtain ⟨Y,hY,hy⟩ := supply_of_root (hv.trans hu)
  have h3 : 3^(4*K) ∣ 2*(2^(4*K)*3^(4*K)) := by rw [← Nat.mul_assoc]; exact dvd_mul_left _ _
  have h2 : 2 ∣ 2*(2^(4*K)*3^(4*K)) := dvd_mul_right _ _
  refine ⟨X,Y,hX,hY,?_,?_⟩
  · exact (Nat.ModEq.refl K).add_left_cancel
      ((hx.of_dvd h3).trans (he.symm.trans (hy.of_dvd h3).symm))
  · have ha := hx.of_dvd h2
    have hb := hy.of_dvd h2
    unfold Nat.ModEq at ha hb
    omega

end PentagonalTail
