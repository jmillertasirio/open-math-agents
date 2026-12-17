import OneLayer
import Close

/-!
# Density for an arbitrary positive bound on the relative distance

The target ratio can depend on the prescribed modulus, while the index
and the input are allowed to grow.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2

def Within (C d : ℕ) : Prop :=
  ∃ a b : ℕ, 200 ≤ a ∧ 67 ≤ b ∧
    d < 2*(2^a*3^b) ∧ 8*C*(2*(2^a*3^b)) ≤ (8*C+1)*d

theorem eventual_within (C : ℕ) (hC : 0 < C) : ∃ N : ℕ, ∀ d ≥ N, Within C d := by
  let c : ℝ := 1 + 1 / (32 * C)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc₂ : (8:ℝ)*C*(c*c) ≤ 8*C+1 := by
    have h₁ : (1:ℝ) ≤ C := by exact_mod_cast hC
    unfold c
    field_simp
    nlinarith
  obtain ⟨T,hT⟩ := p373_dense 1 201 67 (by decide) c hc
  obtain ⟨M,hM⟩ := exists_nat_gt T
  refine ⟨M+1,?_⟩
  intro d hd
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd₁ : (M:ℝ) ≤ d := by exact_mod_cast (by omega : M ≤ d)
  have hd₂ : (d:ℝ) < c*d := by simpa using mul_lt_mul_of_pos_right hc hd₀
  obtain ⟨i,j,hi,hj⟩ := hT (c*d) ((hM.trans_le hd₁).trans hd₂)
  have hpow :
      (2 : ℝ)^(201+1*i)*3^(67+1*j) = 2*(2^(200+i)*3^(67+j)) := by
    rw [one_mul,one_mul, show 201+i=200+i+1 by omega, pow_succ']
    ring
  rw [hpow] at hi hj
  refine ⟨200+i,67+j,by omega,by omega,?_,?_⟩
  · exact_mod_cast hd₂.trans_le hi
  · have h : (8:ℝ)*C*(2*(2^(200+i)*3^(67+j))) ≤ (8*C+1)*d := by
      refine (mul_le_mul_of_nonneg_left hj.le (by positivity : (0:ℝ) ≤ 8*C)).trans ?_
      rw [← mul_assoc c,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc₂ hd₀.le
    exact_mod_cast h

theorem within_size {C K d m : ℕ} (hp : 0 < C) (hk : K ≤ C*d) (hd : 2*d < K)
    (hl : d < 2*m) (hu : 8*C*(2*m) ≤ (8*C+1)*d) :
    2*m ≤ K ∧ 50*K*(2*m-d) ≤ 49*m^2 := by
  have ht : 8*C*(2*m-d) ≤ d := by
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.add_mul, one_mul] at hu
    omega
  have h1 : 2*m-d ≤ d :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*C)).trans ht
  refine ⟨by omega,?_⟩
  have h2 := Nat.mul_le_mul_right (2*m-d) hk
  have h3 := Nat.mul_le_mul_left d ht
  have h4 := Nat.pow_le_pow_left hl.le 2
  nlinarith only [h2,h3,h4,sq_nonneg m]

theorem within_mul {C K d c : ℕ} (hp : 0 < C) (hc : 0 < c)
    (hk : K ≤ C*d) (hd : 2*d < K) (hh : Within C (d/c)) :
    ∃ a b, 200 ≤ a ∧ 67 ≤ b ∧
      let m := c*(2^a*3^b)
      d < 2*m ∧ 2*m ≤ K ∧ 50*K*(2*m-d) ≤ 49*m^2 := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := hh
  let m := c*(2^a*3^b)
  have he : 2*m = 2*(2^a*3^b)*c := by unfold m; ring
  have hl : d < 2*m := he.symm ▸ (Nat.div_lt_iff_lt_mul hc).mp h₁
  refine ⟨a,b,ha,hb,hl,within_size hp hk hd hl ?_⟩
  rw [he,← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ h₂).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self d c)

end Factor
end PentagonalTail
