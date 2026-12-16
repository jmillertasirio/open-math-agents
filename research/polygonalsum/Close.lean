import Separate

/-!
# A smooth period just beyond the stable remainder

The parent reduction proves multiplicative density of powers of two times
powers of three. Here the ratio is fixed independently of the target.
-/
namespace PentagonalTail
open OMA.S_oeis_a373421
open OMA.R_oeis_a373421_R1_H2_R2

def Hit (d : ℕ) : Prop :=
  ∃ a b : ℕ, 200 ≤ a ∧ 67 ≤ b ∧
    d < 2*(2^a*3^b) ∧ 8*ratioBound*(2*(2^a*3^b)) ≤ (8*ratioBound+1)*d

theorem eventual_hit : ∃ N : ℕ, ∀ d ≥ N, Hit d := by
  let c : ℝ := 1 + 1 / (32 * ratioBound)
  have hc : 1 < c := by norm_num [c,ratioBound]
  have hc₂ : (8:ℝ)*ratioBound*(c*c) ≤ 8*ratioBound+1 := by norm_num [c,ratioBound]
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
  · have h : (8:ℝ)*ratioBound*(2*(2^(200+i)*3^(67+j))) ≤ (8*ratioBound+1)*d := by
      refine (mul_le_mul_of_nonneg_left hj.le (by positivity : (0:ℝ) ≤ 8*ratioBound)).trans ?_
      rw [← mul_assoc c,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc₂ hd₀.le
    exact_mod_cast h

theorem hit_size {K d m : ℕ} (hk : K ≤ ratioBound*d) (hd : 2*d < K)
    (hl : d < 2*m) (hu : 8*ratioBound*(2*m) ≤ (8*ratioBound+1)*d) :
    2*m ≤ K ∧ 50*K*(2*m-d) ≤ 49*m^2 := by
  have hp : 1 ≤ ratioBound := by decide
  have ht : 8*ratioBound*(2*m-d) ≤ d := by
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.add_mul, one_mul] at hu
    omega
  have h1 : 2*m-d ≤ d :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*ratioBound)).trans ht
  refine ⟨by omega,?_⟩
  have h2 := Nat.mul_le_mul_right (2*m-d) hk
  have h3 := Nat.mul_le_mul_left d ht
  have h4 := Nat.pow_le_pow_left hl.le 2
  nlinarith only [h2,h3,h4,sq_nonneg m]

theorem hit_contradiction {n K X B d : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (hB : 67 ≤ B) (hu : K < ratioBound*3^B)
    (hd : 3^B ≤ d) (hs : ∀ b, 67 ≤ b → b ≤ B → SmallRemainder X K b d)
    (hh : Hit d) : False := by
  obtain ⟨a,b,ha,hb',hl,ht⟩ := hh
  let m := 2^a*3^b
  have hk := hu.le.trans (Nat.mul_le_mul_left _ hd)
  have hsmall := (hs B hB le_rfl).1
  obtain ⟨hm,hsize⟩ := hit_size hk hsmall hl ht
  have hq : 2^200*3^b ≤ K := by
    have h := Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    omega
  have hle : b ≤ B := by
    by_contra! h
    have h1 : 3^(B+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) h
    have h2 := (Nat.mul_le_mul_left (2^200) h1).trans hq
    have h3 : 2^200*3^(B+1) = ratioBound*3^B := by unfold ratioBound; rw [pow_succ]; ring
    omega
  obtain ⟨_,t,hp,hr⟩ := hs b hb' hle
  have he : 2*m = 2^(a+1)*3^b := by dsimp [m]; rw [pow_succ',Nat.mul_assoc]
  have hdv : 2*m ∣ 2^t*3^b := by
    have h := hm.trans hp
    rw [he] at h ⊢
    have hv : 2^(a+1) ≤ 2^t := Nat.le_of_mul_le_mul_right h (by positivity)
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv)) _
  have hr' := Nat.mod_mod_of_dvd X hdv
  rw [hr, Nat.mod_eq_of_lt hl] at hr'
  have hfail := cap_tail (m:=m) (D:=2*m-d) hb hx bad ⟨a,b,by omega, by omega,rfl⟩
    (by dsimp [m]; omega) (by dsimp [m]; omega) hsize
  change d = X % (2*m) at hr'
  omega

end PentagonalTail
