import Separate

/-!
# An explicit gap bound for the smooth periods

Two near equalities between powers of two and three suffice. The calculation
uses integer comparisons and does not use irrationality or a density limit.
-/

namespace PentagonalTail
open OMA.S_oeis_a373421

def gapThreshold : ℕ := 2^1255 * 3^10348

def FineHit (d : ℕ) : Prop :=
  ∃ a b : ℕ, 200 ≤ a ∧ 67 ≤ b ∧
    d < 2*(2^a*3^b) ∧ 2720*(2*(2^a*3^b)) ≤ 2721*d

theorem dyadic_exchange :
    (2:ℕ)^1054 < 3^665 ∧ 2720 * (3:ℕ)^665 ≤ 2721 * 2^1054 := by
  decide +kernel

theorem ternary_exchange :
    (3:ℕ)^10281 < 2^16295 ∧ 2720 * (2:ℕ)^16295 ≤ 2721 * 3^10281 := by
  decide +kernel

theorem next_larger (a b d : ℕ) (ha : 200 ≤ a) (hb : 67 ≤ b)
    (hl : 2*(2^a*3^b) ≤ d) (hu : gapThreshold ≤ d) :
    ∃ c e : ℕ, 200 ≤ c ∧ 67 ≤ e ∧ 2*(2^a*3^b) < 2*(2^c*3^e) ∧
      2720*(2*(2^c*3^e)) ≤ 2721*d := by
  by_cases ha' : 1254 ≤ a
  · let z := 2*(2^(a-1054)*3^b)
    have hz : 0 < z := by unfold z; positivity
    have h₀ : 2*(2^a*3^b) = z*2^1054 := by
      unfold z
      have h : 2^a = (2:ℕ)^(a-1054)*2^1054 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 1054 ≤ a)]
      rw [h,Nat.mul_right_comm _ (2^1054),Nat.mul_assoc 2 _ (2^1054)]
    have h₁ : 2*(2^(a-1054)*3^(b+665)) = z*3^665 := by unfold z; rw [pow_add,Nat.mul_assoc 2 _ (3^665),Nat.mul_assoc _ _ (3^665)]
    refine ⟨a-1054,b+665,by omega,by omega,?_,?_⟩
    · rw [h₀,h₁]
      exact Nat.mul_lt_mul_of_pos_left dyadic_exchange.1 hz
    · rw [h₁, Nat.mul_left_comm]
      refine (Nat.mul_le_mul_left z dyadic_exchange.2).trans ?_
      rw [Nat.mul_left_comm z, ← h₀]
      exact Nat.mul_le_mul_left _ hl
  by_cases hb' : 10348 ≤ b
  · let z := 2*(2^a*3^(b-10281))
    have hz : 0 < z := by unfold z; positivity
    have h₀ : 2*(2^a*3^b) = z*3^10281 := by
      unfold z
      have h : 3^b = (3:ℕ)^(b-10281)*3^10281 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 10281 ≤ b)]
      rw [h,Nat.mul_assoc 2 _ (3^10281),Nat.mul_assoc _ _ (3^10281)]
    have h₁ : 2*(2^(a+16295)*3^(b-10281)) = z*2^16295 := by unfold z; rw [pow_add,Nat.mul_right_comm _ (2^16295),Nat.mul_assoc 2 _ (2^16295)]
    refine ⟨a+16295,b-10281,by omega,by omega,?_,?_⟩
    · rw [h₀,h₁]
      exact Nat.mul_lt_mul_of_pos_left ternary_exchange.1 hz
    · rw [h₁, Nat.mul_left_comm]
      refine (Nat.mul_le_mul_left z ternary_exchange.2).trans ?_
      rw [Nat.mul_left_comm z, ← h₀]
      exact Nat.mul_le_mul_left _ hl
  refine ⟨a+1,b,by omega,hb,?_,?_⟩
  · have h : 0 < 2^a*3^b := by positivity
    rw [pow_succ',Nat.mul_assoc 2 (2^a)]
    omega
  · have h₁ : 2*(2^(a+1)*3^b) ≤ gapThreshold := by
      rw [← Nat.mul_assoc,← pow_succ']
      have grow (u v : ℕ) (h₂ : a+1+1 ≤ u) (h₃ : b ≤ v) :
          2^(a+1+1) * 3^b ≤ 2^u * 3^v :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h₂)
          (Nat.pow_le_pow_right (by decide) h₃)
      exact grow 1255 10348 (by omega) (by omega)
    exact (Nat.mul_le_mul_left 2720 (h₁.trans hu)).trans (Nat.mul_le_mul_right _ (by decide))

theorem fine_hit {d : ℕ} (hd : gapThreshold ≤ d) : FineHit d := by
  classical
  let S := (Finset.range (d+1)).filter (fun t =>
    ∃ a b : ℕ, 200 ≤ a ∧ 67 ≤ b ∧ t = 2*(2^a*3^b))
  have hn : S.Nonempty := by
    have hm : 2*(2^200*3^67) ≤ gapThreshold := by decide +kernel
    exact ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans hd)),200,67,le_rfl,le_rfl,rfl⟩⟩
  obtain ⟨hu,⟨a,b,ha,hb,he⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem S hn)
  have ht : 2*(2^a*3^b) ≤ d := he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  obtain ⟨c,e,hc,he',hl,hbound⟩ := next_larger a b d ha hb ht hd
  refine ⟨c,e,hc,he',?_,hbound⟩
  by_contra! h
  have hmem : 2*(2^c*3^e) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),c,e,hc,he',rfl⟩
  exact hl.not_ge ((Finset.le_max' S _ hmem).trans_eq he)

theorem fine_hit_size {K d m : ℕ} (hk : K ≤ 665*d) (hd : 2*d < K)
    (hl : d < 2*m) (hu : 2720*(2*m) ≤ 2721*d) :
    2*m ≤ K ∧ 50*K*(2*m-d) ≤ 49*m^2 := by
  have ht : 2720*(2*m-d) ≤ d := by omega
  refine ⟨by omega,?_⟩
  have h₂ := Nat.mul_le_mul_right (2*m-d) hk
  have h₃ := Nat.mul_le_mul_left d ht
  have h₄ := Nat.pow_le_pow_left hl.le 2
  nlinarith only [h₂,h₃,h₄,sq_nonneg m]

theorem fine_hit_contradiction {n K X B d : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (hB : 67 ≤ B) (hu : K < ratioBound*3^B)
    (hk : K ≤ 665*d) (hs : ∀ b, 67 ≤ b → b ≤ B → SmallRemainder X K b d)
    (hh : FineHit d) : False := by
  obtain ⟨a,b,ha,hb',hl,ht⟩ := hh
  let m := 2^a*3^b
  have hsmall := (hs B hB le_rfl).1
  obtain ⟨hm,hsize⟩ := fine_hit_size hk hsmall hl ht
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
