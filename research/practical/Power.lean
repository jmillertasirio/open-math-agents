import AllSplit

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Split

/-- Round the sixth root of z up to a power of two, then round the
fourth and square roots of that scale down and up, respectively. -/
lemma dyadic_scale {z : ℕ} (hz : 0 < z) :
    ∃ D K P : ℕ, 0 < K ∧ z ≤ D^6 ∧ D^6 ≤ 64*z ∧ z ≤ (2*K)^24 ∧
      (4 ≤ K → Sizes D K P) := by
  let b := Nat.log (2^6) z
  let t := b+1
  let k := t/4
  let p := (t+1)/2
  have ex : 0 < t ∧ k*2 ≤ p ∧ p+k*2 ≤ t ∧ t ≤ p*2 ∧ p*2 ≤ 1+t ∧
      t*6 ≤ (1+k)*24 := by unfold k p t; omega
  obtain ⟨ht,kp,pd,dp,top,last⟩ := ex
  have lo : z ≤ (2^t)^6 := by
    rw [← pow_mul, mul_comm t, pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2^6) z).le
  have hi : (2^t)^6 ≤ 64*z := by
    rw [← pow_mul, mul_comm t, pow_mul]
    unfold t
    rw [pow_succ']
    exact Nat.mul_le_mul_left (2^6) (Nat.pow_log_le_self _ hz.ne')
  refine ⟨2^t,2^k,2^p,by positivity,lo,hi,lo.trans ?_,fun hk => ?_⟩
  · rw [← pow_mul, show 2*2^k = 2^(1+k) by rw [pow_add 2 1 k, pow_one], ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) last
  have hkp : (2^k)^2 ≤ (2:ℕ)^p := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) kp
  have hpd : 2^p*(2^k)^2 ≤ (2:ℕ)^t := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) pd
  have hdp : 2^t ≤ ((2:ℕ)^p)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) dp
  have htop : ((2:ℕ)^p)^2 ≤ 2*2^t := by
    rw [← pow_mul, show 2*2^t = (2:ℕ)^(1+t) by rw [pow_add 2 1 t, pow_one]]
    exact Nat.pow_le_pow_right (by decide) top
  exact ⟨⟨by exact_mod_cast hk,by exact_mod_cast hkp,by exact_mod_cast hpd,
    by exact_mod_cast hdp,by exact_mod_cast htop⟩, pow_dvd_pow 2 (by omega), ⟨t,ht,rfl⟩,
    ⟨t+p,(pow_add _ _ _).symm⟩⟩

/-- Every positive even number 2z is a sum of two practical numbers
within 44544 z^(23/24) of its midpoint. -/
theorem practical_power {z : ℕ} (hz : 0 < z) :
    ∃ m, Near z m ∧ m^24 ≤ 44544^24*z^23 := by
  obtain ⟨D,K,P,kp,lo,hi,le,sizes⟩ := dyadic_scale hz
  let m := 348*D^6/K
  have near : Near z m := by
    by_cases large : 4 ≤ K
    · exact split_scale hz (sizes large) lo
    apply (near_trivial hz).mono
    unfold m
    rw [Nat.le_div_iff_mul_le kp]
    exact (Nat.mul_le_mul lo (by omega : K ≤ 348)).trans_eq (mul_comm _ _)
  have lim : m*(2*K) ≤ 44544*z := by
    have h : K*m ≤ 348*D^6 := Nat.mul_div_le _ _
    rw [show m*(2*K) = 2*(K*m) by ring]
    omega
  refine ⟨m,near,Nat.le_of_mul_le_mul_right ?_ hz⟩
  calc
    m^24*z ≤ m^24*(2*K)^24 := Nat.mul_le_mul_left _ le
    _ = (m*(2*K))^24 := (mul_pow _ _ _).symm
    _ ≤ (44544*z)^24 := Nat.pow_le_pow_left lim _
    _ = 44544^24*z^23*z := by rw [mul_pow, pow_succ z 23, mul_assoc]

end Split

/-- A uniform power saving in the upward step of A198472. -/
theorem q_power (n : ℕ) : (q n - (n+1))^24 ≤ 44544^24*(n+1)^23 := by
  obtain ⟨m, near, le⟩ := Split.practical_power (Nat.succ_pos n)
  exact (Nat.pow_le_pow_left near.q_bound _).trans le

end PracticalOrbit
