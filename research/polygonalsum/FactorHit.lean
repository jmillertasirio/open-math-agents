import FactorBridge

/-!
# Finish the prescribed-factor construction from a pair of lifts

The gap bound is applied to the integer part of d/c. Scaling back up
rounds in the safe direction at both ends.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

theorem close_contradiction {n K X B d c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (hB : 67 ≤ B) (hu : K < ratioBound*(c*3^B)) (hk : K ≤ 665*d)
    (hs : ∀ b, 67 ≤ b → b ≤ B → Small X K c b d) (hh : FineHit (d/c)) : False := by
  obtain ⟨a,b,ha,hb',hl,ht⟩ := hh
  let t := 2^a*3^b
  let m := c*t
  have hl' : d < 2*m := by
    rw [show 2*m = 2*(2^a*3^b)*c by unfold m t; ring]
    exact (Nat.div_lt_iff_lt_mul hc).mp hl
  have ht' : 2720*(2*m) ≤ 2721*d := by
    have h := Nat.mul_le_mul_right c ht
    rw [Nat.mul_assoc 2721] at h
    rw [show 2720*(2*m) = 2720*(2*(2^a*3^b))*c by unfold m t; ring]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self d c))
  obtain ⟨hm,hsize⟩ := fine_hit_size hk (hs B hB le_rfl).1 hl' ht'
  have hq : 2^200*(c*3^b) ≤ K := by
    rw [Nat.mul_left_comm]
    have h : 2^200*3^b ≤ t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    exact (Nat.mul_le_mul_left c h).trans (by change m ≤ K; omega)
  have hle : b ≤ B := by
    by_contra! h
    have h1 : 3^(B+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) h
    have h2 := (Nat.mul_le_mul_left (2^200) (Nat.mul_le_mul_left c h1)).trans hq
    rw [show 2^200*(c*3^(B+1)) = ratioBound*(c*3^B) by unfold ratioBound; rw [pow_succ]; ring] at h2
    exact hu.not_ge h2
  obtain ⟨_,r,hp,_,hr⟩ := hs b hb' hle
  have he : 2*m = c*(2^(a+1)*3^b) := by unfold m t; rw [pow_succ']; ring
  have hdv : 2*m ∣ c*(2^r*3^b) := by
    have h := hm.trans hp
    rw [he] at h ⊢
    have hv : 2^(a+1) ≤ 2^r := Nat.le_of_mul_le_mul_right
      (Nat.le_of_mul_le_mul_left h hc) (by positivity)
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right
      (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv)) _)
  have hr' := Nat.mod_mod_of_dvd X hdv
  rw [hr, Nat.mod_eq_of_lt hl'] at hr'
  have hp' : IsPractical m := hsz t (practical_smooth _ _ (by omega))
    (by change K ≤ 1330*m; omega)
  have hfail := restriction (m:=m) (D:=2*m-d) hb hc hx bad
    ⟨a,b,by omega,by omega,hp',rfl⟩ (by omega) (by omega) (Or.inr hsize)
  omega

theorem last {K c : ℕ} (hc : 0 < c) (hk : 665*gapThreshold*c ≤ K) :
    ∃ B, 67 ≤ B ∧ 2^200*(c*3^B) ≤ K ∧ K < ratioBound*(c*3^B) := by
  have ht : 2^200*3^67 ≤ 665*gapThreshold := by decide +kernel
  obtain ⟨B,hB,hl,hu⟩ := last_layer (ht.trans ((Nat.le_div_iff_mul_le hc).mpr hk))
  refine ⟨B,hB,?_,?_⟩
  · convert (Nat.le_div_iff_mul_le hc).mp hl using 1
    ring
  · convert (Nat.div_lt_iff_lt_mul hc).mp hu using 1
    ring

theorem of_pair {n K X Y B c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hk : 665*gapThreshold*c ≤ K)
    (hx : Roots n K c X) (hy : Roots n K c Y)
    (hB : 67 ≤ B) (hl : 2^200*(c*3^B) ≤ K) (hu : K < ratioBound*(c*3^B))
    (he : X ≡ Y [MOD c*3^B*3^126]) (hne : X%2 ≠ Y%2) :
    Realizes n c (K+X) ∨ Realizes n c (K+Y) := by
  by_contra! h
  obtain ⟨Z,d,hz,bad,hd,hs⟩ := separate hb hc hsz hx hy h.1 h.2 hB hl hu he hne
  have hlarge : gapThreshold ≤ d/c := by
    rw [Nat.mul_assoc] at hk
    exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_of_mul_le_mul_left (hk.trans hd) (by decide))
  exact close_contradiction hb hc hsz hz bad hB hu hd hs (fine_hit hlarge)

end Factor
end PentagonalTail
