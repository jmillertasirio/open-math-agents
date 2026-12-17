import Within
import FactorHit

/-!
# Existence from one prescribed smooth lift

A bound depending only on c works for all the lifted roots at once.
-/

namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

theorem exclude_one {n K X B d c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : 1330*c*c ≤ d) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (hB : 67 ≤ B) (hu : K < ratioBound*(c*3^B)) (hk : K ≤ loss c*d)
    (hs : ∀ b, 67 ≤ b → b ≤ B → Small X K c b d) (hh : Within (loss c) (d/c)) : False := by
  obtain ⟨a,b,ha,hb',hl',hm,hsize⟩ :=
    within_mul (lt_of_lt_of_le (by decide) (loss_large hc)) hc hk (hs B hB le_rfl).1 hh
  let t := 2^a*3^b
  let m := c*t
  change d < 2*m at hl'
  change 2*m ≤ K at hm
  change 50*K*(2*m-d) ≤ 49*m^2 at hsize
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
  have hp' : IsPractical m := supported hc hsz t (practical_smooth _ _ (by omega))
    (by change d ≤ 1330*m; omega)
  have hfail := restriction (m:=m) (D:=2*m-d) hb hc hx bad
    ⟨a,b,by omega,by omega,hp',rfl⟩ (by omega) (by omega) (Or.inr hsize)
  omega

/-- A version with an explicit hypothesis on gaps of smooth periods. -/
theorem of_gap_bound {n K X c N : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hx : Roots n K c X) (hk : 2^210*c*c ≤ K) (h₁ : 665*gapThreshold*c ≤ K)
    (h₂ : loss c * (1330*c*c + N*c) ≤ K)
    (hgap : ∀ d ≥ N, Within (loss c) d) : Realizes n c (K+X) := by
  by_contra bad
  have hp : 0 < loss c := lt_of_lt_of_le (by decide) (loss_large hc)
  have hl : loss c ≤ K := (Nat.le_mul_of_pos_right _ (by positivity)).trans h₂
  obtain ⟨B,hB,hlo,hhi⟩ := last hc h₁
  have h : c*(2^194*3^(B-63)) ≤ K := by
    rw [Nat.mul_left_comm (2^200)] at hlo
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide : 2^194 ≤ 2^200)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le B 63)))).trans hlo
  have hsz := supported hc ((Nat.mul_le_mul_right c (Nat.mul_le_mul_right c
    (by decide : 1330 ≤ 2^210))).trans hk)
  obtain ⟨d,hd⟩ := stable hb hc hsz hx bad hB h
  have hlim := separated_one hb hc hk hl hhi hx bad (hd 67 le_rfl hB) (hd B hB le_rfl)
  have hd' := Nat.le_of_mul_le_mul_left (h₂.trans hlim) hp
  have hq := hgap (d/c) ((Nat.le_div_iff_mul_le hc).mpr (by omega))
  exact exclude_one hb hc (by omega) hx bad hB hhi hlim hd hq

/-- Uniformity over the choice of the lift X, with c fixed. -/
theorem all_lifts (c : ℕ) (hc : 0 < c) :
    ∃ M, ∀ n K X : ℕ, Boundary n K → M ≤ K → Roots n K c X → Realizes n c (K+X) := by
  obtain ⟨N,hN⟩ := eventual_within (loss c) (lt_of_lt_of_le (by decide) (loss_large hc))
  refine ⟨2^210*c*c + 665*gapThreshold*c + loss c*(1330*c*c+N*c),?_⟩
  intro n K X hb hk hx
  exact of_gap_bound hb hc hx (by omega) (by omega) (by omega) hN

end Factor
end PentagonalTail
