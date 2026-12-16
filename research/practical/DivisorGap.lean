import Barrier

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- A dyadic block of reciprocal divisors contributes at most h. -/
lemma reciprocal (h t : ℕ) : ∑ i ∈ Finset.Ico 1 (2^t), h/i ≤ t*h := by
  induction t with
  | zero => simp
  | succ t ih =>
    have one : 1 ≤ (2:ℕ)^t := Nat.one_le_pow _ _ (by decide)
    have next : (2:ℕ)^t ≤ 2^(t+1) := by rw [pow_succ]; omega
    rw [← Finset.sum_Ico_consecutive (fun i => h/i) one next, Nat.succ_mul]
    apply Nat.add_le_add ih
    have upper := Finset.sum_le_card_nsmul (Finset.Ico (2^t) (2^(t+1))) (fun i => h/i) (h/2^t)
      (fun i hi => Nat.div_le_div_left (Finset.mem_Ico.mp hi).1 one)
    rw [Nat.card_Ico, pow_succ, show 2^t*2 - 2^t = (2:ℕ)^t by omega, smul_eq_mul] at upper
    exact upper.trans (Nat.mul_div_le _ _)

/-- A target exceeding the sum of all divisors of every integer in [1,h]. -/
def cutoff (h : ℕ) := (Nat.log 2 h+1)*h+1

lemma cutoff_large (h : ℕ) : h < cutoff h := by
  unfold cutoff
  rw [Nat.succ_mul]
  omega

lemma sigma_lt {d h : ℕ} (hd : d ≤ h) : ∑ i ∈ d.divisors, i < cutoff h := by
  let t := Nat.log 2 h + 1
  have sub : d.divisors ⊆ Finset.Ico 1 (2^t) := by
    intro i mem
    have hi := Nat.pos_of_mem_divisors mem
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp mem).2)
      (Nat.dvd_of_mem_divisors mem)
    exact Finset.mem_Ico.mpr ⟨hi, le.trans_lt (hd.trans_lt (Nat.lt_pow_succ_log_self (by decide) h))⟩
  calc
    ∑ i ∈ d.divisors, i = ∑ i ∈ d.divisors, d/i :=
      (Nat.sum_div_divisors d (fun x => x)).symm
    _ ≤ ∑ i ∈ d.divisors, h/i := Finset.sum_le_sum fun _ _ => Nat.div_le_div_right hd
    _ ≤ ∑ i ∈ Finset.Ico 1 (2^t), h/i := Finset.sum_le_sum_of_subset sub
    _ ≤ t*h := reciprocal h t
    _ < cutoff h := Nat.lt_succ_self _

/-- Only the small divisors of x are available to make the target.
If they all divide a small positive d, no representation is possible. -/
lemma excluded {x h d : ℕ} (hx : cutoff h ≤ x) (pos : 0 < d) (hd : d ≤ h)
    (all : ∀ i : ℕ, 0 < i → i ≤ cutoff h → i ∣ x → i ∣ d) : ¬ IsPractical x := by
  intro px
  obtain ⟨s,sub,eq⟩ := px.2 (cutoff h) (by unfold cutoff; omega) hx
  have small : s ⊆ d.divisors := by
    intro i hi
    have mem := sub hi
    have le : i ≤ cutoff h := (member_bound hi).trans_eq eq
    exact Nat.mem_divisors.mpr ⟨all i (Nat.pos_of_mem_divisors mem) le
      (Nat.dvd_of_mem_divisors mem),pos.ne'⟩
  have u : ∑ i ∈ s, i ≤ ∑ i ∈ d.divisors, i := Finset.sum_le_sum_of_subset small
  exact (sigma_lt hd).not_ge (eq ▸ u)

/-- A practical x close to a multiple of all small divisors of x
must coincide with that multiple. -/
theorem rigid {x T h : ℕ} (px : IsPractical x) (hx : cutoff h ≤ x)
    (left : x ≤ T+h) (right : T ≤ x+h)
    (div : ∀ i, 0 < i → i ≤ cutoff h → i ∣ x → i ∣ T) : x = T := by
  rcases lt_trichotomy x T with lt | eq | gt
  · exact (excluded (d := T-x) hx (by omega) (by omega)
      (fun i hp hi dv => Nat.dvd_sub (div i hp hi dv) dv) px).elim
  · exact eq
  exact (excluded (d := x-T) hx (by omega) (by omega)
    (fun i hp hi dv => Nat.dvd_sub dv (div i hp hi dv)) px).elim

end Gaps

end PracticalOrbit
