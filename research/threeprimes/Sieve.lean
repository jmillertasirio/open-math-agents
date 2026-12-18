import Polygonal

namespace ThreePrimes

open Finset PracticalPolygonal

/-- A finite form of the estimate for the density of coprime residues. -/
theorem block_totient (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) :
    ((∏ p ∈ t, p).totient : ℝ) * (1 + ∑ p ∈ t, 1/(p:ℝ)) ≤ ↑(∏ p ∈ t, p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have h := ht p (mem_insert_self _ _)
    have hs : ∀ q ∈ t, Nat.Prime q := fun q hq => ht q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ t, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes h (hs q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,sum_insert hp,Nat.totient_mul hc,Nat.totient_prime h,
        Nat.cast_mul,Nat.cast_sub h.one_le,Nat.cast_one,Nat.cast_mul]
    have hm : 0 < (p:ℝ) := by exact_mod_cast h.pos
    have hdiv : (p:ℝ)*(1/(p:ℝ)) = 1 := by field_simp
    have hu : 0 ≤ ∑ q ∈ t, 1/(q:ℝ) := by positivity
    have hv : 0 ≤ 1/(p:ℝ) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) hm.le)
    rw [mul_assoc, mul_left_comm (↑p : ℝ) (↑(∏ q ∈ t, q).totient : ℝ),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem thin_block (k L : ℕ) : ∃ t : Finset ℕ,
    (∀ p ∈ t, p.Prime ∧ L ≤ p) ∧
    k * (∏ p ∈ t, p).totient ≤ ∏ p ∈ t, p := by
  obtain ⟨t,ht,h⟩ := large_prime_block L (2*k)
  refine ⟨t,ht,?_⟩
  have hs := block_totient t (fun p hp => (ht p hp).1)
  rw [mul_comm]
  push_cast at h
  have he : (k:ℝ) ≤ 1 + ∑ p ∈ t, 1/(p:ℝ) := by linarith
  exact_mod_cast (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans hs

def skipped (P X : ℕ) := {s ∈ range X | 3 < s ∧ P.Coprime (s-2)}

theorem skipped_bound (P X : ℕ) (hp : 0 < P) :
    (skipped P X).card ≤ (X/P+1)*P.totient := by
  rw [Nat.totient_eq_card_coprime,← card_range (X/P+1),← card_product]
  apply card_le_card_of_injOn (fun s => ((s-2)/P,(s-2)%P))
  · intro s hs
    obtain ⟨hx,_,hc⟩ := mem_filter.mp hs
    have h := mem_range.mp hx
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),?_⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
    exact hc
  intro a ha b hb hab
  have h := (mem_filter.mp ha).2.1
  have h' := (mem_filter.mp hb).2.1
  obtain ⟨h1,h2⟩ := Prod.mk.inj hab
  have he := Nat.mod_add_div (a-2) P
  rw [h1,h2,Nat.mod_add_div] at he
  omega

theorem skipped_small {P k X : ℕ} (hp : 0 < P) (hx : P ≤ X)
    (h : 4*k*P.totient ≤ P) : 2*k*(skipped P X).card ≤ X := by
  have a := Nat.mul_le_mul_left (4*k) (skipped_bound P X hp)
  rw [mul_left_comm] at a
  have b := a.trans (Nat.mul_le_mul_left _ h)
  rw [add_mul,one_mul] at b
  have c := Nat.div_mul_le_self X P
  linarith

end ThreePrimes
