import OMAReductions.R_arxiv_2602_07563_R1_H3_R2
import Mathlib

/-!
For the transpose of the triangular matching recursion, reverse a path
and send (i,j) to (k-j,k-i). This exchanges horizontal and vertical
steps. At height h = i-j use the weight h! z^h to compensate for
their different coefficients. We match the two weighted recursions
locally and sum over the triangle, so only the endpoints survive.
-/

namespace MatchingSwap
noncomputable section
open Finset

abbrev Table := ℕ → ℕ → ℂ
def Raw (k m n : ℕ) (z : ℂ) (L : Table) : Prop :=
  L 0 0 = 1 ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
    (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
      ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
        if j = 0 then 0
        else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
          ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k →
    ((n - k + i : ℕ) : ℂ) * L i i =
      z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))

variable {k m n i j : ℕ} {z : ℂ} {L T : Table}

private lemma denom (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hz : ‖z‖ < (m : ℝ) * n / k) (hi : i ≤ k) (hj : j < i) :
    ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z ≠ 0 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha : m * (i-j) ≤ (m-j) * i := by
    rw [Nat.mul_sub, Nat.sub_mul]
    exact Nat.sub_le_sub_left (by nlinarith) _
  have hb : i * n ≤ (n-k+i) * k := by
    have aux : i * (n-k) ≤ k * (n-k) := Nat.mul_le_mul_right _ hi
    rw [Nat.mul_sub, Nat.mul_sub] at aux
    have := Nat.mul_le_mul_left i hn
    have := Nat.mul_le_mul_left k hn
    rw [Nat.add_mul, Nat.sub_mul, Nat.mul_comm n k]
    omega
  have hc : (i-j) * (m*n) ≤ (m-j) * (n-k+i) * k := by
    calc
      _ = m * (i-j) * n := by ring
      _ ≤ (m-j) * i * n := Nat.mul_le_mul_right _ ha
      _ = (m-j) * (i*n) := by ring
      _ ≤ (m-j) * ((n-k+i) * k) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have lt : ((i-j : ℕ) : ℝ) * ‖z‖ < ((m-j : ℕ) : ℝ) * ((n-k+i : ℕ) : ℝ) := by
    apply (mul_lt_mul_of_pos_left hz (show (0:ℝ) < ((i-j : ℕ) : ℝ) by
      exact_mod_cast Nat.sub_pos_of_lt hj)).trans_le
    rw [← mul_div_assoc, div_le_iff₀ hk']
    exact_mod_cast hc
  intro h
  have eq := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_mul, Complex.norm_natCast] at eq
  exact lt.ne eq.symm

private def fill (k m n : ℕ) (z : ℂ) (i j : ℕ) : ℂ :=
  if i = 0 then 1
  else if i = j then
    (z * fill k m n z i (i-1) + ((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) (i-1)) /
      ((n-k+i : ℕ) : ℂ)
  else
    (((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) j +
      if j = 0 then 0 else
        ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * fill k m n z i (j-1) +
        ((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) (j-1)) /
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z)
termination_by i+j
decreasing_by all_goals omega

private lemma fill_ok (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hz : ‖z‖ < (m : ℝ) * n / k) : Raw k m n z (fill k m n z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fill, if_pos rfl]
  · intro i hi hik j hj
    rw [fill, if_neg (by omega), if_neg (by omega)]
    exact mul_div_cancel₀ _ (denom hk hm hn hz hik hj)
  · intro i hi _
    rw [fill, if_neg (by omega), if_pos rfl]
    exact mul_div_cancel₀ _ (show ((n-k+i : ℕ) : ℂ) ≠ 0 by exact_mod_cast (show n-k+i ≠ 0 by omega))

private def wt (z : ℂ) (h : ℕ) : ℂ := (h.factorial : ℂ) * z^h

private lemma wt_succ (z : ℂ) (h : ℕ) :
    wt z (h+1) = (↑(h+1 : ℕ) : ℂ) * z * wt z h := by
  simp only [wt, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

abbrev Point := ℕ × ℕ
private def tri (k : ℕ) : Finset Point :=
  ((range (k+1)) ×ˢ (range (k+1))).filter fun p => p.2 ≤ p.1

private lemma mem_tri {p : Point} : p ∈ tri k ↔ p.2 ≤ p.1 ∧ p.1 ≤ k := by
  simp only [tri, mem_filter, mem_product, mem_range]
  omega

private def rev (k : ℕ) (p : Point) : Point := (k-p.2, k-p.1)

private def mass (k m n : ℕ) (z : ℂ) (L T : Table) (p : Point) : ℂ :=
  let i := p.1
  let j := p.2
  (1 - ((i-j : ℕ) : ℂ) * z / (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ))) *
    L i j * T (k-j) (k-i) * wt z (i-j)

private def up (k m : ℕ) (z : ℂ) (L T : Table) (p : Point) : ℂ :=
  L (p.1-1) p.2 * T (k-p.2) (k-p.1) * wt z (p.1-p.2) / ((m-p.2 : ℕ) : ℂ)

private def across (k n : ℕ) (z : ℂ) (L T : Table) (p : Point) : ℂ :=
  L p.1 (p.2-1) * T (k-p.2) (k-p.1) * wt z (p.1-p.2+1) / ((n-k+p.1 : ℕ) : ℂ)

private def diag (k : ℕ) (z : ℂ) (L T : Table) (p : Point) : ℂ :=
  L (p.1-1) (p.2-1) * T (k-p.2) (k-p.1) * wt z (p.1-p.2)

private lemma balance (hm : k ≤ m) (hL : Raw k m n z L) (T : Table)
    (p : Point) (hp : p ∈ tri k) :
    mass k m n z L T p =
    (if p = (0,0) then T k k else 0) +
    (if p.2 < p.1 then up k m z L T p else 0) +
    (if 0 < p.2 then across k n z L T p else 0) +
    (if 0 < p.2 then diag k z L T p else 0) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hj,hi⟩ := mem_tri.mp hp
  change j ≤ i at hj
  change i ≤ k at hi
  by_cases h : i = 0
  · have : j = 0 := by omega
    subst i j
    simp [mass, wt, hL.1]
  have hn' : ((n-k+i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  simp only [mass, up, across, diag, Prod.mk.injEq, h, false_and, if_false, zero_add]
  rcases hj.eq_or_lt with eq | hj'
  · subst j
    have hz0 := hL.2.2 i (by omega) hi
    simp only [lt_self_iff_false, if_false, zero_add, Nat.sub_self, Nat.cast_zero,
      zero_mul, zero_div, sub_zero, one_mul, if_pos (show 0 < i by omega)]
    rw [wt_succ, Nat.zero_add, Nat.cast_one]
    field_simp
    linear_combination (T (k-i) (k-i) * wt z 0) * hz0
  · have hm' : ((m-j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m-j ≠ 0 by omega)
    have hz0 := hL.2.1 i (by omega) hi j hj'
    rw [if_pos hj']
    by_cases e : j = 0
    · simp only [if_pos e, add_zero] at hz0
      simp only [if_neg (show ¬ 0 < j by omega), add_zero]
      field_simp
      linear_combination (T (k-j) (k-i) * wt z (i-j)) * hz0
    · rw [if_neg e] at hz0
      simp only [if_pos (show 0 < j by omega), wt_succ]
      field_simp
      linear_combination (T (k-j) (k-i) * wt z (i-j)) * hz0

private def left (k : ℕ) := (tri k).filter fun p => p.2 < p.1
private def lower (k : ℕ) := (tri k).filter fun p => 0 < p.2

private lemma total (hm : k ≤ m) (hL : Raw k m n z L) (T : Table) :
    ∑ p ∈ tri k, mass k m n z L T p =
      T k k + (∑ p ∈ left k, up k m z L T p) +
      (∑ p ∈ lower k, across k n z L T p) + ∑ p ∈ lower k, diag k z L T p := by
  have zero : ((0,0) : Point) ∈ tri k := mem_tri.mpr ⟨le_rfl, Nat.zero_le _⟩
  rw [sum_congr rfl (balance hm hL T)]
  simp only [sum_add_distrib, left, lower, sum_filter, sum_ite_eq', if_pos zero]

private lemma flip_mass (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (L T : Table) :
    ∑ p ∈ tri k, mass k m n z L T p = ∑ p ∈ tri k, mass k n m z T L p := by
  apply sum_bij' (fun p _ => rev k p) (fun p _ => rev k p)
  · simp only [rev, mem_tri]; intros; constructor <;> omega
  · simp only [rev, mem_tri]; intros; constructor <;> omega
  · simp only [rev, mem_tri]; intro p hp; ext <;> simp <;> omega
  · simp only [rev, mem_tri]; intro p hp; ext <;> simp <;> omega
  · rintro ⟨i,j⟩ hp
    simp only [mem_tri] at hp
    simp only [mass, rev]
    rw [show k - (k-i) = i by omega, show k - (k-j) = j by omega,
        show n - (k-i) = n-k+i by omega, show m-k+(k-j) = m-j by omega,
        show k-j-(k-i) = i-j by omega]
    rw [mul_comm (((n-k+i : ℕ) : ℂ)) (((m-j : ℕ) : ℂ))]
    ring

private lemma flip_step (k m : ℕ) (hm : k ≤ m) (z : ℂ) (L T : Table) :
    ∑ p ∈ left k, up k m z L T p = ∑ p ∈ lower k, across k m z T L p := by
  apply sum_bij' (fun p _ => (k-p.2,k+1-p.1)) (fun p _ => (k+1-p.2,k-p.1))
  · simp only [left, lower, mem_filter, mem_tri]; intros; omega
  · simp only [left, lower, mem_filter, mem_tri]; intros; omega
  · simp only [left, mem_filter, mem_tri]; intro p hp; ext <;> simp <;> omega
  · simp only [lower, mem_filter, mem_tri]; intro p hp; ext <;> simp <;> omega
  · rintro ⟨i,j⟩ hp
    simp only [left, mem_filter, mem_tri] at hp
    simp only [up, across]
    rw [show k+1-i-1 = k-i by omega, show k-(k+1-i) = i-1 by omega,
        show k-(k-j) = j by omega, show k-j-(k+1-i)+1 = i-j by omega,
        show m-k+(k-j) = m-j by omega]
    ring

private lemma flip_diag (k : ℕ) (z : ℂ) (L T : Table) :
    ∑ p ∈ lower k, diag k z L T p = ∑ p ∈ lower k, diag k z T L p := by
  apply sum_bij' (fun p _ => (k+1-p.2,k+1-p.1)) (fun p _ => (k+1-p.2,k+1-p.1))
  · simp only [lower, mem_filter, mem_tri]; intros; omega
  · simp only [lower, mem_filter, mem_tri]; intros; omega
  · simp only [lower, mem_filter, mem_tri]; intro p hp; ext <;> simp <;> omega
  · simp only [lower, mem_filter, mem_tri]; intro p hp; ext <;> simp <;> omega
  · rintro ⟨i,j⟩ hp
    simp only [lower, mem_filter, mem_tri] at hp
    simp only [diag]
    rw [show k+1-j-1 = k-j by omega, show k+1-i-1 = k-i by omega,
        show k-(k+1-i) = i-1 by omega, show k-(k+1-j) = j-1 by omega,
        show k+1-j-(k+1-i) = i-j by omega]
    ring

theorem endpoints (hm : k ≤ m) (hn : k ≤ n)
    (hL : Raw k m n z L) (hT : Raw k n m z T) : L k k = T k k := by
  have H := flip_mass hm hn z L T
  rw [total hm hL, total hn hT, flip_step k m hm, flip_step k n hn, flip_diag k z L T] at H
  linear_combination -H

theorem transpose (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hz : ‖z‖ < (m : ℝ) * n / k) (hL : Raw k m n z L) :
    ∃ T, Raw k n m z T ∧ L k k = T k k := by
  have hT := fill_ok hk hn hm (show ‖z‖ < (n : ℝ) * m / k by rwa [mul_comm (n:ℝ)])
  exact ⟨_, hT, endpoints hm hn hL hT⟩

end
end MatchingSwap

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2.H1 := by
  intro k m n hk hm hn z hz
  dsimp only
  intro L hL
  exact MatchingSwap.transpose (by omega) hm hn hz (L := L) hL
