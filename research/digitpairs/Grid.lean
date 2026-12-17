import Mathlib

/-!
# An obstruction for rotations of a decimal expansion

On an evenly spaced grid of a prime number of points, read the absolute
difference between the first and second decimal digits. For primes at least
seven this word cannot give the leading digits of a progression modulo one.
-/

namespace DigitPairs

def jump (n : ℕ) : ℕ :=
  n / 10 - n % 10 + (n % 10 - n / 10)

def slot (p u j : ℕ) : ℕ :=
  jump (((u + 100*j) / p) % 100)

/-- For the digits of a progression modulo one, this second difference
must be one of the residues of minus one, zero or one. -/
def second (p u i k : ℕ) : ℕ :=
  (slot p u i + 8 * slot p u (i+k) + slot p u (i+k+k)) % 10

def bad (p u i k : ℕ) : Bool :=
  let v := second p u i k
  2 ≤ v && v ≤ 8

def small (p u : ℕ) : Bool :=
  (List.range 21).any (fun j => bad p u 0 (j+1) || bad p u 1 (j+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem small_table :
    (List.range 100).all (fun p => !(decide (7 ≤ p) && decide (p ≠ 9) && decide (p % 2 = 1)) ||
      (List.range 100).all (small p)) = true := by
  decide +kernel

theorem small_window {p u : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hlt : p < 100) (hu : u < 100) :
    ∃ i k, 2 ≤ second p u i k ∧ second p u i k ≤ 8 := by
  have he : p ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hp
  have ho : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left (by omega))
  have h := List.all_eq_true.mp small_table p (List.mem_range.mpr hlt)
  simp [hp7, he, ho] at h
  have h' := h u hu
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h'
  simp only [Bool.or_eq_true, bad, Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with h | h
  · exact ⟨0,j+1,h⟩
  · exact ⟨1,j+1,h⟩

theorem large_window {p u : ℕ} (hp : 100 ≤ p) (hu : u < 100) :
    ∃ i k, 2 ≤ second p u i k ∧ second p u i k ≤ 8 := by
  let k := (9*p+19)/20
  have hk₁ : 9*p ≤ 20*k := by dsimp [k]; omega
  have hk₂ : 20*k ≤ 9*p + 19 := by dsimp [k]; omega
  have h0 : slot p u 0 = 0 := by
    simp [slot, jump, Nat.div_eq_of_lt (show u < p by omega)]
  have h1 : 1 ≤ slot p u k ∧ slot p u k ≤ 2 := by
    have h₁ : 45 ≤ (u + 100*k) / p :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
    have h₂ : (u + 100*k) / p < 47 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega)
    have h₃ : (u + 100*k) / p = 45 ∨ (u + 100*k) / p = 46 := by omega
    unfold slot
    rcases h₃ with h | h <;> rw [h] <;> decide
  have h2 : 7 ≤ slot p u (k+k) ∧ slot p u (k+k) ≤ 9 := by
    have h₁ : 90 ≤ (u + 100*(k+k)) / p :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
    have h₂ : (u + 100*(k+k)) / p < 93 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega)
    unfold slot jump
    omega
  refine ⟨0,k,?_⟩
  simp only [second, zero_add, h0]
  have h₃ : slot p u k = 1 ∨ slot p u k = 2 := by omega
  rcases h₃ with h | h <;> rw [h] <;> omega

end DigitPairs
