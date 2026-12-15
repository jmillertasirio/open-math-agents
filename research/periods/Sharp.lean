import Sound

/-!
# Sharp bounds in a finite interval for the four-term difference

All comparisons are integral. In particular, the two equality cases are
certified by the same calculation as the bounds. No monotonicity of the
individual counts is needed.
-/

open OMA.S_oeis_a005434
namespace PeriodCertificate

def gapAt (n : ℕ) : ℤ :=
  (a (n+13) : ℤ) - a (n+12) - (a (n+1) - (a n : ℤ))

def quarter (n : ℕ) : ℤ := a ((n+12)/4)

abbrev sharpBounds (n : ℕ) (g w : ℤ) : Prop :=
  0 < w ∧
  7890 * w ≤ 7729 * g ∧
  155 * g ≤ 548 * w ∧
  (7890 * w = 7729 * g ↔ n = 267) ∧
  (155 * g = 548 * w ↔ n = 76) ∧
  (n = 267 → g = 7890 ∧ w = 7729) ∧
  (n ≠ 267 → 49 * w < 48 * g)

/-- Check both ends of the range of ratios, including the exceptional index. -/
def sharpTest (t : Table) (n : ℕ) : Bool :=
  match get t n 0, get t (n+1) 0, get t (n+12) 0, get t (n+13) 0, get t ((n+12)/4) 0 with
  | some a, some b, some c, some d, some w => decide (sharpBounds n (d-c-(b-a)) w)
  | _, _, _, _, _ => false

theorem sharp_sound {t : Table} {N limit : ℕ}
    (w : testWeights t N = true) (tests : rows t N 0 t.size = true)
    (checks : block (sharpTest t) 1 limit = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ limit → sharpBounds n (gapAt n) (quarter n) := by
  intro n lo hi
  have test := (block_iff _ _ _).mp checks n lo (by omega)
  unfold sharpTest at test
  split at test
  · rename_i _ _ _ _ _ ea eb ec ed eq
    unfold gapAt quarter
    rw [count w tests ea, count w tests eb, count w tests ec, count w tests ed,
      count w tests eq, decide_eq_true_eq] at test
    exact test
  · contradiction

/-- A single unit separates the exact value from the next integer threshold. -/
theorem exceptional (h : sharpBounds 267 (gapAt 267) (quarter 267)) :
    gapAt 267 = 7890 ∧ quarter 267 = 7729 ∧ 48 * gapAt 267 + 1 = 49 * quarter 267 := by
  have x := h.2.2.2.2.2.1 rfl
  exact ⟨x.1, x.2, by rw [x.1,x.2]; decide⟩

end PeriodCertificate
