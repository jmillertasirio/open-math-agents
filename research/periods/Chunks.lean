import Check
namespace PeriodCertificate

/-! Keep arithmetic on subintervals separate from evaluation of block.
When a proof uses several chunks, matching the parameters of a structure
avoids reducing the entire test again to compare two equal endpoints. -/

structure Chunk (f : ℕ → Bool) (i l : ℕ) : Prop where
  valid : block f i l = true

theorem combine {f : ℕ → Bool} {i l j : ℕ} (x : Chunk f i l)
    (y : Chunk f (i+l) j) : Chunk f i (l+j) := by
  constructor
  apply (block_iff _ _ _).mpr
  intro n lo hi
  rcases lt_or_ge n (i+l) with h|h
  · exact (block_iff _ _ _).mp x.valid n lo h
  · exact (block_iff _ _ _).mp y.valid n h (by omega)

structure Subrow (t : Table) (i skip l : ℕ) : Prop where
  valid : slice t i skip l = true

theorem combineRow {t : Table} {i a l j : ℕ} (x : Subrow t i a l)
    (y : Subrow t i (a+l) j) : Subrow t i a (l+j) :=
  ⟨join x.valid y.valid⟩

theorem finish {t : Table} {N i l : ℕ}
    (x : Subrow t i 0 l) (len : (t.row i).len = l)
    (hi : first (t.row i).mask + l ≤ N+1) :
    Chunk (testRow t N) i 1 :=
  ⟨singleton x.valid len hi⟩

end PeriodCertificate
