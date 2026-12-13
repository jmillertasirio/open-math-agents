import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Int.Basic

/-!
# Certificate checker for the marked border counts

An untrusted table suggests the short cases and the weights. Nonempty
sets of required border lengths are encoded with one bit per length.
The programs in this file use only arithmetic and structural recursion.
The correctness proof is in Sound.lean.
-/

namespace PeriodCertificate

/-- A row stores a mask and a contiguous list of counts starting
at length twice the largest required border plus one. -/
structure Row where
  mask : ℕ
  len : ℕ
  values : ℕ

def first (b : ℕ) := 2 * b.log2 + 1

/-- The width only limits the size of the entries we can certify. -/
def entry (r : Row) (n : ℕ) := (r.values >>> (48 * (n - first r.mask))) % (2^48)

structure Table where
  size : ℕ
  index : ℕ → ℕ
  row : ℕ → Row
  weight : ℕ → ℤ

/-- The mask and interval checks are essential. The lookup function
may be arbitrary and need not be injective. -/
def fetch (t : Table) (n b : ℕ) : Option ℤ :=
  let i := t.index b
  let r := t.row i
  bif (Nat.ble (i+1) t.size && Nat.beq r.mask b && Nat.ble (first b) n && Nat.ble (n+1) (first b + r.len)) then
    some (entry r n)
  else none

/-- Normalize the marked lengths, looking up a value only when
the recurrence has no further overlap to contract. -/
def read (t : Table) : ℕ → ℕ → ℕ → Option ℤ
  | 0, _, _ => none
  | k+1, n, b =>
    bif Nat.beq n 0 then some 1 else
    let m := b.log2
    bif Nat.ble (2*m+1) n then fetch t n b else
    let tail := b % (2^m)
    bif Nat.beq m n then read t k n tail else
    let p := n-m
    bif Nat.ble tail.log2 p then
      read t k (p+n%p) (tail ||| 2^(n%p))
    else
      read t k m (tail ||| 2^(n-2*p))

def get (t : Table) (n b : ℕ) := read t (2*n+2) n b

/-- The sum of l consecutive lookups, beginning at i. -/
def total (f : ℕ → Option ℤ) (i : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | j+1 =>
    match total f i j, f (i+j) with
    | some x, some y => some (x+y)
    | _, _ => none

def block (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => block f i j && f (i+j)

def testWeights (t : Table) (N : ℕ) :=
  block (fun h => total (fun j => some (t.weight (h/j))) 1 h == some 1) 1 (N/2)

def term (t : Table) (n b d : ℕ) : Option ℤ :=
  let c := t.weight (n/2/d)
  if c = 0 then some 0
  else match get t (n-d) (b ||| 2^(n-2*d)) with
    | some x => some (c*x)
    | none => none

def recompute (t : Table) (n b : ℕ) : Option ℤ :=
  let start := b.log2
  match total (fun m => get t m b) start ((n+1)/2-start), total (term t n b) 1 (n/2) with
  | some x, some y => some (x+y)
  | _, _ => none

def testRow (t : Table) (N i : ℕ) :=
  let r := t.row i
  decide (first r.mask + r.len ≤ N+1) &&
  block (fun n => recompute t n r.mask == some (entry r n)) (first r.mask) r.len

def rows (t : Table) (N start len : ℕ) := block (testRow t N) start len

def growth (t : Table) (n : ℕ) : Bool :=
  match get t n 0, get t (n+1) 0, get t (n+12) 0, get t (n+13) 0 with
  | some a, some b, some c, some d => decide (b-a < d-c)
  | _, _, _, _ => false


/-- Split one long row or a sequence of rows into independent proofs. -/
def slice (t : Table) (i skip len : ℕ) : Bool :=
  let r := t.row i
  block (fun n => recompute t n r.mask == some (entry r n)) (first r.mask+skip) len

theorem block_iff (f : ℕ → Bool) (i l : ℕ) :
    block f i l = true ↔ ∀ n, i ≤ n → n < i+l → f n = true := by
  induction l with
  | zero => simp [block]; intros; omega
  | succ l ih =>
    rw [block, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ n lo hi
      by_cases e : n = i+l
      · exact e.symm ▸ g
      · exact h n lo (by omega)
    · intro h
      exact ⟨fun n lo hi => h n lo (by omega), h _ (by omega) (by omega)⟩

theorem append {t : Table} {N i l j : ℕ} (a : rows t N i l = true)
    (b : rows t N (i+l) j = true) : rows t N i (l+j) = true := by
  apply (block_iff _ _ _).mpr
  intro n lo hi
  rcases lt_or_ge n (i+l) with h|h
  · exact (block_iff _ _ _).mp a n lo h
  · exact (block_iff _ _ _).mp b n h (by omega)

theorem join {t : Table} {i a l j : ℕ} (x : slice t i a l = true)
    (y : slice t i (a+l) j = true) : slice t i a (l+j) = true := by
  unfold slice at *
  dsimp only at *
  apply (block_iff _ _ _).mpr
  intro n lo hi
  rcases lt_or_ge n (first (t.row i).mask+a+l) with h|h
  · exact (block_iff _ _ _).mp x n lo h
  · exact (block_iff _ _ _).mp y n (by omega) (by omega)

theorem singleton {t : Table} {N i l : ℕ}
    (x : slice t i 0 l = true) (len : (t.row i).len = l)
    (hi : first (t.row i).mask + l ≤ N+1) : rows t N i 1 = true := by
  unfold slice at x
  dsimp only at x
  simp only [rows,block, testRow, len, decide_eq_true hi, Bool.true_and, Nat.add_zero]
  exact x

end PeriodCertificate
