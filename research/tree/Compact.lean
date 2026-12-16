import Powers

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Finish with a possibly composite multiplier. The width a already
covers m. The usual layer construction for r is sufficient when r ∤ m. -/
def last (n m a : ℕ) : Bool :=
  decide (m ≤ a ∧ (n = m ∨
    (n%m = 0 ∧ 0 < n/m ∧ n/m ≤ a+1 ∧ m%(n/m) ≠ 0)))

lemma finish_layer {n m a : ℕ} (pos : 0 < m) (f : Filled m a)
    (ok : last n m a) : IsPractical n := by
  obtain ⟨le,eq|⟨dv,hr,small,no⟩⟩ := of_decide_eq_true ok
  · exact eq.symm ▸ (show IsPractical m from ⟨pos,fun k hk => f k (hk.trans le)⟩)
  let r := n/m
  have e : r*m = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero dv)
  have g := layer f f pos (dvd_refl _) hr small (fun d => no (Nat.mod_eq_zero_of_dvd d))
  rw [← e]
  exact ⟨Nat.mul_pos hr pos,fun k hk =>
    g k ((hk.trans (Nat.mul_le_mul_left r le)).trans (Nat.le_add_left _ _))⟩

/-- A short code for powers of 2, powers of 3 and small odd multipliers.
A zero byte instead introduces an exponent byte and a two-byte base. -/
def base (c : ℕ) :=
  let d := c%256
  if d = 0 then c/65536%65536 else
  if d < 32 then 2 else if d < 64 then 3 else 2*(d-64)+5

def exponent (c : ℕ) :=
  let d := c%256
  if d = 0 then c/256%256 else
  if d < 32 then d else if d < 64 then d-32 else 1

def rest (c : ℕ) := if c%256 = 0 then c/4294967296 else c/256

def consume (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, m, a => last n m a
  | i+1, c, m, a =>
    if c = 0 then last n m a else
    let r := base c
    let e := exponent c
    decide (0 < r ∧ r ≤ a+1 ∧ m%r ≠ 0) &&
      consume n i (rest c) (m*r^e) (width a r e)

lemma consume_ok {n i c m a : ℕ} (pos : 0 < m) (f : Filled m a)
    (ok : consume n i c m a) : IsPractical n := by
  induction i generalizing c m a with
  | zero => exact finish_layer pos f ok
  | succ i ih =>
    rw [consume] at ok
    split at ok
    · exact finish_layer pos f ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hr,small,no⟩,k⟩ := ok
    exact ih (Nat.mul_pos pos (pow_pos hr _))
      (power f pos hr small (fun d => no (Nat.mod_eq_zero_of_dvd d)) _) k

def packed (n c : ℕ) : Bool := consume n 16 c 1 1

theorem packed_ok {n c : ℕ} (ok : packed n c) : IsPractical n :=
  consume_ok (by decide : 0 < 1) start ok

end Cert

end PracticalTree
