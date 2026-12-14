import Strip

/-!
# Rounding polygonal values upward

One bit can stand for a block of h successive integers. Round each
summand up to a multiple of h and solve in units of h. After restoring
the three rounding errors and the unused part of the last block we
get an exact solution with the allowed remainder.
-/

namespace Levels

def Solved (d n : ℕ) : Prop :=
  ∃ x y z r : ℕ, r ≤ d - 2 ∧ n = Sum d x y z + r

namespace Sweep

def poly (d i : ℕ) := d * T i + i
def rnd (h d i : ℕ) := (poly d i + (h - 1))/h
def slack (h d : ℕ) := (d + 2)/h - 4

def Approx (d h m : ℕ) : Prop :=
  ∃ x y z r, r ≤ slack h d ∧ m = rnd h d x + rnd h (d + 1) y + rnd h (d + 2) z + r

def delta (h d i : ℕ) := rnd h (d + 2) (i + 1) - rnd h (d + 2) i

theorem jump (h d i : ℕ) : rnd h (d + 2) (i + 1) = rnd h (d + 2) i + delta h d i := by
  unfold delta
  have m : rnd h (d + 2) i ≤ rnd h (d + 2) (i + 1) := by
    unfold rnd poly
    rw [step]
    apply Nat.div_le_div_right
    nlinarith
  omega

theorem error_bound {h : ℕ} (p : 0 < h) (d i : ℕ) :
    poly d i ≤ h * rnd h d i ∧ h * rnd h d i ≤ poly d i + (h - 1) := by
  have a := Nat.div_add_mod (poly d i + (h - 1)) h
  have b := Nat.mod_lt (poly d i + (h - 1)) p
  unfold rnd
  omega

theorem lift {n d h : ℕ} (p : 0 < h) (k : 4 * h ≤ d + 2) (A : Approx d h (n/h)) :
    Solved d n := by
  obtain ⟨x, y, z, r, v, e⟩ := A
  have t : h * r + 4 * h ≤ d + 2 := by
    have c : 4 ≤ (d + 2)/h := (Nat.le_div_iff_mul_le p).mpr k
    have r4 : r + 4 ≤ (d + 2)/h := by unfold slack at v; omega
    nlinarith only [(Nat.le_div_iff_mul_le p).mp r4]
  have f := Nat.div_add_mod n h
  have g := Nat.mod_lt n p
  have a := error_bound p d x
  have b := error_bound p (d + 1) y
  have c := error_bound p (d + 2) z
  rw [e, mul_add, mul_add, mul_add] at f
  have s : Sum d x y z = poly d x + poly (d + 1) y + poly (d + 2) z := by
    rw [unpack]
    unfold poly
    ring
  exact ⟨x, y, z, n - Sum d x y z, by omega, by omega⟩

end Sweep
end Levels
