import Offset

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Only set bits make claims. The mask need not find every practical
number in this progression. -/
def Marks (n a M mask : ℕ) : Prop :=
  ∀ i, mask.testBit i → Good n (a+M*i)

lemma Marks.join {n a M u v : ℕ} (x : Marks n a M u) (y : Marks n a M v) :
    Marks n a M (u ||| v) := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (x i) (y i)

lemma Marks.change {n a M u v : ℕ} (x : Marks n a M u) (eq : u = v) :
    Marks n a M v := eq ▸ x

/-- At most sixteen bytes for a positive certificate. -/
def maskCode := 340282366920938463463374607431768211456

def readMask (n a M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | len+1, i, bits =>
    let c := bits%maskCode
    let tail := readMask n a M len (i+1) (bits/maskCode)
    if c = 0 then tail else
    if packed (n-4*(a+M*i)) c then (1 <<< i) ||| tail else tail

lemma marks {n a M len lo bits mask : ℕ} (eq : readMask n a M len lo bits = mask) :
    Marks n a M mask := by
  subst mask
  induction len generalizing lo bits with
  | zero =>
    intro i h
    simp [readMask] at h
  | succ len ih =>
    rw [readMask]
    split
    · apply ih
    split
    · refine Marks.join ?_ ih
      intro i h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      have : i = lo := by omega
      subst i
      exact packed_ok (by assumption)
    apply ih

def intervalMask (L U : ℕ) := (2^(U-L)-1) <<< L

lemma contains_interval {L U combined : ℕ}
    (ok : intervalMask L U &&& combined = intervalMask L U)
    {i : ℕ} (lo : L ≤ i) (hi : i < U) : combined.testBit i := by
  have present : (intervalMask L U).testBit i := by
    rw [intervalMask,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  have v := congrArg (·.testBit i) ok
  rw [Nat.testBit_and,present,Bool.true_and] at v
  exact v

end Cert

end PracticalTree
