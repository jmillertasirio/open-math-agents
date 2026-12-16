import Compact

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- If k = (N-p)/2 - 1, a split a+b=k gives an upper bound on h p.
The summands in the practical-number problem are n-4a and n-2-4b. -/
def Good (n a : ℕ) : Prop := IsPractical (n-4*a)

def Split (n k : ℕ) : Prop := ∃ a b, a+b = k ∧ Good n a ∧ Good (n-2) b

def Covered (n lo hi : ℕ) : Prop := ∀ k, lo ≤ k → k < hi → Split n k

lemma Split.bound {n p k : ℕ} (sp : Split n k) (e : p+2*k+2 = n) : h p ≤ n := by
  obtain ⟨a,b,rfl,hx,hy⟩ := sp
  have := hx.1
  have := hy.1
  exact (compare (p := p) hx hy (by omega)).2.2.trans (by omega)

lemma Covered.join {n a b c : ℕ} (f : Covered n a b) (g : Covered n b c) :
    Covered n a c := by
  intro k lo hi
  rcases lt_or_ge k b with l|l
  · exact f _ lo l
  exact g _ l hi

/-- Read a fixed number of low-order digits at consecutive indices. -/
def scan (test : ℕ → ℕ → Bool) (radix : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | i+1, lo, bits => test lo (bits%radix) && scan test radix i (lo+1) (bits/radix)

def Rows (test : ℕ → ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ r, lo ≤ r → r < hi → ∃ c, test r c

lemma scanned {test : ℕ → ℕ → Bool} {radix i lo bits : ℕ}
    (ok : scan test radix i lo bits) : Rows test lo (lo+i) := by
  induction i generalizing lo bits with
  | zero => intro r a b; omega
  | succ i ih =>
    rw [scan,Bool.and_eq_true] at ok
    intro r a b
    rcases eq_or_lt_of_le a with rfl|lt
    · exact ⟨_,ok.1⟩
    exact ih ok.2 _ lt (by omega)

lemma Rows.join {test : ℕ → ℕ → Bool} {a b c : ℕ} (f : Rows test a b) (g : Rows test b c) :
    Rows test a c := by
  intro r lo hi
  rcases lt_or_ge r b with l|l
  · exact f _ lo l
  exact g _ l hi

end Cert

end PracticalTree
