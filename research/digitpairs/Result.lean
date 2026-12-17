import Exclude
import Modular

namespace DigitPairs

/-- A prime outside the three entries of OEIS A045616 used for comparison.
This does not presume that the finite list is exhaustive. -/
def Outside (p : ℕ) : Prop :=
  Wieferich10 p ∧ 487 < p ∧ p ≠ 56598313

def WidthAlternative (w : ℕ) : Prop :=
  56598312 ∣ w ∨ ∃ p : ℕ, Outside p ∧ p^2 ∣ 10^w-1

theorem Witness.alternative {w Q x y : ℕ} (H : Witness w Q x y) :
    WidthAlternative w := by
  obtain ⟨p,hp,hu,_,hd,_⟩ := H.large
  by_cases hn : p = 56598313
  · subst p
    exact Or.inl (next_width (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd))
  · exact Or.inr ⟨p,⟨hp,hu,hn⟩,hd⟩

theorem Leading.alternative {b : Digit} {v hi : List Digit} {e i j : ℕ}
    (L : Leading b v hi e i j) : WidthAlternative (v.length+1) := by
  obtain ⟨Q,x,y,H⟩ := L.witness
  exact H.alternative

/-- This applies to every sample certificate satisfying the hypotheses of R1.H2.
It makes no restriction on how big the fixed parts or the index increments are. -/
theorem sample_width (lo u mid v hi : List Digit) (a b : Digit)
    (htop : 0 < ((b :: hi).getLast (by simp)).val) (hw : u.length = v.length)
    (i di j dj : ℕ) (hdi : 0 < di) (hdj : 0 < dj)
    (h :
      let m := fun k : ℕ => Nat.ofDigits 10
        ((lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate k (b :: v)).flatten ++ (b :: hi)).map Fin.val)
      let q : ℕ := 10 ^ (u.length + 1)
      let s := fun k : ℕ => ∑ r ∈ Finset.range k, q ^ r
      ∀ k : Fin 3,
        2 * m k = (i + di * s k) * (i + di * s k + 1) ∧
        2 * OMA.S_oeis_a087597.a040115 (m k) = (j + dj * s k) * (j + dj * s k + 1)) :
    WidthAlternative (u.length+1) := by
  rw [hw]
  exact (leading_of_samples lo u mid v hi a b htop hw i di j dj hdi hdj h).alternative

theorem short_width {w : ℕ} (ha : WidthAlternative w) (hw : 0 < w)
    (hlt : w < 56598312) : ∃ p : ℕ, Outside p ∧ p^2 ∣ 10^w-1 :=
  ha.resolve_left fun hd => hlt.not_ge (Nat.le_of_dvd hw hd)

end DigitPairs
