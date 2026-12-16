import Failure

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

lemma even {x : ℕ} (p : IsPractical x) (hx : 2 ≤ x) : 2 ∣ x := by
  obtain ⟨s, sub, sm⟩ := p.2 2 hx
  by_contra h
  have ss : s ⊆ {1} := by
    intro d mem
    have pos := Nat.pos_of_mem_divisors (sub mem)
    have ne : d ≠ 2 := fun e => h (e ▸ Nat.dvd_of_mem_divisors (sub mem))
    have : d ≤ 2 := (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem).trans_eq sm
    exact Finset.mem_singleton.mpr (by omega)
  have le := Finset.sum_le_sum_of_subset (f := id) ss
  rw [sm] at le
  norm_num at le

/-- A 24-bit digit names a side of a proposed pair and a divisor of
that side. Check digits starting with the most distant candidate. -/
def skip (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | i+1, bits =>
    let digit := bits % 16777216
    let x := if digit%2 = 0 then p+2*(i+1) else p+2-2*(i+1)
    bad x (digit/2) && skip p i (bits/16777216)

lemma excluded {p i bits : ℕ} (ok : skip p i bits)
    {x y : ℕ} (px : IsPractical x) (py : IsPractical y)
    (sum : x+y = 2*(p+1)) (lt : p < x) (pos : 0 < p) (ep : 2 ∣ p) (hi : x ≤ p+2*i) : False := by
  induction i generalizing bits with
  | zero => omega
  | succ i ih =>
    simp only [skip,Bool.and_eq_true] at ok
    have ex := even px (by omega)
    by_cases l : x ≤ p+2*i
    · exact ih ok.2 l
    have badSide := failure ok.1
    split at badSide
    · exact badSide (by rwa [show p+2*(i+1) = x by omega])
    exact badSide (by rwa [show p+2-2*(i+1) = y by omega])

def leg (p q bits : ℕ) (upper lower : Factors) :=
  decide (0 < p ∧ 2 ∣ p ∧ p < q) &&
    valid q upper && valid (2*(p+1)-q) lower &&
    skip p ((q-p)/2-1) bits

theorem exact_step {p q bits : ℕ} {upper lower : Factors}
    (ok : leg p q bits upper lower) : h p = q := by
  simp only [leg,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pos,ev,lt⟩,pr⟩,pl⟩,gaps⟩ := ok
  have left := practical pr
  have right := practical pl
  have small := right.1
  have ep := even left (by omega)
  let C := {u | p < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(p+1)}
  have mem : q ∈ C := ⟨lt,left,_,right,by omega⟩
  have least : h p ∈ C := Nat.sInf_mem ⟨_,mem⟩
  have le : h p ≤ q := Nat.sInf_le mem
  obtain ⟨gt,px,v,py,sm⟩ := least
  by_contra ne
  have ex := even px (by omega)
  exact excluded gaps px py sm gt pos ev (by omega)

end Cert

end PracticalTree
