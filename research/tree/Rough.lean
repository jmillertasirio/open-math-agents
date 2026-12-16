import SmallSum

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- It suffices to test factors no greater than the square root of
the cofactor. A factorial packages the checks into a single gcd. -/
lemma rough {b t : ℕ} (large : t < b)
    (g : Nat.gcd b (min t b.sqrt).factorial = 1)
    {d : ℕ} (pos : 0 < d) (le : d ≤ t) : d.Coprime b := by
  let r := Nat.gcd d b
  have rd : r ∣ d := Nat.gcd_dvd_left _ _
  have rb : r ∣ b := Nat.gcd_dvd_right _ _
  have bp : 0 < b := by omega
  have rp : 0 < r := Nat.pos_of_dvd_of_pos rb bp
  have rt : r ≤ t := (Nat.le_of_dvd pos rd).trans le
  have small (k : ℕ) (div : k ∣ b) (kp : 0 < k) (kt : k ≤ t) (ks : k ≤ b.sqrt) :
      k = 1 := by
    have all := Nat.dvd_gcd div (Nat.dvd_factorial kp (le_min kt ks))
    rw [g] at all
    exact Nat.eq_one_of_dvd_one all
  change r = 1
  by_cases l : r ≤ b.sqrt
  · exact small _ rb rp rt l
  have q : b/r < r := (Nat.div_lt_iff_lt_mul rp).mpr (Nat.sqrt_lt.mp (by omega))
  have sq : b/r ≤ b.sqrt := by
    by_contra! bad
    have e := Nat.sqrt_lt.mp bad
    exact e.not_ge ((Nat.mul_le_mul_left _ q.le).trans_eq (Nat.div_mul_cancel rb))
  have p : 0 < b/r := Nat.div_pos (by omega) rp
  have one := small _ (Nat.div_dvd_of_dvd rb) p (by omega) sq
  have eq := Nat.div_mul_cancel rb
  rw [one,one_mul] at eq
  omega

/-- If the first missing target exceeds the sum of divisors of a,
its representation would have to use a divisor outside a. -/
lemma no_large_cofactor {a b t : ℕ} (pr : IsPractical (a*b)) (ap : 0 < a)
    (low : (∑ d ∈ a.divisors, d) < t) (lt : t < b)
    (g : Nat.gcd b (min t b.sqrt).factorial = 1) : False := by
  obtain ⟨s,sub,eq⟩ := pr.2 t (lt.le.trans (Nat.le_mul_of_pos_left _ ap))
  have inc : s ⊆ a.divisors := by
    intro d hd
    have top : d ≤ t := (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd).trans_eq eq
    have div := sub hd
    have cop := rough lt g (Nat.pos_of_mem_divisors div) top
    exact Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors div),ap.ne'⟩
  exact low.not_ge (eq ▸ Finset.sum_le_sum_of_subset (f := id) inc)

end Cert

end PracticalTree
