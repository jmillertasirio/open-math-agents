import Quintuples
import Powers

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

def sigma (m : ℕ) := ∑ d ∈ m.divisors, d

/-- If a multiple of m is practical, one can append some nontrivial
divisor of the remaining factor using at most sigma m + 1. -/
lemma small_factor {m r : ℕ} (pr : IsPractical (m*r)) (gt : 1 < r) :
    ∃ g, 1 < g ∧ g ∣ r ∧ g ≤ sigma m + 1 := by
  have pos : 0 < m := Nat.pos_of_mul_pos_right pr.1
  by_cases sm : r ≤ sigma m + 1
  · exact ⟨r,gt,dvd_refl _,sm⟩
  let t := sigma m + 1
  have le : t ≤ m*r := (le_of_not_ge sm).trans (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨s,sub,eq⟩ := pr.2 t le
  by_contra neg
  have inc : s ⊆ m.divisors := by
    intro d hd
    have lo := Nat.pos_of_mem_divisors (sub hd)
    have hi : d ≤ t := (Finset.single_le_sum (f := id)
      (fun _ _ => Nat.zero_le _) hd).trans_eq eq
    have cop : Nat.Coprime d r := by
      change Nat.gcd d r = 1
      have l := Nat.gcd_dvd_left d r
      have bound := (Nat.le_of_dvd lo l).trans hi
      have gp := Nat.pos_of_dvd_of_pos l lo
      by_contra ne
      exact neg ⟨_,by omega,Nat.gcd_dvd_right d r,bound⟩
    exact Nat.mem_divisors.mpr
      ⟨cop.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors (sub hd)),pos.ne'⟩
  have bad : t ≤ sigma m := eq ▸ Finset.sum_le_sum_of_subset (f := id) inc
  unfold t at bad
  omega

/-- Exchange a for b in a practical product aR. The required hypotheses
only concern b, the two divisor sums and coprimality with R. -/
theorem exchange {a b R : ℕ} (pa : IsPractical (a*R)) (pb : IsPractical b)
    (ca : a.Coprime R) (cb : b.Coprime R) (less : sigma a ≤ sigma b) :
    IsPractical (b*R) := by
  have rp : 0 < R := Nat.pos_of_mul_pos_left pa.1
  classical
  let S := R.divisors.filter (fun d => IsPractical (b*d))
  have one : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,rp.ne'⟩,by simpa using pb⟩
  obtain ⟨d,hd,maxd⟩ := Finset.exists_max_image S id ⟨_,one⟩
  obtain ⟨dv,pr⟩ := Finset.mem_filter.mp hd
  have dp := Nat.pos_of_mem_divisors dv
  have div := Nat.dvd_of_mem_divisors dv
  have e := Nat.mul_div_cancel' div
  by_cases right : R/d = 1
  · rw [right,mul_one] at e
    exact e ▸ pr
  have gt : 1 < R/d := by
    have := Nat.div_pos (Nat.le_of_dvd rp div) dp
    omega
  have orig : IsPractical ((a*d)*(R/d)) := by rwa [mul_assoc,e]
  obtain ⟨g,gp,gd,gl⟩ := small_factor orig gt
  have bound : sigma (a*d) ≤ sigma (b*d) := by
    unfold sigma
    rw [(ca.of_dvd_right div).sum_divisors_mul,(cb.of_dvd_right div).sum_divisors_mul]
    exact Nat.mul_le_mul_right _ less
  have more : IsPractical (b*d*g) :=
    Prac.practical_mul pr (by omega) (gl.trans (Nat.add_le_add_right bound 1))
  have inS : d*g ∈ S := by
    rw [mul_assoc] at more
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(mul_dvd_mul_left d gd).trans (dvd_of_eq e),rp.ne'⟩,more⟩
  have big : d < d*g := by simpa using Nat.mul_lt_mul_of_pos_left gp dp
  exact False.elim (big.not_ge (maxd _ inS))

end Branching

end PracticalTree
