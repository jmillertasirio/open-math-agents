import Factors

/-!
# A prescribed index in the case of an exact pentagonal number

If m is a practical multiple of a fixed integer with divisor sum at
least seven times itself, and 6K/13 ≤ m ≤ K/2, then
P(K) − P(K−2m) is practical. Use the elementary scale covering from
Layers.lean to locate such an m in the required residue class.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

def base : ℕ := 360717251848678221517212192000

theorem base_sum : 7*base ≤ ∑ d ∈ base.divisors,d := by
  rw [show base = 2^8*(3^5*(5^3*(7^3*(11^2*(13^2*(17^2*(19^2*(23^1*(29^1*(31^1*(37^1*(41^1*(43^1*(47^1)))))))))))))) by decide +kernel]
  iterate 14
    rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime _ _ from ?_)] <;> [skip; decide +kernel]
  iterate 15
    rw [Nat.sum_divisors_prime_pow (show Nat.Prime _ from ?_)] <;> [skip; decide +kernel]
  decide +kernel

theorem abundant {m : ℕ} (hm : 0 < m) (hd : base ∣ m) :
    7*m ≤ ∑ d ∈ m.divisors,d := by
  obtain ⟨k,hk⟩ := hd
  rw [Nat.mul_comm] at hk
  have h := sigma_mul_lower k base (Nat.pos_of_ne_zero (fun e => by simp [e] at hk; omega))
    (by decide +kernel)
  rw [hk, Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ base_sum).trans h

/-- A product of powers of two and three, with a given factor and
an exceptionally large divisor sum relative to its size. -/
theorem wide {K c : ℕ} (hc : 0 < c) (hk : 2^210*c*c ≤ K) :
    ∃ m, 2*m ≤ K ∧ 6*K ≤ 13*m ∧ 162*c ∣ m ∧ IsPractical m ∧
      7*m ≤ ∑ d ∈ m.divisors,d := by
  let L := 27747480911436786270554784000
  have hbase : base = 13*L := by unfold L; decide +kernel
  let F := 1048576*(80*L)*c
  have hf : 0 < F := by unfold F L; positivity
  have hle : F ≤ K :=
    (Nat.mul_le_mul_right c (by decide +kernel : 1048576*(80*27747480911436786270554784000) ≤ 2^210)).trans
      ((Nat.le_mul_of_pos_right _ hc).trans hk)
  let j := Nat.log 2 (K/F)
  have hpos : 0 < K/F := Nat.div_pos hle hf
  have hj : 2^j*F ≤ K := (Nat.le_div_iff_mul_le hf).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hu : K < 2^(j+1)*F := (Nat.div_lt_iff_lt_mul hf).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let D := 2^j * (80*L) * c
  have hd : 1048576*D = 2^j*F := by unfold D F; ring
  have ht : 2097152*D = 2^(j+1)*F := by unfold D F; ring
  obtain ⟨a,b,_,hl,hg⟩ := twelve K D (hd.trans_le hj) (hu.trans_eq ht.symm)
  let t := 2^(a+j+1)*3^b
  let m := base*c*t
  have he : 13*(2^a*3^b)*D = 40*m := by
    unfold m t D
    rw [hbase,pow_succ,pow_add]
    ring
  have hmul : 130*K ≤ 7*(40*m) := by
    rw [← he]
    convert Nat.mul_le_mul_left 13 hg using 1 <;> ring
  have hsize : 1330*(base*c)*(base*c) ≤ K := by
    rw [show 1330*(base*c)*(base*c) = 1330*base*base*c*c by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide +kernel : 1330*base*base ≤ 2^210))).trans hk
  have hp : IsPractical m := supported (Nat.mul_pos (by decide +kernel : 0 < base) hc)
    hsize t (practical_smooth _ _ (by omega)) (by change K ≤ 1330*m; omega)
  have hdv : 162*c ∣ m :=
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (by decide +kernel : 162 ∣ base) c) _
  exact ⟨m,by omega,by omega,hdv,hp,abundant hp.1 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩

theorem exact_index {K c : ℕ} (hc : 0 < c) (hk : 2^210*c*c ≤ K) :
    Realizes (polygonal K) c K := by
  obtain ⟨m,hl,hu,hd,hp,hs⟩ := wide hc hk
  let q := 6*K-6*m-1
  let k := K-2*m
  have hm := hp.1
  have he : K = k+2*m := by dsimp [k]; omega
  have hq : q+6*m+1 = 6*K := by dsimp [q]; omega
  have he' : m*q + polygonal k = polygonal K := by
    have hv := twice_add K
    have hw := twice_add k
    rw [he] at hv hq ⊢
    nlinarith only [hv,hw,congrArg (fun j : ℕ => m*j) hq]
  refine ⟨m*q,k,practical_mul hp (by omega) (by omega),dvd_mul_of_dvd_left hd _,he',?_⟩
  obtain ⟨z,hz⟩ := (show c ∣ m from (dvd_mul_left c _).trans hd)
  exact (Nat.modEq_iff_dvd' (show k ≤ K by omega)).mpr
    ⟨2*z,by rw [show K-k=2*m by omega,hz]; ring⟩

end Factor
end PentagonalTail
