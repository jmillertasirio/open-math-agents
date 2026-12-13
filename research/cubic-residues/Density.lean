import Chain

namespace CubicResidues

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1
open OMA.R_oeis_a123365_R1_H2_R1 (powerBounds)
open Finset

def weight (p : ℕ) : ℚ := (p:ℚ)^2 / ((p:ℚ)^2+p+1)

theorem weightPos (p : ℕ) (hp : 0 < p) : 0 < weight p := by unfold weight; positivity

theorem weightNonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity

theorem weightLe (p : ℕ) : weight p ≤ 1 := by
  unfold weight
  rw [div_le_iff₀ (by positivity)]
  linarith [show (0:ℚ) ≤ p by positivity]

theorem weightMono : Monotone weight := by
  intro p q h
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t : (p:ℚ) ≤ q := by exact_mod_cast h
  have sq : (p:ℚ)^2 ≤ (q:ℚ)^2 := by gcongr
  linarith only [sq,mul_le_mul_of_nonneg_left t (show 0 ≤ (p:ℚ)*q by positivity)]

/-- The local recurrence gives a lower product for the global density. -/
theorem densityProduct (n : ℕ) (positive : 0 < n)
    (labels : ∀ p, p.Prime → p ∣ n → p%3=2) :
    (∏ p ∈ n.primeFactors, weight p) * (n:ℚ) ≤ cubes n := by
  have localLe (p e : ℕ) (hp : p.Prime) (res : p%3=2) :
      weight p * ((p^e:ℕ):ℚ) ≤ cubes (p^e) := by
    obtain ⟨E, eqn, _, _⟩ := OMA.CubeOdd.errorTerm p e hp res
    have lo : p^2*p^e ≤ cubes (p^e)*(p^2+p+1) := by rw [mul_comm _ (p^2+p+1),eqn]; omega
    unfold weight
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact_mod_cast lo
  have upper := prod_le_prod (s:=n.primeFactors)
    (f:=fun p => weight p * ((p^n.factorization p:ℕ):ℚ))
    (g:=fun p => (cubes (p^n.factorization p):ℚ))
    (fun p _ => mul_nonneg (weightNonneg _) (by positivity)) (by
      intro p h
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact localLe p _ pr (labels p pr hd))
  have eqn : cubes n = ∏ p ∈ n.primeFactors, cubes (p^n.factorization p) := by
    rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one positive.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
  rw [prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,← eqn,
    ← Nat.prod_primeFactors_pow_factorization positive.ne'] at upper
  exact upper

theorem needSquare (n : ℕ) (hn : 1 < n) (labels : ∀ p, p.Prime → p ∣ n → p%3=2)
    (hit : 3*cubes n=n+2) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ n) :
    r^2 ∣ n := by
  obtain ⟨e,b,he,_,form,cop⟩ := split_pow r n hr (by omega) hd
  have el : 2 ≤ e := by
    by_contra! bad
    have t : r ∣ cubes n := by
      rw [form,L3_cubes_mul _ _ cop,show e=1 by omega,(OMA.CubeGap.local_counts r hr
        (labels r hr hd)).2.1]
      exact dvd_mul_right _ _
    have x := dvd_mul_of_dvd_right t 3
    rw [hit] at x
    have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right hd).mp x)
    have := hr.two_le
    omega
  rw [form]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ el) _

/-- The correction at the least prime already exceeds two after
multiplication by the remaining cofactor. -/
theorem correction (p e b : ℕ) (hp : p.Prime) (ps : p%3=2) (size : p^2 ≤ b) :
    weight p * (((p^e*b:ℕ):ℚ)+2) < (cubes (p^e):ℚ)*b := by
  obtain ⟨E,eqn,lo,_⟩ := OMA.CubeOdd.errorTerm p e hp ps
  have ht : p^2*(p^e*b+2) < cubes (p^e)*b*(p^2+p+1) := by
    have ep : 3 ≤ E := by have := hp.two_le; omega
    linarith only [congrArg (fun z => z*b) eqn,
      Nat.mul_le_mul ep size, show 0 < p^2 by have := hp.pos; positivity]
  unfold weight
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact_mod_cast ht

theorem belowThird (n : ℕ) (hn : 1 < n)
    (labels : ∀ p, p.Prime → p ∣ n → p%3=2) (hit : 3*cubes n=n+2) :
    (∏ p ∈ n.primeFactors, weight p) < (1:ℚ)/3 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have ps := labels p hp pd
  obtain ⟨e,b,he,missing,form,cop⟩ := split_pow p n hp (by omega) pd
  have bp : 0 < b := by by_contra! h; rw [show b=0 by omega,mul_zero] at form; omega
  have big : 1 < b := by
    by_contra! bad
    have pp := hp.two_le
    have h := (powerBounds p e hp ps he).1
    have eq : p^(e-1)*(p-1)+p^(e-1)=p^e := by
      rw [← Nat.mul_succ,show (p-1).succ=p by omega,← Nat.pow_succ,
        show (e-1).succ=e by omega]
    have t := Nat.mul_le_mul_left (p^(e-1)) (show 1 ≤ p-1 by omega)
    rw [Nat.mul_one] at t
    rw [show b=1 by omega,mul_one] at form
    rw [form] at hit
    omega
  have bd : b ∣ n := ⟨p^e,by rw [mul_comm]; exact form⟩
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have lt : p < r := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le (rd.trans bd))
    (by intro h; rw [h] at missing; exact missing rd)
  have sq := needSquare n hn labels hit r hr (by have := hp.two_le; omega) (rd.trans bd)
  have rc : r.Coprime (p^e) := ((Nat.coprime_primes hr hp).mpr lt.ne').pow_right e
  rw [form] at sq
  have sqb : r^2 ∣ b := (rc.pow_left 2).dvd_of_dvd_mul_left sq
  have sz : p^2 ≤ b := le_trans (by gcongr) (Nat.le_of_dvd bp sqb)
  have dn := densityProduct b bp (fun q hq hd => labels _ hq (hd.trans bd))
  have dpos : 0 < ∏ q ∈ b.primeFactors, weight q :=
    prod_pos fun q h => weightPos q (Nat.mem_primeFactors.mp h).1.pos
  have a := mul_lt_mul_of_pos_left (correction p e b hp ps sz) dpos
  have c := mul_le_mul_of_nonneg_left dn (show 0 ≤ (cubes (p^e):ℚ) by positivity)
  have cnt : (3:ℚ)*(cubes n:ℚ)=n+2 := by exact_mod_cast hit
  have prod : (∏ q ∈ n.primeFactors, weight q) =
      weight p * ∏ q ∈ b.primeFactors, weight q := by
    have hm : p ∉ b.primeFactors := fun h => missing (Nat.mem_primeFactors.mp h).2.1
    rw [form, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) bp.ne',
      Nat.primeFactors_pow p (by omega),hp.primeFactors,singleton_union,prod_insert hm]
  rw [prod]
  apply (mul_lt_mul_iff_left₀ (show (0:ℚ) < (n:ℚ)+2 by positivity)).mp
  rw [form,L3_cubes_mul _ _ cop,Nat.cast_mul] at cnt
  rw [form]
  linarith only [a,c,cnt]

end CubicResidues
