import Classify

/-!
Bounds for a residual equation A C(n) = B n + 2.

The product n is composed of odd primes congruent to 2 modulo 3.
Every prime occurs with multiplicity at least two. We peel off the
least prime power and bound the next least prime in terms of A, B
and the number of primes left.
-/

namespace CubicResidues.Check

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1
open OMA.R_oeis_a123365_R1_H2_R1 (powerBounds)
open OMA.CubeQuotient (localize residueConstraint)
open Finset

def Valid (lo n : ℕ) : Prop := 0 < n ∧
  ∀ q ∈ n.primeFactors, q%6=5 ∧ lo ≤ q ∧ q^2 ∣ n

theorem Valid.size {lo n : ℕ} (v : Valid lo n) : lo^(2*n.primeFactors.card) ≤ n := by
  rw [pow_mul,← prod_const]
  apply le_trans _ (Nat.prod_primeFactors_pow_factorization v.1.ne').ge
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p mem
  obtain ⟨hp,_,hz⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨_,hlo,sq⟩ := v.2 p mem
  exact (Nat.pow_le_pow_left hlo _).trans
    (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hz).mp sq))

theorem Valid.cubesPos {lo n : ℕ} (v : Valid lo n) : 0 < cubes n := by
  have h := densityProduct n v.1 (by
    intro p hp hd
    have := (v.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,v.1.ne'⟩)).1
    omega)
  have pos : 0 < ∏ q ∈ n.primeFactors, weight q :=
    prod_pos fun q h => weightPos q (Nat.mem_primeFactors.mp h).1.pos
  have hn := v.1
  exact_mod_cast lt_of_lt_of_le (mul_pos pos (by exact_mod_cast hn)) h

theorem Valid.split {lo n : ℕ} (v : Valid lo n) (count : 0 < n.primeFactors.card) :
    ∃ q e m : ℕ, q.Prime ∧ q%6=5 ∧ lo ≤ q ∧ 2 ≤ e ∧ n=q^e*m ∧ (q^e).Coprime m ∧
      n.primeFactors.card=m.primeFactors.card+1 ∧ Valid (q+6) m ∧ Valid q n := by
  have nn := v.1.ne'
  have hn : n ≠ 1 := by intro eq; simp [eq] at count
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn
  have hd : q ∣ n := Nat.minFac_dvd _
  obtain ⟨res,lb,sq⟩ := v.2 _ (Nat.mem_primeFactors.mpr ⟨hq,hd,nn⟩)
  obtain ⟨e,m,he,missing,form,cop⟩ := split_pow q n hq nn hd
  have mp : 0 < m := by by_contra! h; simp [show m=0 by omega] at form; contradiction
  have ee : 2 ≤ e := by
    by_contra! bad
    rw [form,show e=1 by omega,pow_one,pow_two] at sq
    exact missing ((Nat.mul_dvd_mul_iff_left hq.pos).mp sq)
  have facts : Valid q n := by
    refine ⟨v.1,fun r mem => ?_⟩
    obtain ⟨hr,div,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨(v.2 r mem).1,Nat.minFac_le_of_dvd hr.two_le div,(v.2 r mem).2.2⟩
  refine ⟨q,e,m,hq,res,lb,ee,form,cop,?_,⟨mp,?_⟩,facts⟩
  · have hm : q ∉ m.primeFactors := fun h => missing (Nat.mem_primeFactors.mp h).2.1
    rw [form, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) mp.ne',
      Nat.primeFactors_pow q (by omega),hq.primeFactors,singleton_union,card_insert_of_notMem hm]
  · intro r mem
    obtain ⟨hr,div,_⟩ := Nat.mem_primeFactors.mp mem
    have ne : r ≠ q := by rintro rfl; contradiction
    have div' : r ∣ n := by rw [form]; exact dvd_mul_of_dvd_right div _
    obtain ⟨rs,le,sq'⟩ := facts.2 _ (Nat.mem_primeFactors.mpr ⟨hr,div',nn⟩)
    have rc := ((Nat.coprime_primes hr hq).mpr ne).pow_right e
    rw [form] at sq'
    exact ⟨rs,by omega,(rc.pow_left 2).dvd_of_dvd_mul_left sq'⟩

private theorem localLoss {lo q e : ℕ} (hq : q.Prime) (res : q%6=5)
    (bound : lo ≤ q) (ee : 2 ≤ e) :
    lo*q^e+lo ≤ lo*cubes (q^e)+q^e := by
  have h := (powerBounds q e hq (by omega) (by omega)).1
  have eq : q^(e-1)*(q-1)+q^(e-1)=q^e := by
    rw [← Nat.mul_succ,show (q-1).succ=q by omega,← Nat.pow_succ,show (e-1).succ=e by omega]
  have h' : q^e+1 ≤ cubes (q^e)+q^(e-1) := by omega
  have le : lo*q^(e-1) ≤ q^e := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ bound).trans_eq
      (by rw [← Nat.pow_succ,show (e-1).succ=e by omega])
  linarith only [le,Nat.mul_le_mul_left lo h']

/-- Multiplying the local lower bounds costs at most one reciprocal
of the smallest prime per distinct factor. We retain the correction
from the first factor to obtain a strict bound. -/
theorem loss {lo n : ℕ} (v : Valid lo n) (count : 0 < n.primeFactors.card) :
    lo*n+lo ≤ lo*cubes n+n.primeFactors.card*n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    obtain ⟨q,e,m,hq,res,lb,ee,form,cop,cnt,w,_⟩ := v.split count
    have mp := w.1
    have lt : m < n := by
      rw [form]
      simpa using Nat.mul_lt_mul_of_pos_right
        (one_lt_pow₀ hq.one_lt (show e ≠ 0 by omega)) mp
    have step : lo*m ≤ lo*cubes m+m.primeFactors.card*m := by
      by_cases zero : m.primeFactors.card=0
      · have hm := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp zero)
        rw [show m=1 by omega,L1_cubes_one]; omega
      · have vl : Valid lo m := ⟨mp,fun r hr =>
          ⟨(w.2 r hr).1,by have := (w.2 r hr).2.1; omega,(w.2 r hr).2.2⟩⟩
        have := ih m lt vl (by omega)
        omega
    have h := localLoss hq res lb ee
    have a := Nat.mul_le_mul_right (cubes m) h
    have b := Nat.mul_le_mul_left (q^e) step
    have c := Nat.mul_le_mul_left (q^e) (L2_cubes_le m mp)
    have d : lo ≤ lo*cubes m := by simpa using Nat.mul_le_mul_left lo w.cubesPos
    rw [cnt,form,L3_cubes_mul _ _ cop]
    linarith only [a,b,c,d]


theorem gap {A B n lo : ℕ} (v : Valid lo n) (hit : A*cubes n=B*n+2) : B < A := by
  have h := Nat.mul_le_mul_left A (L2_cubes_le n v.1)
  exact (Nat.mul_lt_mul_right v.1).mp (by omega)

/-- The smallest prime is in a short interval. The left endpoint
uses a prime power localization after moving all other factors over
to the coefficients. -/
theorem interval {A B n q e m : ℕ} (v : Valid q n) (count : 0 < n.primeFactors.card)
    (hq : q.Prime) (res : q%6=5) (ee : 2 ≤ e) (form : n=q^e*m) (cop : (q^e).Coprime m)
    (w : Valid (q+6) m) (hA : 2 < A) (hit : A*cubes n=B*n+2) :
    A/(A-B)-1 ≤ q ∧ q*(A-B) < n.primeFactors.card*A ∧
    e%3 ≠ 1 ∧ B*q^e < A*cubes (q^e) := by
  have pos := gap v hit
  have sub : A-B+B=A := Nat.sub_add_cancel pos.le
  have mp := w.1
  have big : 2 < A*cubes m := by
    apply lt_of_lt_of_le hA
    simpa using Nat.mul_le_mul_left A w.cubesPos
  have h : A*cubes m*cubes (q^e) = B*m*q^e+2 := by
    rw [form,L3_cubes_mul _ _ cop] at hit
    linarith only [hit]
  have h' : A*cubes (q^e)*cubes m = B*q^e*m+2 := by linarith only [h]
  have loc := localize hq (show q%3=2 by omega) (by omega) ee big h
  have ec := residueConstraint hq (show q%3=2 by omega) (by omega) (by omega) big.le h
  refine ⟨?_,?_,ec.1,gap w h'⟩
  · have k : A*cubes m-B*m+B*m=A*cubes m :=
      Nat.sub_add_cancel (by have := loc.1; omega)
    have l : A < (q+2)*(A-B) := by
      apply (Nat.mul_lt_mul_right mp).mp
      have hm := Nat.mul_le_mul_left ((q+1)*A) (L2_cubes_le m mp)
      linarith only [loc.2.2.1,congrArg (fun z => (q+2)*z) k,
        congrArg (fun z => (q+2)*z*m) sub,hm]
    have := (Nat.div_lt_iff_lt_mul (show 0 < A-B by omega)).mpr l
    omega
  · have diff := loss v count
    apply (Nat.mul_lt_mul_right v.1).mp
    have lt := Nat.mul_lt_mul_of_pos_right hA (show 0 < q by omega)
    linarith only [Nat.mul_le_mul_left A diff,congrArg (fun z => q*z) hit,
      congrArg (fun z => q*z*n) sub,lt]

theorem lastPrime {A B q e : ℕ}
    (hq : q.Prime) (res : q%6=5) (ee : 2 ≤ e) (hA : 2 < A)
    (hit : A*cubes (q^e)=B*q^e+2) :
    let x := A/(A-B)
    x-(if x%6=0 then 1 else 0) = q ∧ (A-2)%q=0 := by
  have loc := localize hq (show q%3=2 by omega) (by omega) ee hA hit
  have ec := residueConstraint hq (show q%3=2 by omega) (by omega) (by omega) hA.le hit
  refine ⟨?_,Nat.mod_eq_zero_of_dvd ec.2⟩
  by_cases two : e=2
  · rw [loc.2.2.2.1 two]
    split <;> omega
  · rw [loc.2.2.2.2 (by omega)]
    split <;> omega

end CubicResidues.Check
