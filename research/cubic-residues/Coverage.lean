import Bounds
import Search

namespace CubicResidues.Check

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1

theorem scan_complete {keep take : ℕ → Bool} {fuel start i : ℕ}
    (ini : start ≤ i) (fin : i < start+fuel)
    (pass : ∀ j, start ≤ j → j ≤ i → keep j = true)
    (test : take i = true) : scan keep take fuel start = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ n ih =>
    rw [scan,pass start le_rfl ini,Bool.true_and,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le ini with h|h
    · exact Or.inl (h.symm ▸ test)
    · exact Or.inr (ih (by omega) (by omega) (fun j h1 h2 => pass j (by omega) h2))

theorem primePass {p : ℕ} (hp : p.Prime) : probable p = true := by
  unfold probable
  rw [beq_iff_eq]
  have := hp.pos
  exact hp.coprime_factorial_of_lt (by omega)

theorem cost_eq {q : ℕ} (hq : q.Prime) (res : q%6=5) (e : ℕ) :
    cost q e = cubes (q^e) := by
  obtain ⟨h0,h1,h2,step⟩ := OMA.CubeGap.local_counts _ hq (by omega)
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => rw [cost,h0]
    | 1 => rw [cost,h1]
    | 2 => rw [cost,h2]
    | e+3 => rw [cost,step,ih e (by omega)]

theorem exponentCap {N B q e : ℕ} (cap : N ≤ 10^24) (bp : 0 < B)
    (res : q%6=5) (size : B*q^e ≤ N) : e < 42 := by
  by_contra! h
  have h' : 5^42 ≤ B*q^e := by
    calc
      (5:ℕ)^42 ≤ q^e := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ B*q^e := by simpa using Nat.mul_le_mul_right (q^e) bp
  omega

theorem final_complete {A B q e lo N : ℕ} (hA : 2 < A) (hB : 0 < B)
    (hit : A*cubes (q^e) = B*q^e+2) (size : B*q^e ≤ N) (cap : N ≤ 10^24)
    (hq : q.Prime) (res : q%6=5) (lb : lo ≤ q) (ee : 2 ≤ e) :
    finalTest N A B lo = true := by
  obtain ⟨eqn,cong⟩ := lastPrime hq res ee hA hit
  unfold finalTest
  simp only [eqn,lb,res,cong,decide_true,beq_self_eq_true,Bool.true_and]
  apply scan_complete (i:=e) ee (exponentCap cap hB res size)
  · intro i _ hi
    exact decide_eq_true ((Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hi)).trans size)
  · simp only [cost_eq hq res,hit,beq_self_eq_true]

theorem qCap {q n t : ℕ} (v : Valid q n) (size : n ≤ 10^24)
    (count : n.primeFactors.card=t+2) : q/6 < 1000000 := by
  by_contra! h
  have bound := v.size.trans size
  have : (6000000:ℕ)^4 ≤ q^(2*n.primeFactors.card) :=
    (Nat.pow_le_pow_left (show 6000000 ≤ q by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  omega


/-- Every true solution passes every filter on its path. Only this
direction is needed. In particular, possible composite entries in the
search cannot invalidate a negative certificate. -/
theorem search_complete {N t n A B lo : ℕ} (cap : N ≤ 10^24)
    (count : n.primeFactors.card=t) (v : Valid lo n) (hA : 2 < A) (hB : 0 < B)
    (size : B*n ≤ N) (hit : A*cubes n=B*n+2) (pos : 0 < t) :
    search N t A B lo = true := by
  induction t generalizing n lo A B with
  | zero => omega
  | succ t ih =>
    obtain ⟨q,e,m,hq,res,lb,ee,form,cop,cnt,w,all⟩ := v.split (by omega)
    have mp := w.1
    have ep := pow_pos hq.pos e
    have total : B*q^e*m ≤ N := by rw [mul_assoc,← form]; exact size
    have small : B*q^e ≤ N := le_trans (by simpa using Nat.mul_le_mul_left (B*q^e) mp) total
    cases t with
    | zero =>
      have one : m=1 := by
        have := Nat.primeFactors_eq_empty.mp
          (Finset.card_eq_zero.mp (show m.primeFactors.card=0 by omega))
        omega
      rw [one,mul_one] at form
      rw [form] at hit
      rw [search]
      exact final_complete hA hB hit small cap hq res lb ee
    | succ t =>
      obtain ⟨low,upper,ec,next⟩ := interval all (by omega) hq res ee form cop w hA hit
      have capN : n ≤ 10^24 := by
        exact le_trans (by simpa using Nat.mul_le_mul_right n hB) (size.trans cap)
      have qlim := qCap all capN count
      have lea : 2 < A*cubes (q^e) := by
        have h := (OMA.R_oeis_a123365_R1_H2_R1.powerBounds q e hq (by omega) (by omega)).1
        exact lt_of_lt_of_le hA (by
          simpa using Nat.mul_le_mul_left A (show 1 ≤ cubes (q^e) by omega))
      have newhit : A*cubes (q^e)*cubes m=B*q^e*m+2 := by
        rw [mul_assoc A,mul_assoc B,← L3_cubes_mul _ _ cop,← form,hit]
      have newsize := Nat.mul_le_mul_left (B*q^e) w.size
      have rule : m.primeFactors.card=t+1 := by omega
      rw [rule] at newsize
      rw [count] at upper
      have qsize := all.size
      rw [count] at qsize
      rw [search]
      apply scan_complete (i:=q/6) (by omega) (by omega)
      · intro i _ hi
        have heq : 6*i+5 ≤ q := by omega
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ heq) upper),
          decide_eq_true ((Nat.mul_le_mul_left B
            ((Nat.pow_le_pow_left heq _).trans qsize)).trans size)⟩
      · dsimp only
        rw [show 6*(q/6)+5=q by omega,primePass hq,Bool.true_and]
        apply scan_complete (i:=e) ee (exponentCap cap hB res small)
        · intro i _ hi
          exact decide_eq_true (le_trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hi)))
            (newsize.trans total))
        · rw [cost_eq hq res,show (e%3 != 1) = true from bne_iff_ne.mpr ec,
              decide_eq_true next,Bool.true_and,Bool.true_and]
          exact ih rule w lea (Nat.mul_pos hB ep) total newhit (by omega)


theorem complete {p m N : ℕ} (cap : N ≤ 10^24) (size : p*m ≤ N)
    (hp : p.Prime) (hp3 : p%3=1) (hm : 1 < m)
    (labels : ∀ q, q.Prime → q ∣ m → q%3=2) (hit : (p+2)*cubes m=p*m+2) :
    possible N = true := by
  have seven := prime_ge_seven p hp hp3
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have res : p%6=1 := by omega
  obtain ⟨count,_,facts⟩ := mixedMinimum p m hp hp3 hm labels hit
  have v : Valid ((p+3)/2) m := by
    refine ⟨by omega,fun q h => ?_⟩
    obtain ⟨modulus,sq,bound⟩ := facts q h
    exact ⟨modulus,by omega,sq⟩
  have budget := (Nat.mul_le_mul_left p v.size).trans size
  have minimum : 7 * 5^(2*m.primeFactors.card) ≤ N :=
    (Nat.mul_le_mul seven (Nat.pow_le_pow_left (by omega) _)).trans budget
  have len : m.primeFactors.card < 23 := by
    by_contra! h
    have := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 0 < 5)
      (show 46 ≤ 2*m.primeFactors.card by omega))
    omega
  have maxp : p < 60000 := by
    by_contra! h
    have a := Nat.pow_le_pow_left (show 30000 ≤ (p+3)/2 by omega) 6
    have b := Nat.pow_le_pow_right (show 0 < (p+3)/2 by omega)
      (show 6 ≤ 2*m.primeFactors.card by omega)
    have := Nat.mul_le_mul h (a.trans b)
    omega
  unfold possible
  apply scan_complete (i:=m.primeFactors.card) count len
  · intro i _ hi
    exact decide_eq_true ((Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 2 hi))).trans minimum)
  · unfold row block
    apply scan_complete (i:=p/6) (by omega) (by omega)
    · intro i _ hi
      have h : 6*i+1 ≤ p := by omega
      exact decide_eq_true ((Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)).trans budget)
    · dsimp only
      rw [show 6*(p/6)+1=p by omega,primePass hp,Bool.true_and]
      exact search_complete cap rfl v (by omega) hp.pos size hit (by omega)

end CubicResidues.Check

namespace CubicResidues

open OMA.S_oeis_a123365 (cubes)

theorem fromCertificate {N : ℕ} (cap : N ≤ 10^24) (cert : Check.possible N=false)
    (k : ℕ) (bound : k ≤ N) :
    (1 ≤ k ∧ 3*cubes k=k+2) ↔ k=1 ∨ k.Prime ∧ k%6=1 := by
  apply classify
  · intro hk labels hit
    have ok (e : ℕ) (he : 24 ≤ e) : ¬ 10^e < k :=
      not_lt_of_ge ((bound.trans cap).trans (Nat.pow_le_pow_right (by decide) he))
    rcases inertMinimum k hk labels hit with even|odd
    · exact ok 29 (by decide) even.2.2
    · exact ok 235271 (by decide) odd.2.2
  · intro p m h hp hp3 hm labels hit
    rw [h] at bound
    rw [Check.complete cap bound hp hp3 hm labels hit] at cert
    contradiction

#print axioms fromCertificate

end CubicResidues
