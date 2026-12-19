import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# A246133: the multi-prime digit sieve below ten million

Starting with the least prime p, enumerate the cofactor n/p by prefixes,
appending only digits d with 2d < p. Carry along the partial product of
central binomial coefficients modulo p. Leading and trailing zero digits
are harmless, so n/p works even when the valuation of p exceeds one.

At the leaves, remove powers of p and try the digit tests in other prime
bases dividing n. A factorial gcd shortcuts trial division. `survivors`
shows only eight possible inputs remain, including 787 * 2543. Each is
excluded by one central binomial coefficient modulo a prime cube.

No table of prime factors or binomial coefficients is imported. All
finite Boolean checks are by kernel reduction.
Credit: @jmillertasirio
-/

namespace BinomialSieve

private def cb : ℕ → ℕ := Nat.rec 1 (fun i v => 2 * (2*i+1) * v / (i+1))

private def score (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun _ recu x =>
    if x = 0 then 1 else if 2*(x%p) < p then (cb (x%p) * recu (x/p)) % p else 0)

private def strip (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec id (fun _ recu x => if x%p = 0 then recu (x/p) else x)

private def seek (x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun _ recu i =>
    if x < i*i then x else if x%i = 0 then i else recu (i+1))

private def fac : ℕ → ℕ := Nat.rec 1 (fun i t => (i+1)*t)

private def dismiss (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ recu x =>
    let q := if x ≤ 4000000 ∧ Nat.gcd x (fac 2000) = 1 then x else seek x 1900 2
    if q < 2 then false else if score q 24 n != 2 then true else recu (strip q 24 x))

private def exceptions : List ℕ :=
  [333, 27173, 30899, 61479, 115625, 708831, 2001341, 2126493]

private def classify (p n : ℕ) : Bool :=
  let x := strip p 24 n
  x == 1 || dismiss n 4 x || exceptions.contains n

private def every (k : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i t => f i && t) k

private def branch (p : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x v => if v = 2 ∧ p ≤ x ∧ x%2 = 1 then classify p (p*x) else true)
    (fun k recu x v =>
      every (min (p/2+1) (9999999 / p^(k+1) + 1 - p*x)) (fun d =>
        recu (p*x+d) (v * cb d % p)))

private def run (p : ℕ) : Bool :=
  if seek p 60 2 = 1 ∨ seek p 60 2 = p then branch p 10 0 1 else true

private theorem cb_eq (i : ℕ) : cb i = Nat.centralBinom i := by
  induction i with
  | zero => exact Nat.centralBinom_zero.symm
  | succ i ih =>
    change 2 * (2*i+1) * cb i / (i+1) = _
    rw [ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (by omega)]

private def Good (p x : ℕ) := ∀ d ∈ Nat.digits p x, 2*d < p
private def wt (p x : ℕ) := ((Nat.digits p x).map Nat.centralBinom).prod % p

private theorem step {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    (Good p x ↔ 2*(x%p) < p ∧ Good p (x/p)) ∧
    wt p x = wt p (x/p) * cb (x%p) % p := by
  rcases x.eq_zero_or_pos with rfl|hx
  · simp [Good,wt,cb_eq]; omega
  simp only [Good,wt,Nat.digits_of_two_le_of_pos hp hx,List.mem_cons, List.map_cons,
    List.prod_cons,cb_eq, Nat.mod_mul_mod]
  exact ⟨⟨fun h => ⟨h _ (.inl rfl),fun d hd => h d (.inr hd)⟩, by
    rintro ⟨h,hh⟩ d (rfl|hd); exact h; exact hh d hd⟩,by rw [mul_comm]⟩

private theorem tailGood {p x : ℕ} (hp : 2 ≤ p) (hx : Good p x) (k : ℕ) :
    Good p (x / p^k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (((step hp _).1).mp ih).2

private theorem zeros {p : ℕ} (hp : 2 ≤ p) (x k : ℕ) :
    (Good p (p^k*x) ↔ Good p x) ∧ wt p (p^k*x) = wt p x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, (step hp _).1, (step hp (p*(_*_))).2]
    simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (show 0 < p by omega),
      cb_eq,Nat.centralBinom_zero,mul_zero,zero_lt_two.trans_le hp,true_and,mul_one]
    simpa only [wt, Nat.mod_mod] using ih

private theorem score_eq {p x k : ℕ} (hp : 2 ≤ p) (hx : Good p x) (hb : x < p^k) :
    score p k x = wt p x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hb
    rw [show x = 0 by omega]; change 1 = _; simp [wt,Nat.mod_eq_of_lt (show 1 < p by omega)]
  | succ k ih =>
    change (if x = 0 then 1 else if 2*(x%p) < p then (cb (x%p) * score p k (x/p)) % p else 0) = _
    by_cases z : x = 0
    · simp [z,wt,Nat.mod_eq_of_lt (show 1 < p by omega)]
    have h := (step hp x).1.mp hx
    rw [if_neg z, if_pos h.1, ih h.2 ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])),
      (step hp x).2,mul_comm]

private theorem strip_eq (p x k : ℕ) : ∃ j : ℕ, x = p^j * strip p k x := by
  induction k generalizing x with
  | zero => exact ⟨0,by simp [strip]⟩
  | succ k ih =>
    change ∃ j : ℕ, x = p^j * (if x%p = 0 then strip p k (x/p) else x)
    by_cases hd : x % p = 0
    · obtain ⟨j, hj⟩ := ih (x/p)
      exact ⟨j+1,by rw [if_pos hd,pow_succ',mul_assoc,← hj, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]⟩
    exact ⟨0,by simp [hd]⟩

private theorem seek_eq {x i : ℕ} (hx : 1 < x) (lo : 2 ≤ i) (hi : i ≤ x.minFac) (k : ℕ) :
    seek x k i = 1 ∨ seek x k i = x.minFac := by
  induction k generalizing i with
  | zero => exact .inl rfl
  | succ k ih =>
    change (let z := if x < i*i then x else if x%i = 0 then i else seek x k (i+1)
            z = 1 ∨ z = x.minFac)
    dsimp only
    split
    · rename_i h
      right; symm; suffices hpr : Nat.Prime x from (Nat.prime_def_minFac.mp hpr).2
      by_contra hn
      have h' := Nat.minFac_sq_le_self (show 0 < x by omega) hn
      rw [sq] at h'; exact h.not_ge ((Nat.mul_le_mul hi hi).trans h')
    · split
      · rename_i h
        exact .inr (le_antisymm hi (Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero h)))
      · rename_i h
        apply ih (by omega)
        have : i ≠ x.minFac := fun e => h (e.symm ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
        omega

private theorem fac_eq (k : ℕ) : fac k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => change (k+1)*fac k = _; rw [ih,Nat.factorial_succ]

private theorem finder {x : ℕ} (hx : 0 < x) :
    let q := if x ≤ 4000000 ∧ Nat.gcd x (fac 2000) = 1 then x else seek x 1900 2
    2 ≤ q → q.Prime ∧ q ∣ x := by
  rcases eq_or_lt_of_le (show 1 ≤ x by omega) with he | ht
  · subst x; decide +kernel
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  dsimp only
  split
  · rename_i h
    intro _; refine ⟨?_,dvd_refl _⟩
    by_contra hn
    have hf := Nat.minFac_sq_le_self hx hn
    have hl : x.minFac ≤ 2000 := by nlinarith [h.1]
    have d := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hp.pos hl)
    rw [← fac_eq,h.2] at d; exact hp.not_dvd_one d
  · rcases seek_eq ht le_rfl hp.two_le 1900 with he | he
    · omega
    · rw [he]; exact fun _ => ⟨hp,Nat.minFac_dvd _⟩

private def Conditions (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → Good p n ∧ wt p n = 2

private theorem dismiss_false {x n k : ℕ} (hn : 1 < n) (hu : n < 10000000)
    (hc : Conditions n) (hd : x ∣ n) : dismiss n k x = false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    let q := if x ≤ 4000000 ∧ Nat.gcd x (fac 2000) = 1 then x else seek x 1900 2
    change (if q < 2 then false else if score q 24 n != 2 then true else dismiss n k (strip q 24 x)) = _
    by_cases h : q < 2
    · simp [h]
    have hp : 2 ≤ q := by omega
    obtain ⟨hq,dq⟩ := finder (Nat.pos_of_dvd_of_pos hd (by omega)) hp
    have c := hc q hq (dq.trans hd)
    have ub : n < q^24 := lt_of_lt_of_le (show n < 2^24 by omega) (Nat.pow_le_pow_left hp 24)
    obtain ⟨j,hj⟩ := strip_eq q x 24
    have dd : strip q 24 x ∣ x := ⟨q^j,by rw [mul_comm]; exact hj⟩
    simp [h, score_eq hp c.1 ub, c.2, ih (dd.trans hd)]

private theorem every_ok {k : ℕ} {f : ℕ → Bool} (e : every k f = true) {i : ℕ}
    (hi : i < k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (f k && every k f) = true at e
    rw [Bool.and_eq_true] at e
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|lt
    · exact e.1
    exact ih e.2 lt

private theorem tree_ok {p x : ℕ} (hp : 2 ≤ p) (hg : Good p x) (ub : p*x ≤ 9999999)
    (k : ℕ) (t : branch p k (x / p^k) (wt p (x / p^k)) = true)
    (hv : wt p x = 2) (lo : p ≤ x) (odd : x%2 = 1) : classify p (p*x) = true := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.div_one] at t
    change (if wt p x = 2 ∧ p ≤ x ∧ x%2 = 1 then classify p (p*x) else true) = true at t
    rwa [if_pos ⟨hv,lo,odd⟩] at t
  | succ k ih =>
    apply ih
    let y := x / p^k
    have e : x / p^(k+1) = y / p := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [e] at t
    change every (min (p/2+1) (9999999 / p^(k+1) + 1 - p*(y/p))) (fun d =>
      branch p k (p*(y/p)+d) (wt p (y/p) * cb d % p)) = true at t
    have yy : y ≤ 9999999 / p^(k+1) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [pow_succ,← mul_assoc,mul_comm _ p]
      exact (Nat.mul_le_mul_left p (Nat.div_mul_le_self x (p^k))).trans ub
    have h := (step hp y).1.mp (tailGood hp hg k)
    have e' := Nat.div_add_mod y p
    have r := every_ok t (i:=y%p) (by apply lt_min <;> omega)
    rw [e',← (step hp y).2] at r
    exact r

private def ternary (i : ℕ) := branch 3 11 i (score 3 24 i)
private def batch (i : ℕ) := every 8 fun j => run (2*(32+8*i+j)+5)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem small3 (i : Fin 19) : ternary i = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem small (i : Fin 32) : run (2*(i:ℕ)+5) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem large (i : Fin 196) : batch i = true := by
  fin_cases i <;> decide +kernel

private theorem initial {p x : ℕ} (hp : p.Prime) (lo : 3 ≤ p) (hi : p ≤ 3163)
    (hg : Good p x) (ub : p*x ≤ 9999999) (hv : wt p x = 2) (lx : p ≤ x) (odd : x%2 = 1) :
    classify p (p*x) = true := by
  by_cases h : p = 3
  · subst p
    let y := x / 3^11
    have gy : Good 3 y := tailGood hp.two_le hg 11
    have t : branch 3 11 y (score 3 24 y) = true := small3 ⟨y,by unfold y; omega⟩
    rw [score_eq hp.two_le gy (show y < 3^24 by unfold y; omega)] at t
    exact tree_ok hp.two_le hg ub 11 t hv lx odd
  have hp' : 5 ≤ p := by
    have w := hp.eq_two_or_odd'; rw [Nat.odd_iff] at w; omega
  obtain ⟨i,e⟩ : ∃ i : ℕ, p = 2*i+5 := by
    have w := hp.eq_two_or_odd'; rw [Nat.odd_iff] at w; exact ⟨(p-5)/2,by omega⟩
  have t : run p = true := by
    by_cases a : i < 32
    · rw [e]; exact small ⟨i,a⟩
    let r := (i-32)/8
    let j := (i-32)%8
    have u := large ⟨r,by unfold r; omega⟩
    have z : run (2*(32+8*r+j)+5) = true := every_ok (k:=8)
      (f:=fun j => run (2*(32+8*r+j)+5)) u (i:=j) (by unfold j; omega)
    rwa [show 2*(32+8*r+j)+5 = p by unfold r j; omega] at z
  have m := (Nat.prime_def_minFac.mp hp).2
  have z := seek_eq hp.one_lt le_rfl (show 2 ≤ p.minFac by omega) 60
  rw [m] at z
  rw [run,if_pos z] at t
  have hx : x ≤ 9999999 := (Nat.le_mul_of_pos_left x hp.pos).trans ub
  have lt : x < p^10 := lt_of_lt_of_le (show x < 5^10 by nlinarith) (Nat.pow_le_pow_left hp' _)
  apply tree_ok hp.two_le hg ub 10 _ hv lx odd
  rw [Nat.div_eq_of_lt lt]
  have c : wt p 0 = 1 := by simp [wt,Nat.mod_eq_of_lt hp.one_lt]
  rwa [c]

/-- Exhaustion using just the carry and digit product conditions. -/
theorem survivors (n : ℕ) (ho : Odd n) (hn : 1 < n) (ub : n < 10000000) (np : ¬ IsPrimePow n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) :
    n ∈ [333, 27173, 30899, 61479, 115625, 708831, 2001341, 2126493] := by
  have h : Conditions n := by
    intro p hp hd
    have h3 : 2 < p := by
      have := hp.two_le
      have nd : ¬2 ∣ n := fun d => by have := Nat.mod_eq_zero_of_dvd d; rw [Nat.odd_iff] at ho; omega
      exact lt_of_le_of_ne this (by rintro rfl; exact nd hd)
    obtain ⟨g,v⟩ := hc p hp hd
    have z := zeros hp.two_le (n / p ^ n.factorization p) (n.factorization p)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at z
    rw [z.1,z.2]
    exact ⟨g, Eq.trans v (Nat.mod_eq_of_lt h3)⟩
  let p := n.minFac
  have hn' : ¬ n.Prime := fun r => np ⟨n,1,Nat.prime_iff.mp r,by decide,pow_one _⟩
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  let x := n / p
  have e : p*x = n := Nat.mul_div_cancel' hd
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hn'
  have hu : p ≤ 3163 := by nlinarith
  have lx : p ≤ x := Nat.minFac_le_div (by omega) hn'
  rw [Nat.odd_iff] at ho
  have oo : n%2 = p%2 * (x%2) % 2 := by rw [← Nat.mul_mod, e]
  have ox : x%2 = 1 := by by_contra ne; rw [show x%2=0 by omega,mul_zero] at oo; omega
  have hl : 3 ≤ p := by
    have := hp.two_le
    have ne : p ≠ 2 := by intro h2; rw [h2] at hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    omega
  have hpx := h p hp hd
  have z := zeros hp.two_le x 1
  rw [pow_one,e] at z
  have c := initial hp hl hu (z.1.mp hpx.1) (by omega) (z.2.symm.trans hpx.2) lx ox
  rw [e] at c
  obtain ⟨j,hj⟩ := strip_eq p n 24
  have d : strip p 24 n ∣ n := ⟨p^j, by rw [mul_comm]; exact hj⟩
  have ne : strip p 24 n ≠ 1 := by
    intro eq
    rw [eq,mul_one] at hj
    exact np ⟨p,j,Nat.prime_iff.mp hp,Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega),hj.symm⟩
  simpa [classify,ne,dismiss_false hn ub h d,exceptions] using c

private theorem obstruction {n : ℕ} (p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (eq : n = p^e*t) (ht : 0 < t) (hd : ¬p ∣ t) (hv : cb t % p^3 ≠ 2 % p^3)
    (hc : ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n →
      Nat.centralBinom (n / q ^ n.factorization q) ≡ 2 [MOD q ^ 3]) : False := by
  subst n
  have hh := hc p hp hp5 (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _)
  have val : (p^e*t).factorization p = e := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ht.ne',Nat.factorization_pow]
    simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd hd]
  rw [val,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at hh
  rw [cb_eq] at hv
  exact hv hh

end BinomialSieve

open BinomialSieve

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n ho hn ub np hc cu
  have he := survivors n ho hn ub np hc
  simp only [List.mem_cons,List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine obstruction 37 1 9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 937 1 29 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 53 2 11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 23 1 2673 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 5 5 37 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 2917 1 243 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 2543 1 787 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
  · refine obstruction 2917 1 729 ?_ ?_ ?_ ?_ ?_ ?_ ?_ cu <;> decide +kernel
