import OMAReductions.R_oeis_a290281_R1_H1_R1_H2_R1
import Mathlib

/-!
# A totient bound from the Korselt divisibilities

No squarefreeness is used: even with up to **2048** distinct prime divisors,
`p - 1 ∣ n - 1` for each of them implies `n < 3 φ(n)` (at least two divisors).

Branch on membership of a few small primes. Each yes answer `p ∣ n`
eliminates every prime `q ≡ 1 [MOD p]`; a no answer eliminates p itself.
At a leaf, form a table of the smallest odd candidates. Its first 2048
entries dominate the true support in the product of `q/(q-1)` by a
finite rearrangement. Testing a candidate need not prove it prime: it
is enough never to discard a prime which could divide n. Each table's
cardinality and integer products are independently checked in the kernel.

Credit: @jmillertasirio
-/

open Finset
namespace KorseltSieve

private def fact : ℕ → ℕ := Nat.rec 1 fun i v => (i+1)*v

private def take (a b q : ℕ) : Bool :=
  if Nat.gcd q (fact (min 256 (q-1))) = 1 then
    decide (b%q ≠ 0 ∧ Nat.gcd a (q-1) = 1)
  else false

private def pack (a b : ℕ) : ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (0,1,1) fun i t =>
    let q := 2*i+3
    if take a b q then (t.1+1,t.2.1*q,t.2.2*(q-1)) else t

private def ok (a b k : ℕ) : Bool :=
  let r := pack a b k
  decide (2048 ≤ r.1 ∧ r.2.1 < 3*r.2.2)

private def factor (q : ℕ) : ℚ := (q : ℚ) / ((q-1:ℕ):ℚ)

private theorem anti {x y : ℕ} (hx : 1 < x) (h : x ≤ y) : factor y ≤ factor x := by
  have hy : 1 < y := by omega
  unfold factor
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hy) (by exact_mod_cast Nat.sub_pos_of_lt hx)]
  rw [Nat.cast_sub hx.le, Nat.cast_sub hy.le, Nat.cast_one]
  have : (x:ℚ) ≤ y := by exact_mod_cast h
  nlinarith

private theorem lower {x : ℕ} (hx : 1 < x) : 1 ≤ factor x := by
  rw [factor,le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hx),one_mul]
  exact_mod_cast Nat.sub_le x 1

-- Any primes not covered by T are at least as large as every element of T.
private theorem cover {S T : Finset ℕ} {d : ℕ} (hd : 1 < d) (card : S.card ≤ T.card)
    (small : ∀ q ∈ T, 1 < q ∧ q ≤ d) (large : ∀ q ∈ S, q ∉ T → d ≤ q) :
    (∏ q ∈ S, factor q) ≤ ∏ q ∈ T, factor q := by
  rw [← prod_inter_mul_prod_sdiff S T, ← prod_inter_mul_prod_sdiff T S,inter_comm T S]
  have pos : ∀ q ∈ T, 0 ≤ factor q := fun q h => zero_le_one.trans (lower (small q h).1)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun q h => pos q (mem_inter.mp h).2)
  calc
    _ ≤ ∏ _q ∈ S \ T, factor d := by
      apply prod_le_prod (fun q h => by unfold factor; positivity)
      intro q h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact anti hd (large q h₁ h₂)
    _ ≤ ∏ _q ∈ T \ S, factor d := by
      rw [prod_const, prod_const]
      exact pow_le_pow_right₀ (lower hd) (card_sdiff_le_card_sdiff_iff.mpr card)
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one.trans (lower hd))
      (fun q h => let g := small q (mem_sdiff.mp h).1; anti g.1 g.2)

private theorem quot_lt {S : Finset ℕ} (lo : ∀ q ∈ S, 1 < q)
    (bound : (∏ q ∈ S, q) < 3 * ∏ q ∈ S, (q-1)) :
    (∏ q ∈ S, factor q) < 3 := by
  have nz : 0 < ∏ q ∈ S, (q-1) := prod_pos fun q h => Nat.sub_pos_of_lt (lo q h)
  simp only [factor, prod_div_distrib, ← Nat.cast_prod (fun q : ℕ => q), ← Nat.cast_prod]
  rw [div_lt_iff₀ (by exact_mod_cast nz)]
  exact_mod_cast bound

private theorem totient {n : ℕ} (hn : 0 < n)
    (h : (∏ q ∈ n.primeFactors, factor q) < 3) : n < 3*n.totient := by
  have nz : 0 < ∏ q ∈ n.primeFactors, (q-1) :=
    prod_pos fun q h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  simp only [factor, prod_div_distrib, ← Nat.cast_prod (fun q : ℕ => q), ← Nat.cast_prod] at h
  rw [div_lt_iff₀ (by exact_mod_cast nz)] at h
  have h' : (∏ q ∈ n.primeFactors, q) < 3 * ∏ q ∈ n.primeFactors, (q-1) := by exact_mod_cast h
  have e := Nat.mul_lt_mul_of_pos_left h' (Nat.totient_pos.mpr hn)
  rw [Nat.totient_mul_prod_primeFactors, ← mul_assoc, mul_comm n.totient 3] at e
  exact (Nat.mul_lt_mul_right nz).mp e

private def table (a b : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => if take a b (2*k+3) then insert (2*k+3) (table a b k) else table a b k

private theorem size {a b k q : ℕ} (h : q ∈ table a b k) : 1 < q ∧ q ≤ 2*k+2 := by
  induction k with
  | zero => simp [table] at h
  | succ k ih =>
    rw [table] at h
    split at h
    · rcases mem_insert.mp h with rfl|hm
      · omega
      · specialize ih hm; omega
    · specialize ih h; omega

private theorem contains {a b k j : ℕ} (h : take a b (2*j+3) = true) (hj : j < k) :
    2*j+3 ∈ table a b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [table]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
    · split
      · exact mem_insert_of_mem (ih h')
      exact ih h'
    simp [h]

private theorem pack_ok (a b k : ℕ) : pack a b k =
    ((table a b k).card, ∏ q ∈ table a b k, q, ∏ q ∈ table a b k, (q-1)) := by
  induction k with
  | zero => simp [table,pack]
  | succ k ih =>
    have fresh : 2*k+3 ∉ table a b k := fun h => by have := size h; omega
    change (if take a b (2*k+3) then ((pack a b k).1+1, (pack a b k).2.1*(2*k+3),
      (pack a b k).2.2*(2*k+3-1)) else pack a b k) = _
    rw [table,ih]
    split
    · simp only [card_insert_of_notMem fresh, prod_insert fresh]; simp [mul_comm]
    · rfl

private theorem fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => change (k+1)*fact k = _; rw [ih,Nat.factorial_succ]

private theorem allowed {a b q : ℕ} (hq : q.Prime) (ha : a.Coprime (q-1)) (hb : ¬ q ∣ b) :
    take a b q = true := by
  have f : q.Coprime (min 256 (q-1)).factorial :=
    hq.coprime_iff_not_dvd.mpr (fun h => by have := hq.dvd_factorial.mp h; have := hq.two_le; omega)
  rw [take,fact_eq,if_pos (show Nat.gcd _ _ = 1 from f),decide_eq_true_eq]
  exact ⟨fun e => hb (Nat.dvd_of_mod_eq_zero e),ha⟩

-- `a` is a product of selected divisors, `b` a product of rejected divisors.
private def Goal (a b : ℕ) : Prop := ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ 2048 →
  (∀ p ∈ n.primeFactors, 3 ≤ p ∧ n.Coprime (p-1) ∧ a.Coprime (p-1) ∧ ¬p ∣ b) → n < 3*n.totient

private theorem split (a b p : ℕ) (hp : p.Prime) (yes : Goal (a*p) b) (no : Goal a (b*p)) : Goal a b := by
  intro n hn hc hs
  by_cases e : p ∣ n
  · apply yes n hn hc
    intro q hq
    obtain ⟨l,r,s,t⟩ := hs q hq
    exact ⟨l,r,Nat.coprime_mul_iff_left.mpr ⟨s,r.of_dvd_left e⟩,t⟩
  apply no n hn hc
  intro q hq
  obtain ⟨l,r,s,t⟩ := hs q hq
  refine ⟨l,r,s,fun h => ?_⟩
  -- Branching below uses primes only.
  have d := ((Nat.prime_of_mem_primeFactors hq).dvd_mul.mp h).resolve_left t
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp d
  exact e (eq ▸ Nat.dvd_of_mem_primeFactors hq)

private theorem leaf (a b k : ℕ) (certificate : ok a b k = true) : Goal a b := by
  intro n hn hc hs
  simp only [ok,pack_ok,decide_eq_true_eq] at certificate
  apply totient hn
  refine lt_of_le_of_lt (cover (d:=2*k+2) (by omega) (hc.trans certificate.1)
    (fun _ h => size h) ?_) (quot_lt (fun _ h => (size h).1) certificate.2)
  intro q hq ne
  obtain ⟨l,_,s,t⟩ := hs q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have ho := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho
  by_contra! h
  let j := (q-3)/2
  have hj : q = 2*j+3 := by unfold j; omega
  have u := allowed hp s t
  rw [hj] at ne u
  exact ne (contains u (by unfold j; omega))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c1 : ok 170085 1 31298 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c2 : ok 5865 29 29999 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c3 : ok 7395 23 29723 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c4 : ok 255 667 28589 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c5 : ok 345 17 28004 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c6 : ok 15 391 26663 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c7 : ok 33 5 21749 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c8 : ok 3 55 19355 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c9 : ok 7378965685 3 20771 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c10 : ok 125067215 177 20414 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c11 : ok 3380195 111 19854 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c12 : ok 5437705 69 19451 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c13 : ok 146965 2553 18846 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c14 : ok 177905 57 18656 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c15 : ok 7735 1311 17798 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c16 : ok 198835 51 18528 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c17 : ok 8645 1173 17669 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c18 : ok 455 969 16623 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c19 : ok 260015 39 18068 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c20 : ok 11305 897 17163 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c21 : ok 13685 741 16931 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c22 : ok 595 17043 16181 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c23 : ok 15295 663 16869 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c24 : ok 665 15249 16071 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c25 : ok 35 12597 15101 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c26 : ok 482885 21 16304 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c27 : ok 20995 483 15573 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c28 : ok 25415 399 15381 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c29 : ok 1105 9177 14643 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c30 : ok 28405 357 15258 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c31 : ok 1235 8211 14504 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c32 : ok 65 6783 13629 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c33 : ok 37145 273 14876 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c34 : ok 1615 6279 14154 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c35 : ok 85 5187 13256 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c36 : ok 2185 4641 13886 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c37 : ok 95 106743 13173 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c38 : ok 5 88179 12374 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c39 : ok 10023013 15 16176 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c40 : ok 323323 465 15560 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c41 : ok 17017 285 14589 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c42 : ok 19019 255 14466 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c43 : ok 1001 4845 13619 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c44 : ok 24871 195 14100 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c45 : ok 1309 3705 13229 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c46 : ok 1463 3315 13158 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c47 : ok 77 62985 12315 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c48 : ok 676039 165 14466 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c49 : ok 29393 3795 13836 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c50 : ok 1547 3135 12969 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c51 : ok 39767 2805 13508 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c52 : ok 1729 64515 12846 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c53 : ok 91 53295 12048 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c54 : ok 52003 2145 13185 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c55 : ok 2261 49335 12543 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c56 : ok 119 40755 11769 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c57 : ok 133 36465 11646 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c58 : ok 7 692835 10988 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c59 : ok 1339481 105 13295 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c60 : ok 46189 3045 12770 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c61 : ok 2431 1995 11958 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c62 : ok 2717 1785 11838 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c63 : ok 143 33915 11123 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c64 : ok 103037 1365 12011 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c65 : ok 3553 39585 11510 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c66 : ok 187 25935 10869 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c67 : ok 209 23205 10746 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c68 : ok 11 440895 10074 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c69 : ok 96577 1155 11886 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c70 : ok 4199 26565 11318 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c71 : ok 5083 21945 11195 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c72 : ok 221 504735 10691 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c73 : ok 5681 19635 11046 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c74 : ok 247 451605 10509 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c75 : ok 13 373065 9896 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c76 : ok 7429 15015 10784 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c77 : ok 323 345345 10266 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c78 : ok 391 285285 10161 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c79 : ok 17 6561555 9695 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c80 : ok 437 255255 10035 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c81 : ok 19 5870865 9560 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem c82 : ok 1 4849845 8964 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem root : Goal 1 1 :=
  (split 1 1 3 (by decide +kernel)
  (split 3 1 5 (by decide +kernel)
  (split 15 1 17 (by decide +kernel)
  (split 255 1 23 (by decide +kernel)
  (split 5865 1 29 (by decide +kernel)
  (leaf 170085 1 31298 c1)
  (leaf 5865 29 29999 c2))
  (split 255 23 29 (by decide +kernel)
  (leaf 7395 23 29723 c3)
  (leaf 255 667 28589 c4)))
  (split 15 17 23 (by decide +kernel)
  (leaf 345 17 28004 c5)
  (leaf 15 391 26663 c6)))
  (split 3 5 11 (by decide +kernel)
  (leaf 33 5 21749 c7)
  (leaf 3 55 19355 c8)))
  (split 1 3 5 (by decide +kernel)
  (split 5 3 7 (by decide +kernel)
  (split 35 3 13 (by decide +kernel)
  (split 455 3 17 (by decide +kernel)
  (split 7735 3 19 (by decide +kernel)
  (split 146965 3 23 (by decide +kernel)
  (split 3380195 3 37 (by decide +kernel)
  (split 125067215 3 59 (by decide +kernel)
  (leaf 7378965685 3 20771 c9)
  (leaf 125067215 177 20414 c10))
  (leaf 3380195 111 19854 c11))
  (split 146965 69 37 (by decide +kernel)
  (leaf 5437705 69 19451 c12)
  (leaf 146965 2553 18846 c13)))
  (split 7735 57 23 (by decide +kernel)
  (leaf 177905 57 18656 c14)
  (leaf 7735 1311 17798 c15)))
  (split 455 51 19 (by decide +kernel)
  (split 8645 51 23 (by decide +kernel)
  (leaf 198835 51 18528 c16)
  (leaf 8645 1173 17669 c17))
  (leaf 455 969 16623 c18)))
  (split 35 39 17 (by decide +kernel)
  (split 595 39 19 (by decide +kernel)
  (split 11305 39 23 (by decide +kernel)
  (leaf 260015 39 18068 c19)
  (leaf 11305 897 17163 c20))
  (split 595 741 23 (by decide +kernel)
  (leaf 13685 741 16931 c21)
  (leaf 595 17043 16181 c22)))
  (split 35 663 19 (by decide +kernel)
  (split 665 663 23 (by decide +kernel)
  (leaf 15295 663 16869 c23)
  (leaf 665 15249 16071 c24))
  (leaf 35 12597 15101 c25))))
  (split 5 21 13 (by decide +kernel)
  (split 65 21 17 (by decide +kernel)
  (split 1105 21 19 (by decide +kernel)
  (split 20995 21 23 (by decide +kernel)
  (leaf 482885 21 16304 c26)
  (leaf 20995 483 15573 c27))
  (split 1105 399 23 (by decide +kernel)
  (leaf 25415 399 15381 c28)
  (leaf 1105 9177 14643 c29)))
  (split 65 357 19 (by decide +kernel)
  (split 1235 357 23 (by decide +kernel)
  (leaf 28405 357 15258 c30)
  (leaf 1235 8211 14504 c31))
  (leaf 65 6783 13629 c32)))
  (split 5 273 17 (by decide +kernel)
  (split 85 273 19 (by decide +kernel)
  (split 1615 273 23 (by decide +kernel)
  (leaf 37145 273 14876 c33)
  (leaf 1615 6279 14154 c34))
  (leaf 85 5187 13256 c35))
  (split 5 4641 19 (by decide +kernel)
  (split 95 4641 23 (by decide +kernel)
  (leaf 2185 4641 13886 c36)
  (leaf 95 106743 13173 c37))
  (leaf 5 88179 12374 c38)))))
  (split 1 15 7 (by decide +kernel)
  (split 7 15 11 (by decide +kernel)
  (split 77 15 13 (by decide +kernel)
  (split 1001 15 17 (by decide +kernel)
  (split 17017 15 19 (by decide +kernel)
  (split 323323 15 31 (by decide +kernel)
  (leaf 10023013 15 16176 c39)
  (leaf 323323 465 15560 c40))
  (leaf 17017 285 14589 c41))
  (split 1001 255 19 (by decide +kernel)
  (leaf 19019 255 14466 c42)
  (leaf 1001 4845 13619 c43)))
  (split 77 195 17 (by decide +kernel)
  (split 1309 195 19 (by decide +kernel)
  (leaf 24871 195 14100 c44)
  (leaf 1309 3705 13229 c45))
  (split 77 3315 19 (by decide +kernel)
  (leaf 1463 3315 13158 c46)
  (leaf 77 62985 12315 c47))))
  (split 7 165 13 (by decide +kernel)
  (split 91 165 17 (by decide +kernel)
  (split 1547 165 19 (by decide +kernel)
  (split 29393 165 23 (by decide +kernel)
  (leaf 676039 165 14466 c48)
  (leaf 29393 3795 13836 c49))
  (leaf 1547 3135 12969 c50))
  (split 91 2805 19 (by decide +kernel)
  (split 1729 2805 23 (by decide +kernel)
  (leaf 39767 2805 13508 c51)
  (leaf 1729 64515 12846 c52))
  (leaf 91 53295 12048 c53)))
  (split 7 2145 17 (by decide +kernel)
  (split 119 2145 19 (by decide +kernel)
  (split 2261 2145 23 (by decide +kernel)
  (leaf 52003 2145 13185 c54)
  (leaf 2261 49335 12543 c55))
  (leaf 119 40755 11769 c56))
  (split 7 36465 19 (by decide +kernel)
  (leaf 133 36465 11646 c57)
  (leaf 7 692835 10988 c58)))))
  (split 1 105 11 (by decide +kernel)
  (split 11 105 13 (by decide +kernel)
  (split 143 105 17 (by decide +kernel)
  (split 2431 105 19 (by decide +kernel)
  (split 46189 105 29 (by decide +kernel)
  (leaf 1339481 105 13295 c59)
  (leaf 46189 3045 12770 c60))
  (leaf 2431 1995 11958 c61))
  (split 143 1785 19 (by decide +kernel)
  (leaf 2717 1785 11838 c62)
  (leaf 143 33915 11123 c63)))
  (split 11 1365 17 (by decide +kernel)
  (split 187 1365 19 (by decide +kernel)
  (split 3553 1365 29 (by decide +kernel)
  (leaf 103037 1365 12011 c64)
  (leaf 3553 39585 11510 c65))
  (leaf 187 25935 10869 c66))
  (split 11 23205 19 (by decide +kernel)
  (leaf 209 23205 10746 c67)
  (leaf 11 440895 10074 c68))))
  (split 1 1155 13 (by decide +kernel)
  (split 13 1155 17 (by decide +kernel)
  (split 221 1155 19 (by decide +kernel)
  (split 4199 1155 23 (by decide +kernel)
  (leaf 96577 1155 11886 c69)
  (leaf 4199 26565 11318 c70))
  (split 221 21945 23 (by decide +kernel)
  (leaf 5083 21945 11195 c71)
  (leaf 221 504735 10691 c72)))
  (split 13 19635 19 (by decide +kernel)
  (split 247 19635 23 (by decide +kernel)
  (leaf 5681 19635 11046 c73)
  (leaf 247 451605 10509 c74))
  (leaf 13 373065 9896 c75)))
  (split 1 15015 17 (by decide +kernel)
  (split 17 15015 19 (by decide +kernel)
  (split 323 15015 23 (by decide +kernel)
  (leaf 7429 15015 10784 c76)
  (leaf 323 345345 10266 c77))
  (split 17 285285 23 (by decide +kernel)
  (leaf 391 285285 10161 c78)
  (leaf 17 6561555 9695 c79)))
  (split 1 255255 19 (by decide +kernel)
  (split 19 255255 23 (by decide +kernel)
  (leaf 437 255255 10035 c80)
  (leaf 19 5870865 9560 c81))
  (leaf 1 4849845 8964 c82))))))))

/-- No squarefreeness needed: the Korselt divisibilities alone suffice. -/
theorem bound (n : ℕ) (hl : 2 ≤ n.primeFactors.card) (hu : n.primeFactors.card ≤ 2048)
    (hd : ∀ q ∈ n.primeFactors, q-1 ∣ n-1) : n < 3*n.totient := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hl)
  have hc : n.Coprime (n-1) := (Nat.coprime_self_sub_right hn).mpr (by simp)
  have odd : ¬2 ∣ n := by
    intro he
    have eq : ∀ p ∈ n.primeFactors, p = 2 := by
      intro p hp
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd' with h|h
      · exact h
      rw [Nat.odd_iff] at h
      have e : 2 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact False.elim (Nat.prime_two.not_dvd_one
        (by rw [← show Nat.gcd n (n-1) = 1 from hc]; exact Nat.dvd_gcd he (e.trans (hd p hp))))
    have : n.primeFactors.card ≤ 1 := card_le_one.mpr fun p hp q hq => (eq p hp).trans (eq q hq).symm
    omega
  apply root n hn hu
  intro q hq
  have pr := Nat.prime_of_mem_primeFactors hq
  have ne : q ≠ 2 := fun e => odd (e ▸ Nat.dvd_of_mem_primeFactors hq)
  exact ⟨by have := pr.two_le; omega, hc.of_dvd_right (hd q hq), by simp, pr.not_dvd_one⟩

end KorseltSieve

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H2_R1.H1 := by
  intro n _ hl hu hd
  exact KorseltSieve.bound n hl (by omega) hd
