import OMAReductions.R_oeis_a356295_R1_H2_R1
import Mathlib

/-!
# A356295: the noncube exceptions through 78526384

One bit per integer, in blocks of 2^20. Start with the primes *and zero*,
so translating by t³ includes the pure cube as well as the prime sums.
The shifts use at most two input blocks. Complement the union of the
429 translates, clip at the inclusive endpoint, and count set bits by
bisecting nonempty words. We also locate the final exception exactly.

The 75 prime words are cached with eval% but each is checked against its
definition by kernel reduction. No external data are needed.
Credit: @jmillertasirio
-/

namespace CubeHoles
open Finset

-- Prime sieve adapted from my submission #314869.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/314846 (comb)
-- For d>0 the binary expansion is a 1 every d places, k times.
private def comb (d k : ℕ) : ℕ := ((1 <<< (k*d)) - 1) / ((1 <<< d) - 1)

private theorem comb_mul {d : ℕ} (_hd : 0 < d) (k : ℕ) :
    comb d k * (2^d - 1) = 2^(k*d) - 1 := by
  have h : 2^d - 1 ∣ 2^(k*d) - 1 := by
    rw [Nat.mul_comm k, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
  simp only [comb, Nat.one_shiftLeft, Nat.div_mul_cancel h]

private theorem comb_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    comb d (k+1) = (comb d k <<< d) ||| 1 := by
  have hp : 1 < 2^d := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne'
  rw [← Nat.shiftLeft_add_eq_or_of_lt hp, Nat.shiftLeft_eq]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d - 1 by omega)
  rw [comb_mul hd, Nat.succ_mul, pow_add, add_mul, one_mul, Nat.mul_right_comm, comb_mul hd]
  have : 0 < 2^(k*d) := by positivity
  rw [Nat.sub_mul, one_mul]
  have h := Nat.mul_le_mul_right (2^d) this
  change 1 * 2^d ≤ _ at h
  rw [one_mul] at h
  omega

private theorem teeth {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (comb d k).testBit i = true ↔ d ∣ i ∧ i < k*d := by
  induction k generalizing i with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.succ_mul]
    constructor
    · rintro (⟨h,hdi,hlt⟩|rfl)
      · exact ⟨(Nat.dvd_sub_iff_left h (dvd_refl d)).mp hdi,by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨hdi,hi⟩
      by_cases hz : i = 0
      · exact Or.inr hz
      have h := Nat.le_of_dvd (by omega : 0 < i) hdi
      exact Or.inl ⟨h,Nat.dvd_sub hdi (dvd_refl _),by omega⟩

private def line (N d : ℕ) := comb d (N/d+1) <<< (2*d)

private theorem line_bit {N i d : ℕ} (hi : i < N) (hd : 0 < d) :
    (line N d).testBit i = true ↔ 2*d ≤ i ∧ d ∣ i := by
  rw [line, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, teeth hd]
  have ht : N < (N/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have h2 : d ∣ 2*d := dvd_mul_left _ _
  constructor
  · rintro ⟨h,hdi,-⟩
    exact ⟨h,(Nat.dvd_sub_iff_left h h2).mp hdi⟩
  · rintro ⟨h,hdi⟩
    exact ⟨h,Nat.dvd_sub hdi h2,by omega⟩

-- Sieve from 2 through k+1. A set bit means composite, so only
-- still-clear positions have to contribute a new line of multiples.
private def sieve (N : ℕ) : ℕ → ℕ :=
  Nat.rec 3 (fun i a => if Nat.beq (a &&& (1 <<< (i+2))) 0 then a ||| line N (i+2) else a)

private theorem sieve_succ (N k : ℕ) :
    sieve N (k+1) = if Nat.beq (sieve N k &&& (1 <<< (k+2))) 0 then
      sieve N k ||| line N (k+2) else sieve N k := rfl

private theorem survives {N i : ℕ} (hi : i < N) (hp : i.Prime) (k : ℕ) :
    (sieve N k).testBit i = false := by
  induction k with
  | zero =>
    have h : 2^2 ≤ 2^i := Nat.pow_le_pow_right (by decide) hp.two_le
    exact Nat.testBit_lt_two_pow (show 3 < 2^i by omega)
  | succ k ih =>
    rw [sieve_succ]
    split
    · rw [Nat.testBit_or, ih, Bool.false_or, Bool.eq_false_iff, ne_eq, line_bit hi (by omega)]
      rintro ⟨hle,hd⟩
      have := (Nat.prime_def_lt.mp hp).2 (k+2) (by omega) hd
      omega
    · exact ih

private theorem crossed {N i : ℕ} (hi : i < N) (h2 : 2 ≤ i) (hc : ¬ i.Prime)
    (k : ℕ) (h : i.minFac ≤ k+1) : (sieve N k).testBit i = true := by
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := hp.two_le
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sieve_succ]
    by_cases prev : i.minFac ≤ k+1
    · split <;> simp [ih prev]
    have he : k+2 = i.minFac := by omega
    have hmul := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.minFac_le_div (by omega) hc)
    have hle := (Nat.mul_le_mul_right i.minFac hd).trans hmul
    have hb := survives (show i.minFac < N by omega) hp k
    have ht : (sieve N k &&& (1 <<< (k+2))) = 0 := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow, he, hb]
      simp
    rw [if_pos (Nat.beq_eq.mpr ht), Nat.testBit_or, Bool.or_eq_true]
    right
    rw [he, line_bit hi hp.pos]
    exact ⟨hle,Nat.minFac_dvd i⟩

private def bits (N k : ℕ) := ((1 <<< N) - 1) ^^^ (sieve N k % (1 <<< N))

private def Correct (a N : ℕ) := ∀ i, 2 ≤ i → i < N → (a.testBit i = true ↔ i.Prime)

private theorem bits_ok (N k : ℕ) (hlen : N ≤ (k+2)^2) : Correct (bits N k) N := by
  intro i h2 hi
  have hbit : ((1 <<< N : ℕ) - 1).testBit i = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  rw [bits, Nat.testBit_xor, hbit, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hi,
    Bool.true_and]
  by_cases hp : i.Prime
  · simp [hp, survives hi hp k]
  · have hk : i.minFac ≤ k+1 := by
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      by_contra! hn
      have hm := Nat.pow_le_pow_left (show k+2 ≤ i.minFac by omega) 2
      omega
    simp [hp,crossed hi h2 hp k hk]

private def small := eval% bits 10000 100
private def mark (p : ℕ) := Nat.beq (small &&& (1 <<< p)) 0 == false

private def W : ℕ := 1048576
private def stripe (b p : ℕ) :=
  let s := comb p (W / p + 2)
  if Nat.beq b 0 then s <<< (2*p) else s >>> (b%p)
private def strike (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun d a => if mark (d+2) then a ||| stripe b (d+2) else a)
private def raw (b : ℕ) : ℕ :=
  let z := strike b 9000 ||| (if Nat.beq b 0 then 2 else 0)
  ((1 <<< W)-1) ^^^ (z % (1 <<< W))
private def count : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a%2) (fun k f a => if a == 0 then 0 else
    f (a % (1 <<< (1 <<< k))) + f (a >>> (1 <<< k)))
private def readPair (v : ℕ → ℕ) (x : ℕ) : ℕ :=
  let i := x/W
  let s := x%W
  if s == 0 then v i else (v i >>> s) ||| (v (i+1) <<< (W-s))

private def move (v : ℕ → ℕ) (b d : ℕ) : ℕ :=
  if b < d then (if d-b < W then v 0 <<< (d-b) else 0)
  else readPair v (b-d)

private def cover (v : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => a ||| move v b (i^3))

private def holes (v : ℕ → ℕ) (i : ℕ) :=
  let b := i*W
  let w := min W (78526385 - b)
  ((1 <<< w) - 1) ^^^ (cover v b 429 % (1 <<< w))


private theorem marked {p : ℕ} (h2 : 2 ≤ p) (hd : p < 10000) : mark p = true ↔ p.Prime := by
  have eq : small = bits 10000 100 := by decide +kernel
  have ht := bits_ok 10000 100 (by decide) p h2 hd
  rw [mark, eq, Nat.one_shiftLeft, Nat.and_two_pow, ← ht]
  cases (bits 10000 100).testBit p <;> simp
  rw [← Bool.not_eq_true,Nat.beq_eq]
  positivity

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem stripe_ok {b j p : ℕ} (hj : j < W) (hb : b = 0 ∨ W ≤ b)
    (hp : p.Prime) (hl : p < 10000) :
    (stripe b p).testBit j = true ↔ p < b+j ∧ p ∣ b+j := by
  have pos := hp.pos
  have ht : W < (W / p + 1)*p := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have h : W + p < (W / p + 2)*p := by rw [Nat.succ_mul]; omega
  rcases hb with rfl | hb
  · simp only [stripe, Nat.beq_eq, ↓reduceIte, Nat.zero_add, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, teeth pos]
    have hp2 : p ∣ 2*p := dvd_mul_left _ _
    constructor
    · rintro ⟨h1,h2,-⟩
      exact ⟨by omega,(Nat.dvd_sub_iff_left h1 hp2).mp h2⟩
    · rintro ⟨h1,h2⟩
      have := Nat.le_of_dvd (show 0 < j-p by omega) (Nat.dvd_sub h2 (dvd_refl p))
      exact ⟨by omega, Nat.dvd_sub h2 hp2, by omega⟩
  · have hW : 10000 < W := by decide
    simp only [stripe, Nat.beq_eq, if_neg (show b ≠ 0 by omega), Nat.testBit_shiftRight,
      teeth pos, ((Nat.mod_modEq b p).add_right j).dvd_iff (dvd_refl p)]
    have := Nat.mod_lt b pos
    constructor
    · rintro ⟨hd,_⟩; exact ⟨by omega,hd⟩
    · rintro ⟨_,hd⟩; exact ⟨hd,by omega⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem strike_ok {b j : ℕ} (hj : j < W) (hb : b = 0 ∨ W ≤ b)
    (k : ℕ) (hk : k ≤ 9000) :
    (strike b k).testBit j = true ↔ ∃ p, p.Prime ∧ p ≤ k+1 ∧ p < b+j ∧ p ∣ b+j := by
  induction k with
  | zero =>
    simp only [strike, Nat.rec_zero, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨p,hp,h,-⟩; have := hp.two_le; omega
  | succ k ih =>
    change (if mark (k+2) then strike b k ||| stripe b (k+2) else strike b k).testBit j = true ↔ _
    specialize ih (by omega)
    simp only [marked (p:=k+2) (by omega) (by omega)]
    by_cases hp : (k+2).Prime
    · rw [if_pos hp, Nat.testBit_or, Bool.or_eq_true, ih, stripe_ok hj hb hp (by omega)]
      constructor
      · rintro (⟨p,hp',h1,h2⟩ | h)
        · exact ⟨p,hp',by omega,h2⟩
        · exact ⟨k+2,hp,le_rfl,h⟩
      · rintro ⟨p,hp',h1,h2⟩
        by_cases e : p = k+2
        · exact Or.inr (e ▸ h2)
        · exact Or.inl ⟨p,hp',by omega,h2⟩
    · rw [if_neg hp, ih]
      apply exists_congr; intro p
      by_cases e : p = k+2
      · simp [e,hp]
      have : p ≤ k.succ + 1 ↔ p ≤ k+1 := by omega
      rw [this]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem raw_ok {b j : ℕ} (hj : j < W) (hb : b = 0 ∨ W ≤ b)
    (hi : b+j < 75*W) :
    (raw b).testBit j = true ↔ b+j = 0 ∨ (b+j).Prime := by
  have one : (if Nat.beq b 0 then 2 else 0 : ℕ).testBit j = true ↔ b+j = 1 := by
    rcases hb with rfl|h
    · change ((1 : ℕ) <<< 1).testBit j = true ↔ _
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
    · have : 10000 < W := by decide
      simp [show b ≠ 0 by omega]; omega
  simp only [raw, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Bool.true_xor,
    Bool.not_eq_true', Bool.or_eq_false_iff, Nat.testBit_or]
  rw [Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, strike_ok hj hb _ le_rfl, one]
  constructor
  · rintro ⟨hc,h1⟩
    by_cases hn : b+j = 0
    · exact Or.inl hn
    right; by_contra hnp
    have hs := Nat.minFac_sq_le_self (show 0 < b+j by omega) hnp
    have hp := Nat.minFac_prime h1
    have hl : (b+j).minFac ≤ 9000+1 := by
      by_contra! he
      have := Nat.pow_le_pow_left (show 9002 ≤ (b+j).minFac by omega) 2
      unfold W at hi; omega
    have hl' := lt_of_le_of_ne (Nat.minFac_le (by omega : 0 < b+j))
      (show (b+j).minFac ≠ b+j from fun e => hnp (e ▸ hp))
    exact hc ⟨_, hp,hl,hl', Nat.minFac_dvd _⟩
  · rintro (hz|hp)
    · simp [hz]
    refine ⟨?_, hp.ne_one⟩
    rintro ⟨d,hd,-,hl,hdiv⟩
    have := (Nat.prime_def_lt.mp hp).2 d hl hdiv
    have := hd.two_le; omega
private theorem count_ok (k a : ℕ) : count k a =
    ((range (2^k)).filter fun n => a.testBit n).card := by
  induction k generalizing a with
  | zero =>
    change a%2 = _
    rw [card_filter,pow_zero,Finset.sum_range_one]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [Nat.testBit_zero,h]
  | succ k ih =>
    change (if a == 0 then 0 else count k (a % (1 <<< (1 <<< k))) + count k (a >>> (1 <<< k))) = _
    by_cases ha : a = 0
    · simp [ha]
    rw [if_neg (by simpa using ha), ih, ih, pow_succ, mul_two]
    simp only [card_filter, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [mem_range.mp hi]

private def Sound (v : ℕ → ℕ) : Prop := ∀ i j : ℕ, i < 75 →
    ((v i).testBit j = true ↔ j < W ∧ (i*W+j = 0 ∨ (i*W+j).Prime))

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem read_ok {v : ℕ → ℕ} (hv : Sound v) {x j : ℕ} (hj : j < W)
    (hi : x+j < 75*W) : (readPair v x).testBit j = true ↔ x+j = 0 ∨ (x+j).Prime := by
  let i := x/W
  let s := x%W
  have hw : 0 < W := by decide
  have hx : i*W+s = x := by dsimp [i,s]; rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hs : s < W := Nat.mod_lt x hw
  have li : i < 75 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  change (if s == 0 then v i else (v i >>> s) ||| (v (i+1) <<< (W-s))).testBit j = true ↔ _
  split
  next h =>
    have := beq_iff_eq.mp h
    rw [hv i _ li, and_iff_right hj, show i*W+j = x+j by omega]
  next =>
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases lt : s+j < W
    · rw [hv i _ li, and_iff_right lt, show i*W+(s+j) = x+j by omega]
      simp [show ¬ W-s ≤ j by omega]
    · have li' : i+1 < 75 := (Nat.mul_lt_mul_right hw).mp (by rw [Nat.succ_mul]; omega)
      rw [hv i _ li, hv (i+1) _ li', show (i+1)*W+(j-(W-s)) = x+j by rw [Nat.succ_mul]; omega]
      simp [lt,show W-s ≤ j by omega,show j-(W-s) < W by omega]
private theorem sound_of_raw {v : ℕ → ℕ} (hv : ∀ i : Fin 75, v i.val = raw (i.val*W)) :
    Sound v := by
  intro i j hi
  rw [hv ⟨i,hi⟩]
  change (raw (i*W)).testBit j = true ↔ _
  by_cases hj : j < W
  · rw [and_iff_right hj, raw_ok hj]
    · by_cases e : i = 0
      · left; rw [e,Nat.zero_mul]
      · right; exact Nat.le_mul_of_pos_left _ (by omega)
    · have h := Nat.mul_le_mul_right W (show i+1 ≤ 75 by omega)
      rw [Nat.succ_mul] at h; omega
  · simp [raw, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, hj]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem moved {v : ℕ → ℕ} (hv : Sound v) {b j : ℕ} (hj : j < W)
    (hi : b+j < 75*W) (d : ℕ) :
    (move v b d).testBit j = true ↔ b+j = d ∨ (b+j-d).Prime := by
  unfold move
  split
  next h =>
    split
    next =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        hv 0 _ (by decide), Nat.zero_mul, Nat.zero_add, show j-(d-b)=b+j-d by omega]
      by_cases h' : d-b ≤ j
      · rw [and_iff_right h',and_iff_right (by omega),show b+j-d = 0 ↔ b+j=d by omega]
      · simp [h', show b+j ≠ d by omega, show b+j-d = 0 by omega,Nat.not_prime_zero]
    next => simp [show b+j ≠ d by omega, show b+j-d = 0 by omega,Nat.not_prime_zero]
  next => rw [read_ok hv hj (by omega), show b-d+j = b+j-d by omega,
      show b+j-d = 0 ↔ b+j=d by omega]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem cover_ok {v : ℕ → ℕ} (hv : Sound v) {b j : ℕ} (hj : j < W)
    (hi : b+j < 75*W) (k : ℕ) :
    (cover v b k).testBit j = true ↔ ∃ t < k, b+j = t^3 ∨ (b+j-t^3).Prime := by
  induction k with
  | zero => simp [cover]
  | succ k ih =>
    change (cover v b k ||| move v b (k^3)).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, moved hv hj hi]
    constructor
    · rintro (⟨t,ht,h⟩|h)
      · exact ⟨t,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨t,ht,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h'|rfl
      · exact Or.inl ⟨_,h',h⟩
      · exact Or.inr h

def Miss (n : ℕ) : Prop := ∀ j : Fin 429, n ≠ j.val^3 ∧ ¬(n-j.val^3).Prime

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem holes_ok {v : ℕ → ℕ} (hv : Sound v) {i j : ℕ} (hi : i < 75) (hj : j < W) :
    (holes v i).testBit j = true ↔ (i*W+j < 78526385 ∧ Miss (i*W+j)) := by
  have hh := Nat.mul_le_mul_right W (show i+1 ≤ 75 by omega)
  rw [Nat.succ_mul] at hh
  simp only [holes,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow]
  by_cases h : i*W+j < 78526385
  · have ht : j < min W (78526385-i*W) := by omega
    rw [decide_eq_true ht,Bool.true_and,Bool.true_xor,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,cover_ok hv hj (by omega), and_iff_right h]
    simp [Miss, Fin.forall_iff, ne_eq,not_or]
  · simp [show ¬j < min W (78526385-i*W) by omega,h]

open scoped Classical

private theorem total {v : ℕ → ℕ} (hv : Sound v) (k : ℕ) (hk : k ≤ 75) :
    (∑ i ∈ range k, count 20 (holes v i)) =
    ((range (k*W)).filter fun n => n < 78526385 ∧ Miss n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), count_ok, Nat.succ_mul]
    simp only [card_filter]
    rw [sum_range_add]; apply congrArg (fun y : ℕ => (∑ i ∈ range (k*W), if i < 78526385 ∧ Miss i then 1 else 0) + y)
    change (∑ j ∈ range W, _) = _
    refine sum_congr rfl fun j hj => ?_
    exact if_congr (holes_ok hv hk (mem_range.mp hj)) rfl rfl

private theorem window {v : ℕ → ℕ} (hv : Sound v) {c : ℕ}
    (hc : ∑ i ∈ range 75, count 20 (holes v i) = c) :
    ((Icc 1 78526384).filter fun n : ℕ => ∀ j : Fin 429,
      n ≠ (j : ℕ)^3 ∧ ¬(n-(j : ℕ)^3).Prime).card = c := by
  rw [← hc, total hv _ le_rfl]
  apply congrArg (@Finset.card ℕ)
  ext n
  simp only [mem_filter,mem_Icc,mem_range]
  have hbound : 78526384 < 75*W := by decide
  change (_ ∧ Miss n) ↔ _
  have : Miss n → n ≠ 0 := fun h => (h 0).1
  constructor
  · rintro ⟨⟨_,_⟩,hm⟩; exact ⟨by omega,by omega,hm⟩
  · rintro ⟨_,_,hm⟩; have hn := this hm; exact ⟨⟨by omega,by omega⟩,hm⟩

private def part00 := eval% raw (0*W)
private def part01 := eval% raw (1*W)
private def part02 := eval% raw (2*W)
private def part03 := eval% raw (3*W)
private def part04 := eval% raw (4*W)
private def part05 := eval% raw (5*W)
private def part06 := eval% raw (6*W)
private def part07 := eval% raw (7*W)
private def part08 := eval% raw (8*W)
private def part09 := eval% raw (9*W)
private def part10 := eval% raw (10*W)
private def part11 := eval% raw (11*W)
private def part12 := eval% raw (12*W)
private def part13 := eval% raw (13*W)
private def part14 := eval% raw (14*W)
private def part15 := eval% raw (15*W)
private def part16 := eval% raw (16*W)
private def part17 := eval% raw (17*W)
private def part18 := eval% raw (18*W)
private def part19 := eval% raw (19*W)
private def part20 := eval% raw (20*W)
private def part21 := eval% raw (21*W)
private def part22 := eval% raw (22*W)
private def part23 := eval% raw (23*W)
private def part24 := eval% raw (24*W)
private def part25 := eval% raw (25*W)
private def part26 := eval% raw (26*W)
private def part27 := eval% raw (27*W)
private def part28 := eval% raw (28*W)
private def part29 := eval% raw (29*W)
private def part30 := eval% raw (30*W)
private def part31 := eval% raw (31*W)
private def part32 := eval% raw (32*W)
private def part33 := eval% raw (33*W)
private def part34 := eval% raw (34*W)
private def part35 := eval% raw (35*W)
private def part36 := eval% raw (36*W)
private def part37 := eval% raw (37*W)
private def part38 := eval% raw (38*W)
private def part39 := eval% raw (39*W)
private def part40 := eval% raw (40*W)
private def part41 := eval% raw (41*W)
private def part42 := eval% raw (42*W)
private def part43 := eval% raw (43*W)
private def part44 := eval% raw (44*W)
private def part45 := eval% raw (45*W)
private def part46 := eval% raw (46*W)
private def part47 := eval% raw (47*W)
private def part48 := eval% raw (48*W)
private def part49 := eval% raw (49*W)
private def part50 := eval% raw (50*W)
private def part51 := eval% raw (51*W)
private def part52 := eval% raw (52*W)
private def part53 := eval% raw (53*W)
private def part54 := eval% raw (54*W)
private def part55 := eval% raw (55*W)
private def part56 := eval% raw (56*W)
private def part57 := eval% raw (57*W)
private def part58 := eval% raw (58*W)
private def part59 := eval% raw (59*W)
private def part60 := eval% raw (60*W)
private def part61 := eval% raw (61*W)
private def part62 := eval% raw (62*W)
private def part63 := eval% raw (63*W)
private def part64 := eval% raw (64*W)
private def part65 := eval% raw (65*W)
private def part66 := eval% raw (66*W)
private def part67 := eval% raw (67*W)
private def part68 := eval% raw (68*W)
private def part69 := eval% raw (69*W)
private def part70 := eval% raw (70*W)
private def part71 := eval% raw (71*W)
private def part72 := eval% raw (72*W)
private def part73 := eval% raw (73*W)
private def part74 := eval% raw (74*W)

private def part : ℕ → ℕ
  | 0 => part00
  | 1 => part01
  | 2 => part02
  | 3 => part03
  | 4 => part04
  | 5 => part05
  | 6 => part06
  | 7 => part07
  | 8 => part08
  | 9 => part09
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | 16 => part16
  | 17 => part17
  | 18 => part18
  | 19 => part19
  | 20 => part20
  | 21 => part21
  | 22 => part22
  | 23 => part23
  | 24 => part24
  | 25 => part25
  | 26 => part26
  | 27 => part27
  | 28 => part28
  | 29 => part29
  | 30 => part30
  | 31 => part31
  | 32 => part32
  | 33 => part33
  | 34 => part34
  | 35 => part35
  | 36 => part36
  | 37 => part37
  | 38 => part38
  | 39 => part39
  | 40 => part40
  | 41 => part41
  | 42 => part42
  | 43 => part43
  | 44 => part44
  | 45 => part45
  | 46 => part46
  | 47 => part47
  | 48 => part48
  | 49 => part49
  | 50 => part50
  | 51 => part51
  | 52 => part52
  | 53 => part53
  | 54 => part54
  | 55 => part55
  | 56 => part56
  | 57 => part57
  | 58 => part58
  | 59 => part59
  | 60 => part60
  | 61 => part61
  | 62 => part62
  | 63 => part63
  | 64 => part64
  | 65 => part65
  | 66 => part66
  | 67 => part67
  | 68 => part68
  | 69 => part69
  | 70 => part70
  | 71 => part71
  | 72 => part72
  | 73 => part73
  | 74 => part74
  | _ => 0

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem certify (i : Fin 75) : part i.val = raw (i.val*W) := by
  fin_cases i <;> decide +kernel

private theorem checked : Sound part := sound_of_raw certify

private def expected (i : ℕ) :=
  ([5084, 502, 207, 105, 73, 50, 36, 27, 14, 18, 22, 6, 3, 5, 5, 4, 1, 2, 4, 2, 0, 1, 3, 0, 3, 2, 4, 2, 0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List ℕ).getD i 0

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
private theorem rows (i : Fin 75) : count 20 (holes part i.val) = expected i.val := by
  fin_cases i <;> decide +kernel

private def tally : ℕ → ℕ := Nat.rec 0 (fun i acc => acc + expected i)

private theorem sums (k : ℕ) : ∑ i ∈ range k, expected i = tally k := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [sum_range_succ, ih]; rfl

private theorem counted : ∑ i ∈ range 75, count 20 (holes part i) = 6195 := by
  have eq : ∑ i ∈ range 75, count 20 (holes part i) = ∑ i ∈ range 75, expected i :=
    sum_congr rfl fun i hi => rows ⟨i, mem_range.mp hi⟩
  rw [eq, sums]; decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 5000000 in
/-- The final block has just one hole, at its last allowed position. -/
theorem endpoint (n : ℕ) (lo : 77594624 ≤ n) (hi : n ≤ 78526384) :
    Miss n ↔ n = 78526384 := by
  have last : holes part 74 = 1 <<< 931760 := by decide +kernel
  let j := n - 77594624
  have e : 74*W+j = n := by unfold W j; omega
  have h := holes_ok checked (i:=74) (j:=j) (by decide) (by unfold W j; omega)
  rw [e, and_iff_right (by omega),last,Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  rw [← h]; unfold j; omega

theorem card : ((Icc 1 78526384).filter fun n : ℕ => ∀ j : Fin 429,
    n ≠ (j : ℕ)^3 ∧ ¬(n-(j : ℕ)^3).Prime).card = 6195 := window checked counted

end CubeHoles

theorem OMA.solution : OMA.R_oeis_a356295_R1_H2_R1.H1 := CubeHoles.card
