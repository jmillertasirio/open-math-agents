import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2
import Mathlib

/-!
# A square-root margin for Chebyshev's theta function

We establish `θ(x) + (2/5)√x ≤ x` for every real `100000 ≤ x < 2^24`.
The related step SkewesNumber.skewes_crossover_known_bounds.R2.H1.R1.H1.R1.H1
(@vadimloginov) obtains the requested weaker prime inequality by a different
sieve and a count bound in each subinterval. Here masks select factors for
an exact product tree instead. Upper bounds on the binary height telescope
at block boundaries. Inside a block, subdivide only where the total product
is too large to use the same bound throughout. The search is checked with
integer operations alone; `safe_ok` handles the analysis once and for all.

Credit: @jmillertasirio
-/

namespace ThetaGap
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

private def W : ℕ := 131072
private def stripe (b p : ℕ) :=
  let s := comb p (W / p + 2)
  if Nat.beq b 0 then s <<< (2*p) else s >>> (b%p)
private def strike (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun d a => if mark (d+2) then a ||| stripe b (d+2) else a)
private def raw (b : ℕ) : ℕ :=
  let z := strike b 4100 ||| (if Nat.beq b 0 then 2 else 0)
  ((1 <<< W)-1) ^^^ (z % (1 <<< W))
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
    (k : ℕ) (hk : k ≤ 4100) :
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
    (hi : b+j < 128*W) :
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
    have hl : (b+j).minFac ≤ 4100+1 := by
      by_contra! he
      have := Nat.pow_le_pow_left (show 4102 ≤ (b+j).minFac by omega) 2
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
-- Product of the entries selected by the prime mask.
private def prod : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun b a => if a % 2 = 1 then max 1 b else 1) (fun k r b a =>
    if Nat.beq a 0 then 1 else
    let d := 1 <<< k
    r b (a % (1 <<< d)) * r (b+d) (a >>> d))

-- An upper bound for the base-two logarithm, by binary search.
private def height : ℕ → ℕ → ℕ :=
  Nat.rec (fun x => x) (fun k r a =>
    let d := 1 <<< k
    let u := a >>> d
    if Nat.beq u 0 then r a else d + r u)

private def safe (b w e : ℕ) : Bool :=
  let diff := 1000000000*b - 693147181*e
  decide (4 * (b+w) * 1000000000^2 ≤ 25 * diff^2)

private def interval : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun b a u => decide (b < 100000) || safe b 1 (u + height 24 (prod 0 b a)))
    (fun k r b a u =>
    let d := 1 <<< k
    if b+(d+d) ≤ 100000 then true else
    if safe b (d+d) (u + height 24 (prod (k+1) b a)) then true else
    let l := a % (1 <<< d)
    r b l u && r (b+d) (a >>> d) (u + height 24 (prod k b l)))

private def run (b u v : ℕ) :=
  let a := raw b
  decide (prod 17 b a ≤ (1 <<< (v-u))) && interval 17 b a u

private def Mask (b k a : ℕ) := ∀ j, j < 2^k → (b+j).Prime → a.testBit j = true

private theorem split {b k a : ℕ} (h : Mask b (k+1) a) :
    Mask b k (a % (1 <<< (1 <<< k))) ∧ Mask (b+(1 <<< k)) k (a >>> (1 <<< k)) := by
  simp only [Nat.one_shiftLeft]
  constructor
  · intro j hj hp
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    exact h j (by rw [pow_succ]; omega) hp
  · intro j hj hp
    rw [Nat.testBit_shiftRight]
    exact h _ (by rw [pow_succ]; omega) (by rwa [← add_assoc])

private def pp (n : ℕ) := ∏ i ∈ range n, if i.Prime then i else 1

private theorem product {b k a : ℕ} (h : Mask b k a) :
    pp (b+2^k) ≤ pp b * prod k b a := by
  induction k generalizing b a with
  | zero =>
    rw [pow_zero,pp,prod_range_succ, pp]
    apply Nat.mul_le_mul_left
    change _ ≤ (if a%2 = 1 then max 1 b else 1)
    by_cases hp : b.Prime
    · have ht := h 0 (by simp) (by simpa using hp)
      rw [Nat.testBit_zero,decide_eq_true_eq] at ht
      simp [hp,ht]
    · rw [if_neg hp]; split <;> omega
  | succ k ih =>
    let d := 1 <<< k
    have eq : b+2^(k+1) = b+d+d := by simp [d,Nat.one_shiftLeft,pow_succ]; omega
    change pp _ ≤ pp b * (if Nat.beq a 0 then 1 else
      prod k b (a % (1 <<< d)) * prod k (b+d) (a >>> d))
    by_cases e : a = 0
    · subst a
      have e : (∏ i ∈ range (2^(k+1)), if (b+i).Prime then b+i else 1) = 1 := by
        refine prod_eq_one ?_
        intro i hi
        refine if_neg fun hp => ?_
        simpa using h i (mem_range.mp hi) hp
      rw [pp, prod_range_add, e]; simp [pp]
    rw [if_neg (fun t => e (Nat.beq_eq.mp t)),eq,← mul_assoc]
    have h₁ := ih (split h).1
    have h₂ := ih (split h).2
    rw [show b+d+d = b+d+2^k by rw [show d = 2^k from Nat.one_shiftLeft _]]
    exact h₂.trans (Nat.mul_le_mul_right _ (by simpa only [d,Nat.one_shiftLeft] using h₁))

private theorem height_ok (k a : ℕ) : a < 2 ^ height k a := by
  induction k generalizing a with
  | zero => exact Nat.lt_two_pow_self
  | succ k ih =>
    let d := 1 <<< k
    let u := a >>> d
    change a < 2 ^ (if Nat.beq u 0 then height k a else d + height k u)
    split
    · exact ih a
    rw [add_comm,pow_add, ← Nat.div_lt_iff_lt_mul (by positivity), ← Nat.shiftRight_eq_div_pow]
    exact ih u

private theorem advance {b k a u : ℕ} (h : Mask b k a) (hu : pp b ≤ 2^u) :
    pp (b+2^k) ≤ 2^(u + height 24 (prod k b a)) := by
  rw [pow_add]
  exact (product h).trans (Nat.mul_le_mul hu (height_ok _ _).le)

private def Claim (x : ℝ) := Chebyshev.theta x + 2/5 * Real.sqrt x ≤ x

private theorem safe_ok {b w e : ℕ} (wpos : 0 < w) (hs : safe b w e = true)
    (bound : pp (b+w) ≤ 2^e) {x : ℝ} (lo : (b:ℝ) ≤ x) (hi : x < (↑(b+w) : ℝ)) : Claim x := by
  have hx := (Nat.cast_nonneg b (α:=ℝ)).trans lo
  have fl := (Nat.floor_lt hx).mpr hi
  have hb : primorial ⌊x⌋₊ ≤ 2^e := by
    have hh := primorial_mono (show ⌊x⌋₊ ≤ b+w-1 by omega)
    apply hh.trans
    rw [primorial, Nat.sub_add_cancel (by omega),prod_filter]
    exact bound
  have ht : Chebyshev.theta x ≤ (e:ℝ)*0.693147181 := by
    rw [Chebyshev.theta_eq_log_primorial]
    have p : (0:ℝ) < primorial ⌊x⌋₊ := by exact_mod_cast primorial_pos _
    have u : (primorial ⌊x⌋₊ : ℝ) ≤ 2^e := by exact_mod_cast hb
    refine (Real.log_le_log p u).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  simp only [safe,decide_eq_true_eq] at hs
  have hge : 693147181*e ≤ 1000000000*b := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hs
    simp at hs; omega
  have hg : (693147181:ℝ)*e ≤ 1000000000*b := by exact_mod_cast hge
  have hc : (4:ℝ) * ↑(b+w) * 1000000000^2 ≤ 25 * (↑(1000000000*b-693147181*e):ℝ)^2 := by
    exact_mod_cast hs
  rw [Nat.cast_sub hge] at hc
  push_cast at hc hi
  have hv : Real.sqrt x ≤ 5/2*(b - (e:ℝ)*0.693147181) := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · linarith
  unfold Claim
  linarith

private theorem interval_ok {b k a u : ℕ} (h : Mask b k a) (hu : pp b ≤ 2^u)
    (t : interval k b a u = true) {x : ℝ} (hx : 100000 ≤ x)
    (lo : b ≤ x) (hi : x < (↑(b+2^k) : ℝ)) : Claim x := by
  induction k generalizing b a u with
  | zero =>
    change (decide (b < 100000) || safe b 1 (u + height 24 (prod 0 b a))) = true at t
    rw [Bool.or_eq_true,decide_eq_true_eq] at t
    rcases t with he|he
    · have e : b+2^0 ≤ 100000 := by omega
      have : ((b+2^0 : ℕ):ℝ) ≤ 100000 := by exact_mod_cast e
      linarith
    exact safe_ok (by decide) he (advance h hu) lo hi
  | succ k ih =>
    let d := 1 <<< k
    let l := a % (1 <<< d)
    change (if b+(d+d) ≤ 100000 then true else
      if safe b (d+d) (u + height 24 (prod (k+1) b a)) then true else
      interval k b l u && interval k (b+d) (a >>> d) (u + height 24 (prod k b l))) = true at t
    have e : d = 2^k := Nat.one_shiftLeft _
    have ew : 2^(k+1) = d+d := by rw [e,pow_succ,mul_two]
    rw [ew] at hi
    split at t
    · rename_i z
      have : (↑(b+(d+d)):ℝ) ≤ 100000 := by exact_mod_cast z
      linarith
    split at t
    · rename_i z
      have hp : 0 < d+d := by rw [e]; positivity
      exact safe_ok hp z (by rw [← ew]; exact advance h hu) lo hi
    rw [Bool.and_eq_true] at t
    rcases lt_or_ge x (↑(b+d):ℝ) with h'|h'
    · apply ih (split h).1 hu t.1 lo
      rwa [← e]
    · apply ih (split h).2 _ t.2 h'
      · rwa [← e,add_assoc]
      · exact (show pp (b+d) ≤ 2^(u+height 24 (prod k b l)) from by
          rw [show b+d = b+2^k by rw [e]]; exact advance (split h).1 hu)

private def Band (b u n v : ℕ) := pp b ≤ 2^u → pp n ≤ 2^v ∧
  ∀ x : ℝ, 100000 ≤ x → (b:ℝ) ≤ x → x < (n:ℝ) → Claim x

private theorem join {b u c w n v : ℕ} (h : Band b u c w) (g : Band c w n v) :
    Band b u n v := by
  intro hb
  refine ⟨(g (h hb).1).1, ?_⟩
  intro x hx hlo hhi
  rcases lt_or_ge x c with he|he
  · exact (h hb).2 x hx hlo he
  exact (g (h hb).1).2 x hx he hhi

private theorem band_ok (b u v : ℕ) (h₁ : b = 0 ∨ W ≤ b) (h₂ : b+W ≤ 128*W) (hu : u ≤ v)
    (t : run b u v = true) : Band b u (b+131072) v := by
  have h : Mask b 17 (raw b) := by
    intro j hj hp
    have hw : j < W := hj
    exact (raw_ok hw h₁ (by omega)).mpr (.inr hp)
  rw [run,Bool.and_eq_true,decide_eq_true_eq,Nat.one_shiftLeft] at t
  intro hb
  refine ⟨?_,fun _ hx lo hi => interval_ok h hb t.2 hx lo hi⟩
  have hm := (product h).trans (Nat.mul_le_mul hb t.1)
  rw [← pow_add,Nat.add_sub_of_le hu] at hm
  exact hm

-- Endpoints: strict prime prefix products are bounded by powers of two.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg0 : Band 0 0 131072 188523 :=
  band_ok 0 0 188523 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg1 : Band 131072 188523 262144 377194 :=
  band_ok 131072 188523 377194 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg2 : Band 262144 377194 393216 566434 :=
  band_ok 262144 377194 566434 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg3 : Band 393216 566434 524288 755491 :=
  band_ok 393216 566434 755491 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg4 : Band 524288 755491 655360 944052 :=
  band_ok 524288 755491 944052 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg5 : Band 655360 944052 786432 1133138 :=
  band_ok 655360 944052 1133138 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg6 : Band 786432 1133138 917504 1322265 :=
  band_ok 786432 1133138 1322265 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg7 : Band 917504 1322265 1048576 1510931 :=
  band_ok 917504 1322265 1510931 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg8 : Band 1048576 1510931 1179648 1700551 :=
  band_ok 1048576 1510931 1700551 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg9 : Band 1179648 1700551 1310720 1889275 :=
  band_ok 1179648 1700551 1889275 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg10 : Band 1310720 1889275 1441792 2078308 :=
  band_ok 1310720 1889275 2078308 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg11 : Band 1441792 2078308 1572864 2267366 :=
  band_ok 1441792 2078308 2267366 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg12 : Band 1572864 2267366 1703936 2456152 :=
  band_ok 1572864 2267366 2456152 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg13 : Band 1703936 2456152 1835008 2645249 :=
  band_ok 1703936 2456152 2645249 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg14 : Band 1835008 2645249 1966080 2834658 :=
  band_ok 1835008 2645249 2834658 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg15 : Band 1966080 2834658 2097152 3023369 :=
  band_ok 1966080 2834658 3023369 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg16 : Band 2097152 3023369 2228224 3212492 :=
  band_ok 2097152 3023369 3212492 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg17 : Band 2228224 3212492 2359296 3400878 :=
  band_ok 2228224 3212492 3400878 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg18 : Band 2359296 3400878 2490368 3589768 :=
  band_ok 2359296 3400878 3589768 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg19 : Band 2490368 3589768 2621440 3778951 :=
  band_ok 2490368 3589768 3778951 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg20 : Band 2621440 3778951 2752512 3968156 :=
  band_ok 2621440 3778951 3968156 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg21 : Band 2752512 3968156 2883584 4157713 :=
  band_ok 2752512 3968156 4157713 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg22 : Band 2883584 4157713 3014656 4346691 :=
  band_ok 2883584 4157713 4346691 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg23 : Band 3014656 4346691 3145728 4535121 :=
  band_ok 3014656 4346691 4535121 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg24 : Band 3145728 4535121 3276800 4725783 :=
  band_ok 3145728 4535121 4725783 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg25 : Band 3276800 4725783 3407872 4914312 :=
  band_ok 3276800 4725783 4914312 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg26 : Band 3407872 4914312 3538944 5101561 :=
  band_ok 3407872 4914312 5101561 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg27 : Band 3538944 5101561 3670016 5290862 :=
  band_ok 3538944 5101561 5290862 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg28 : Band 3670016 5290862 3801088 5480304 :=
  band_ok 3670016 5290862 5480304 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg29 : Band 3801088 5480304 3932160 5670289 :=
  band_ok 3801088 5480304 5670289 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg30 : Band 3932160 5670289 4063232 5859091 :=
  band_ok 3932160 5670289 5859091 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg31 : Band 4063232 5859091 4194304 6048118 :=
  band_ok 4063232 5859091 6048118 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg32 : Band 4194304 6048118 4325376 6235880 :=
  band_ok 4194304 6048118 6235880 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg33 : Band 4325376 6235880 4456448 6425914 :=
  band_ok 4325376 6235880 6425914 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg34 : Band 4456448 6425914 4587520 6614920 :=
  band_ok 4456448 6425914 6614920 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg35 : Band 4587520 6614920 4718592 6804146 :=
  band_ok 4587520 6614920 6804146 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg36 : Band 4718592 6804146 4849664 6992760 :=
  band_ok 4718592 6804146 6992760 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg37 : Band 4849664 6992760 4980736 7183528 :=
  band_ok 4849664 6992760 7183528 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg38 : Band 4980736 7183528 5111808 7371927 :=
  band_ok 4980736 7183528 7371927 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg39 : Band 5111808 7371927 5242880 7560952 :=
  band_ok 5111808 7371927 7560952 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg40 : Band 5242880 7560952 5373952 7750125 :=
  band_ok 5242880 7560952 7750125 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg41 : Band 5373952 7750125 5505024 7939194 :=
  band_ok 5373952 7750125 7939194 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg42 : Band 5505024 7939194 5636096 8127433 :=
  band_ok 5505024 7939194 8127433 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg43 : Band 5636096 8127433 5767168 8315797 :=
  band_ok 5636096 8127433 8315797 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg44 : Band 5767168 8315797 5898240 8504796 :=
  band_ok 5767168 8315797 8504796 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg45 : Band 5898240 8504796 6029312 8695122 :=
  band_ok 5898240 8504796 8695122 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg46 : Band 6029312 8695122 6160384 8883280 :=
  band_ok 6029312 8695122 8883280 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg47 : Band 6160384 8883280 6291456 9072484 :=
  band_ok 6160384 8883280 9072484 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg48 : Band 6291456 9072484 6422528 9260899 :=
  band_ok 6291456 9072484 9260899 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg49 : Band 6422528 9260899 6553600 9449696 :=
  band_ok 6422528 9260899 9449696 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg50 : Band 6553600 9449696 6684672 9638552 :=
  band_ok 6553600 9449696 9638552 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg51 : Band 6684672 9638552 6815744 9828302 :=
  band_ok 6684672 9638552 9828302 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg52 : Band 6815744 9828302 6946816 10018329 :=
  band_ok 6815744 9828302 10018329 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg53 : Band 6946816 10018329 7077888 10208630 :=
  band_ok 6946816 10018329 10208630 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg54 : Band 7077888 10208630 7208960 10396969 :=
  band_ok 7077888 10208630 10396969 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg55 : Band 7208960 10396969 7340032 10585935 :=
  band_ok 7208960 10396969 10585935 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg56 : Band 7340032 10585935 7471104 10774475 :=
  band_ok 7340032 10585935 10774475 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg57 : Band 7471104 10774475 7602176 10963316 :=
  band_ok 7471104 10774475 10963316 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg58 : Band 7602176 10963316 7733248 11152751 :=
  band_ok 7602176 10963316 11152751 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg59 : Band 7733248 11152751 7864320 11341955 :=
  band_ok 7733248 11152751 11341955 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg60 : Band 7864320 11341955 7995392 11530830 :=
  band_ok 7864320 11341955 11530830 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg61 : Band 7995392 11530830 8126464 11719395 :=
  band_ok 7995392 11530830 11719395 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg62 : Band 8126464 11719395 8257536 11908381 :=
  band_ok 8126464 11719395 11908381 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg63 : Band 8257536 11908381 8388608 12097394 :=
  band_ok 8257536 11908381 12097394 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg64 : Band 8388608 12097394 8519680 12286133 :=
  band_ok 8388608 12097394 12286133 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg65 : Band 8519680 12286133 8650752 12476251 :=
  band_ok 8519680 12286133 12476251 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg66 : Band 8650752 12476251 8781824 12666411 :=
  band_ok 8650752 12476251 12666411 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg67 : Band 8781824 12666411 8912896 12854464 :=
  band_ok 8781824 12666411 12854464 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg68 : Band 8912896 12854464 9043968 13042805 :=
  band_ok 8912896 12854464 13042805 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg69 : Band 9043968 13042805 9175040 13231548 :=
  band_ok 9043968 13042805 13231548 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg70 : Band 9175040 13231548 9306112 13421871 :=
  band_ok 9175040 13231548 13421871 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg71 : Band 9306112 13421871 9437184 13610091 :=
  band_ok 9306112 13421871 13610091 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg72 : Band 9437184 13610091 9568256 13798637 :=
  band_ok 9437184 13610091 13798637 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg73 : Band 9568256 13798637 9699328 13988526 :=
  band_ok 9568256 13798637 13988526 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg74 : Band 9699328 13988526 9830400 14178111 :=
  band_ok 9699328 13988526 14178111 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg75 : Band 9830400 14178111 9961472 14365320 :=
  band_ok 9830400 14178111 14365320 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg76 : Band 9961472 14365320 10092544 14554310 :=
  band_ok 9961472 14365320 14554310 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg77 : Band 10092544 14554310 10223616 14742242 :=
  band_ok 10092544 14554310 14742242 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg78 : Band 10223616 14742242 10354688 14931418 :=
  band_ok 10223616 14742242 14931418 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg79 : Band 10354688 14931418 10485760 15121861 :=
  band_ok 10354688 14931418 15121861 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg80 : Band 10485760 15121861 10616832 15311075 :=
  band_ok 10485760 15121861 15311075 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg81 : Band 10616832 15311075 10747904 15501367 :=
  band_ok 10616832 15311075 15501367 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg82 : Band 10747904 15501367 10878976 15689677 :=
  band_ok 10747904 15501367 15689677 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg83 : Band 10878976 15689677 11010048 15878922 :=
  band_ok 10878976 15689677 15878922 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg84 : Band 11010048 15878922 11141120 16067884 :=
  band_ok 11010048 15878922 16067884 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg85 : Band 11141120 16067884 11272192 16257194 :=
  band_ok 11141120 16067884 16257194 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg86 : Band 11272192 16257194 11403264 16445749 :=
  band_ok 11272192 16257194 16445749 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg87 : Band 11403264 16445749 11534336 16634954 :=
  band_ok 11403264 16445749 16634954 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg88 : Band 11534336 16634954 11665408 16825347 :=
  band_ok 11534336 16634954 16825347 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg89 : Band 11665408 16825347 11796480 17014040 :=
  band_ok 11665408 16825347 17014040 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg90 : Band 11796480 17014040 11927552 17203661 :=
  band_ok 11796480 17014040 17203661 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg91 : Band 11927552 17203661 12058624 17392587 :=
  band_ok 11927552 17203661 17392587 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg92 : Band 12058624 17392587 12189696 17580980 :=
  band_ok 12058624 17392587 17580980 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg93 : Band 12189696 17580980 12320768 17771240 :=
  band_ok 12189696 17580980 17771240 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg94 : Band 12320768 17771240 12451840 17960728 :=
  band_ok 12320768 17771240 17960728 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg95 : Band 12451840 17960728 12582912 18148617 :=
  band_ok 12451840 17960728 18148617 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg96 : Band 12582912 18148617 12713984 18338230 :=
  band_ok 12582912 18148617 18338230 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg97 : Band 12713984 18338230 12845056 18528482 :=
  band_ok 12713984 18338230 18528482 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg98 : Band 12845056 18528482 12976128 18716372 :=
  band_ok 12845056 18528482 18716372 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg99 : Band 12976128 18716372 13107200 18903882 :=
  band_ok 12976128 18716372 18903882 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg100 : Band 13107200 18903882 13238272 19093162 :=
  band_ok 13107200 18903882 19093162 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg101 : Band 13238272 19093162 13369344 19282485 :=
  band_ok 13238272 19093162 19282485 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg102 : Band 13369344 19282485 13500416 19470193 :=
  band_ok 13369344 19282485 19470193 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg103 : Band 13500416 19470193 13631488 19659268 :=
  band_ok 13500416 19470193 19659268 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg104 : Band 13631488 19659268 13762560 19848832 :=
  band_ok 13631488 19659268 19848832 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg105 : Band 13762560 19848832 13893632 20038838 :=
  band_ok 13762560 19848832 20038838 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg106 : Band 13893632 20038838 14024704 20226912 :=
  band_ok 13893632 20038838 20226912 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg107 : Band 14024704 20226912 14155776 20416423 :=
  band_ok 14024704 20226912 20416423 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg108 : Band 14155776 20416423 14286848 20605186 :=
  band_ok 14155776 20416423 20605186 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg109 : Band 14286848 20605186 14417920 20795765 :=
  band_ok 14286848 20605186 20795765 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg110 : Band 14417920 20795765 14548992 20983809 :=
  band_ok 14417920 20795765 20983809 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg111 : Band 14548992 20983809 14680064 21172646 :=
  band_ok 14548992 20983809 21172646 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg112 : Band 14680064 21172646 14811136 21362728 :=
  band_ok 14680064 21172646 21362728 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg113 : Band 14811136 21362728 14942208 21550887 :=
  band_ok 14811136 21362728 21550887 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg114 : Band 14942208 21550887 15073280 21739193 :=
  band_ok 14942208 21550887 21739193 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg115 : Band 15073280 21739193 15204352 21927622 :=
  band_ok 15073280 21739193 21927622 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg116 : Band 15204352 21927622 15335424 22117462 :=
  band_ok 15204352 21927622 22117462 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg117 : Band 15335424 22117462 15466496 22305036 :=
  band_ok 15335424 22117462 22305036 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg118 : Band 15466496 22305036 15597568 22496147 :=
  band_ok 15466496 22305036 22496147 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg119 : Band 15597568 22496147 15728640 22684797 :=
  band_ok 15597568 22496147 22684797 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg120 : Band 15728640 22684797 15859712 22874379 :=
  band_ok 15728640 22684797 22874379 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg121 : Band 15859712 22874379 15990784 23063529 :=
  band_ok 15859712 22874379 23063529 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg122 : Band 15990784 23063529 16121856 23251935 :=
  band_ok 15990784 23063529 23251935 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg123 : Band 16121856 23251935 16252928 23440792 :=
  band_ok 16121856 23251935 23440792 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg124 : Band 16252928 23440792 16384000 23628830 :=
  band_ok 16252928 23440792 23628830 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg125 : Band 16384000 23628830 16515072 23818901 :=
  band_ok 16384000 23628830 23818901 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg126 : Band 16515072 23818901 16646144 24007528 :=
  band_ok 16515072 23818901 24007528 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 40000 in
private theorem seg127 : Band 16646144 24007528 16777216 24197204 :=
  band_ok 16646144 24007528 24197204 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem whole : Band 0 0 16777216 24197204 :=
  (join (join (join (join (join (join (join seg0 seg1) (join seg2 seg3))
    (join (join seg4 seg5) (join seg6 seg7)))
    (join (join (join seg8 seg9) (join seg10 seg11))
    (join (join seg12 seg13) (join seg14 seg15))))
    (join (join (join (join seg16 seg17) (join seg18 seg19))
    (join (join seg20 seg21) (join seg22 seg23)))
    (join (join (join seg24 seg25) (join seg26 seg27))
    (join (join seg28 seg29) (join seg30 seg31)))))
    (join (join (join (join (join seg32 seg33) (join seg34 seg35))
    (join (join seg36 seg37) (join seg38 seg39)))
    (join (join (join seg40 seg41) (join seg42 seg43))
    (join (join seg44 seg45) (join seg46 seg47))))
    (join (join (join (join seg48 seg49) (join seg50 seg51))
    (join (join seg52 seg53) (join seg54 seg55)))
    (join (join (join seg56 seg57) (join seg58 seg59))
    (join (join seg60 seg61) (join seg62 seg63))))))
    (join (join (join (join (join (join seg64 seg65) (join seg66 seg67))
    (join (join seg68 seg69) (join seg70 seg71)))
    (join (join (join seg72 seg73) (join seg74 seg75))
    (join (join seg76 seg77) (join seg78 seg79))))
    (join (join (join (join seg80 seg81) (join seg82 seg83))
    (join (join seg84 seg85) (join seg86 seg87)))
    (join (join (join seg88 seg89) (join seg90 seg91))
    (join (join seg92 seg93) (join seg94 seg95)))))
    (join (join (join (join (join seg96 seg97) (join seg98 seg99))
    (join (join seg100 seg101) (join seg102 seg103)))
    (join (join (join seg104 seg105) (join seg106 seg107))
    (join (join seg108 seg109) (join seg110 seg111))))
    (join (join (join (join seg112 seg113) (join seg114 seg115))
    (join (join seg116 seg117) (join seg118 seg119)))
    (join (join (join seg120 seg121) (join seg122 seg123))
    (join (join seg124 seg125) (join seg126 seg127)))))))

/-- For all reals in the range, not just primes. -/
theorem margin (x : ℝ) (hx : 100000 ≤ x) (hi : x < 16777216) :
    Chebyshev.theta x + 2/5 * Real.sqrt x ≤ x := by
  have seed : pp 0 ≤ 2^0 := by simp [pp]
  exact (whole seed).2 x hx (by norm_num; linarith) (by norm_num; exact hi)

end ThetaGap

theorem OMA.solution : OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2.H1 := by
  intro p _ hlo hhi
  have h : 100000 ≤ (p:ℝ) := by exact_mod_cast (show 100000 ≤ p by omega)
  have g : (p:ℝ) < 16777216 := by exact_mod_cast (show p < 16777216 by omega)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (ThetaGap.margin p h g)
