import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9
import Mathlib

/-! # The cell with 101, 104, 123 and 127 red

We need only positions 0 through 196. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 197-position result, search, byte format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from @elisemory's parent proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.AP197

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp


/- In the new certificate, one byte encodes a node in preorder. Zero ends a
branch. Byte p+1 splits on position p, with true first. The remaining height
is fuel, and running out of fuel simply leaves the node to be checked.
Every coloring consistent with the input must occur in a lane of the output. -/
def unpack : Nat → Nat → State → Block
  | 0, code, s => ⟨1, s.1, s.2, code⟩
  | h+1, code, s =>
    let tag := Nat.land code 255
    let rest := Nat.shiftRight code 8
    match Nat.beq tag 0 with
    | true => ⟨1, s.1, s.2, rest⟩
    | false =>
      let bit := Nat.shiftLeft 1 (Nat.sub tag 1)
      let l := unpack h rest (Nat.lor s.1 bit, s.2)
      let r := unpack h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 197 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 197 c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold unpack
    dsimp only
    cases htag : Nat.beq (Nat.land code 255) 0
    · dsimp only
      let p := Nat.sub (Nat.land code 255) 1
      let bit := Nat.shiftLeft 1 p
      let rest := Nat.shiftRight code 8
      let l := unpack h rest (Nat.lor s.1 bit, s.2)
      cases hp : c p with
      | true =>
        obtain ⟨j, hj, hv⟩ := ih rest (Nat.lor s.1 bit, s.2) ⟨set_color hs.1 hp, hs.2⟩
        exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..),
          join_left512 (by decide) hj hv.1, join_left512 (by decide) hj hv.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 bit) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨l.size + j, Nat.add_lt_add_left hj l.size,
          join_right512 hv.1, join_right512 hv.2⟩
    · exact ⟨0, Nat.zero_lt_succ _, hs⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 197 c → Valid 197 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 197)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 197 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := unpack_cover height code s hs
  unfold verify at h
  dsimp only at h
  cases hsz : Nat.ble (unpack height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (unpack height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hj' := lt_of_lt_of_le hj hle
    have hvm : ValidM 197 c g j
        (Nat.land (unpack height code s).red (tiles g (low 197)),
         Nat.land (unpack height code s).blue (tiles g (low 197))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact closed_false hN hj' hj (advance_sound hN hj' hn rounds _ hvm).1 h

lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block0 : Impossible (0x88000129000400000000000000000000, 0x22a242200000000000000000000000) :=
  checkBlock 7 6 13 0x7a0000574e0000825d4700004d0000005d864a000000003e284a4e00000032000032824e340000008b4a000000964a863b0000008c00005d87477a60000000810000968300003c4f00009300003f00004f5d7b000000963f77860000003f00008300005d7b773800007b00770083004900003100433b6039000000518347000081004f000000003b4b96830000008e3c00009983004f7b554a740000770000000000547a0096378d005100000051960000884e47836d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x88000129000000000000000000000000, 0x22a242200400000000000000000000) :=
  checkBlock 8 7 15 0x8300490000004700008b863b007a4f0000495a0000008e00604e0000006f00008c603a00003500008b86493b000060000000493b6f0000380000877a0000907900007a00007a3a603900004900006f344e43540000004e960000005a877a0000860000008696000090583b007a790000000087003e3a00007986004e9600004e003500864900003f000000003f328e400000003c3b00008b540000003243400000824e49580000470000004793490000472e5a6f00004e00007a004e5400008c008658604d770000004f000000836f55000057007700005700004f6f8a3c0000006f0000003643575144000083000000000049449386770000000083473b00008d00005500493e4f6f4d5a000000863b000000003c8e93770000835100003f00003b0000494100003b8b40000000007b413f860047000000403f00007900839600007d49515b000051007b00003c00516f00004b0000897b0000004b007b008396000083816f3a0000003b47007b5d55000055004400000000007796860000007b5d55283b0000004d005d4f000000836f005d5581000077000047004d6f00000044868b0043495a4a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x88000128900000000000000000000000, 0x22a243200000000000000000000000) :=
  checkBlock 7 7 12 0x424f0000003200460000905879000000868b4f4d0000004700000032478200007a0000863b008b4a4f5300004200008b0047000000860083007a990000428b4b7f00009d004b0000007f428b00007a534f5900000083007b55004d00004f00004f00434759000000459d0000005b00007b9d328a00003400434200008300774d00534e00007700005b7d00004e00008300004e8100005b3b4300007700004e810000390000863c3b4f534a7400000043007f00004277596d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x88000128840000000000000000000000, 0x22a243300000000000000000000000) :=
  checkBlock 8 8 13 0x32003e000000860045325400000000317d88008a00824e000000858600007d3b00004e004f00008d438100003c0000007d3b86494a00007f00000000300088477b0000000055423b7f9900004a000051587d59000000004f8a4700000034000043007d328a000045534e0000590053006f000000432c830000530000473c000047004e963b0000008a0000532c4e8100003e007900008700790047004e3b494a74000000850081450000450000853e0000474a5300008600007d3b00000000863f4a5100004500375400009600000083960045004300003b494a4e790000004a7a000054000037004f45390000007a00007d4954470000002c42000000434200008e00968247000099003200003e3b4a4e7500008a0000008900538a4e00000000964e8300004500004e753b4a7400003b0000002c424e00000000907945540000850000325441000085004900003b00003c49540000008132000035003d3b4e4a0000004e8500004a00004a86004e7d536f6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x88000528810000000000000000000000, 0x22a243340000000000000000000000) :=
  checkBlock 5 6 8 0x9600005300008b7700004d00534f9b00007486000000008300004a879600003a0000a100514a8a9900008c00009690777f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x88000528800000000000000000000000, 0x22a243350000000000000000000000) :=
  checkBlock 8 7 15 0x88007f00008a007d470000003f004900004935454a00004900003a0032000096863b004a0000900000008b86453f000032007d7500008600004a8b000089007900004a8b45744e00008500006f0000914d86008100008600008e00008500007d219e0000394d6f4900008500009139000087477a000000008c47770000009d8200008a323400004500006f4a814e530000850000003500834700000087960000004fa68a7f990000004f8500003a000000004a003aa6998a7f45000047008100004f0000963985530000008651004b0000000000863b4e9900000096860000000081328a004a4e4d37790000003a0000004f320000434a4e3b0000004e53000000004e434d000043534a96000000534300003700008743004f8c7a770000007a4300004300794900007a004e000047454f000047007d5175000000004e79005300004e00004500008141534f3200003b0045004e000043533a000000457f00004e00004e4300008b004e494d0000430000007d4749534a6f540000003b5100003e000000903e0000907d3b000000907d0000004e903e3f4d00004f000000009032000090794e4d00004f427700007d003e00008800004f494d750000004f008100004f39000000000000a2998a3200007900432c3b00544e4d00000000498100000049968539536f58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x88000128810000000000000000000000, 0x22a643340000000000000000000000) :=
  checkBlock 8 8 13 0x7f00004d00007f83990000008d4f5300003a004f00003a0000828354340000007b3f0000003f8c7f00003a003f474200009300004f000042004b00004a004b8c43000000914a003f4700000083004b8d7f990000008d430000004f00454700008c8d4a537a00000000548c00427f00004a000054004f3b0000008d4f007f770000008e7f00000000008c428847557b99000000004a3a477d750000450051000087007b8a00004f000043004f470000009683007b004500004b00003f8e8b55420000530000004f8d81000000007d3f8e424a74000055005800004200004f00004f00004b004f554200004b583b7f00007f000047007f4f00008c00008c4200883e7b0000340000004f008c004d47427700008c003b000090777d6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x88004128800400000000000000000000, 0x22a643350000000000000000000000) :=
  checkBlock 8 7 13 0x832c39008100004700008d390081003b4300000085008d00433900008e0043810000743b4f00000085008d3c0000862800008d0000390000399d7d2100008e008600394d490000004a00008800812c3100008100000000957b3b25004500003e003b4d4300003b008200003b00008d88000000459d8a000047823200003b4a4f00008a00003f00008286000043003f0000000087958a883200000088323e340081554e000000002d4a00003e4e00004a474300003a00004d003a0086000043474a4900008600003c45000088474f540000000049850000499b3900004f00003200000088324f4300008c003e498d000000000000882d4f433200000081453a00003a3e5558 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x88000128800400000000000000000000, 0x22e643350000000000000000000000) :=
  checkBlock 8 9 13 0x314e00004d00004a000095007d4e313b8b000000824e0000004d8d0000004e00868d9900914a0000820000824e34000000008b00009386004ea19d3b000000398d00003900384700000000918c8d00003e00003600384a47547a4300004d0000008d47000000000093a2863c00000045477a3254000000863b000032824e000043003f0000009d863b007a4a4f000000558700340000007b553b00004300008100004500007b008700450055433b30000081003b000055220000004555340000003400812900007b0000430045007d8b00007b553b3a2c8a000000434d000091000043004f4d770083000083000000874d8a810000004e37000039004e43000039003c004d4f3b00004f0000878600004f0000003c86874d494a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x88000128800000000000000000000000, 0x22a643350400000000000000000000) :=
  checkBlock 7 8 10 0x4f0000834e0000008e00008e9683000091008e7b0000009d8d0000438e6f5500008c008b0000004e900086790000008d4300007f00993a7a00004b00003b4f514a000000004e3b0000000096008e83004f425574000000000043243e4a0000004a003e4300008d797a00003d004a00003d82000000434a964e000000004e8c00863200007d0000824e00869d58774d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x88001128100000000000000000000000, 0x22a243a00000000000000000000000) :=
  checkBlock 6 7 11 0x7f00004b8d00004a007f0000000000317f42774b0000004b7f889959000042007f00790000007f43000000597f007b88000077793700007b00007779455c0000004a004100003700417a00577700007a0000000043813655000000384a0088000000988d7a478353 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x88080128180000000000000000000000, 0x22b243a00000000000000000000000) :=
  checkBlock 6 7 11 0x494d3200007d00007d87007b8a00007700400000007b00005a83475500007b007700007b454b0000830049000083434d4200005500007977007d00000000830059437b00775a4a0000000000859300008757009600007b8e30420000000053870000537b348a0000007977007d4a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x88080128100000000000000000000000, 0x22b243a80000000000000000000000) :=
  checkBlock 8 7 13 0x557b007700005b7d00008600003b39004700007700000044348d000000008e773b8600474f000000873b000083475b00003c003b000089003b7b000000340000990087389683555300004500007d3b000000877d490000794d0000004f43000000839600a27900007700570049000083434d42000000007d577900004d007d00000043355387000000004300004f00912c3c0044537b8a000000477b00007977000000490047000043875b7d0000008343008100005b004f3c00005500004f470000003b355b34534a4e0000005581000032004d490000000045531a8800000000005b35a28700000053557b8a000093000095000053004f939d0000004f7b880000550000774d498600004d00005500004759004d9642000000497700005b00004743534400000000897b550000875b00000081878500000000000053854f3687000047779000008300004f00004f47000053007b000053004783552c004496000000005b35870000350000910095557b8a0000004100447b0077000000770096283b00000047004d870000957b00009d00797749864a5a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x88000128100000000000000000000000, 0x2ab243a00000000000000000000000) :=
  checkBlock 7 8 13 0x319959000000585c0037000000955c0059004d8e8b0000004b7f00002900005c004d8e8b5700008e000000007a3c250000008c9d93008b5a004d00009900004d8b0000009d93008b5a594f0000004f0099000000424f0000490000290059004d4f935a00004a003900004600440000003c46004a597a539d470000000057988d000000998b005a7f830000004500008b4b00007d474e0000009300839000007d005a004b8d0000004b38005a0000004e42578b4d00007d009e0000004d49000000407d57000057868d00008d00008200004a0082a64900007d57905c79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x880005280c0000000000000000000000, 0x22a243b00000000000000000000000) :=
  checkBlock 7 7 11 0x85009000814e000045510000004000510047495500004200490000447d005557000051000079000045824e0000004e004a3e000099a1960000009900877d000047794900005800460000004551000045554288750000008700510000814e3200008100005346000075000079454e8a0000003e8700004e830000003e00454e8100004500003e00453b494a7400000079003d008500454e000000850000438145530000007f0057440000003b8a00574e000057008700005500997f000000578b79000000938c0000438e7d42510000008e0000004400557f965100008e00003d00003d7f008596000000433d814e4a6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x880001280c0000000000000000000000, 0x22a643b00000000000000000000000) :=
  checkBlock 8 8 15 0x870051000000000042994588000051007a87000000824e000051007a873b890000004500004b00007b89310000008c3e82420000450000008a7b31000000003b0044423e82960000003b003e00454288000049004a00003f0000304942554700004e0000510047820000874900007f887d00004500003742007d000000824700580000470000008c42887b0000420000004434457f4b00004200007f450000887d51000000007b423f55590000005100008900008100877d4e3200004b0000794900005132000088000049570000455346000000817d0000005343004730000057000043000043799534000000790000578b9500753b00008800008179454e8a0000009500457b00000083593f00002c000000430075007b4700003e83344e00008300007d0096008a4e8100005100003e00008700007947344e494a740000003500570087000000880081313f4e00000000428800004257790000350000357931510000440000000045357f0000000000425744957951410000008a000000008a3f9581000000438c000099880000320000009300003599324300000088993f8e420045000000988e0000008e43814a4e00008500870000002f438e000099008a00007f428800004257517d0000000099317d000090008800550000414300004e8e81000000454600000032003488000095814e8a536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x88004528080000000000000000000000, 0x22a243b40000000000000000000000) :=
  checkBlock 8 9 16 0x83964a00009d008500793b000085000000437f8e42000000007f3b8a0000790000008e0040437f0000968542580000009f0000583132004400003b87000042003b0000004245430000004542888b0000000031003b448a0000003b4e000044000044340000004e00582e3b3a00009d00004b003b009d3d4a9600880000990000318e00003a00003100884b00000000458ca52f96427f000042000000934288795100008800008c00347d00008a8700003600004e45810000004658000000460045313a85530000004a8a00003a000051584200003a00008700005100458c4200003a4a9600000000453a3e00008c0058000035514288550000510000004e3a0000008c005831004e4285000000008b42000093008b44510000008600008b423b4e790000004000834700000042584b5557 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x88000528080000000000000000000000, 0x22e243b40000000000000000000000) :=
  checkBlock 8 9 16 0x584b0000007d4251000000473e00000037004549000037584255008300003b0000914200003400009937000042459d00580000008a7d000000009e454288000000008849008b4500008800004a00004e004245490000004249447d2f00008a0000884500000031497d4751000000914200000000453a3e000037004742885500003e000000003b5542510000850000420000407d5144000047003e0085000042404900004200008200008b423b4e00000049550000004e903e0000004249000036517d58577900004300004279000049000047790000000043004a879d8b000089008b00000043003d3b0000352f00477945510000008b45004e0000470000960000458a460000454e3a53000051000087004749000000453a3e0000008b0045008751000000403a0000000040999e0000968300000098960089008875004b7b470000008e008732494200000051870000403a000033008700004500513b494a5500000051008b0000530039460000004600518b4e8a000049008b000000004985930096000055008b8e3000003f00834042570000003b3f0057004b000045000045008b5142000042003f00003f00008b8a534600008b4a5974 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x88005128084000000000000000000000, 0x22a643b40000000000000000000000) :=
  checkBlock 7 7 12 0x860000860000518c0000000044585390a20000390058008c009e00000043000043004700004731538da62400005800000000478d9b007da2883a000000585300000043a379007f0000000000472b5144004d00004e0000443a430000440000443a537d0000004700514e0046888a000000007d430000000043472900008e3b244e00003b00003b994d00004d00470000437d5142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x88005128080000000000000000000000, 0x22a643b44000000000000000000000) :=
  checkBlock 8 8 15 0x4787000047000000a69b8700004a8396000043007d0000438300000083968c000000478c0000430047968742000042000000997d0000460000474e00004742879b0000004200873f8388000000987d00007900004688004500429b00003a8300003d000088000087422100000087883500008e833b00000000350087964200008a008e000096874e4300003a0000987d00008e0000a326000096007d8743000000008c008ea196833f810000003a00004e8e4300004a4700000040004a473b00000000003b3a2e40000087000047007f8a4e000086003f00003b4e4a960000007f000047839600009b00000047438300009d0000000031a323004d0047437d8e00007d00008c009647874200007d000000433f00584200003a0000008e7d4200007d8a4e8851000000458100000081440000007d00818e00884e0000450000884346000044004658a2000000008100007d88324e00003b0088468a00008c00007b00448a00004500008846000000818d0000810000418d880000009b007b888a4e2c00008100004e3b4d00007b00003b4d00008300445100008845583a530000420000964a00003a00003a0000514a96008800007b42470000003a3f00003300430083424d000000009b453e5355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x88001128080000000000000000000000, 0x22e643b40000000000000000000000) :=
  checkBlock 7 7 13 0x3e824700005900003e0059960000598242000000000044007a9951000000994200000044995159437f000037000043000000433e49570000007a0000493e57000000a2000095008c240000467a575347770000009900593e000000958a7d00008a00004255000000003f4700005800003f4359007d4200008a4e517f0000590000000045005942550000004300913a53477b8800000042470000004e82007a0000960082007a515383000000830000004288477b000049000000437d0000000000423e49438d577779 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x880041280a0000000000000000000000, 0x22b643b40000000000000000000000) :=
  checkBlock 7 6 14 0x77990000444a0000880057000000304200008100424a438b0000420000424a794d0000850000837f000000432e00003f743b00880000008b0000449d8c00003a880000004700837f00003b008385960000004d007f00000000004da332437d00007f963f8e42000000004d428b0000008c423a0000003a424457510000003b003646004400000096468553000042000088005700008e42004047004d00007b004200814a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x88004128088000000000000000000000, 0x22b643b60000000000000000000000) :=
  checkBlock 7 7 13 0x88000088798a00008b00830077004500000079008b77230000773542000000003b4e3200003b00883a000088000088438b00000090008a810000004e99004588794d0000004e0000004e3200000083007f963a2e3b000035007d0000007d8a4e88000035000000853b0000853183000093007f7d42510000002d3f005100000000883f468a0000510000513b3a000046000000884500443a855300004b00003a53004d55000000000044539000003b005100007d46240000003b004624883a00000000958b3500005300797d000053007d888a000000000085003b249800354b0000003d0035774e0000008500558300007f7d514257 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x88004128084000000000000000000000, 0x22b643b68000000000000000000000) :=
  checkBlock 7 8 12 0x7f0086000000850046900000004636a6a200005500000043530039460000a64e24000046000000863b4e883a00004e0000000079954e00000043005344361a000000514e88000046000000518b4e748a000000354b00003d4d000000774b000000430034774e31000000354d4000000055003b00774b004d0000003b4d3a0000430000790041000035003d773100000085008b00799e3b4e24000083000043005500444b3600007f0000003b859500007f000031009685830000000096838500792f000079008500007f8e7d5142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x88004128081000000000000000000000, 0x22b643b6c000000000000000000000) :=
  checkBlock 6 7 9 0x53453a00000000004d3a9600817440000000009e3a470000004335000087008b3f4d4200004b008700005100427f0000874d00000043428100000051004d000047349600004d813a4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x88004128080400000000000000000000, 0x22b643b6d000000000000000000000) :=
  checkBlock 6 7 12 0x8e00000036004e23003e000051003600457d000000007d8e4e00462c00003b4da20000450051000000743b4d00473a0000360000007b4546000045003b00009588000000473a744e8a000000008831a20000004e00462c0000960000460000008800863b4e2c313a85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x88004128080000000000000000000000, 0x22b643b6d400000000000000000000) :=
  checkBlock 8 8 13 0x9600004600004695888a000000009d7731000000008b793b000047004300008b0079773124000000410035313f4200008e00470000004324007496003b000000358b0000838e424a000000003f003b870000008c427d00003b000087007d42779900004200007d000042814a0000470000004a7700004a7d9900004a3f4e8e000088000000994e0000003f8e4200008388000000003f428e008381438b00008a0000007da2000099420000423a00003b007d00009b00008a24994e880000900000424400003b4e0000900088350000888a81794d00003f0000008e008a4e000000368c0000408a4443000000438a00004e4a47000000008b4d4e0000004e32003a2e000000008e4e23743b000000004a8385000000353a0043000045004700003a0000863d3b9b000000854a837f960000004500437d0000009379007d3a00008b8a880000003185004300007f4100003d0000968500009500008c009300003b9685318300000000004b8e00888b4300794d00000000950047452b008500880000478700008300003a00004447000085837f962f00009300008879000047000000318c99007943000000479300004300937f8e7d4251 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x880801280a0000000000000000000000, 0x22f643b40000000000000000000000) :=
  checkBlock 7 6 12 0x96757b008347550000490083530000007b5500007b8800007b007749000043005500490000004759000000835700004d778d0000004d00007b003a5500004759a0873096420000430000435300003b00310000533a490000004957000000962000008b2c538a460000004700004749000000433f597b000000433f0000424900004259774a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x88080128080000000000000000000000, 0x22f643b60000000000000000000000) :=
  checkBlock 8 8 15 0x468a0000790077420000964a00000096008b8300003f000045004a4e000079000000879e000047003f8e4342000000453b0000454a000045420000000040434200459196000000007da3008baa000040000030424749774d00004a0000008b4a4b510000004a00009642004b830000004b42008900004a8300000095000095434200008a0089750000424b477b5500008700004d003f00879100000043457b000000468b000081434e0000910077008300a2000077008b00007b007745000087007b007d00004d458a460000004d430000007b4300000088518b8a4e3a53000000004d0000003b004d30510047870000004d4900797d0000518b0000004d4900003653000000498b394600008b000079000000799500518b3b4e8a00008300008e8b00008800008b8e7d00000085930000830000497700879600000049008b7700008b7d8e3000000083370000008b4d7d0000930000510087960000007749008b00558e3040425700000057004b8a000000774d00513a000000007b3f530000008b4b00007b538a46000043003f000000007d47434d0000003a008b8300008b0000873f57510000000096478300000045477b55420000770000004d774b000077004500473a00004200813f4a59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x88100128080000000000000000000000, 0x2af643b40000000000000000000000) :=
  checkBlock 6 7 11 0x93000000494d77000000510000554259000000004435004942774b00000042000051000000933a55007d000000005a3b00513a59477f000000007f555900007f00590000005a00425955477b8800000000003b88474b79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x88000128080000000000000000000000, 0x3af643b40000000000000000000000) :=
  checkBlock 8 8 13 0x403530007d005a0000005a7a00008700460000008b355a4d59000000597f00004400490000958e8b00004900007a000000244a4e0058004999434b00000000438b35004d000000004b99314e00008b00009d008b5a00005a404957000099000000575a00008c7a530000003e005700003a5a53004d4900003e00003e00004d5a00007a00007a00445a53490000008e4200008c7a0000443e00007a53000000405700003e0036005953004d5a4391000057000099007a4b7f4700005300004a5a00000000535a967a00005357000000594d00005900573e00004d5a42000000009e594d00005900573e3d008b0000003e00003e4200583d0000003f3d00000096994b59000058004e577f8300003b00008d42000000009300450000428d29999d00000035420000424558000000999000008d4200004a00004e00005a4a240000008d7d005a0047424900009e008d7a4d0000007d490000464d000000444900004400007d464d900000007d0000405a498d00008600008d3e000000438d000082937d3d0000820000447a000082008d3e00000082937d0000007a0040495a470000005a4d0000a28b0000430000369900498d425779 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x88004528040000000000000000000000, 0x22a243b80000000000000000000000) :=
  checkBlock 8 7 14 0x44000045004451000000448b4f005300004000850000420032003b000031004f00004f423f0000007d00403b004244000087008b007900003d0000447d4000007d008b00008b7986495100008100008500007d0043498653000000324200530000008500008a79a7000000008b9900873c8649554a0000810000004f28420000005700008542938200000045007900005700458b4200003b00004f5700000096812e0000570081748a00005700000057930000879642824400000045815300003c0000550000873c4200007900007d8e00008e813200004300790000857400000034493c00008e00000043359900007993403b0000007d00818a0000458b00003d3c444a4e00000090008100004600007d530000003153810000310000850090790000315349a2320000007f0000344e3b00004e810000008e003b4e000043003c550000007d00008b8521007986494a540000a2000040000096009039490000900000004282854f00008100420000008796824e00003b000090000082574000003d00007f7d5100004000007f854f4400007d5358 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x88080528040000000000000000000000, 0x22e243b80000000000000000000000) :=
  checkBlock 6 6 11 0x810000538a000081000079004500008100008b5744000045538a4e00000000008b873c550000753f00003c00003c404e0000003e870000454400003e0000003e4e558396000000008b3f4000003d000044454e810000004575008100008600532100004779494a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x88000528040000000000000000000000, 0x2ae243b80000000000000000000000) :=
  checkBlock 8 8 16 0x4300008500870000910000554900000085913f3e00008a4500534a000000810085450000855354000000544700003f3e00009083000000008b4e3f00000000448b00544900008200008b444e57850000440000443f0000810000001b443700004a00003b443f00474e00003500370047544500005100880057000057900000004e3700004e4700003e00440047000082004700444e57937d000049003e0000370000903e000047494a0000820000450000930083374a000082574e557900004e00004e000000594f003e000000554e4599420000005400005500004a4e00589600903e8700009b005800004300450000823e000042003b4a4e7d00005500004a008a4e0000550091000000004e3e3f8796000000874a00440000008e8900870000008e894500000087437d00007d000000437d87008900004a8ea2000000937d0000963e824e00005900000000824e3e4f584200004a00000051873f7aa100000054a00000004600007d495447005588000000004e0055370000540082478a0000588800008a0000823e9100005500004e3f857975 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x88080128040000000000000000000000, 0x22a643b80000000000000000000000) :=
  checkBlock 8 9 15 0x5347000053000087007d0075000000474344219b8a000075008700004f0000877d49000000870000758999007d88000000007d343100000043870000437d00007d490000950000437d883200003b005500450000433c0044538a4e000040005500003c00003c404e0000008999000000008900533c004e8755860000003f9500754f00000000557b530000870000004e557b006f0000004e7b79950000400000000051404e5583000000554b00006f0083510000006f404400000047005545530000003e95005300000051990053834e3400009500004e550000510000954e00558300008775000083793b9600006f000000008b007d593f400000835500008700005589009000008700830000003b3453960000006f9500448a4e810000470000530000950055867b000000930055536f00006f000000446f004e7d000055532100004e007d00003e4779494a000000304f0000007500830079300000000089005700430075873b3c55000041000041004749000049000000443b0049865100000083002c9600004749554a00008500007d4700008586000000814500490000830000493b3e000037004500008300812c0000810000983b3c4a55535a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x88000128040000000000000000000000, 0x2aa643b80000000000000000000000) :=
  checkBlock 8 9 16 0x4f32004300000000000000864399317d8800003f00003100004555390000008e95438100007d004600003b000000457d81448a00824e00004100008100003c498d00008d0000814500007d4931000000853b004982540000810000937d0000003249000043008100003c004349548d00000000548d0000349500000093497d310000450000007d3b544386000043000034003c3b00003f000000957d004543814e00000000319300003221490000814e000085008145554a000000867d0000430000827d0055490000004a00558e81000000003e7d430055000000558e812400003e000043812e000000430055490000863e885a00008100004600497d000000448700004400458100853900004600004688000000320000545a43810000000099433c00003c3e00004300440000883e5a000000393e4f0000003c3254498d5800005100003e4f00003900008800427f00514300004400008c7b00007f00007b3f0044420000447d4a00007a540000880000007f45000000447d5100003e4f425859 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x88080128030000000000000000000000, 0x22a243bc0000000000000000000000) :=
  checkBlock 7 7 12 0x3b00004457870077000044000051578500005300420000534a4f0000003b5300008900887b5500000000460044578700004d770000004d43000000830077438d9100003f00008d00008d30460000534a4f00008300000047437b0000534a55960000005587000055000000818b445300004d004f000053008d4600004700008d8b44570000880000434f00004a557b8a0000004f8700004f00557b00000055004f7b8800004d004f57004a000000533b00008b000000518b43574486 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x88080128020400000000000000000000, 0x22a243bd0000000000000000000000) :=
  checkBlock 8 8 13 0x4f00000049000049448d85000000004d6f00003b893e0000003b873c5500006f00006f4d00000000553b1a0000550000004f874d3e3c88000000003b4f00006f552c00002c4a00004700005100008737850000003a39005100003a000000518d007d364749449000008800004d8700008300879b00000043000000446f494a000046003e00003e4d4f0000000046578700004900003e4f6f000046004a0000494477318d0000005787008300003e005700003a49444700004d0000004d4f6f000083470000008300812c4a55960000330000440000494a8700004f00004d4900004d81007d6f0000005700818b00004400360000364a00004d49000046004a000046004a4d4f6f8d00003a00570046004a00005700003a00007d008d3649444700004500003b2c00004d00003b3c4a558a000057004a0000430000009d0085a293000000493a3e000093009600000093773c4a3b0000550057000000556f3e0000004f004377000000773c3b000000a4006f00773c494a4d000096000000470000a236004a4900008b00490043578d000000570000474987000049008b0091a000003096774486 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x88080128020000000000000000000000, 0x22a243bd0400000000000000000000) :=
  checkBlock 8 8 14 0x31007900004300003e00777995000000008677794400003200008a4600005700003b000000007d793657430000790000008a7d6f4944510000009500008a00869d2900007b00003b770031494f00003a0000003b870095008300003a86300000000000003587004f00008757260000753e309642000000953b0000887b00008d8a000000953b006f0000957b863c55000028000000867b4100004177000000860032770000004100478a00863c490000008700494f00004f004900008b8600476f5100000083000096477b0000836f00004749554a000049000000003e9000494f8700000049004f4700004200938d7700004400000000438d4a490000494f00556f0000880087000000000043496f4a004f8d000083004f00000000423a2c4600003a00454400003a00003f300000790045443e470000004a6f00004a83559600000049004a0055870000465700004700008d00008b464f0000004400498d000049554a6f8a000000004f8d6f00008d009177000057006f0000003b43004f000000009da23c0000910000449d47497793000000008d7700004993330000880057518b864d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x88400128020000000000000000000000, 0x2aa243bc0000000000000000000000) :=
  checkBlock 8 8 15 0x419d000000003225238b00004f59000000320000355943004f4d00000057530000004f530000000054003c4653499d00000000594457007a43000000534a0000000000969143537a00007f570000004100399d00008c00009100003a9d3200009d7a530000544d49240000530000003e003c537a2e00003100004f5900004f00004f434d424700004d000000444d00008d5300002e967a00008d570000597f0000008b370000354300007a0000598d00474d428300000000578d00004a9600009600544700000096008d7a2e00000000930046004a8d96424d79000000008b8d4900004f00008e00008e00008c008e479d4900004900008600464f570000004600004f3e962e000046008b0000474300000000007d288e3200394900000047008b494f424d000000443b00004757000000399d0000008600009082444700008c00003c8e000000000043478e9d4a244900004a003b00000000394a000039479d494f536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x88000128020000000000000000000000, 0x6aa243bc0000000000000000000000) :=
  checkBlock 8 9 13 0x43427f000000510000008c55477f0000008c9600003e5500000099430000434f000000423b0000963e55477b88590000004a39000044470000008d820000003b82000000474a8e9d4900008100008200003900003c478e9d4f000000820000828d000058004a8e495500005500004900003a9d540086000000323c00008146000000008d004f00008d559d8100004300009d7b0081494a8e240000003b3e00850000009b3b00009b00003c003e00468d814f2e0000004f000031490000493a5400007d004900009b00474f000043004900004f0049475500004f00007d9500007d0047a48a000055000049004300004d5598863c000000369d00000049004d9d4f000049004f550000547d00004900009d00954f00004f550000004f3900554d00002000004f2e589600003a863e886f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x88000528008000000000000000000000, 0x22a243be0000000000000000000000) :=
  checkBlock 8 7 16 0x3e5500830000003f0000008638570000819b0000000099385700918a00008100005457294d000000543800003d3b0000863f0000004990770055000090000090400000888600004200008b00824d550000424e573e000000903b0000004e90770000490000868a3f0000420000863b00003b000086442f000086000049903f51000000009082008a4e577d7900000000960090394900004200824e00008c0000990057000093008c3642000057004200824e5500000049000090008800003d3b00003649a23200008b0000008b9b4900008b008c28003c420000a600009342824f00004200008240000000008590404b00003d00002e4000002e00008b427f4f00004f004000004f00008b008c7f42000000002e3b7f00002e40905144000000495400000000998800003c813f4f0000008b790000003e814f39000000003843004f00004f004b9900004f3f9d0000320024000000323f000000328e54384900008e00009b8a810000002d790046003e00002a004f008b9b5740000079008b003e00003d004900008e813200002e0000008e3d0081328a0000008e00960049005724824e00000083008b570000574f0000003749000000009943004b8800008b573a54554d000000008a7d009d4900007d004f000044004f000082498539000000008743004b8800003e00003e364955536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x88000128008000000000000000000000, 0x22a643be0000000000000000000000) :=
  checkBlock 8 9 15 0x570000900000003f7d0000383e490000007d000086383a000038007d8257790000004f00004f3f0000004ba200004f3f400000824e9d0000008e009000009b00908b008d00004e00005435003ea23200000000a25438004e8249000000002d003aa2400000003e824e576f000000004b003f3a00516d00008100000000544d810000463b6d000000874d00004d6d00006d00003c3b9d4900004f00004f00009d498700003200003e49004f810000900000002e3a004f9585000000328a0000003e324f9b3900004d00004d3200390000460000464b850000008c0044360000003938003e8200007d0000873c0000380000007d433c36000000823c54324900000000810049323c00008144000000334d00493e4f0000008800814600003a4b00004400003e002f32496d8d0000004338008200000000884f4300002d00004d3549320000007b45000045813a0000007b2d004d000000003c4982383e556f5300007f008b0000934f00008b8300004f004b00000000267f4b004f8800000000887d7f517500004b0000003e4200000000553b4b7f00004f7b88007d00003f0051536d59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x88000128010800000000000000000000, 0x22a243be8000000000000000000000) :=
  checkBlock 6 8 11 0x7a4300002d00430000003e004a37005700437a6d00007a00007f6d51000000007f3a00477500003a00003a008c000000474b7a7f00008a7b6d88000000005343007f0000825700005700004a7f004700537a7700007a00004a000000988d7a476d83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x88000128010000000000000000000000, 0x22a243be8800000000000000000000) :=
  checkBlock 8 9 13 0x4b0000007f44004d570000007f4b0000004f3c00005796537a0000004b0043000029384d007a4200003a00004b7a00004f004b4200007f007d51750000008a4400000000447f510000440000007a44470000003a7a0042774b9900004b00004457000000373c000057967a536d00007f00006b00006b8500003f4f00005100004700004b384200004b00518a7f750000003f4700004f430000004f0053477b000000003e4700513a0000004b99007d8a000047008a7a7f6d8800007f000000963857000091008b420000966d000000917f0000434d00007f6b0000000000968d6d47537a83000000008d0053919600000000008b4d7700008b838d00007b000000913a3847000000513500007d008b3f40420000007b47000000005347430000003f9d00534f9b000000518b8d8a7400000042007d7f00000000005100444b997f6d00004b007a000000004f006d968c00003c7a5300004300004f0000393744427700007f0055005100004b0000007f96008b42000000967f00537a7700003f6d830000550000554500005500004f445300006b00008600003c775300000000514090440000440000444500004f00005583539634000055003f00440000830045960000008b7700008b007d3f8e420000008b008300008b00004353870000534f3900006b00004d8b007d4000004f00535581744a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x88000128004800000000000000000000, 0x22a243bf8000000000000000000000) :=
  checkBlock 7 7 12 0x3d303e0000004e40000000866f3a000000793d004f00006f000090008d793a3e240000000083823d000086006f490000008d00004b86790000000099798600000049a2406f3a3877000000007a47830000003e436d0000006d4d003e00000000494738826f530000550000004d00475583000000004100553e4b00003e000000002d8a400000994b384d00008600007d007a4700000000002d4000002d55383a4d49004e79000000004d00000085008b244e00004b004d550000004d88863e00000055008c4b000000008b997900008b400000000099868b554d383a6f6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x88000128004020000000000000000000, 0x22a243bf8800000000000000000000) :=
  checkBlock 8 9 14 0x6d6f0000403e0000007d003e790000003e246f82000049008300008b0000003ea28d7900003e00003a00007900007d6da70044996f4200007900004900003e0000778d7942000000003d00003e553b00008b00008b006f55404200007d000000518b79005500003d448a4d74000083006d00002c0000518a0082000000004b8600512c008285000000868d00008d88000000354d3e0000518a00826d6f00006f000030510000009b8100518b74530000004200008a000086000000863e8224000000448b423b00004400000090823e00004451000000818b42407900008a0000005500479300004f0000554d00474200009600003b9300008b008c423e00000086004200963e82240000008c240000008b008c0086243e00004d007d8a0000005500008b00473a0000793b0000283e00004f44a24299000079008b008a000055004f420000004079004f44516f00000000998b00960000558e00004400008e6f0040a2420000008b790055000000445140000000816f4f8a746b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x88000128004000000000000000000000, 0x22a243bf8820000000000000000000) :=
  checkBlock 7 9 13 0x8d420000007a00003e000000a2902c3a0000008d00008da24700008300008d797a3800004700004700004049384277000000518a744d00006d000044000000430000436d2c003e000000446d2ba26f00007400006d6f8a00006d7a00008d0000773a007a0000007d6f00007a77490000490000967a00000088009600498d000038007d8a6f6d475300000096790000856f0000008b7400007d6f9b0000003e49008b00004d00448a00004d000079446f0000008b8a000000008b448a6f9b40000000837a000000877400007d6f4900000093007a880000006f0088938a79476b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x88000128000800000000000000000000, 0x22a243bfc000000000000000000000) :=
  checkBlock 7 7 13 0x8300000000328a0000497a47000000964a004700009300000091003138963e83000088005100000093008b00494d004a00003c0000004993008b4d00007a210000004d3a4b383700008a0000007b3735000000888a00000088933749477900008800007b0079000037000087474d490000004b960000008c4b88000000009943004b880000430033000000439938494d3a000000380000833a00000023007b833496000000850087a7000000004d963886000000004300003547998e7b494a6f6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x88000128000020000000000000000000, 0x22a243bfc800000000000000000000) :=
  checkBlock 8 8 13 0x870000004b407b00003b00007b00007b00518b4f8900008d0000990000994b006f96830000000099964a00008a0049004200004200008b494a6f4d0000007b8a004a00003f000043007b8a00004300004f3e0000430000007443964a0000430000006d880045320000934a293400003f000000326d4300006d00006d3f8a00004300874a816f530000003e00000083344a00510000914279000000875300008e000024834a00004d00002f00514a4900004f00000087968200000082264d00004f000000399687000000359e8b000035000032004d9900518e4a426f000000403b0000514900000000003e9687000087006f404d4200003b000034538a00004200003b005100003b0000003e006f83963500003b4b340000420000989d3c00003b002c00000000758e423c00003d0000003d874d9d404a746b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x88000128000400000000000000000000, 0x22a243bfc820000000000000000000) :=
  checkBlock 7 9 11 0x81360000008d7a478300000000838d34000000492f00003b004d00838738000083000086008e00007b008e983b3c00007b003b45000083000083007b3b4b740000740038000000957b45000000450000938a7b000093000043398d0000008e7b4b00008d0045000000477b00008e834b96340000003400384300000000314f3600000095368a3c0000008e00951f458100009000810000998d000086008d9300009900937b000087008d0000870000008a6b00003938323c210000008100873c4d496f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x88000128000000000000000000000000, 0x22a243bfcc20000000000000000000) :=
  checkBlock 8 9 13 0x8300000037004783000000009687420000374b000089477b000081000000838e420000961a000083516f00000000914b83000083000045470000470000753b4b7b0000008300005100833496000083816f3a0000003e4700007b00008b4d6f49740000000096918700000000474b0042008b3700000090373e7900008e000040000040993b000000834b0000830000008342873e9674000000009e4399008e0000420000510099008583004d966f00000000836f0000835196000000519600008a797a0000003e7a40000083000000008593000000389699790000008396743b00000099470000009199837a4b3a000045005100000000003c7a8593008b37000093003e4700008b000090850000003b7b470000a40086000047004200003b98370000003c00424d3e8774000087000033470000510042000087003500008700423700008e00870035473c9e00008700790000008693850000870000004093008a7b9d3200008700000033398b4d6f496b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x880001a1800000000000000000000000, 0x22a24a200000000000000000000000) :=
  checkBlock 7 7 13 0x320000475100003200000047820000008300008300005d478732963400000035943b53000000005500004f538700000053968634000000008d004937533a75000077000043470000475b00516d0000007d00375100000043910000393b0000005d477a530000770000430000917700007b3b0000003a4700777a00495375000077005b000049516d4a000000539100000000510000539e9100005d000000530043352e968700005d00538a7a0000770055000000374a0000004a877700880000950047000096777a537500008300004377000000478a00000049470000474300004b004f284a5d6d4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x88080121800400000000000000000000, 0x22a2ca200000000000000000000000) :=
  checkBlock 6 7 9 0x8100005500770000003e8d00005581000000001a94963b83370000003c3e00003e0000004b838d3a540000004d91000039830000008d0000484783008a810000005b8600393b00007b00005b7500008d00754f0000003c4f4d494a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x88000121800400000000000000000000, 0x2aa2ca200000000000000000000000) :=
  checkBlock 8 8 15 0x5100834d007d000000003e004a860000004d94005d4e87008337000000004a94a100003e00003e834d91000000003e007d000095005d4700948732000091007d86000000479500007d380000009194000086009100005d379c3200540000860000004799007d324e82000032000000478700864f0000003f004700005d934f4e000000954354963400000000908b48004a0000350000354a9400000048004a00000051320000004d480000514a940000825d9337863b00008300005d4700000083955400009500003a5400003a4a000000540031373e00004f005d0000373a474e7a0000430000498200004f000047494a00003a000049820000495800003700004e00004e3e00003a477a00004300003a47494a000000954300880000008d4a004e7a00007d005849540000003a0000940047008600000047968234320000003a0000430047000047823432007a4e00000086325400003a007a00003a494a4f8700000091820000488600000000a186370000864a00000094864f3b000000934e88000039497b000086004e000000378700914a000000324e00004e9600004f004e005486000038000086009432000090004f4e000043540000470000474e9682340000480000948c0000000048004a3793863b0000003a4700000047874e7a7775 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x88000121800000000000000000000000, 0x22a2ca200400000000000000000000) :=
  checkBlock 8 7 14 0x550051005b3400003b000037770000009637006f553a0000000000008335300000006d8300000087000087836d4e3a4354005100008600008300006d3f000000474f3a5100003800510000517f543b00004f0000000000478a008c7f3b5100004300000000517f3b000087008c433a547a00003b000049410000003b7b00775d00008300003700005b3f00004800770000774f3a3b00005b495100000043005b81004900004b0000003700496f8d00004b00008377393a54744a0000005500495400005d0000004a4300004a4e5400004a000000864a510000009686540000007b007d3200006d86000000006f8c32000093006d00004882869d583b00005400002e4e7a77000000003b7b4f0055000000497b000077514a000081000000556f00813500004f00004a6f4954744d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x88004121420000000000000000000000, 0x22a24aa00000000000000000000000) :=
  checkBlock 7 8 14 0x4700000047000049000049740047813600004900864a4400004a4800003b004a00000000358ba54900004000000000358b0085240000855b3b000000003600009c400086a58b008700003b854944510000007900490000474a4000008d00008b0086003d00008147400000003900960086404a00000036003b3a00004a49000000003b00003b000000aa940000aa3a358b00007900009500778b86249c405144570000000086007435004443000000867941004a000000743a00004400007a3d00004400813a3200864d00004a0000400000003a403b445154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x88004121400800000000000000000000, 0x22a24aa20000000000000000000000) :=
  checkBlock 8 6 14 0x7a320037000000879600004d0000004d7a0057a33a8d0000570000574400004b0000003b51442b0000008b3a7b40000081008800008200007900004d814044000082007a0000450000812e0040a200004d874e9800004800003d790000007aa33a000000793a0057007a0000933794000094008100007900004d8100008b00004d7988a20000003b4400004500002400009b254d8100573a000081007900877a4000007a000040004100003a430000007a4000003a00007a40410000444324a200874e3500007b00440000007b0000a20051859337000000008500004b0051792e320000440000513b3a400000009b790000414e880000880000000041443a4057860000008d00003b00883d0000440000818b000000814431403200008d0000510045000044004b403b0000009640813a7400004500004535000082004a00000040458144000085000082007a3500007a000040864b00454e5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x88004121400000000000000000000000, 0x22a24aa20800000000000000000000) :=
  checkBlock 8 8 12 0x880044000000853b000000773b450000008b3b340000003b8b4049000000323b000000007732934982000000408500003b4700003b00000028358b0000003b8537493a510000005b0049000000853400003a498600003b48000034000000869685003f00008b00474940510000003800510000518685000043008b00510047490000008649000085002c0000003b8586400000400000408d00004098380000003b405144574a0000007a380000494a000000452e000000452e82004a4400000087470088000045494800004a0000880000380000850000854100494a000000888d7a2400004900008a007a35514057000045004a00004a00988100003700820000454a48000000448a000087008d7a00008d00009300490051854a405b4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x88080121420000000000000000000000, 0x22e24aa00000000000000000000000) :=
  checkBlock 7 8 12 0x478d00004900884d000000009b8d0000000041938d005b85494f00004700004900474d00003a00008d000077007b9b494f8a000000003700838100494d00005700003b4900003b00493a514400000032004700000047813a450000003b00008d008b004d2e49000000818d008600003b26000000938d0000759600004986323a4f480000004d350000000088000000008388439648352e00007d00770083000045003700007700004829963b00004500008300008d8a91813a54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x88080121400000000000000000000000, 0x22e24aa20000000000000000000000) :=
  checkBlock 8 9 12 0x81440000934900003b00490000000093373b000000773b49000045004f44340000360049405100004f0040000000004f96913400007d00770000004b32403b00004f000077000032280000280032343b0000007d3b4b49000081004f003b0000005100008d00754f960000008d4f3c370000810000008d00008d81444f4d533a000000004500480000310000510000008b814d79403500008d0000960000004d004f98408144320000005b004d3c000000533c00009600008d81442e0000004f75000000007588008145004d35000000009b813244408a00007d00009377000051000051008e8d8300004400004400452e00008d370000514000000040008d79000040008677000048004029963b000000003953000096488d000043000000904400458a0000008348008a8d9100004d003600008a000096a00000008396904440813a54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x88100121400000000000000000000000, 0x2ae24aa00000000000000000000000) :=
  checkBlock 8 6 16 0x35540047880000004b002a44000000478700000045000045823200004f3a00003a00534a964800540000007d007f8a00007f009b860000009b96853b000000007700873f00684a00000045003a9100003540547a00008c00003300479b0000005332003a000000444f4e00000053374a960000004a5300002c000000402b473a000000374800440000968500002e00375393000000963a000000a33a7d7f3b0000400000403b0000003a00684000004047877a8d000000007a3854004800008a007a4e885100004e0000444a000000404a3b00004e7a005a00008600008d7a54007b79000000345300003f0000003243534a00000043405a00003f0000380000003837000086794a4e00004f004a5a00005a00003800004b005100384a344400000053004500009100007f8d4f3400004f003b8200004700005300860047340000400000953400000094345343000000474e007b794a005a489600008a004800009800790000438a540000510000004035545a8800005a0000008d794e00005a004e8700007900007935000040004387547a5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x88000121400000000000000000000000, 0x3ae24aa00000000000000000000000) :=
  checkBlock 8 10 13 0x9549007a0000007f0087000000864a94960000877a2000004000820000823a0000405a00008b000091008b824ea4000000003b3a0040440000003b7f00680000007d3f0049404a0000004a44000093000095007d8b404e570000004a0000354e0000005a40515700000000007f385400007f004e513500005300000040514e005a0000009c51000098000043004500000040384d35900000004e4d87547a00000000404e0000005a445135003d57918300000000004e579500009583400086000000007a355400005700005a00003d4a00375439004e00004a00004a57009b00007d8b00009500004d0000005154005a357a00009557834090000054005700000000407d0086578b8a79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x880011a1000000000000000000000000, 0x22a24ae00000000000000000000000) :=
  checkBlock 8 8 13 0x51000000005196002c8d007700000037320000009137003a814783530000004700510000470000867b53960000478100004f000000867b53003b825b00007f00008d000000378d000000003543918100008100003896344783000000003b407700000047775351000047005100007d00003f0000435d4757000000370000003448475383000000003f8c537b5b4a00007a000000009ba2004881000000003c8d3a7a0077470000003a87000000003c434700004b00003c477f8857000000004b833d00007f00007f8800000081438300005300007700837a2e475d0000007a770000000044437d00004a008a7757514e0000000000003aa23b4b00004b53830000870000007d4900008a5777510000810000005744510000574b5b58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x880001a1000000000000000000000000, 0x22b24ae00000000000000000000000) :=
  checkBlock 7 9 13 0x4a00007a4e0000008700007d000000951e00009394358b4000000000493e8a0000494a00007a00007d00008b354a404e57000087000000009500007d4300004e007d8b3249000000434e578a580000000000003a4e477a00004a5d530000515800009100003e0000393540007f000000953551000000439100004100003a3c9500000099405d4700007f000000403500000095965100003a474a000043000091877a4e00005100003d4e58578300004a008b00007a4e0000400051587900004f003a0000964a00003a004e7a0088000000474a0000004e4700437a00004a775100003a00007f4a0000007a4a535500000040490000007f7d0053885875 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x88080121000400000000000000000000, 0x22a2cae00000000000000000000000) :=
  checkBlock 8 9 13 0x2e0000810000814f910000240000368100000000005194968d3b000075000096000044758600008300008381557b000000444f00000093863b000044007d49773700008100770000380081003f0000009686773b000000557b00000096009186774f4d00003e000049000044960000393c2e0000004f00863b0000008d004800444f81000077000044000096818d000049007786370000810000009681830000009677864d3a54000049000000964383004f0000003c3b004300495700005b0075000000445b7b000057000044004d00000043773491000057000077514900000000447b96000054495b2486000057000000303a000000837734910000570000757b00007577370000570049000000835734383900007500570077000000004896810000435700003c00435d834700004f00009600003b00000000293b4b3837000000918147830000003b0000344800008e00004d4800009600918338377b554a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x88000121000400000000000000000000, 0x2aa2cae00000000000000000000000) :=
  checkBlock 8 8 15 0x484e0000484700008b00008b93000048470000574e7d0000003a4a00000099863b007a4d0000430000007a2e4e000000434e510000484700003b007a00004a000000384a910000547a4e4d000047000047485d830000003200004f820000004a39004f37480088000044000032490000950082008858000000470037484a00004800002b4300004400437a0000000082360032584954000087000000a4938600004847775100004a000000544a000082483b004700004e0000000000960000a186243b94008248000049544f000043007a004900004300004700009543344800003f00007a4e000000344a0082484f0000490000437a5487000043000000374834004900000087495400000000343200003f4a4800884f7b5b75000000003b4b8d005b00000048004a5b0000004b5800003e54000098008100003e96480051000058000000513e5400485b8d00009600003448000000002e8d987a000000987a82005100004300008200003e00814a480000003e7a445b4e3700007a000032004a000032004a370088000000354300008d00003a3337814847000000914e000048008100005800008848860000008e0088990000880083914e5b7b000000007a4e950000540082910000000000910034514e004700004e549600004e0000004e54907a83776d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x88080121100002000000000000000000, 0x22a2cae00400000000000000000000) :=
  checkBlock 7 7 13 0x8500009489000000793b474f00003b0086000040000043470096810000940000003c0086945b8900003b000044000000792d3b5b0000003400433b4700000000403b79000049438d7d5700003b005b00000081000000308100003c3b405547000055000000393b000000a28d0099003c00008d0090964740000000443b0000003b8543000000002d933b79000099000093969400009600430000900043007940475b57830000005b89000000003b2d005b894f7b00000000400047934f00000047400000400000404793000000009900794740835777 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x88080121040002000000000000000000, 0x22a2caf00400000000000000000000) :=
  checkBlock 7 7 12 0x4b0000813f00008b6f000000493b0000794100854f00004900008148000000444f34940000790049000000948500795700000094930079007b410000005a57898600000057490000430034834700004900004185000047750000008500754f006f51000000797d000000430086006f8500008b7d000095007d004f3f3b0000004900359500004b006f000093868500004b000043008b9b7d4400000000908e0096008b1c00003b000000959630430000002835004b0000359644835740 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x88080121020002000000000000000000, 0x22a2caf40400000000000000000000) :=
  checkBlock 6 8 9 0x5700490000006f55000047578a00003f48000077000000550043966f5400005500004f000057007b558a00000049570000006f49320000006f0000377796004986440000006f00006f838100007b0077960000007796864828 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x88080121000002000000000000000000, 0x22a2caf60400000000000000000000) :=
  checkBlock 8 8 15 0x497739430000000049867b0000003739004900000051490000004d00003d00513249863b7700004b00004d008637000043000000770000438d96860032496f3a00008500003b00005137000000510000004b403b960000480000483581478300008e00810000005183000083008581000051000000830047308135406f000000000081489183004b00004d4f0000003c4d6f7b5500003b0000384300004347000000009083008b39005525000000009000005199835537000000436f0000775100008b0047000000850000552428513b00008b00003b00002843a200000096305500009338000096003c47000000950055960000009095008500550000969400002c8928518340000086000000004f3b514000004f0000510000007d470000008b7d513b40773f000000006f00963b4f00003700003700000025903839340000000043963000002d00003543004100002d4f3b00000090003f0000838928000000779c8600009900860000000079832590963800007d0000000000968377940000008a1e003f8b350000008693000086003500000077210000007794792d9c0000300000852d4f3b5140440000004743008b0000510047770000008b77000077380000000035407751444957 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x88080121000000000000000000000000, 0x22a2cae00402000000000000000000) :=
  checkBlock 8 9 14 0x775d00510000003400009100438140005d00008300816f55000000370000000090919e40810000816f3a000000774f000088550000007700000000813a8d6f4f00558a000000003b77494400007700006f3a00003a0000886f55485a0000790000008900862e7b000000474000007b00004700007b4f813a550000370055008800004900003b557b000000558100004900557b4f000000008300513a3b004900003b00009300a249867700000049008600008d0000818b00554000005500440049a2320000004f8d0000778300009300008e833b0000960000964081000000438d000000438da2000000968d81493a6f5400000035005d8100005d8800770000003b0088557b000000003a496f000000003a4349000049008100776f470000008b6f007b558a0000006f00006f470045810000008100866f000000816f47494400008800003a3b0000005589000000003a55894f7b00003a00008d49000000324900003e3a4f6f007700002e003a00003a3b00004f7b007796000000005d0047937700004900770000778b6f000000450000008b33003d3b22000000373b00008b00006f4f493a7b86480000004400490000440000aa3a966f00003b000000774449860000007b4f00008300886f55545a4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x88400121000010000000000000000000, 0x2aa2cae00400000000000000000000) :=
  checkBlock 8 8 14 0x6d00408a580000009386963b00003f00000043549b7a00005a00008e007b5800005400005a0000004095543b9600005a00004000004e0000a39000000051408743547a830000008340000086000086485a00004e00002e00003a4044004f540000480000007d9300000051400000323a9654000000003d40a2000000008651408a00008200939d583b0000005a00003700009640548300000000403e548a7a7900003a004000004f008600004f00830000000044860000873e3a43400000000035320000003e0086a23a403b9600002e0000434e00007b3500864900006d000096830000490000434e00004340877a000000946d00003700007b6d9d0000380000328e008a00003e00003f8e9d4000000000488b000043873200000082483500003b00400000434e3e4958000000007a334f000000003e3a5400582e00008b003500003b3e49000000449600004a0048005449860000330048475a6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x88400121000000000000000000000000, 0x2aa2cae00410000000000000000000) :=
  checkBlock 8 8 16 0x7a3a54000047000093008b95007a0000008a004f3f00002d00283a3b00008700003b005a8b0000008b35008694445700005a000000007f3a51000000004e9100004e6d3d435400005a00003a00006d003843547a00007f000000007a5140000047000040513a0000474391000000433500000000002300002328313540510000003c94004347950000003b400000008795475d578300004f0000008a7a5a00003a003d00003751000037435400004e008600004e510054000044004e0000008b7d3f0000000000448b7d00863b5d00005d47000095000093008b7d51405779000000004924400000007940510000008649006d00003b000083000000448ba5000043000041003b00988e00009c8b003800002300005a8b510000003c3a004347953500003b004300960000003b518a6d40570000350000008b0000323a4986000049000000876d00494300006d574e546f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x88000121000000000000000000000000, 0x6aa2cae00400000000000000000000) :=
  checkBlock 7 7 12 0x4b00870000870088834e000000438d5a0000370055000043490000004f8d006d000037006d83000000008333a3006da10000009b810083000000a3818735000000258d004e00004f0087000090008d833700009000836d3e3a000024004e0000003a00248d0087440000009b81008300004387350000380000005100383a9000320000004b004300003b83000038998d0087963e40546f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x88080130040000000000000000000000, 0x22a24b200000000000000000000000) :=
  checkBlock 8 9 14 0x40004500008e00868b00000030003e4000003f004b0000003f4b4000460000003700008749003f40485c55000000488e0000007d31000086799600004400330000494800008e000000488b7b2f0000005c7b008689000000008b9e91008e00004500a70000008b798e906b4000008b006b0000870000006b8e794700006b00495c0000870000878b55460000440000443e0000967d00004800000079443e0000890079456ba254320000008749000000007d493200009500006b7900553c003e4700009500008b86000075004f0000816b0000006b8e31000000996b79472e000081006b00006b7900003c00003e3055460000004900000087493b55005400000087008b55004500008b0055590000005f79000079000000796b322000003500474954465c8a000000003b940000478a000000873b005f860000a2004700005f864800004644530000870000460000490046873b00003f0000965300008700862848550000860000490000004400005348a2470086008b00003d000000358a46558700000000958a790000008a475500867b545a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x88100530040000000000000000000000, 0x2aa24b200000000000000000000000) :=
  checkBlock 6 7 11 0x7a0086000045004289000000894f0000005986420000877a5300000087310000877d0000590000863e4f00000082320086008900003f004f008759535800003e00000047000044004fa3890000004f3e91310000008600004500000053454f89008732007a9400000099000086007a9f470000008a470037003e4f7954 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x88100130040000000000000000000000, 0x2aa64b200000000000000000000000) :=
  checkBlock 8 8 15 0x428d7d0000445a00007d0000445a4000004400003f000040583e4f0000004731000000354700497d0000000046354700495a000059000091003d4700008a004000005a9400005c000089008d7a000038a0005a82443700004f0000497d00004400495a5854000000004f00005989487a00004886000046004f000000493c003f580000004689008600004400003558a25400004600000046008600322d4f0000003f4400003fa35900008600440059584200004600440000480044545a940000003c003e0000003c2d420000445958000046000000592e44000000384400003c465854825300000000445a4300004345000031000058454f000045007d00008d000091318a000000499100008e000044008e470086945a547f000000484000004000007f4300445a00004400003e3f007f45000000950000829900455c4b0000005a48000039580000860000890087585953000094008700000000008e37459400008e799900000053958a00008e008c000000004599008a005f799500009400958782000049000000003d44581700008a007f225a547b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x88000130040000000000000000000000, 0x3aa24b200000000000000000000000) :=
  checkBlock 7 8 13 0x85000000944000009147810055000000598500004300009f9400009100874781530000440000814500000094850000480000000091a3003e314700004694815354000049000049400000864200008100857a00550000004600004049555c000000900000340040830037450000009032000000450000468ea78a00000040320037914700007d0000007a9400454f49000000000085999400008b000037004f007d90a23200000091000000a37d990046470000995c8a00008a7a44540000490057000000403b4f00000057540000000048998b00003b3f490000864f3e00003f00577d5879 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x88004130808000000000000000000000, 0x22a24b240000000000000000000000) :=
  checkBlock 8 7 13 0x7b003d0000008c8553000000826b000036854900004f0049000000854939000000483700008b000000488b00008b4f6b4d0000850000008700850000856b2e4f5332940000000032435300003e0000003c53434d000000823b0000008b3b000000438c00008285350000537d3800004d00008700483b3e4900004900530000008800823c00482c000048594f8d00004500003e0000420000434500548c0000008b0043007d00000087466b000000906b3e8a3b490000008d94004900003d00008ba1230000482c0000900096008a0000009d2b00498b6b000042594f7f000000008e7f3600004300540035490000008a88005400000000953a8800009037000037364800493e000048000048000082362c000088000037543e4d000042008a0000878c00000048320000483a00003a004d3e8800000042360000313e49530000004f00007f00883e0000004f7f4248000083465955 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x880041b0088000000000000000000000, 0x22a24ba40000000000000000000000) :=
  checkBlock 6 5 8 0x33880000008a7b00007b003d00578b00000000883a8b554d00000088004000004344320000003f4300448a00008b000094008c00003100004043009d96854251 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x880041b0028000000000000000000000, 0x22a24bac0000000000000000000000) :=
  checkBlock 7 6 14 0x8d0000408b00969c0000968800007f0046000000a18d00430000400000828d853500008d00008e7f7d0000007f8b000033003b8d00003300008200004200829485000000460082a28b3500008d7d4400008a00003b8d000085008d007b963e49000000008549440000440000832500000044a200855700003e43400000570083004355510000000044003d00498b390000004900888b554d0000004600440082850000003b0000420039358d000000828d8549000000883a000087000099884600003c00004685495553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x880041b0018000000000000000000000, 0x22a24bae0000000000000000000000) :=
  checkBlock 5 7 8 0x405100007f00003f535500000042000000425387000055005100428b9d00000000879d3f00008c427f4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x880041b0008000000000000000000000, 0x22a24baf0000000000000000000000) :=
  checkBlock 8 7 17 0x8b00000000363233003b8d0000440042000094008a008e327f000033000099000042940000000082a2398d8b0000420000828d8500000042947f350000008596000036003b8d3e00008d00007f3f00008d007f3b00007f437d00007b0049000000498d000046007b003d0049398b4d0000007f40000000498d3c00007f0000008543007f23420000000049428d0000009432008a7f000087008a0045003c2c440000008b0000003c3a00822c404d0000004d00003b428d007f3e4f00004200003244000000009d4f0036000000008ba29d00004f00008b43449c32000000004f8796420000008500009d008587940000850000003b4f879682405100004900004f0000000042874f2e00008549940000460000424f000000943300003c00420000828535498d5300003200007f0000358b49000039000051000082364346000000954600490000870000883f8300008a008200003a00007f8a3f0000830000368b51433e00000049000082003e3c8b4d000046000000008100833a4300468800003c000082854953550000003a4300000000438200424000003e555100000000857f3a0000008d00993a40000085420000008a3a4400008d000040005599000055513e4f0000550000518b0000008d00558b3e4d57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x88004130088000000000000000000000, 0x22a2cba40000000000000000000000) :=
  checkBlock 8 8 15 0x4000000036003f88a2000000248e007f000059883a000087007b007f0000590087888a00006b00007f00403542000024000000008c430040998800003700590024000000006b0040005999a2883a00006b00008e460000007f36000043008e403242485500008d00003a008a00887b00000048360000884500002c0000400044003a489900009400000098369d00450000440000a13a487b0000883d000088438b00008800008840554d000000320000448a000000003548320000000040003b48993a000000483a420000458a3700000000888a2b000000480000483a370000324000008c88004299438b0000003a3b000000003b008ba200000040003b993a37480000a300400000004440a20000008840000040963a43000000839400008c003b00404300008b8700003b000035007d4096428500000037480000964300000088963a000000003b000083599400003b0000830000593b373a00002f43964200008b000096003e4300448a7f0000008a3e0000324000000000408b370000880040430000004000833700433a4800007f0000876b425551 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x88004530009000000000000000000000, 0x22a2cbac0000000000000000000000) :=
  checkBlock 8 8 13 0x4000004083007f430000008b8a009600007b00350000574000318e4600008e00008200009d0036428c00000037850000002f9900903600002f40000000008e2f4054324900004f004900004f005400000088543500000048540000484083a200000049004f8b8a000046000087490054004f96000000854f000051490000008b00838200004f00490048329c00004938903e00004300009d0000004000003a4837990000005437000090005433498b0000000036009d4900009d00003699378b8700008b00008b004399834d00008e000000319d8700004800000032900087000036314985530000420000427f00009400008c4248000087008b00534659 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0xc8004530008000000000000000000000, 0x22a2cbac1000000000000000000000) :=
  checkBlock 7 9 15 0x463a0000008a0043008b900000360094008e4000008b00003600484454000000003f96007b00000000879c940000003600000094a12f54000036488b000000364843a23200008b000046003c9d8a3b4900000000540042968c00000000963e00003d440000962a3f8a00000000489e32009000008a00004400009c3b49a1009d8b00000044960000369d854f000000000000002b438332908b0000005400008a3b490087a1000000943200002b0000009432493b000000003a592b0090000087943f0000900094439d00003b009000009d877d51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x88004530008000000000000000000000, 0x4022a2cbac1000000000000000000000) :=
  checkBlock 8 7 14 0x8200980000000000383690323b0000003d4d818b00000082000044310000900000000042314400004443a38b4900009000000090480000324431538500004f000051004d008500008b000044000099850000003f0048a281324f2e000057000000328b4d00008b000085324f370000008500003f003c00483b0000854f000000483b000000483744003c540000003f3b000000873354000051004f00003754440000003b00a100008b85008720000000008b772400008b4f00008b00000037003b8b77549948a2320000003c4400002b3b0085824994000054000044510088009800000044aa0000004f00512e0000540000875144000000548b4d32940000870000002f3836000000433800834d00008100854f000000383600003b008b87008351900000004d004f3a00004f000049464200004300003f00003f4300003f7b00003b00a18b49004f000000490000814f540000510000519000004954384d328e000087008e00000044850000834d0000004300003b498b51000032000083008b4d0000854f00008300009c00318b51a2900000009c8700004f85948240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x88004130028400000000000000000000, 0x22a6cbac0000000000000000000000) :=
  checkBlock 7 6 13 0x7d000000323e0000003e883b8d000000002e39000000392e008832480000000094008d259c4400003900004400009000003e318da30000003ea28843850000003b9d0000008244850000009d870000448594000043003c004400004800393e00008c0000004400008e324399360000007d445400003b009800002b00008200003600480044a231003b3e9d0000a20044000082000039003631003b3e858d4900008800003f003e00003e88480000000048323e49000046003e00003e00468800003500008800423e493655 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x88004130028000000000000000000000, 0x22a6cbac0400000000000000000000) :=
  checkBlock 8 8 14 0x54000033409c000095004000548800000040830042000000548388485500008b00008c3c004800003c000094008e48000094008d00430000000033400048a2853500008e008d000096000048437f7d3200000077008b0000967b000036004243320000008b0088483b3e000000900000003e3b8d0000003e3b87b200009c0042960000003b9c8a0000005400000054353300000024a23b9c460000009d8d0000007d0000541e0000003926a29c2400008b0000393342824449000042003a002c00004900430000009c43000000854383000083967f00009500009500404300000000883643004283553e0000003b490000003b005700007d439c4000003b00a100420000003b0000433e9c9000009c8a000085003f0042967f445100008d0000003b0044003e32000046390000393d0000008832438b0000005400398b000000008b3b8d3e49000000498e00003e8800004900004900007b3e3754554d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x88004130018000000000000000000000, 0x22a6cbae0000000000000000000000) :=
  checkBlock 7 8 11 0x8d00004400003b2f40000040510000000000008c004644943b3a000038003f0000002b9d3b008300000040009d378b517f00008100000087008b4000004200488d9d000051003f008d00008d00002b9d3b000000449d00003b8d8b7f4f000000534200004f00000000338b008d9c00883e00008c42480000007f8300003f534655 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x8800413000c000000000000000000000, 0x22a6cbaf0000000000000000000000) :=
  checkBlock 8 7 15 0x3a850000374d000000003699003d4d0000000099aa00420000004300833e828b00000000433a3b00004300000043003e3182004283855100000085960042000085824f400000003c4f0000393700005100000000008b0085513a2c4f00008b4d000000513a003544409400002b008500000044250088000000a200394385530000404d00004400003a0040004d0000003b3a008a442c000000888b0000883100403e4f8d00000000009d8a900000430000430000003700439f8583400000009d420000000000948300008c9d3a85433b5100000000853a000000513a402c000000963a00003a008d8a440000004200008b8d2b0000963d000085513e4f7f00003a00007f0083008b42000000438a4600000000838543000000825400000000338b834046000099000029434f3e00000046990000003e008299834d55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x88004130009000000000000000000000, 0x22a6cbaf4000000000000000000000) :=
  checkBlock 8 8 15 0x7f830000002400008300000082858b2340430000008300008a88007f4346000000002f8b43005400000000003c8b9e42980000000036420000428c8b35490000007f5100000088324000002b0081000040850000857f4f00008800490000400000434982007f000048005400003700434f0000000049007f9c329000003c989e000000998a000043003840958b000000820040430000007f3a000040005400008d008800543aa200008b824600003a0042000000007f46000040329c0000003299880042a2488300008300000043958b0000498a7b3e00008200810000003e3300004f00003e4300004000003e3a000000403a4f48000048003e0000884f549900003e498b00005400002c4000000040a23e00000099003e403a00000000403f008d990000378b828300003a003200000082990000480083008b402c00980000003a008a8800000098888b3e7b4d00004d00460000460000003f46313a00008e003e004f42000048003e0000004835000048004f3e3a000000003200952c46000046004d3e8a8800003200003c00483e0000980000003e319d000042004d008c9f00003e7b00003e870000008c4200003300878285364953 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x88004130008400000000000000000000, 0x22a6cbaf5000000000000000000000) :=
  checkBlock 7 7 14 0x319d4900003200000090324800000088320000003a00322c4443000044498500004f0000000035a2320000000044a300810085324f2e0000004f009d870000009900433285499400000039000048a32500003e008a8800000025390000324600003e00324800000000829000008231a3000000324888438500003e003c004800008e0000002b8200002b0000007d00359f32439936000044004d00004d825400004300a20098000000484d3e9d0000a70042000000a732003e82854900004900004200820032002900814400008800000088a2482c00000031813e4f8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x88004130008100000000000000000000, 0x22a6cbaf5400000000000000000000) :=
  checkBlock 8 7 14 0x4f008b4400000042000043002f0000428c4837004900008b4400000000a299480000008b37434d3200004400000000003a00823e378325000000002d853a0000007d3a00007d423800000099820000903200008800000000a28390823e36000000838200003a000000a2009432003a9600009d00a30000328300000032009883948285000000002d3e32000000329c00002d3e828b4443000000003a0036a299000000000000270036a2320000002d2c82998b434d40000048000000859600002b450000009685433a000000008e48490000000083854300482c0000493500008800490048000035007d428c000000a14f00493f3200000000427d002c3b000000002b7d3b00008583008e3a00004900000000462c90378b0000008a000083008e3a2c000000493b000096857d433800004300830000380000460000854383903e0000a500850087000000430000002b4f00003e43a23200003e007d8a9000004f0000283b0000858300008a00384396447f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x88004130008040000000000000000000, 0x22a6cbaf5500000000000000000000) :=
  checkBlock 8 9 12 0x4300000082000054328b4d000000453a0000880048322c00005400004800883a000087000000459c8b823e000000003f00850000002b77879d250043000081008b000000003c8742000000009d42878298000085000032a200000000323f9d00004085822c44000000810087a3000000004000493b328b4d940000420000428e000049820000493200008b00003b008b4900984400004d000000a38c4400008c8200000000008b37440000008b853ba2482c00008b00003c4300000081004da300000048a2880000004d3b49320000008b004d54403e8d0000008d940000008c8b490000000085483a004200008b003d3223000000003a3f400000008e94482c0000a20000a29400003f0000004832a2000000003a002a9c9d008d8a2c4400008a0000000043a232008a9000004200003f00883a000042003f43963e7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x88004130008000000000000000000000, 0x22a6cbaf5540000000000000000000) :=
  checkBlock 8 9 16 0x8c3c82000000438d00004800438b0000008d9c7f000094008d0043000099008d000099820000430039a285000028000000a18c8b000048437f35000048008d00008a000048437f7d320000004600853500000043003b7d400000003533008b00003600003c007d324300008200008254007d3b8d00008e00009000a1008c0043350000008a3b00003b437d7f380000008a00003600003633820000003654328d0000540000a2947f000000008500002b8794008d42000000428b004000000042879482980000330000338d00004300003b004639000000430042a29400009800003b00003946a28d8b0000003300004800364332004200004000003b94000099000043a3008b8d82850000003b3300009e009c00a10000a28d8b00437f350000450000008d823b00008d437d44000039000077000000448d000032888b00008a7b3600007f00008a7b3f00003f0044430000008d00903600440000363b003f25000000008d0000888ba23b0042483e00008d00000088407b00003900000048403b0000008d00000044334539000000000077008d8e0000940000004677008d1ba2483200008200003e0048a2409900004800390000770000a246947b3700008d00400045438b00008200003f00003b483e494d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x88100530008000000000000000000000, 0x22e24b240000000000000000000000) :=
  checkBlock 6 6 12 0x3a54000086008a774d000000007b5477490000003a4d000000400000405944894f0000005c910000000043004f007791008a86005c993e000000005400429f000086005c77000096005c87497d000000009100874900590000003282000048003f894f9400004900000035430000498700004954910000914f8653 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x88100130008000000000000000000000, 0x22e64b240000000000000000000000) :=
  checkBlock 8 7 14 0x400000008d596800008d000048004d86000000958600009d0095820000009d00008600919582544900003a00004442000000002ba38900002d2c3200003e0000320082003e42000048888d0000003f3200680059864f53000000003f59680000900068003e330000900000448d000091000086003e0044405a0000916800008c00003e6845000000860091684f00000029008c38003e00004500003a5900005941009000009f00598d7d00004000000049323e00445a51437f00000086003288000000870000008695363e00003e00003e5c4500008a000000958a3e00009500009579007f8668490000008e4000004000688600008e0000000000404268005a7986950000687f0000003f005a000086003f95794d43000095000000320088000095869f0000368749537b0000000000988294005c3700007f5100003e0045000000998e7d000000958a680000683349000045008a0087000045008600879d7b00003e0000009194007f450000a6680000007f900000004d910000447f4500003e002d68334f00007b00003e95000068000000868e7b000068950000008c5a8d9d000035008600003e9c008d91000091009c008d7f000000400045006800008d3e0086914d000068000000003e495a000040689100007d0000915a7f51000091004000004d4500004000910000917f684f4377 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x88400130808000000000000000000000, 0x32e24b240000000000000000000000) :=
  checkBlock 7 7 11 0x430000002b433e00000000370054328b6b0000000091008a6b990000000048323700918b864d0000860000004d0000593800003e0036329943000000486b000000324d370000003a0000003a8d380000004d0000483b373299438b000000908b008600008b8a7f5100004d00008d3b0000866b00000000422b7f0000864d0000480042590000008d0086870059000032004d48378b00004d454f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x884001b0008000000000000000000000, 0x32e24ba40000000000000000000000) :=
  checkBlock 7 8 12 0x36a200008b008e5a000000437f00003e5c8a00008a0000438b7b000000453a008d0000008d008b008e3a000000879482400000003f3a00465c00005a008a000082403e4d00003e0000439100004d005700438b5100009100000057004d9900000000009540a28b94870000000042a200000042947f3b000000448a000049000037440000442c00003c3ea28b8d4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x88400130108000000000000000000000, 0x32e2cba40000000000000000000000) :=
  checkBlock 7 10 12 0x408d002d0000004800000032488da28600008600000000a29987406b0000005a99000045004000578b794d00007f00004500000086870000868d5a00005a7b0079000000993c008200004837005a8b3b00003b00009000008200009d0000a100005c8a99873b000000004d36330000009986005c87378b000087007f7d6b490000450000008d00869d0057000032009800007f0000403b2c4400008600004000863b4d0000007f44598b4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x88400130088000000000000000000000, 0x32e2cbb40000000000000000000000) :=
  checkBlock 7 8 12 0x4332407d000000903b3e0000008b7b00007d404200007d00006b00006b402e0000003237007b00404248000000003b3e000046003e3fa60042454900008a0048008b00008b2e0000004400468298000082864d00008700006b7d0000008200490000003a24004243999100007d7f00000045003700000036000040006b32003a994300000000990033324300003e6b49a600003200004987428b51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x88400530008000000000000000000000, 0x32e2cbbc0000000000000000000000) :=
  checkBlock 7 7 12 0x8a000000864d00009400009491498700000048005400008786497b0000007f9000007f00004d86913e0000004f0049540000a551000000a15182000000400000005144540000a2483294000091000051009da27f000000499900000000540051919c7f8a0000003c3b003e009d0000002d4d0000003c3b003e499900004d0000aa4900919400000000003b3c499986878b000000008a860000008a907f49000000907f517d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x8840013000c000000000000000000000, 0x32e6cbbc0000000000000000000000) :=
  checkBlock 6 7 11 0x7f7d00004000008a7f3e000000860000863e8b0000003e400086794d00004400004200447f00008600009000427f0000003682403e4f0000004046000000005a918d0000008200003a00828b3e0000445a40430000000033403e4f0000003e4f007d000000444300000044439c5a7f51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x88400130008040000000000000000000, 0x32e6cbbc4000000000000000000000) :=
  checkBlock 7 7 14 0x8700002c4d000000008294873b00004d008a00004d004400003b422b000048004d00008d0059004d9100004200004d32008240990000004d900000909d00000000003c44599d000000442d4d9900000048320000864d00444900004d2900007f8c378b000087000043003b8d00008d000043907f000000438d000000914386990000510000323c0040000032005100480000823c9c000000498d4200008d000090003600422b0000000051328d0000598699298b3e0000000051408200004d00000000909c00448b7f8a45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x88400130008000040000000000000000, 0x32e6cbbc4040000000000000000000) :=
  checkBlock 8 8 13 0x3b8b00004400008b3294000032005a009c7f000000003ea20000334832000033003e4200000044335a8d00000086007d360000007f5a4400007d0000007d5a4400003f3e2b000033007d0000330086007d003e3600003e3f0000007d4400004400003b3c9c5a328a0000005a000045005a3b8e008c000040003e005a950000860000005a323e0044003b8b7b00003200003f400000408b0000404500000000008b7b4082005a98000049002b00403e000000498d00009900005a0000490000495a3b8d8b00008e009c00003c8b7b864d0000005a40000000008600464d00008a00590086380000008d3e320000008e3a0042008240990000003e8d00865a9100000000380000440086918d00000000468d00004d0000193b3a373200000000004d37003e8d2700003a0044003294409900004400004433498b00000049007d3200009c5a000000498b8a00009f007d008e8d7f51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x88400130008000000000000000000000, 0x32e6cbbc4040040000000000000000) :=
  checkBlock 8 11 15 0x32000048400000002d004800004840a28d003e0000003a0087008da2000000450048997b860000480000543e3d00008600008645003e790000003200404d0000008b9000357f51000000008e0090540000002f0041540000244837003e000000870000004d9c8648000000415400008600008600008600909c8b48370000003c483ea23200004d00000000994d8b86007f8a00004500007d003e40000087000000a94d8b86820000008c009000003e31008e00869d00003e0086820000004d3c0000002f0086323300008700980000009d4d8648000000a28d00009c7f908b5a4900000000458294000000989483000094008a00005a837900005a0000009482005a830000947f510000004d40007f0000004200405a330000007d79007f00870000007d40007fa33b0000005a4000003b00980000004d8286000094879d7b493f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x88000130008000000000000000000000, 0x72e24b240000000000000000000000) :=
  checkBlock 6 8 11 0x4800008a492f000038003b0000008a464d57000048004d0000550000464d5700000055280000940000994d324f290000005c9100000000554d004f90000055a2000055005c8a9900004d004900003c4f00570000490057a5000086910000005c8a000049004d00000048404f32908b3e0000008a00008a5c497d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x88004130881000000000000000000000, 0x22a24b248000000000000000000000) :=
  checkBlock 7 6 10 0x424b000000423a4800008b0000358e000035420000598a46000000594b00004b4200004b00475400003f00008d003600008d683a483700000000854399007b0000008a4b004800008a463f0000008c0036005948000000003f5999000083008ba50000008b598a463a8800007b00003a008a4600009d000000475900003a6894487f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x88004130801000000000000000000000, 0x22a24b2c8000000000000000000000) :=
  checkBlock 8 7 14 0x95833f0000007b00008c8d4353004b0000534f00004300003e4b0000474f3700007b0000594f7f00003f0000004d8d000043000043530000473a993649000000004b596800004b00680000598a3e00004d0000350068433800003500003e00343a00004f00009500008b593e8a8800008300003a00688e000000944200004f00423f00008e000000005994343500008300004f438d3aa20000590000593e00004f328a7f0000003f7b00003300004d82360000003e8b684946000046004700007b004f00433f005300006800008c380000477f000000953e00003c0000a23e5900004b007b000068003e8b49000094008e7fa5000000003e838d0036004f0000004b94000038008c8e68373a00008b00005300008b388c00005900003f000039532c0000004346388e000038003f00353700000059947f00003e007b00000043993649420000008d870000004b888300008300907f7a48000082000047000059000085884b3500004f0000990083007a00003e594b3a00004700460000008e33004b3a4954 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x880041b0081000000000000000000000, 0x22a24ba48000000000000000000000) :=
  checkBlock 6 6 10 0x5a8500008800005a85810000594b000099008a00004b0046888b0000880000404d00000094374800004800004000888b007f0000400088814300008800005948833a00007f004b0000940000469600000088963e00004800460000963e59833f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x88004130091000000000000000000000, 0x22a2cba48000000000000000000000) :=
  checkBlock 5 6 10 0x390000005a3e0000957b3f000000000042957b00006b00008e8b353300007f0000957b3f480047000000428b00007b3f4b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x88004130081000000000000000000000, 0x22a2cba58000000000000000000000) :=
  checkBlock 8 7 14 0x8c5a427b47000000833f000057005a0000833f8800005a0035003f7f460000006b35003f0000350000003f8e287b4800004700007f460000350000008b0035007b8e3a4800005a00003a00003f7f46240000004b99007a003e00003a003f4d00003e00007b4737007f4200008a005a0000004700005a0000473a9f00006b8b990000004b47954600007a000000478d00353a48883600000051004b320000007a47000000007b30474d3a00006b0000325a007a000000877a000047000047485a3f00004d000051005a4700000086990000008b86004795483a880000008e0000432c3f00003f000000997b000043007a944800513500004b0000867b4d00005a00004d005a3a00007a0046352242000000008b000081434835000000854b00008500008e7b433f000047004800006b000000487b004300008e6b29000043323500004b00007b433f420000004700008b4d42000000008b430000876b510000003f43000042003f7b4d30000032000094860000003532008b000000294300950000004d95287b8e483a7440000000488e0000405a000037004600008b00006b884b007a0000460000477b5a350000005a88000033000000009f998800008b00007b8e743748000074003700002d404d3a54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x88004130001000000000000000000000, 0x22a24bac8000000000000000000000) :=
  checkBlock 8 9 15 0x47003f9900002f000000838840a50000830000838800006b7f7a0000004f3100002800004b003f464000009d7f420000008b00884b000000007a8846000040000000888b007a3e4b00004000008b006b380000880000830000828b993e4d3a00004600004b00004b467a0000480000002f48003c000083404b3a595400004900004659000049860000003546000051007a49000083590000008800810000277f3200007f000088327b474000009500009500477b0000000024952c53000035007b000032000035830000470000830000863a37883e4000000000838b35007b004700009500007f00007f7a833f00008c007b00885359480000370046000048590000003e3700000000320074333a494d0000003748000000373e4d8300004800490000494d00000074003a4d37000000004d889d007f477b540000009500850000858881007f00000085005900460000994d00000040460000370000003e405900003a86483500004300008d4d499c0000460049000049004d8a000099009586888b000000003a4048000000409c0088460000003f48598300004800009c00002c4887000000473100004d9f0085490000008700008d8600004600837a3c8853685a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x88080530001000000000000000000000, 0x22e24b248000000000000000000000) :=
  checkBlock 7 7 11 0x2f8b0000425387000000000048873a59540000005140000000510047403a000000477b000086009687420000850000003b420000009e914800003b498700005400000096874200000040480000543a0000004b3b42997b37000090007b0000870090a200000047004b0000793b998a3e000000494000000049400000460000594800403a00005900003b8642870000008700008754490000009987468a8b5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x88080130001000000000000000000000, 0x22e64b248000000000000000000000) :=
  checkBlock 8 7 14 0x370000008137426000008a00485a000085000000485960000081000000484260534f00004b57000060000000465a5700006000578b00000000380035914200008d004f00005900003c00003b0000494d860000004d91968d42600000490000004688000033493b000046590000008d91000035004946004d485a538700008b00530000003f0047008b4042000047540000000047403a0000490000004900593f00005947404200009400004b0000478742000000404800004800543a00004b00004b0048404299370000880089000087004800470000404ba2008a3e000048000000004248374b8b5c00004d0000988800005300008600433b49000047005300594800004800009546004700004300420000880000958a463b0000004688595c00008a00004946545a00000000998e3f00009587000042000053008e4800000087004b423b00004b54370000005499008a008b000099470000358749607b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x88000130001000000000000000000000, 0x2ae24b248000000000000000000000) :=
  checkBlock 6 8 10 0x91870000873a0000915300000059870000004b00483a8300000000578300004687990000910000830000004d5787993a3e540000004b8a00008b00820000003e000047549f000054000057468b8a000000000042470000004900004742a7378e997b5c79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x88000130800000000000000000000000, 0x22a24b249000000000000000000000) :=
  checkBlock 8 10 17 0x8100003f0000000000828994320000470000860082320068912d00009100009600004982477a000089004d00004d8d0086004700857487000081000091750000004375866b0000008d0000002e4385000000003b2e4d873c000047496f000000003b68006f0000683f7f000068006f000000437f75000075006f534759000000598d000000868b00008b7f775d00006b0047003f00006b750000475d00008b0000008a8d00008d00476f597400000000875d470000008d008e7f00008d00470000003f3b7f6f59684600000000008d748b3b0000454700003a490000007a7f00007f00007f6f680000740000007f476f000047007f00004700003b7f6f683a5900003b004700000047874200000042000000322d3a00009d860000477a8d7500008900000075890081470000003275866b000047008100007a00868d0000002e430042856f53000000008d680000008d684b00003b000000003645003ba29000007f428b775d4800000000006f8d41260000006f4600006b0088410000745f3200008a0000006b00006b6f3b3a00007f000000826f47003a7a000046003a7449000000006f2e003a000045473200003a745354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x88000130000000000000000000000000, 0x22a24ba49000000000000000000000) :=
  checkBlock 8 10 15 0x400086680053006b000000009d87008d0043687f000040000040850000810000868d3000006b53740000004499003000008b00443e77000033005300003b7f0000996b00008d0000816ba56f000000008da3680000a353006b000000009d87008d687f000040004400008630000081000086004787006b537400004000007f4400008d006b000086008d8b3000004b3e77000000448c0000870053466f42000000906f000000006b4b3e006800006f00684200006b00006b0000907f6f00006f683f400000003e77000053003c007f6f477a000000008b74490000004575000086008d743a00000091777a00004d000000444d008674535f00000086280000002e00408b00004b0000000000002c37004020a29c8b9000004000005900000000004d86403b0059878b0000594b4200008d00008d4b7a775d0000006f4d00000040007f6f410000860000400000407a7700007f004b0000880086007f2400004d406f3e00000000373a6b00003e000000004d373e6f00748d007f0000004d3e00003a6b00744044000000000094008d8b3277000045000045008b00327786000045000000468a000085868b740000004082004700008b0045744400004d0000440046000000482d004d00863a74535f54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x88004520840000000000000000000000, 0x22a25b200000000000000000000000) :=
  checkBlock 8 7 14 0x7d7f3b000079003d007d000000799600007a48454e00004e00007a000090004e0000907a79455400003f00000000829485460000003246544100000049007f85000046007a000000467f495400000043300000430081320000450000813200008a7a284e4a000000004554008800003c420000434a000049004200009600003c934f828500002800000096000000824293328600004200454e7d53000000009b4e3d0000003b4e007f00004e81455900004200810000790000a246004a5400008c000079007d8e000035000087007d8a004a00004342960000003d870048814e00004e0000880085008145000000814e8a00004342535c00000000997f000042004a85000000000093854241004a494f00000000930000435c42004a85536800000045000093008185000000004982937d4e00008500000087320000875c46000000854300454e545f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x88080520840000000000000000000000, 0x22e25b200000000000000000000000) :=
  checkBlock 6 7 11 0x753b4e000000874e0054990000004e834500813200000059000059439100790000544900000000814e8b3d000079450000455d8a0000450081000000005d434e0000004694000037005c9199008183000000794500004e00870000549975005d3b4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x88100520840000000000000000000000, 0x2ae25b200000000000000000000000) :=
  checkBlock 8 6 13 0x284a005800540000004f00000047548832000000430079000000893f594e00000059374f420000320000893b00005900000059284e420000004e8e003e494a990000005f51000000797a5400490000004a940000003ba18200008e004f794e00008800004e004f4289000000499300004f2b0000004a3f004f99854500000046004e00004e4200004900005f4e4a28000000935c0000495400004258310000005100004900005f00a33b4e93827d00000089420000850034007a3f00470000007a3500007a00004e00354243000047494a0000007a00003f003400008286324800008500470000000091823286420000820000820000933242007a4e00004e4a4f0000490000437a5400004a00009600580000004f4e0000825c8c4200004e7a5953 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x88000520840000000000000000000000, 0x3ae25b200000000000000000000000) :=
  checkBlock 8 7 13 0x43855400000000824e005d90007f000093850000005f4e814500004e00009300004a004e5d8100000000424f390000009c824e000000874e5d85530000005985000082008100004385530000820000829300003e0053005d9148000000855300009147007f4a680000004a3f005f0000004a540000685100003e007a4e83000000960000814300005f494e00005f540000008642000000930086426800008b5f0000000041939e009600004e3700684a4f850000003b007a5100009000007a514e0000005c93008500009600007a830035005c4e3700008a00490000494a00008a007a0000007a83000043354a4e3f004f450000005c0000964e3700003b00510000008a0000494a964e3f000000908b5f7d79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x88001120840000000000000000000000, 0x22a65b200000000000000000000000) :=
  checkBlock 8 8 13 0x5546004e8a00004e00008c00340046554200003e004200003e3b008d960000003e430000438a8800008c008e000086008c3e000000558c887b000047000089000000003b96a3314e7d000055000000004842950000280000004842559b390000004e258700000000004b0000823b9900004b95254e7d00008c00008c88000055957b6f0000540000814a00004200000087006f465500007d000046004a6f0000005500007d8a468854350000750042000083004a510000006f870000008245830000007b990000876f88553f000000479600004700009559008d00000000954743889900009500967d000000003e004796008145830000004700005988997b00000043870079000000a7000088004295310000008899000031963d000096457d0000007d00009487960000460000464288596f4e5c00004f00000000997b6f0000000096000089008388a2000038003b824655350000950000004a5c510000880082550000008600594f0000830000005c59435100004800009600824655870000880000594f7b000086007d0000008800957b0087596f3f0000470000957b000083000000824700000082478346555d68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x88004120c40000000000000000000000, 0x22b65b200000000000000000000000) :=
  checkBlock 7 8 13 0x884600003f4a00007a0000008d00008d00414300822c32000000498d000000498d864a5300003400000079344300000034957d0000000079350000003f798a95000049000000494800008294438d00008d00009382000049317d3b0000850000008a957d000082007a48450000003000483b0049000043007a0049284a000000483b00007b0000004a957d3f0000008b00824845594e00004a00000093850000850000598d00003c794b000000340000798832000000340088a25c463500007a004a5300004600430000450000463b0000007d468800008d7aa200874e54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x880041a0850000000000000000000000, 0x22b65b600000000000000000000000) :=
  checkBlock 5 6 9 0x4600007f008d000000007a7f55000000865c0000997f7d3f4b000042000000958b007f3f4f00007a00008c0034004500008d4f4253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x880041208d0000000000000000000000, 0x22b6db600000000000000000000000) :=
  checkBlock 6 6 13 0x4200004654000039007b0000427f4b000046004200000087417a4a3500000042460000007a00425500008a0000004131427d4b00007f0042007a4a3f0000000095000095313b0034008c004642000034000088468a0000814a00003f00008d3d00008d317a4e00004200000094424800003400008c420000957a4e53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x88004120850000000000000000000000, 0x22b6db680000000000000000000000) :=
  checkBlock 8 7 18 0x3d550000424f004a0000880042000000820055465400004200460000957b000099008d7f4b000000937a00860000420000937a7f4a35000000007a7f4200003e00003e484600000042007b0000a17f550000009b7f7d4b0000000042958b007f4f00008b0000007d42007a7f4a3f0000002c3100002c2e00003448004600000000957b0000997f3500000095009b2f00008c7f7d3f00004a007a0000008a008238003e004a370000003e004a280034423d0000008b0082484500008800008d0000008c317d000000317d3f4200008d7a4b00004200340000420000428d2c00003f0000423d4a4f000000007d3100468a004a74000082004a007a54000034004600820000000081008796004695000000992c00003e288c420000420000393e00009500930096347a554e0000007a003e4800000000488100000094488d39000000008d3948554200004f000042864a000000004a31007b350045000000874200488d0000420045008200003b317d00004200003f0039007a280000009642007a34554e530000004b0000814e00004e3e8a0000468200004f00004f7f00003e00384e4258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x88004120840400000000000000000000, 0x22b65b610000000000000000000000) :=
  checkBlock 8 6 17 0x85008145000000822c00000086940000933c324f00000000937d32004f000000007d88a200822c000000398d00003900494f42480000008a0000430000003b43314800003b004f0000003b31003543328d0000000000483b8d0000498e31000000488d0000428543864a00008200008d4300008d00854a0000003f00484f39000000004a00879600323b00003e7a00008100003f003b004a2c950000000086323f00004a00323b7d3100008500007d008148450000000095873f000088008145554e0000450000004e3800498200003e0000434e7a00004e004900004e434a5400002c000081420000220081007a0042480000002c3400007d8800003400450000000000323b998d438a0000454200008d7a4e5c00004900003900453e0000003b8d007d00004500008d3e394200003900008100008d007d3b00000087a2008500002c8d4f48325800007a00002c32000086008c00007b4f000039009b000000392d00874f0000940082488d00008200350000820000008248938685000081454200000049000000813c318d4a68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x88004120840000000000000000000000, 0x22b65b610400000000000000000000) :=
  checkBlock 7 7 12 0x4f0000418600000096008a00003b8e7d4e0000004a004679000000007935430000003543000087003934000035003f2e3200004200790074464e00004b00008846410000004b003400468800008a004a000000969300004b0000004a963f9500008a00008a88000000343f42993100000095004588794e7d5c0000003f00007949004a004641005568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x88080120840000000000000000000000, 0x22f65b200000000000000000000000) :=
  checkBlock 8 8 19 0x5500005d00005d0094344e00000000000000005d433b000000433b344e0054a299007d870000000046949900004691839600007d810000510000874e00008300004e7d9600815f0000005100003e4e000046548700815c3200000043000037007d348700007d5f000000595500008b007d4e46000079000000470000533e5400004f0055000000595500005c5435460000007d00004700005d435321000047000000005d3b5553000000534393374e87960000005500005f4e0000537b000000314e000047547d21000000007d8b5f794900008b00005f000000894e7d005387818a000000323100000095990053430000000000313f4e79000047000045005d00994e4383000000300000864832000030000045007d0000793e4896000000003c3586533b00000000434e5300000095878a810000790000473c49000048004f008100000000593500003b53870000004f00533b4986000083007d00490000830081595c280000870000007d9600818a0000839400000059003b004999007d47000081000049545c464a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x88000120c40000000000000000000000, 0x2af65b200000000000000000000000) :=
  checkBlock 6 8 12 0x7a540000513f000043004a000088007a34008e4e000000008846004a51005400000047004531000000303b4a00824e7d00004500007a00000000893b00433400003b82007a3248000045000000453b4300000000862e3b8200005400457a4e000000433b007a4a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x880001208c0000000000000000000000, 0x2af65b600000000000000000000000) :=
  checkBlock 7 10 14 0x4a000089000000008c3142004a00007b824700000000003e88424755000088540000008c4e0000559600008c005588599900008800007900493b0037000000340000880034374e470000420000009942597f4500000047000047498200000000494a28870000004200008d4a967f7d00003b000000823b4e003e00005900003532000000593782000037000034003747554200004800002e0055420000550000005542892b0000002e4800007a4e000034007d425900003e54870000490000003442597b53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x88000120840000000000000000000000, 0x2af65b680000000000000000000000) :=
  checkBlock 8 10 16 0x7a450049540000003e000032860000430000438600552c454200000086434a00004a0055000055490000420000494a0000004958549f2f000000424a00005500005500000000008219320000824e510055a19f3b3700004900004e004200004a494300550000000032425500007a5434470000003c4200004a494f0000007a00000086324300008d0086824800005500007a340000552b4e0000000082324800003f4e00002c000000869594000095003c8242000042494f00008500860000430094003b00004e420000357a0049284a0000490000437a548700002c004700009400009182009500000086940082394f000000004e00862842880000540000474a497b00004700000000478c4e7f00000000374f0000820046474200004700004e4f8800005500008c470000473e00008c887b00000000550000464e423b7f99000000000047007f31424a000051580000007f003f0000008c00968700003b7f31420000007f3100008c424a00824e7d00000037000000553e7a0000000042557a344700004e000000822c420000004e424a4f00004800007a4e0000550000894e0000007a5500824742000000424f00434a00004e004a7d87000000950000870000944f8c427b5359 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x880011a0900000000000000000000000, 0x22a25b240000000000000000000000) :=
  checkBlock 7 7 12 0x47957b00007f000091000049957b000094008e00000000912c4796834300000041004b284600000042000047007f007b464b590000009d86000047004e590000004759430000008a00009942004b597f000000820000004200462d430000420000824695470000000082479100004e0000340046a295597b000087000000480042960000794b8d00008d00464a000042000000007b2d874647774f00003b007f0000000034004647960000004746828355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x880011a0800000000000000000000000, 0x22a25b340000000000000000000000) :=
  checkBlock 8 7 15 0x430088003b00474e00004700004e438300003b0000008a43003b4e770000830000006f00879600008900838800000087963fa2000000004b000000833429478e0000008d830000883e00000083006f00008d883447a23a000000004d6f000000914783968200006f0000960000343f00007f00008e6f00009b00003583813a47004d4800000083880000463b0000880000008394002c3b3a00007f0000816f8a4e5500004b000086003f000000887b0000003c8c0000009e880000883c0082874700008d00008700948c7f3a4f00004f00004f42000000004b009d00823b00424f00007f00004b6f553a4800000000007f3b8e0000004800006f8e3b00007f007500006f004f004b8d88a23a0000470000474b00003f00000087008da23a4f42000000003f83000087008d0000873f6f9682460000460000006f96004642000000556f8a4e590000008600474900004e00007900008c494a00008c002c0046424300004e004200008746770000003b4a00008700008c7b4200008e0088004e466f0000008300008a4e7751000000284e00004200514359000000813a00008a0000008d8a477f00003a000000473a480000008100883a466f555c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x88001120880000000000000000000000, 0x22a2db240000000000000000000000) :=
  checkBlock 8 7 14 0x3f00009600005d4200003a82450000000051000000553fa145960000420000513b590000830000007d495100004200004e3b007d5900004600004600008c00830000498d3e3a000096000043003b9900005d454255477f00008c000000884700007900884d000046008859997b0000470000004500473b4d000034007b00008a7d59000000474e000045420000003f42590000420047008300007f000082830000a10000008d00824e0000003e3b3aa20000003a3b7f99510000004d42599643770000008800000022328a4e00003b4a00008c0000839600000087963242000087004200004700007d4288000000907900438100004200003b8a4e4600004a00003a5400003b00420000348a4e590000000042464d0000008c008100007f008135008d3a470000420000003a0042293500000087424d4300004200004800590000810000429647008d3a83000047008a000000000000593aa2998c00004700838e8800000000469b00434d0000009b3547817b556f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x88001120810000000000000000000000, 0x22a2db2c0000000000000000000000) :=
  checkBlock 8 8 14 0x890043000000464e8a00003a00434a00003a0082370000000000474f005543420000004e0000964f42000000424f0043004b3700004b00004e008a863e3b7f00004f005500004f4a00008c000086008c42000055883e7b0000004a00374f003400008600000047430000757b290000438c00004b0000437b4d42770000003b0000003b51587f0000004d8a00008a4b0058777d00004700004200003b00003b7f000034473a4b00000000873a3b00824e000000543a00004d8a3e0000008d394a0000000000958e7b00873c00004200003b3a480000004296000000343b824e00003f003a00007f4800004200004200000039473a96000000873b824e2c00003a00424a4f00002b008a004b00003a00003f4e000000478300000082833446960000007b004d46000000478d00007f4b0000007f997b000095007f833a880000004f7f0000353300007f4b000087000037004b3500007f00008e9500873f8300000048000046958e0000958c0000a2008c0000004d8c99887b42550000000000007f8d4b00003e4e3a00004d0000003a7f000046394b00003a00003a464e8a3b000048003e000000004b8c008331a200004b00004b3c00004e004d3e8a880000008d83004f00004b00004b38003e5500000096008e384e42586f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x88001120800000000000000000000000, 0x22a2db2d0000000000000000000000) :=
  checkBlock 5 9 11 0x4f5d000000008a3a3b007d510000000000006f94328700004e8a00008a79000000009487007d0086329d5800424d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x88000520808000000000000000000000, 0x22b25b240000000000000000000000) :=
  checkBlock 8 8 14 0x4300008a3f0000484f0000008a4e00008a86000000863b510000008a00863b0000008a008b00003200824e3b3f4d7d0000009600007d903b0000000096000096883200004e0000868b8a3b3f00007d00000000883b3286004e0000004900003b3286004e3f513e00007d000000004e8a4d00008b4f37007f00004f005d00000000948600007900009e8ba2320000005d370000867d824d9d000059000091530000917b00004f00004b000053003d4f8600000059874e93427700003a00004e420000324d0000004e85590000490000a200008559993e00004d7d000000320000323a4f0000850000438688000059000000410088864f4200000039820054004f495375000000008b00003d887900000000003c8b883f4f000087009600819400008100000000943b4900818b00000000948b3b79000000810082484f390000540000790000799600004300000038468b00002e0049798a00009d00003849823b4e4d0000008500002d00003f4d00854f320000004f810000003a0042008c9685395300000081003d4d000081000042000048813d4e00000000428139000000483d4e4f00003d00000088000096428c00004f004b00008c008a4e000000424f2d000000464e3d3b9d7f596f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x88000120818000000000000000000000, 0x22b65b240000000000000000000000) :=
  checkBlock 8 10 12 0x8d9d00004f00867f00003e0000004b00007f8337384e0000004f53007f000053007b007f8800007b00003800003f7b55004f000039000000887b5553427500004b0048000000374d00003b0088000000464d374b8d000000000048263a8800003f003d4d390000460042008100008d00003e3d88000045004d00008a88008100003e003842374e0000003b4500008a0000830000383f4200004200008b8a3b4e000026000000008a997d0000350000264e373b0000380000264e424b7f000000007f3a480000007b2d004e42004d00004b0000000039007f00823b4b3c00482c4f000053003e00003e004f810000008a810000004b38003e4237000000008d8e00003e8c000000484b003f83427f0000002c3e00002d00004500313e000000009e3c480000003c484b263a000048004b0000263e4288556f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x88000120808000000000000000000000, 0x22b65b250000000000000000000000) :=
  checkBlock 8 9 14 0x8d008679000000004800433200008600004f0000465d8d8a8b37000000009487000000378b00798600000000002b2e8d3e00009300000048000087005d8d378b86a23200007d00007d00004e8637829d0000004800a325000000483237000048004300004b0000003200868d00000082867d48000032009d4d378b00008a0000368600004d000041a100009d86324f0000008b480000008d91003243000095008d000000912d008d864f420000320000002c323a0000a2005588000000958649000049000000435500230000008d910043864f4200004f0000553a0000000088864f4200005500005482497b00000045430000a1008d0000008d9186000086414f77750000004d8d0000004d8d0000003e42a32500880000880082000000420000818da300008d8843850000007d2b0000423900003b007d00004d0042393e4900000000814d008523000000328a008d0000453a00000088a20082482c4f00003e000000483200004b3a00003a000093008300000048938d3200004285350000008ca2004d00008100004283453e880000008c0045420000450000008545423e49556f53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x880041a0801000000000000000000000, 0x22b25b248000000000000000000000) :=
  checkBlock 7 7 12 0x8847000000498100004900004b590000004f470000003f004b345988a23a000000008b4d498200003a0000004b3a59005300000059000083373a810000007f93000000837f8d7a000046008b007a00534948000053003a0049000000008b3e4900000000a69532003a5300003a598a0000380000830000594b3e000000a288000000a2880053323a7a4e0000000059343f00003a4700007a480000008100883a465c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x88004120811000000000000000000000, 0x22b2db248000000000000000000000) :=
  checkBlock 8 8 13 0x95000035008c0000384600009900004f0053879d420000003a480000007b424f8100000090837a00004b00003a5400004f00000083994b4200000042008793000000003e8c4200818b00008100009300394200008d7a834e3700004e00007b003c00003f004b95004d0000345c4600008e0000009e8e3c000045540000452c00004b004800008b008c00004b83a2000031000047468a3e00008300470048000047465c3a0000007b3f0000a2000087962600004b0000879531000046a400009900873c4200008c0000534800004800004e0042538700003c0000003f4e005c00a995837a8800008c0000000046000047004b348396000083883a00008600007b8e0000003800007b3ea4000093004b960000004b968e8c0000003f960000488d000088000088969983420000990000990000424f4e003500009000888300008d000099834b7a7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x88004120801000000000000000000000, 0x22b2db258000000000000000000000) :=
  checkBlock 8 8 13 0x430049000000883f0049000000334948004f0000495400004600420054744d000000480000438d3a00004b007a0000007a483a2f000000358700007a8300004200004246000023000083008c7b3a8800003f00460000830000960046343a0042000042003f00000000358c483a7a7f4700004600004600884200544d5c00009500000000878c9d4200004d00350000009000004d8d3e837a000045000045000095348a0000453a00000083340000003e7a4d480000008334003a0000000034953a0000003a963e00004500009995003a0000003e002c9534328a000000453e7a4e0000008d390000954d0047000000438100008300813645000000478d009500008d007b00873c4f42880000003e7a00004700008e008c00283800002b008d008c3e000000003e368145424953 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x88000120801000000000000000000000, 0x22f25b248000000000000000000000) :=
  checkBlock 8 9 14 0x7a008d000000004f434e004800004e000047000048003ba1373a000000a13700490088000037004f00599600004900009691864200004e00009b0068004f4700009d597a000000940059004f3700004f91004900000049007a9000003a00003a374f005948004e825300008d00000049964200004600008e00003b8d3a68000048000048470000003b688d000047000000008893003f3b9942597f00004d00008c00884700007f0000003e42885900004f000000594e3b00000087008c37009100003700919d4200003e003b4900000047930000003f4e00009300004791428988537b000000008a8159000042000048003a008a815300000000294e00004800000091964e3a0000940000002999594200003c00004f004e960000004f00493c0000004f009100493c860000004f3b004d96428d5387000037005c0000004691470000460000008d530000000045a747000000593700002c345391960000350000900000489100008d9653813a0000870000008d00434700004e004300003900435953370000450000004596990000009900008e8d59530000000045a7964b91428300003b0000490091004d00000091425900000000893b4d9d99000000794900890000000049958a00004f424d000000954f0091598b00004e000000918100490000494b3a00005900004f000059008e9100493c42537b74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x88000120900000000000000000000000, 0x22b25b249000000000000000000000) :=
  checkBlock 8 10 15 0x53000046004a3b007a8d00005900004d45000000340082007a4800008d0000004e8786425300004e0000003b00487a8d68000000004e53005f008632000090004e820000002c530059000032004d005986428b000000468d0000864d00008b5f792e0000470000860047530059000032008d005f000047007a0032530000000094478700007a8d684800004200008700005f0053004700598d7a00824e0000470000000094004e874768460000000082485300590000003400824800463b0000a1000000004ea168530059428b00004e0000468d0000864d00008b5f79370000007a9300008b00007a684a0000008b000068007a8d4800460000684a5f0000008642000000424b7a00005f8b597f00004d0000770000324e5f000000000091868d00003c00917b000000879300004e000087868d774200003b00864a5374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x88004120810000000000000000000000, 0x22b25b349000000000000000000000) :=
  checkBlock 8 10 12 0x7a007f000047007f0000006b0000417b393a0000008d390000479d53000047000000002d349d53873c0000200000003a474200008d00478a000000008b393f000039002d3a684600007a0000464200007f00003d007f00007a002b00333c473a00007a0000813a00425348000000002d3c00003c7a00003a4639000000003c7a3a47000086000000398d3a370000420000003d000096993a7a7f4a00004600004642000034000068463b000000004b9d3b00007a00483995000000473400003b48000088000046483900006800009600468a007a7f0000420000933700000042007a8c88008b1d8d0000006b7a0000009d7a00429600003b0000003793008d7a82000087003a00286800000037284a3d4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x88000120810000000000000000000000, 0x22f25b349000000000000000000000) :=
  checkBlock 8 9 14 0x8a7f000000004742004a7b0000004a86000000857a4e6b7500004e0000007f6b4a0000a30091007f4200007f004a00003d00008c004a3a4e7a770000004200857f00004e00004e42006b750000003c00474a000047420000004a8600007a7f3f00009100003400004a422900009d00428c00006b009d000087827a4e7737000000390000464e00004e007f0000003d4e4a8c0000304d420000008d004e460000008d00008d8a46004e3a004a0000007b0048003f39004e42748b000000397a003a00008d00008d7500008d0075470000770000008d00820000753a77477a0000003f000000756b00008b779e0000008d8b3b3900009e47744200008200008c8d00008800470000280000007b883a420082750000003a3b744e0000004286000000373f4e00007500009177008100004700006b00000047008d7577377a3a4a530000003a93007f0000003b0000008d7f4700003f0000473c880000007f3b48000000470039884e3a00003a00000000939e41000000003b878d964e7a0000005347000000303b00002f534e0000009489004e7b000000938600009600934e6b00004700003b8d003f0000002f00008c7b284e00004e00003f002894867f427568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x88000120800800000000000000000000, 0x22b25b359000000000000000000000) :=
  checkBlock 7 8 12 0x4700003a008600007a006f004d45000045000000883c6f000000450000773991754732530000450000455300000045000082344e0000455386000000474e000000458653755f000000490000344e8a000000008839413a00008a0000940000006f9b880000455f3a0000006f3b00007f000045798a4e000000373a00007547000081004d455332000047000000450047325300004700324e000000009b85410000005f4500000000799b8841323a7a6b00004e00004900530000324e000000008d818b468a0000850000004300008d818b5f00002d0041533a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x88000120800420000000000000000000, 0x22b25b359800000000000000000000) :=
  checkBlock 8 9 15 0x96000000000047008d3a91968a008200004742000088000088003b0000415f9600003b008800858c00003400003b2e000000880047960000888c3a42000086827500000042340000810042003b2e00008d00420000000087008d3a968a886f000000410000009b9100003a93298500009100008b000042918d000082003a00004100422e2d000000004334007a004229457700004200003b004282000077004100003f00416b1f00007a00003a004300002500003a43418700007a778d0000007b880039004500008800373a477500004200004234000042004100008100424500007a0042000034004245a32e0000450000008d00478a007a95886f320000007a00423f0000770081007a0000003975000029003b0000477a77373a4a0000003442000000410000003b8d4837004200005f003700008d00008d75a300000045008d8a912c3a00000000772d91003b4a7400004a00008a880000009c0096857a00007700750000004a75370000006b752f420000007586000045008d00003b6f8a00000096857a2e00007500009e42007a0000000093750000888a2c3200004300007588000075428c3a68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x88000120800402000000000000000000, 0x22b25b359820000000000000000000) :=
  checkBlock 6 7 10 0x493c003b000000363b0000a23c74000000422c0000426b3200003f006f0000009c0096870000004900918775006f8d000000429177860000006b2d00000000396f812c00008d00008d810000477a91000047003b000077008d2d3700008d00007547493a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x88000120800400800000000000000000, 0x22b25b359822000000000000000000) :=
  checkBlock 8 8 16 0x3a006b00000091007537470000370000755f00003436000000008200006f0089284d8600000086006f008928390000007700822d47422c00009100009b8500006b0091003a0000370000008d5f86000000212d00933c00000087a300000086a1000093005f8d9196340000002da100863b0000000086912d42000047000000430047918d7a7700003a00008700a1004700008500346b96000000009d009177a10000346b004782000000004d910000477a7700004d0000822c5f8d0000000043913400000088003934002e420000004200000047349691828675000000423400007a000042850000420000428200004d0000816b7aa32e0000008d9d000086007a9500008500008100858c6b886f3200005f003c000000003b77940000009600493b000085000077aa5f8d00003b0000003b005f8d49203700008e00002c8600004700003b8d006b0000470091779642740000002c3b0000960082007a91000075370000008237000096910000323900494200009600009100340000496f8200008d00770000006f948200006b0032006f8642000000828d0000966b7a2e000082003200000094000000917a8d7700004900007a8d753700423a68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x880001a0800400000000000000000000, 0x22b25b359822800000000000000000) :=
  checkBlock 7 8 12 0x930000007a870000002d478d00004d008d8b00008b00004d87a300000047008d2d00008d000000969d47004d8791770000000000a19d868d00008600470000868d41000000862e4d00008700009586000047917b000091000000410091478700000000304741000000477a918d7700000000930000008800499385000049911f860000007a9300008691476b7500008d008800000085008d88000000003a4788873c00008d00006b85496f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x88000120800400000000000000000000, 0x22b2db359822800000000000000000) :=
  checkBlock 8 10 14 0x8d000000914d86000000392d3c0000002d914700000091770000003445004d00003b004d2b8600009100770000916b390000002d9147750000000041004d873c6f00003700000000878d86910000000000472d82910000002d0000003b864d872e3c00000000884734000000868d00474100008d00008d864d00000093009586000082917b0000470000918d0000008d0043918600009100003b2e3c77000000850088009186000091476b7500000095880000880000882e0000940088000085410000864d873c6f3200006f00910000006f8d000077913200007500870000002d00917700883c0000910000008d6f498200008c00870000456f00008d00008d4900009177753a0000450000886f00008800410000917775324700003600003c850000009b85009139000000819100008145000088009175476b7a0000008729004d004900009e002c0000008d6f00008d7700008d00006f778700008d00009194006b759600000077200000413b3c2b000034002800000000a38d6f00008d7796000000778d000081008d6f3c0000340028360000343f00009100008d7700008500916b753900006b00860000750000753c0000003c912c3a4774 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x88000120800000000000000000000000, 0x22b25b359c00000000000000000000) :=
  checkBlock 7 9 11 0x478d3b7f00009100477a0000470000790000797a4e000000792d4a6b0000008900883200007a4e00006b0000007a6b4e4700003200004700494800000000477500749300007a0089007f6b4e5f4500007700003774000000796b49000077000000323a00460000464e745f8b0000004100474600006b000046494a00000088410000494a0000910000006b9c004800005f0077006b967a2e00464e68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x88004520440000000000000000000000, 0x22a25ba00000000000000000000000) :=
  checkBlock 6 7 9 0x494a0082937d510000008b00008b3f4500004500004a5c008185000000004982937d4e00000079004532007a00004a00000000854532004a8144000000454a0000877a4e54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x880045a0040000000000000000000000, 0x22a25be00000000000000000000000) :=
  checkBlock 8 6 14 0x794500000000934249850000450000827d000000937d00008b79495100008b55000081000082004285530000004500008e00797d51005300007a008b00003d00000093577d8a0000007900577d8e400000857f000000008b79510000855700008553000000998e000000999c8b0000009693850000005100458e0000518b7949554a00000000007d8a7f3c00008200007f7d3f000039000081008b000079008b9b00008b7f2d0000007f7d3f3e000000007f998a00000042998544000000005744007f854f000079003d00003e00797d5100008253580000550000007d000093009685000000854144574a00005500003d005587000000009342887900008e00008e8a0099000042009331000000423143000093797d51000046008100004600000035434285535c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x880045200c0000000000000000000000, 0x22a2dbe00000000000000000000000) :=
  checkBlock 8 7 14 0x9900000051318e00000000009b7d350000468579930000540000434e0059003d0000004a59550000450000510042557f0000005300000099584e0000002e9400555432000000993400000044435400554a0000004a4300009955428500004a00004a93000000444a0000530000445131a60000004451004500005100458a0000444a0000000051318e0000458c42437d9600000046540051003f000079580000850000317d530000007d0000993e510000007955468a0000007d008c0000007d3240003f00007d585100534288000000008b3d440000004532004a5400007d0000430000858b0000008a9b008b5900008e00444a3d000048454e000000437d0085538100005800008b0079002a000079007d425100003d00000079428500544e000000008b853b0000514e0000810000517d00007d00008b8535444a57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x88004520048000000000000000000000, 0x22a2dbe80000000000000000000000) :=
  checkBlock 7 8 11 0x493b00590000008a4e00497f00790000004e00009642a200000000395749004e8a0000003b490000404f4400008b00009b008b4e593d0000007f0000008c4e00004088a29900004f00400000824e570000008100424f0000820000324f0000007932540000824049000000004f824057440000490081000032003e00423953850000008a40000000510000993b437f00003b000093824e0000008a4000000000498a437f4400537d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x88004520040800000000000000000000, 0x22a2dbe88000000000000000000000) :=
  checkBlock 7 7 13 0x85004400008500003b87460000008541000048450000008594538100002f004600004400007d008500814021000046000000859400005186447949000000887900008846004e00000046880000007d7900002f0048400046494100000085410000484500007d0000484549440000009485007d53a2320000490000490000454e0000490000003c8557559e000000378100002f49320000410000870000874e3b000000003b963800558e000093008e0000004e3c570000410000873b9686340000440000967f00004955464a00000079000090814500000049870079557a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x88004520040000800000000000000000, 0x22a2dbe88800000000000000000000) :=
  checkBlock 7 6 12 0x5900007a404f00008b4e000000498b0000004e740000904a00008c7a00004a003f378100008100004400004e4a8b794500004500009300794900008b00008b3d4a00008100007949440000814e000000812c0042538500000000933142000093008200000093000093443142490000490000828c4e00004500008286004e537d000087000000007a2f0000934579490000590082000088855355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x88004520040000000000000000000000, 0x22a2dbe88800800000000000000000) :=
  checkBlock 8 8 15 0x7900007900937d00007d00008b85573b007a00008b003d0000007d3b007a5100593f000079000079007d570055000042003f005500003f513200003d00003d00000093797d513b000000938a000055877a4900004900009081008700790000458b0000008500007d964200000042005132490000420051348600003d00004500000028317d5100004559000000000049003231997d0059357f000059000079003d000079000079497d51000000008b8685000090008a00008a0093797d5740440000810000008b5100008b0085554900004000003f00008657853b000081008b00000093858600003d0000008b5785404474000000430079003d0000820000574a8500008e00008e0057790082003c7d3b0000550051000093877a000057007900008a008b00008b3f00009b873d0000810000818b000000348b00008b7951450000000000420000004682872b9300003b999600008b81000082004f00008b000000000000944035823d93a20000949957850000430000004579000000420057a2000057868293000042000057828c00008200005100450000793b9600009b810000009351578a7d4400004400003b005700003b009687000087818a0000003b8b0055000096008100008b00853b000057004344340000008b8500008b44404a744e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x88080520040002000000000000000000, 0x22e25ba00000000000000000000000) :=
  checkBlock 8 7 13 0x79450000004e3c750000870000510000008b9900000000378699873c3555005d0000004e860053000055000053449100008a0000750055000075449179000037000000434e4400003e000075000000354e55373b870000003d4e00000091355500005d00003f79450000000055370000449487000037005c91998396000000874e0000854f000000454e440000458b0053810000004475000000534f8100000091470000558700000087558b00532100004000003b003e4700003e4f79490000400000404e0000793e0086000040000086000000379989000099853555005d000085000087003e0000879699008b8300004e000000003b008b8500008b4e35374457 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x88080520040000000000000000000000, 0x22e25ba00002000000000000000000) :=
  checkBlock 8 9 14 0x4500004551005500000087400000008749555c0000550045008100007900004f00798b004549540000480000874e000054880000003b87000079830049000000550000558796993e00000000444f0055480000550000812e4e000088008137000081000081850000003f2800548879000000444e000049000000998800490000472e795435000093000000515c000047549900810000850000003e4f79494045a232000089000000558b870000003e754900009900590000550044750000910099799600004500005d538100000000553b9900000079558b5700000000478800008843990089000049790000008b810000810000868b794500005300004788750000003e87000087005700490000008b8846350000490000009187008b88405554000000574900005f0051000000558b00005f4549320000004928000051004932003700000000514991793e000000008b8854003f0000005400577949000075000054915346000043007500005457000000458b814e5c8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x88100520440000000000000000000000, 0x2ae25ba00000000000000000000000) :=
  checkBlock 5 6 8 0x465400000091794e00000086440000548800008889000000407a854500000000889889000054937d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x881005200c0000000000000000000000, 0x2ae25be00000000000000000000000) :=
  checkBlock 7 8 10 0x3b0087008c000000510058893100004400910093820000917900009900850000007d4a005987000000003f53590099a196000099008500007d005387000000993e0047794900003f000054003f40000000873e49000096003946000091000000003b544793000091878a00007d000045007d510053000045000047005953554288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x88100520048000000000000000000000, 0x2ae25be80000000000000000000000) :=
  checkBlock 7 6 11 0x497d00004e0000400044000044424f590000000000869100003d934f42000000408700009100854f4900000049004286000000490000494f8800004f0000594e42a200008800004f498a99000087005100000087494000547d3e000032004200003200008900008285423900000000932b3c0000853949000043000000004f9432495400004800880000004f8900004487000000824486425953 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x88100520040800000000000000000000, 0x2ae25be88000000000000000000000) :=
  checkBlock 6 8 8 0x450000310079470000930087000093478a00000047435300004a000000463288000091007d00007d0053882100008a00457949000047004600004e004437000000918a7900008c0000008c882b0000003e4f854500000000350000934f859400008543537a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x88100520040000000000000000000000, 0x2ae25be88800000000000000000000) :=
  checkBlock 8 6 12 0x4900003b3f0000003f3742990000877d000053000049005100005100004349533200007a00514044000000008900864a00004a007d8e000000003e4f890000948700008a00008999007da1a43b0000003e9100003e870000000090823e797a00008a00004a0000874300823b0000009e89009600002e82420000004f910000008259003e877a00004500008691000000853b004f000085459600004f003e000085457a79444e00004400004f530000534900005300000053599b0000535500009b00005955960000440055007d0000590000917900553e000000445953864200008700007986000000533200009300009979864200000086005500004332000086000086793b0000008755003b00005500007d005386422898964a0000003f0000553e0000003f4f533200003e005100003e0000937d00384e3b00000051008900007d000000594453930079864200005300009342000000863e7949820000000047004e4f4400004e00004955000055004e000047005542000000004f8593009179a03e000000944f00002e004e37000088790000004e3f0000004e444f8545000000854a00000093854f00009359537a48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x89000520440000000000000000000000, 0x3ae25ba00000000000000000000000) :=
  checkBlock 4 5 6 0x5400680000680000009b818b85000000908b7d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x890005a0040000000000000000000000, 0x3ae25be00000000000000000000000) :=
  checkBlock 6 6 11 0x2f00447a0000460044949300009600003f94000049404a850000009345003f004f510000000027003b514a00000000460000388b4a510000009382480000914749550000007d3f00003f007d5100000042934f58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x89000520041000000000000000000000, 0x3ae2dbe00000000000000000000000) :=
  checkBlock 7 7 11 0x3b00003e7a00000037007a4a00000083430038008800374754000042000047000054468a5c0000004000004a515c00005c4800003b00005c3e470000003e007a000040003e5c4a00008b54574900005400000082377a000000003b937a00545700003700003754000000008593000054004883377a000037003b0000003b9300003e7a40574a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x89000520040000000000000000000000, 0x3ae2dbe01000000000000000000000) :=
  checkBlock 8 9 15 0x4700005100004754310000000058000037000000914a47540000914e9699830000007a0000994a003e008b00003e583f00000054004e000000007a482b000058413e93000029000040009600580000002d325441990000818b4f0000005c41000000004a3b00004f41930000004f419937000090000000404e0000002f4f49000058005c41933e000000000000583e4f494200004e0000003e005c9e0044494a8b5785000000820000937a490047000049007a008244000034005c003f0000444f5100004f0000280000404f000000373f4a000083007a0081474800000083960000837a0000008a3f814400000047815c4e00008a00004783007a0049000046002e00380000818a00000047344a00008a00837a4e00008a000000478a3b0049000081007a4044540000000083002948000081003b00003b35443f00540000007a930000889900008100000048937a4400414f85450000004400008e0000003b54000044450093964e37000000008a86005158000000580044964e3f000086000000008a344544000000003b8e930000003200003b4a0000322e000043388e00a3000000388e9b000000a18e939600008a009b8854470000003b4e0000004700403b8a000000004e388a000047000000003840850000859c00514e3b930000004e0000515c938b577d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x88000520040000000000000000000000, 0x13ae25ba00000000000000000000000) :=
  checkBlock 8 8 14 0x8200000082445d4e00005d550000005d4300004e00004a4855910000003f4a004e0094000000444e5d810000570000943f0000934e000059000094570000870000008293a74e44000000943b0055000082000093944f48850000004354004e0000490057000000009140000000914083824e3d0000005435000000487f495500009100000000420000574e8355938500008700009157000000858200914e000085000085424400008500000085824e005500007f000000824f8500554248a03e00000000433f00a390000055008a7f00009b0000004e00944f005f93850000005f4e00004f004ea0814500004a00000059885500009b0000550000944f93000044005400004e00004e0055a95987850000008700009b00878548000000878554815300000055830000008391008100004f0082000053559385000053000000535d558700000057810000005d00005d559c000000515596830000005d47005500005d005593000051003d00007f5d000000510057000096833555918700004300009b0000578100000048000057409c93940000005700489300004800578755854a68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x880011a00c0000000000000000000000, 0x22a65ba00000000000000000000000) :=
  checkBlock 8 8 13 0x820000550058960000000089354a0000004a004035475700004600005851880000000000007a422e000096873f51000040000046820000967a55000000003e0059964258000000597a0000484600000088430000910045007a470000004643594200000082480000a74200004800597a8d000000423f00000043424781538300000091000088460000002e8200814800009500008c003f00489400002e0046820000880000470086000096882c000022000086820059484342537b00000046550000007d574a00000085000043874100590000580000004396420000990000425888000042004a0043577d5100008a00008d7a00007a4800008e008800008d7a460000007a2e000081008500004800510000513400582f94000035000086950081000000960086003595854342536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x880011a0048000000000000000000000, 0x22a65ba80000000000000000000000) :=
  checkBlock 7 8 13 0x3f0059005700005900005900008600350000008d350000957b4100006f59a2240000590000597b0000596f3f4200003b00003e0000003f94007b320000940000867b42410000003e8a000028000000009439870000390000008c952f7ba20000948942594f00005900000040596f0000833b000000007d6f320000837988000087005900003e008d00007d00856f2f4200007d575100008100004400463200004f00004f8d00008d005900862800003f000059510000867b00008100850000004fa28d6f944253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x880011a0040000000000000000000000, 0x22a65ba88000000000000000000000) :=
  checkBlock 8 8 14 0x5d005100530000830000835d0000003f2c0047007b53000000473400008353000000475500004753007b0000533ba6a29600000089940043002c0000000038834347000000434700002c004700009b6f535581000000005d5500003f00590000003700592e4753830000590000002e86537b0000008d6f0094000000003f00595383963b820000006f0000867b3f00003b0000007b5d00394700003f00007b008700899400004482594f0000005900863451000000468200008d000043003f2c005900009100003f00413047960000960000899400002d4381000000478c00860000008c47000000433f86827b00008200000094818c00860000818d6f534200009f00000000424753005591000000915581000051005d0000002f000000963000824247538d00004f00536f7a00000000004357407d000057003f0000575d470000890000514200000089350047570000570000475d968d0000870000403f0000003f00003c8d3500002d00005d008100003c000031488d2f00005d004800814347530000007a4b00000096480035000045000000378d484753000000004396350087000081007a000000489600000048969179475d5583000047000042000000428c3500000046005d0000002d43423547537b00008a005300005700003b003100004235538d00000051410000008a577d400000009b81556f4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x880051200c0000000000000000000000, 0x22a6dba00000000000000000000000) :=
  checkBlock 8 7 15 0x445700003900003987000085000087354300008600465700007a0046444e0000005779008751000086000000439587000094004a00448500008d007900007a44000000000088357a79955441000000004200880000880042953100008a00313d00009b45000000458500440000880081290035434e0000340000002f434200000099318851000000005199007932004a5400008a000000444e0000354a00003595430000440095009b51577d0000580046000048000055468100004600003b4e0058000000997d88000000442f0000008d2c007d4381a20000460000344e00007b007d88000046000045004e007d43818a00000000008551962e000081000035850000812f94000000957b008155000000359f00003e003230000046003b00008100003585007d322c0000002d3b484342000000540000464e3500817a53000055000000484e3900000051940000004e00420095250000008a000094424e39960000550042888700008a0000a64a0000003f00008e008c99314200004e00003142887d00000000882f3f00004e004a0000009686008c42957b59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x8c0011200c0000000000000000000000, 0x22e6dba00000000000000000000000) :=
  checkBlock 7 8 12 0x4a480000434e00004800000037824e2e0000003f32000000825300004a8c950000470000475987a600004500009500009182538300004a00008a4e00004e004a83340000000046594e000000958e0091530000000047539500000047538c000000955987000000860000598c53a100004500009500915383964200000000758a4e00003f83000055008a590000005542000055008a9100000091428353880000003f0055830000000000323f45430000002f00439f00000000459f4342835381 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x880011200c0000000000000000000000, 0x422e6dba00000000000000000000000) :=
  checkBlock 8 9 15 0x424700003b590000000000005443350055954700598d00009800004a0000820000554a35890000400000000000553595828d4757000000440000444e00002c3b5700005500003f89000000004243889959370000005800005842960000002800580000554a00008200553b8900004247570000820000470000470000423595000000999559960000004482004a0000820000820055893b000034004447578d00008c00990059000055009b000000554700004359998a883e000000474e0000234a00000047964200008a00510000008c3500004e23000089444a570000004ea200004e00004e4300958a887d000034005800008c0000004742913f0000004755000088000047424e000042580000004e7a9000003f004700558145000000483e00003f00008d3b98008800004100004100453e000094000043000044349f3f8100000088000000454300558e0000883e000000342c00003f5994000000482f4796000041004800002c3f000034005500003e434781420000004746000000433f000000484337000046004e3b2e0000003f3e00464282000000813f000034420000004e900000000041829f8d3700009100009100903f000000958d000000958d8947597a5383 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x88001120050000000000000000000000, 0x22a6dba80000000000000000000000) :=
  checkBlock 8 8 16 0x4e8a88000091890000820088000055008937000082000000883f48423e0000000000003e40a68900004f588a0000000044003e894e8200004a0055009c0000484300004600004f3700008d3e8942000058004200004300004800583e3b0000548d9600004300004e00434288990000000000a6898a4e0000005800003f4e003ba60043960000003b4e0089004342000043004700008a4e887d000043005500000090894e0000890000003891553f000000000031957a8d000000880000907a5400003148434783000055004e00008e00750000870075008e424a000000910000003900008247000087559500914842000058000000002d484700554200008c88993e000000889900005591000000434800880000008248424700002d0000003c7547009100008200580000004e8242954f537b0000550000580048000058000048420000487a95000028000048559b3900000000008a4e005599000000943b00559525000000003e00003f3b584f00009b008d000000003c429400550000463f954e39870000000082424800002f4000000042000000003b420000448a9900004b95310082254e7d00008c00008e008c4200008c880000004f58000058000096860000558c42957b6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x88005120040000000000000000000000, 0x22a6dba90000000000000000000000) :=
  checkBlock 7 8 11 0x86008d00008d00004600004542007a2500007a008100008551434e0000007d880000007d438100000041820000827d000000997d880000008843004a812c00000000997d8e000000559b8d00005500002b419f000000818d00007b008d00008e812c00007b8694424800007d0000460000434a8d0000008d00434a3400007d8800002f0000004e434a8100000046350000a74100004e4300817a54000000003e0035428d0000005100357d000035000048318d000000814800004f0051003542943258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x8c001120040000000000000000000000, 0x22e6dba90000000000000000000000) :=
  checkBlock 7 7 15 0x454e0000940091810000008300880081370000005500470086a70000838e00008e3400009400008e83814a000086000000998c4700002541000083008600008c475d00009500835542000000558e008600000043af8800810000009500838e00005586000083814a9800000055000032479500009586009100002c000000302d47000000470000413f9586000095000037003e830046554282480000003747004e00880000004748815400008100004f42000088004200958658 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x88001120040000000000000000000000, 0x422e6dba90000000000000000000000) :=
  checkBlock 8 10 16 0x518d00005100005d005100003f00008d370047907a0000007a43814e00000000004642007a003200004a00004a2c559f430000004e000043559100900000558d000091a7000000812c0098000051000041810000320081004a0000513e7a8d00007a0081003e00007a00002c43514e00004a00880000004a96003e420081559f3700004500000000002da14396000042812c0000004300814a008200004300450000960000814a000096822c980000002d373e4e0000960000a1000043a700007a90008191553f00000034004396000043000043340088000043004a812c0000000000434a2d0000004355002f9196008100004a00558d000041000034559f37000043000043000043342f0000002b894100004300000043963700008d345542474800004300003e004a370000380037470000002d004847000000003747484a340088000045004100003748000048008947004a8100003e0000003e0046432f00004e00004135000044004e3e370000380000003246410000009f9000002d003448004437477a5400000089810000000098008d37003f483b00003500940081000035004800518d4258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x880041a0440000000000000000000000, 0x22b65ba00000000000000000000000) :=
  checkBlock 6 7 11 0x5900004900000000937d404a0000007a460000007d00860046494400000000350000498685007d93405a000093004800003b4400007d4a5c5100002c00003200007a4800004500003f35007a465c004a00008100007a0000480046940000480046828d0000960000968d00008886855a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x880041204c0000000000000000000000, 0x22b6dba00000000000000000000000) :=
  checkBlock 7 7 12 0x740051400000534600004000a60000007d5100007d00874e74a23200000053468a000000980000347da64a0000480000405400002800465300000043000048398d0000004398850000987d4e000046000000452800003b464e8a8800003f00007d31004500000046748a000000850044434a00000000444132000041000044434a540000950000000044a22e9400007d000041854300007d8a53810000810000008746000000005443354e000046000043004654538d7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x88004120460000000000000000000000, 0x22b6dba80000000000000000000000) :=
  checkBlock 6 6 10 0x3d0000863b0046490000007a0044004993400000860000007d3100004a008500008d7d490000008200493b4644000093007d002c004a485300003d000000740040463500000000432a46000000744181440000430000482e000000358d465354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x88004120440800000000000000000000, 0x22b6dbaa0000000000000000000000) :=
  checkBlock 7 6 13 0x53463b000000008e7d31000000373500009385940000460044004e79a23200003800000035460000464e000000404e380000860000008685930000a200598d443b8200004400003100435300000079344e4a0000009f460000454e00003153880000000046440045000000482f533200000041000041438d00000034434e4a810000005381000000874600004a00465300004000870000400087594e8d7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x88004120440000000000000000000000, 0x22b6dbaa0800000000000000000000) :=
  checkBlock 8 8 15 0x7a0000004049510000940093007d000000008843810000003900008141940000009c0088a2433b000000468d822c5300002c00004b8d000000007d93510000004b00519c3486000000538d00005386480000004993000000817b0000008b2f3f59404a00005900000096000045935937000082007a0000828e3800003700008d590000003b377d4a000000240000000082a28e430000950000958e3f3500007a00008a00827d380000430000497d4a790000008d00008d007d008596820000004b38000043814a00004500000087438d7a2c000087004500005100384a000046000000878d82004a00000043000051798a00007d0000510093850000878d82004a963b0000450000598a00007d00434a81440000008d49000000498d3400007d46000000988800940000980094374500008d004982000053000045814a000000490000530049438d7a4800000049004543000049000087812e00000000003f8795000088000044877d31000000454843340000008100409500009500004993000046009300004087437d8a744e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x880041a0050000000000000000000000, 0x22b65be00000000000000000000000) :=
  checkBlock 7 6 15 0x55950000828d7a0000007d000046007f4f3f0000340082440000390000008293000082398d534200000040007f42000000007f00398d3b00880000000000939600822d8d003e00007f440000820000398c3c424f000000008a008200004f3b0042934051000044004600004f00004f39425358000000510000880000884b3e8a000000957b0000887d00007d008d000099008d8b2f000099008d7f000095000095008b87007d5100008d0000860000863400469453420000810000008855870000007f4b0000004695538d7a5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x880041200d0000000000000000000000, 0x22b6dbe00000000000000000000000) :=
  checkBlock 8 7 13 0x95000051004b0000584e31000046550000580000344e0000954688000000003e4655818a00003000007f240074000000410000957b00007f44a60074340000008b2f814a000000450095000000967f000048818c0000007f3d0000350081958700007b000099008d7f00004e812f940000000099968d0000004193000000004b8e9600004100968c7b950000002f96000000a3958c00008c00008d96447d310000004581000025007b0046950000004e004ba000004e468d8b00000035460000008796004695000000003e4b000000357b4a348c5542000055000000009e0042af950000395587000039005400003d0000314100424a00007f4b00004200540000954b4400000087960000008ca231000048944e000044009300009495538d000095008d000042008d940055817a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x88004120058000000000000000000000, 0x22b6dbe80000000000000000000000) :=
  checkBlock 7 6 14 0x51004f004e0000007d000040000000353c00964e000000934e7d873b00000000223e4e883100004e004f000000004e00004e3e3c958800004e818b8a0000008d000099008d8b0000004e8d00003d008d87963b820000480000004fa2930000480000003c3e4f390000004f2600000000822d00394f3b4000003500480000003d945100002e0000440000008b2d3b8d4f7f0000003595000094003c00007d823b00000035007b007d310082380000008c823e4e42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x88004120050800000000000000000000, 0x22b6dbe88000000000000000000000) :=
  checkBlock 6 7 11 0x44007d00008d873b820000300046000000007f41007b8c3400004e00007b55814a00000000534a004e0044004893000000004635400000314e00003555870000008d9400558100008700008c0000004100400000554694a18d7f7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x88004120050000800000000000000000, 0x22b6dbe88800000000000000000000) :=
  checkBlock 7 8 12 0x4a00000099008d8b00005500744a00000000318d00000081008d8c942e000000938d8200003b0000390045a3000081008d2b4e000000950055873f7a2c0000007f4f0055000000957b0000008b4a4000000082003b2d0000009b8c5539000000948700007d00008855003b997f3f000039008d000039007f000051280000007f51413d0000008286000000008d99317f7d4400003900003900003b000044398d0055945342 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x88004120050000000000000000000000, 0x22b6dbe88800800000000000000000) :=
  checkBlock 8 8 14 0x3500008b3f2f00005500004235939500000087510000873f7a00000000003c428600409300004b004500004b3100004b00007d9600000000997d31344200008700004b8d7a7f440000007b550000009540440000008b3f0055817400008100008a0000814a000096004f429500000000888b000087390000387f8a0000003e9382000000354200008d007d822c00003d4f3b0000810000398d0000008d00313b0000008d8200003f55a4877a00008a000038000038314a0000004000004000468b000037968a00004600005100008d8796823b000086008700008b0086990000000051310000827d00007d7f999600000051004b31a44200008a00007d8700003d00003d873981000000948100000000353195870000008c00820000829c0000422493007f00003100009c820000967f878d7a440000004000009900958b0000407d00000095007d3100559600000055008b009535004b00400038880000550096818a00004000004b4400008b814a744e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x880041a0040400000000000000000000, 0x22b65be10000000000000000000000) :=
  checkBlock 8 9 14 0x8d0086002c0000810087008600000046007a9400828d0000000032004682940000828685420000004f0031004900004900423500000093004235328d00000048009b81008d0035554a00008d00000043490000390049443200000000855132460000850000810087008da1000094000096850000468d35425800000000860043354200000086427b0000a381000042000046004a3b000046350000443900004a00004a960000357a0000004a00482d95310000490000490000810096584400007a4800469400004600007a2e0000002886007a42828d000082000088004800004944000099003f4286850000320000000035493c4a00002c480000008e3c00007a9c008846555a00000087008d000000392381007a3200007a4800009600008e0088a200008d7a460000850000488d000081008700009685000000488d0000350095852f94000035007b00005100358543425c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x880041200c0400000000000000000000, 0x22b6dbe10000000000000000000000) :=
  checkBlock 7 9 12 0x58000045460000003f463b0000007d4800009400007d8e46810000440046002c000000463b5800008e000058240000003f4e2e8100000000004399317d88a2000000007d4434004500004e00008d3b2400004e00007b46740000007d45000028003e000095344e004688000000007d4e8e004100004655818a000000488d00000000855100442e000035469400008100000081480000009f95258d00009400510035854300007d0000930043007d514542000000005400004600874e8d357a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x88004120048400000000000000000000, 0x22b6dbe90000000000000000000000) :=
  checkBlock 8 7 15 0x4200819500008100003c00547d00009800004f0000433542007b008100004900008195859432000000480000005a4800443b000035004f420000008c427b000000949800004200008a9e0044a381950000940000004f810000003594420000003b8100965a95853900007d0000003e5a000000435a8148000000445a0000323e0000329300004400004332000082480000008c9300480000433c5a7d490000004600493c000000964600445a000035420000440000003546420000009c3e0000000082393e42000093004900390043324800000024460000930039004948000000393e00424400003e004400004448435aa20000390048004900858c000042005a004900480043813b00003c00002500009449420000814400000000880081320000815a482c00000032008248000000253249000000423b393e4f000044000048000044002f964900000048000048493b003500000048313ea20000380000007d3249820000480000003c4944000048004300823e5a548d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x88004120040c00000000000000000000, 0x22b6dbe98000000000000000000000) :=
  checkBlock 7 7 14 0x814500493100000086314a0000437a00005a0000357a4600000046000046004a3b2d005a00004a00448600850000004a00448d00003b820000004a8d004e437d000000487d0000325a8800000046004a2f00004a0041004e438100000087810000988d7a160000440046000046410000354e000000324600003b00434a2d00004900410031004a0000000035463200003b00434a2d0088990000440049007a00009b2f00000046490000467a00004932a700004a4390000000442500004a00003b4600442f000044435a000000490000494a93000046004400000000a3329349820000004a8d00004a4e437d21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x88004120040400000000000000000000, 0x22b6dbe98800000000000000000000) :=
  checkBlock 8 9 13 0x5500003b00553c000085000085000000313c4e3b4a000055000085865a000045007d000043004200004349860000003100002f42498d00003800007d8a0000384a00004a0082003c00463b0000460000460000317d34000043008d8a0000434a810000003b510000007d854542000000458100003b003e0039000031878d7a4e00003b0000004a8d0000003f867d00003b007d8100000039003e8d7a3100003e000086003e3b0000434a008500004300427d49000000004a498d465a44000093000000317d00000000437d3b5a880000003b004398009400007d8e81000000002d43005a0000004638828d00005a00827d000000008d317d88000000438800008d008e000043554a00000094745a812c000032005100000000328d95002d390000002c5a0000002c5a414600005100554a000000938d0039000000823900000033449400002d003985494f4248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x880041a0040000000000000000000000, 0x22b65be10400000000000000000000) :=
  checkBlock 8 7 14 0x5700004f0000865a947f008100004f00005a79000057004800004f79498d000051450000000086794200000000009331358d0000000085355700005179404a0000003142004400000000423100004385354a0000430000002f34004a850000002e930000864479515c00000046510000510046445a954100000000003b4900887900000000425a0000005a8e7993000000415a4340000093000093490000000042934400004200004143405a8600000040004400000044003ea68a004a3400000093860000439642000000993e004200004200863f885c5100000000433e00004342510000410000858200000000938240515a000000419500007f00008140490000005c0000997f8a00005a00378d00850000410000a68a0085440000008c7f008d49280000350000003b937f000035000081415c434a5700003f00007f5a00007f00402d00000040a70000315a007f350000004299000000828d008a5a440000007f3f0000930000823f5a3b000000578a00005700008c425c4b0000570000008e88790000008800578a00425c51587d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x980041200c0000000000000000000000, 0x22b6dbe10400000000000000000000) :=
  checkBlock 8 7 15 0x54000000404a0000004340585100003f00004340000031440054000000a6007431000000742c434e000040000031440000a600009900957400454e8a000000004441a600004e744a34000000000035439500000000243f004a32008c318e0000003d00454e00008e00008600008c8e315193000043870000005158000000584e00510000a70000a72f950000a38c00004e8d310000008c4e00000035322c000032007f000031005800007f3f2f000000457f358e43964200003f00009900008d795400008d00003100000037003499008543234e00004e0000004e8c000000008c994e8d00008d0000510000a3439695314200000000583e5100009b00954e8a880000000000002f3f95310000450000003f9531434e00000041a300004443548100004100004451005400004300009500438c000079004200434e000000009541a6000035008543000095005179444a57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x880041200c0000000000000000000000, 0x1022b6dbe10400000000000000000000) :=
  checkBlock 7 9 14 0x4400008b00002e790057003f00000086790000572844510000002e0046445400007900004a004831000000447a2e000000438a00000079357a34000000794300003500453400007a00002c422e320000003500854300004479000042007a94464e00000000483900000035394300003e2f000035464e000043008a00003100003e48425158000000000035448d4a000000003f457f00795100007900007a0000008d46794454000044000000002f2400420043008631000043850000004385000085008679444a00009400004a0000003400579442850000002e9300009800005786447951000000464a00000000887a350000007a464479549541 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x88004120040000000000000000000000, 0x22b6dbe90400000000000000000000) :=
  checkBlock 7 7 11 0x4e0000434000004385000085810000004581000081000057860000350000510000855744409541000000512800000000433b004900008a0085000085434400003b00449b574000000096990000004800343293000000403b8a0000003b0049a7000049003b938700008a004800004000483b0000008148000048340000003b00000023004499879640a2434e7d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x88080120060000000000000000000000, 0x22f65ba00000000000000000000000) :=
  checkBlock 8 10 17 0x350089550000494f0000470000004900000000853b57350000839487000000815d89554a000000852e5f000000004a3b550093000000870000855f000045838100000083814a945300000053390000794700004700004900470000494a55000000554a57358a0000005388000047000000933b0000495f53000000494a57228600000000000087325f49005751000075007d003f004a00000085398100004a495300004a000053004a8a464400003b0000005d8147000000850079495f000000003d835d00000098830000008396814755000000005d81830000850000005d87943900000000438381470000000094008881835500004100007546000000754339000000834a0000832e470000003e00458355960000003b00003b2c22865348000047000047530000008747490000009300a2470081000000007b7947498a0000005f0047005500005f329648000000004347009183000055005381000079005500003247494a00003e00004948000045000053485f0000870000003e530000a28a810000530000534896472e000081007900003b003d00003041000044794700008300003e4755000088008100008800810000884100007b794700003500008847558a4654 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x88080120044002000000000000000000, 0x22f65ba20000000000000000000000) :=
  checkBlock 8 8 14 0x8a000095000000259500558a8700000079940000a30000469487830000850000310000000099353b5587000094004e0085000085000000870094964e55833700000000478a7900003b00004e798500003b000000355589000000000043005c352885000000283555002c9587000000905500009085009600005100430000855500005c3f000000343c00964e99833e00000099003f8a0000858900838b0000008e79000000795d3b00009044000035000033003700008143440000980000009989005da600005d8500005d433b87000000004321003f3b00008a449b00000079950000793b4700008500008587000000005d3b850000a28e790000900000009b3c8a8b4e00008700003f00438b0000002c00004979a7955c7d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x88080120040003000000000000000000, 0x22f65ba24000000000000000000000) :=
  checkBlock 6 7 10 0x814700004700537b000047008b000000404e00003b4700005d000000435d3b0051877d000044532100003f0000003f4e7d00008100007d54007b4700009300007500413e4f79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x188080120040002000000000000000000, 0x22f65ba24001000000000000000000) :=
  checkBlock 6 7 10 0x4f0000009400933789000000003f00558937870000005d000040004e44877d0000440094000094a400004700000034945d000098558353000090000000593700005d0000004041447d000044005d005553879600005d00550000950000009b00004e4090447d0000009b448b8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x20000088080120040002000000000000000000, 0x10022f65ba24001000000000000000000) :=
  checkBlock 8 8 14 0x7500790000797d00009400004f8700004e00550000005545487b5300004700004745000000798e0000750043877d320000000086998700000047557b0000877d0000470000004f4e8a000000004e2f477b7995000000404e0000790091550000370000550000004e353791000000484e004379450000a70000a38700005500000000a7aa40940000a700a85c91990000470000475d00002f0000430037009900008e000043989148555383000047000035007d000044537500007d008a7900005300007d0000559500007d4400535100009900003e950000000037449959000000474800004700a300000047a348437d0000007544534e0000000047437d00535d87000000003e4300550000004830000000458e4e79470000455900000055990044537b000079000037000000353791000048794500004e00004745550000940000a300000000a79f00593794870000005c00004555a79199000047000000434e5d000048003555538334000000008653000053437500008a79000000474e00000035005d4e430000004e000000434e755300002500003175000000005d404e437d2100000000944e00555300005100007500404e000054000000474800994e437d3787000045005d00005d550079000094004400004400438799000000345d005553833b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x88080120040002000000000000000000, 0x2000010022f65ba24001000000000000000000) :=
  checkBlock 6 9 11 0x7500005d55000075000000890000437d005d00003c958a874e00000000005d4e439300005d004300000053a95500007d950000a78b8a9c0000005375000075000093008b4e000000000094894035005d550053878600005d00008900004095005d87000053754f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x200880801200c0000000000000000000000, 0x22f65ba20002000000000000000000) :=
  checkBlock 7 8 13 0x4b3f0000794900004b00004b0049000000877d4154000000005f7d960000498851320000490000493b0000004b000087003f004951323400004b000000327d414000007d005300007d00003b538800007d57370000570000937d00008100490000887d32793e00000093750000005953000037548700005f0000450054537b0000005359000000995400539f000059007d00534788000054000055007b5381000000007d5449574600000043003b00005f5400007d813200000079008900003f00457d323400003b0034464e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x20088080120040000000000000000000000, 0x22f65baa0002000000000000000000) :=
  checkBlock 8 8 12 0x433d004b340000007996450000430088007900005d000035005d4300000035953187990000960000963b00000079388e00000046440000008900964431877d00005d00460000223e00004300460000004f3b3e8800810000008100463b3800008144530000004700403c0000007d0055874600000053007d3100000053875596000000354600004b005526004000003b388800005500009b8b815900000040750000958b0000003c755300009600009643000049000096a30000404387000087008800818b7d5f00000087960000795700000000550095888799000000a38e00008100004437000089410000004600372a000037002a4143877d00007500003e003c4e00009600007d812e00003e00008800814e465300007b008700003c00400046880000470000008b004e7d00538781590000530000877d000000957d8800008b00008b7d815f54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x88080120040000000000000000000000, 0x2000022f65ba20002000000000000000000) :=
  checkBlock 8 8 16 0x404500000000300088994000004045550000007d4300005d0000008e000000893b87317d004548000000007b0000318300004b0044004879450000480000004443877d96000000437d812e00003d00003d00004b753e0000007b4b000000969579450000002c00003b4300798e00002c000096003543877d344e000000004679000087009100455583007d008100007d490000004e880000007500794e3e00008100830055000081008800008e008100009988837945000000968e00000048440089007587000048797da25400000045490000004400004437454f0000480000008144310000810085002e43000000498e0000850000458e43000049002e00004400a3340043877d4e00007d00007d880000008b7d81545f00000087004940005500007b0000558700810000874954000087003f004900005f4800003f00005f494000004b004500008348000000888900003b833e5500004b00005f40000087495400005f00007b0000008783990000877d88000000437d8100000000498e003d00547d2e0000003d830000000049438e7d0000003d3e3b00000037005f4b45344ea25c32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x88000120440000000000000000000000, 0x2af65ba00000000000000000000000) :=
  checkBlock 8 9 15 0x4a00005a0000533200000053434a0000004a53380000000043865300000086534a34480000004a0000430082000082384e7d0000355a400000005900380045000000874a0000438d7d4e00004f5a0000007938000053007d00384a0000008a4300008782007900000043530000437d4a0000465a3b4400004f0000004f004600007b0087008d34945300005300004000000045322e00384e00004e0053008e000086873b820000004700597d00008d00860000008d34007d43534a000000390000463b535a4800004a0000453b00003b004600004a344e000048004600455300004e007d00538d5c9600008e0000540000544e93000045004600545300004e00004e00004e00438d877d000059003800003c000079400038540000465c0000545300004e00005c000054004e95877d8a0000007900544700000000403254350000004348535a88000000434e000000004e89a4000054004e9345000000204600008800007946545a0000008d004f0000434a00004a379800004300000043353400003700003235465400000045000045005446355c537a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x8c0001200c0000000000000000000000, 0x2af65be00000000000000000000000) :=
  checkBlock 6 9 12 0x3f994500003f0045424e8800000089002c42000042000045a1960000008c0034458800550000885447000000583e004500008c0000440000008247004b0055993e00454200009300008c0045428859000000340082590000009400870000470087965942000054490000008a28000042000000464259558853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x880001200c0000000000000000000000, 0x42af65be00000000000000000000000) :=
  checkBlock 8 9 14 0x8251000000008688453b00000044004251000049540000884553000079000042004b00497d000000495453000000490000420082004900553b539f2f000000457a00000086007a3188000000004e357a000082000055889f3b0000000051004582427d000055000000444e0000484294000000854e005100558900007a5453000053007a00007a88593700000082530000357a00990000003b005435003e000049004200000000a04e420049827d000044007a00007a008200007a5542000000467a54538d000000495400008c0000420000004b8945344e0000003e00003442535588000000004e00958a8800000000952b457a7947000055003b0000003b51000000553b7a89000000474e0000004493205900000055003f470000005596008859000089009600882b3e000051005900008a0000494a287d000048004e000000822e420000000098898200004800423900882b00008254000000003b820000940000820055474296000055880000008d000093a3897a5953870000008a4e00004255000000968a00000042459400004200009949559b0000004e0000444a9600000044420000550000888a993e0000009900964200009900005542884559000000a1009b510000960000008c9600888a28000093000000004a0000348aa796008899317d7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x8c000120050000000000000000000000, 0x2af65be80000000000000000000000) :=
  checkBlock 7 7 12 0x2c4e00000086008c000055534a480000007f4500008253580000004f4a00008c00534800008a0000534a443400007f00550000008c964a000000007f4f005548000095000047005589008c993e00008e00004e9300004e4745000000394e0000860089009500000086a90000434a00559800003900860055824800004f00000082003f44865853420000007f930000009900008953480000007f588c4288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0xc8000120050000000000000000000000, 0x42af65be80000000000000000000000) :=
  checkBlock 7 7 13 0x8d005500004400548a000044000044424a0000000000963f4842000000480058420000424a00008800588a993e00008a00008e42000055008a880000004a420000004e428893000000433500009600004a0000580000004a944442860000968a0000580000588a8899a100004800004a005896000000004a944400004e008558429b4500000044005400588a0000440000403f4a00009300008d440000004a48004ea60000008c4800003e00385843427d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x88000120050000000000000000000000, 0x442af65be80000000000000000000000) :=
  checkBlock 8 9 13 0x530000547a00888900004a004e7d00007a0042005400004a00003742007a0000008e7d00883100003b00008d440000008d447a824e00007a00007a8200003c00007a82000034003c43000042007a00007a345548000000370000823e7a54534700008a00000000823b0000a100002599444e000042583700004e0000004e440058310000004e7a823e000086004e0000008c0000334a005800008c00864400000058a4894200004e000042487a940000580000487a82534f000000343b003800000096007a8200000039428d44005400003f0000285500007a00007a88004200003400008240a44e00543e000000540051310000510000543b430000004251580000000095000000448aa33b000000428d0000482147314e00002e0000000096424a9c00004e883f7d000042000000003c42820000858d4e0000004e3b00004f000043344a007a00007d00009c00008d00004439959400003f00004f390055890000003400822d00002d55474248000000437a5400004600004400003e000000373f448600004f00443942585387 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x8c000120040000000000000000000000, 0x2af65be90000000000000000000000) :=
  checkBlock 6 8 13 0x8a004a0000004e454200490000820000344700880000004347000086004300008900008700899c55424a00008600005a000000478c0095004942000095003900499894000042008c824f480000004239000082000049000000493242940000000095322d864f5800005a00009400820000008658954954 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x88000120040000000000000000000000, 0x42af65be90000000000000000000000) :=
  checkBlock 8 11 15 0x8d000000007a8d4298008694004300004f0000007a00823b514e0000370000004a4249000049465a00004200004982000000420034519f00005500434a00000055420000000032008d42559f000000004a42940000004e4a004300820089513b37000043000042007a008d5500003400884547000086004a000000a12d0044007a00005a00007a00000032a142478c00000000968d4200003b0000008c3442a14a94000042007a824f480000860043008200004300004a007d218d000047005a8800004700009c4600430000000038003e4700469c827a540000008835000000380000003c3200889f49540000003c003e450000008632003c0000323e49000088003e8c4f58000000007a3451004f000000492b00465a0000430000003b340049514a00008d000000393e7a00005100460000464200008600465a94000000340000007a34a3a44300000086a1000046890000009038003fa300858200000000008d42940000943b370000860000477d430000009437510000370000438d554a0000000000393e7a8d00004286000000008d9600954a000085008d00008d00919542000034005a000028008500324239000000954249940000950000a1910000007a2e39824f48000000823200003f000082003e394200008d009549580000007a4300007a004437000049585487 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x89001120100000000000000000000000, 0x22a25ba40000000000000000000000) :=
  checkBlock 6 7 11 0x91000000004a00484f916800005500000000812f5547000000474e0000009f000048000000484a5547968e000000960000467a0000003848008155479168830000570000005800573b5c00000000584f3b00004e00000000444235584b68000090005800004a688377 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x488001120100000000000000000000000, 0x122a25ba40000000000000000000000) :=
  checkBlock 8 8 14 0x4300474e00000042000042340000424047555c000000007a9f4800000000353f320000328d00003f0000003f2d00453200595c4200000035002d0000000088343500008100882d2c0000340000952d424800004e00002c420000423600004e415c4700004e000043470000008d774800007700007a00003482475c46000000008e4a34003f0000910043008142000042000081430000003800882c00000081890000007b2d434234470000007a460000000081890000364347425c5553000000008200003f3100344000007f46420000003432004a0000002d3500000081004294484700003600410000002c0036470032425c0000004877004700007700007a475c4653000000594b00004400470000950087420000005953000077317a460000008735000087420000003042000000420048964a00007a2e0000350000817a4647434e0000004e7a000000354b00534a00007a0000820034003032000000008d7a465c000000912d00002d4800810000960000468d7a00007a000000344896a54a4755000000944e00009400003f960088000000947700590000887b00009496424b5868 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x88001120100000000000000000000000, 0x40122a25ba40000000000000000000000) :=
  checkBlock 8 10 15 0x860000008999000000ab0086008289680043590000004e8900004e0086008268000000008299000040684e000000354a43595700006800004b597f000000004f4a5700000000464b5937000000004f4a004e00480000487a00005700008700484f963b00004e002c0000004a57000057004458314b6800009c00590000003b482800004e000048254f537700000000864a00004a00425543000000994f000037435900000057826800000089597f00005900004f0057004b990000005c5700004600000000487a004e29000048004e394f00573b004b68000044004100004a0000447a000048424f537747000000004e00004e8a476800006800004f43590000680000007a00007a684b597f00000000914e68000000005c480091425300008a00008a680087597b88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x880051a0080000000000000000000000, 0x22a25bb40000000000000000000000) :=
  checkBlock 8 8 17 0x425700000081570000993b000042008a00887b4d0000007d420000873b000042009483000094008a4451000000004e003f96810000003b998700002e0000817a00008100008c00960000967d8742a300008c0088009500004a00420094817b0000320000343e0000004d40000000007d9d96007a2e4200008a007a440000007a2e4e510000008a51000000008c3a4d000000368c8100850000008594009600003a8c2d0000343242000000814200008c0000818e324800008800008800813a00009600324200007b00003f818a000000818a7a4e5300000000000099358c3a005100004700009500003a00008a004a2899354e7d00008a00004e95770000470000428500815357430000007b42000000968d7a000096008e00007a00007a4e884d00004200002e8e00007a885346000000574d0000340000810000997f574700005700005735004d4300000094008e8100008d7a000000813a007a3f8300008d008800008148535500008300003f0000463b004200574e000000810000810000813b00007d579b0000887b3a00008100888a4d0000004e32000000558700008800003d577d8a0000770000003e005996830079425100007b00810000814500008d0000578a4400003a46000083002e004600000044943300008d008c00463a425358 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x880011a0080000000000000000000000, 0x22e25bb40000000000000000000000) :=
  checkBlock 8 7 13 0x5900000035554700004a005842000000009959477f0000003349000000009b49753b00000035420000515800004200004a0042009b33495700000035580000000048943500008c3a4900000000008c3a424947000044004200570000425851537700000000a28c00964200004d0000964700518a0000550000003a00424e570000008c5700003a0000467a55477f00000000003fa10046434d00000043990000002c4300003f819600004391530000003a00000040004642434d000000003a8c00008c0096009b4342004653477b8800000000967a4700004800008100003e82007a3f550000960046000077450000450000462c320000960000963f59000000967a00003a00465500004e00003742000088000088427b00004100420000967a8143475300004e00003442005900580000007a00004e0000344253434700000000538e000048003e82007a00009142437700000058007a2f8d00000000003f424396000000824347875183000000880000428600000095860088477b00007a7779 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x88005120088000000000000000000000, 0x22a2dbb40000000000000000000000) :=
  checkBlock 8 7 14 0x8700008a7b000000004000002e3a3f8300004600004e003a008c2e7b960000003f3a0046008e00008e00008300003f960032a22e81000098007d8800000083880000000000483200962b7d00003f003e834200004800440000004e32000000964d003e3a2e00008300008331880000008c48423b510000002f48003a0081004200003f0000460048003a884d5500004400003b46000044510000810000009883884800004500007b4800000088350000884500004800454d81000044000000003e318848000000819d452d00004600350000442e00007b883b3a0000008144000081007b46000000447d510000004d81458a0000008135007d000081007d0096880000009d7d8c000000354800003b512e00007d008d4600004500004800008c442d000045463a000035000000813546000081455542530000007d003b0000003a3b44510000424e000000469500000000468881007d9b4d000000004d003b3a4400004400007d4d008a460000514253570000530000009000963a0000440000870096468a000000004d51004e3a2e3b00000026008c4d00008d460000830046480000003f4e00003f00003a4e468a88000051000087000053000000872e3a519600000053003a5100008800003f005355488c0000003b31464259 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x88005120081400000000000000000000, 0x22a2dbb48000000000000000000000) :=
  checkBlock 7 7 11 0x7a8c004600007a00000036434248000048000000468e00008c0000488e43420000240000009d8e42a700008800480000004d0047007a8c0000478d429b81000000814800008100883e00004500340088000048003e0047813a0000597a00000000478c814283000000000043888145000045008a000045008a88460000004d0046003a884800000036008c4d004600004600009b8c22427b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x88005120081000000000000000000000, 0x22a2dbb48400000000000000000000) :=
  checkBlock 8 8 13 0x4a000000004246334d00004a0000887a0000004d005733424700000086000087000090813533000048008759000042000000003657997f000000577f000000578d00007a7f00004286353300008700812b473a00000042000048007f7a0000000042578d95002b29000042007f0081000000948d007f7a00008c0096000042008887007900000096008c8d7a9535000000350042814d430000009688007a000000594a0000424d00004a3700005100007a4a00004a00512f0000424d4321000000810088a2000000364347000039592b00000040003a007a004296000048004d0000403a007a00428100004700000059963995000042873f8300008e0088000000423a0098000000887f00000042439535000000a295008a00000043838100007f00838836470000350000833a00008e00003a004700003a838881000000002c3a8e004700008800950000008c9b81350000470000003a364340424d00004d0047000000403a3f004200004d004700004d00004d429988597b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x88005120080000200000000000000000, 0x22a2dbb49000000000000000000000) :=
  checkBlock 8 8 14 0x9000430000440000008e4e43a200004e00009b0000474e888a00004e000081008835000000002c8a4e473b0000004e8a000083887a00009600003500007a47880000009b00817900000036473a00000047434e8e420000002954003f000000853f3b00009000009d00002e3b8e810000004390002e008800007b00004390008845a20000810000443b000088004da23a000000003b488e00007b3a0000007d00478800008d00009f8e4843420000003f96008100888a000000008aa6002e004200888d0000900000438d8100008300008a77000043000096310000004431000090004143548d000000438d42477a530000008d00008e7d003b004743000043004d3900007d00003d0000770088008d0000887a24474e000090000029000000368d47004d0000003a8d7a0042a753000000000053473a007a900000004a7d00530000900036478a44570000004a000000538d7a1b0000003f007b4a000000887b00003b42000000838d7a00003b007b8a4e00005754000000887b00007b00009d00884e00578a0000004100778d00008d837a533100005300008a440000007b3f00000000967a8d00007f8a00008a007a3f4e000000773f0057000000773f7a533100004a000000002490574400004200887b3a4759 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x88005120084000040000000000000000, 0x22a2dbb49000200000000000000000) :=
  checkBlock 7 8 13 0x353a004200000044244e000086000042855100003100002c350000008c00007aa33599000000008c4a352d0000004a1e794700000042008a0099290000008a950000002c42008a9900443500003a0000360040003a44510000440000992900008c00008c00008a44990000a6004295354a000000950000003a51994e00002d350000358c00003a44477d0000004a8c00008c008a00008a4e0000004a007a8c00008c8a0000008a4a00442d47950000004a004e290000002c004200994a00004200994e358d7700000000772d000000347d513e000000479900514e00004e7a00005100540044000000284e2c3a0000514253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x88005120080400040000000000000000, 0x22a2dbb4d000200000000000000000) :=
  checkBlock 7 6 14 0x450000880000863a0000003400887d8a5100007a0034000000837a5144000000818e00004d00a0940000004d2c00004d3a9600007a0000450000000030a181007d4d3a8c0000008500819400007d009651000096472d00002c00008e3432420000003b3a00008100007d882c000094004700324248000000348e00003b00007d81000098007d882c00003b00007d884d00003b0000968100007d00008396880000008881003b4d3a000000003a4d960000343242000000349600007b8800003f818a000081000000420099968d000083004100003431477a4e0000000048004481aa007d000000900041814d0000002481004e00008d00353a7a54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x88005120080000040000000000000000, 0x22a2dbb4d400200000000000000000) :=
  checkBlock 8 9 18 0x4e00008e008c420000003f8e000000004296359f81000000423f000000429600004e00427d99870000000000002c3a003500004e32004a990000303f967d0000000032967d8c0000940000003d00327d968700000047777a00000000547d3a0090000040004e00004e00007d543a007a2e0000007d8e000000303a00328c4281a3000000900000004e329881007a0000000000423a818c00007a900000969821000000403a004a00003a004a26007a000000008e962342000088004a983f830000000000880026244e3b00008800003a96000000363a8c000036470000003f9683000099003f0000360088403242000000790000799d8e00008ca1000000988e00009400478c83817b000032004d000000968347000000403e0000007d404100002d880000007f007700853e3b0000003b3742000077007f000090837a2e000088000085007f000000879500773b004d968600007d007700003e002f340000002f96000000322f007a7700000000238e32003a7d00007d008300002e324d423f00000000473a3b000077007f00837a4400003b0000007d8e3400003b000088863a000000349600888a0000003a3b0000324d00008e000000322e003a967d420000007f8a7a4e51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x88005120080000000000000000000000, 0x22a2dbb49000240000000000000000) :=
  checkBlock 7 7 13 0x3500007b007a00833f96420000007a475400003d0000420000008742353b000096009000009659004700007a44000000007a948100009000008198320000004294000087004200883a0000005900423aa6963f830000810000003726000000833f2e000037478800003f00003f008832427b4d00004700005900004d000000889b00597f863b000000837a00007a3b440000007d420000770087000000008e008aa1597f3b00007f0000473a00420000003ba10042007a94833f510000007a0000445147004d00003300514a00003a0000814d88000000814d00514257 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x89001120080000000000000000000000, 0x22e2dbb40000000000000000000000) :=
  checkBlock 7 6 12 0x45810000830000000000362f42450000880049374d00000000a0880049370000880081450000004d00838800009100458155477b000000000054437d490000457a000000997a8a000000008d9b000000009f008a7d95008d43490000000082434700000043993700004d457a5100008a003b0000008aa00000004795824300008a00000047498d00423e00000000958a437d5777 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x488001120080000000000000000000000, 0x122e2dbb40000000000000000000000) :=
  checkBlock 8 8 13 0x42000042814700000042007a4700007b0000960000812b00000000967f00403a3f0000817b47550000003a0042770000007f554700007a9051450000004500559600000045960058a20000009496820000008e32004600552c0000003f004558000096003f553e00008d0000433f0000437759000037000000377a31000000008d487a00003400003648422d00002c000000482e82000054004e7a41000000005400340042968200008d0000009142967a46000082000082007a4600007a003a48000000008c81890000480000810000487b2d4342554700003e0000914200003a00003a42009500002991470000003242000082007a000032422e9f000000322e000000472d950000a1004291770000009100597a9000000082004200008e779600009b008200597a8d00003a0000003a9642585153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x8088001120080000000000000000000000, 0x40122e2dbb40000000000000000000000) :=
  checkBlock 7 8 13 0x49003a0059000000990095470000009947598a3e0000000000543a8ca2000095004d000095438a7d000000003200310000008c962f42008a7d000042000042003a51590000007a4e00003b00007a3f0000008c0000009b3b993a430000003b3e007d49510000005942000000424900459b554700003500004e005159000000004300559900598a3e00008c7d577f00004d00004e5900008c0000990000292f000096000000003a439900009996a2a19f5300003a004500000048008c9900003a454d00004e000042003a55590000420000420000489600469e00000000753a00550043003e428c53477b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x88001120080000000000000000000000, 0x840122e2dbb40000000000000000000000) :=
  checkBlock 8 7 13 0x8600594300004200864a000000003a434700003b428200003500000042004399593700002c0000003a00004995470000435951000033423e000000994a00003b004451000000993b00004e00515957000000000000497a3a0055a1960000000000517a96a143000000003b51490000590000594399370000550049005900000089998a3e477f00003700000054434700003b0000007a8c0000002c4a00008c7a9b43000049000049434200000049423e57000000004a3b0000004a3b000042433e490000007a00004a49000058573b0000003a8c000000a23a57000000598c00004e0000913a377a00000000960047a67a000042000042573e9b4399510000008c00008c48004658000000960000005735994e004843000048004300007a00443a490000003a96000096000000599d8c420000220000353a00425700004800004800420095960000448c7a00005400000037000037753a424900009500008a4400003a000043540042000042957a46470000570000003a5400003a9600002e8c7a00000000593a7a0000004e003e00008c3a9f578a000000425758000000440032000000478c7a9f000054003b00957500003a00425749515377 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x88005120018000000000000000000000, 0x22a25bbc0000000000000000000000) :=
  checkBlock 8 8 14 0x3a00003f007b00008d534600000000004e8e7d000040004e87000000004e388700004b005100008d9ca27f00004f004d00004d5100008d00003f404b00003e4e963a00003e0000007b95310000004d0000684e870000003a9b8e007f960000009000003a517d0000004400404f87000000964e00003a4f00000051004f2b9b004b7f9d8a3b00003c00007f0000264b000000519b4d9600004b0000004e87008d008331000000003d8d4600004b8c68a20000007f3f0000964000003b3c0000530000004b00007b4e3100004e3a3b4600007b00003a4b00009b00003c3b4e000053000031003a3b463800004f00003c4e00004e004d003a00004f559b0053007b3e0000004f00004d3e00003e4e96000000004e313b3c688a880000004b00003b539d00004f000051384000007b00003b008d007b3e390000008e9900008e000000a28d24003f3a00480000008c4b00003b945100003b0000008c4494003c4f7f00008700003c4f00003b003a380000833e4e00004e004b0000003f4e0000334b380000008c480000334f3e5500003a000051004f8700880000004f7f8c00007f0000510000464e879e00000000a28300009b7b880000000035a23b0051870033004f966842 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x88005120010800000000000000000000, 0x22a25bbc8000000000000000000000) :=
  checkBlock 7 8 10 0x8300004b4d880000004b4d573a0000004d9600008d57820000004d830000005700009683308d000047887a00008200003a4a008800008200003a00003a964a34000000534a0000003a00828d445700008300880000007f00003c5300003a000047534a9c0000007f00003a579c448d7a460000007f4b000047000082000000244b00474a349600000087003c4d000000a20048264b8800000000354d837a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x88005120010000800000000000000000, 0x22a25bbc8800000000000000000000) :=
  checkBlock 8 8 14 0x4d9c000000009c26003e4e009d823b00008e003e88000000883f0000260000008e3f4a28000000998e000039002600008300874d00004b68948242000000002b0000822e83900000830000424b004e8d7a00003b00880000003831006842000000398d00008e008700004b00538d9d820000000000824083007f9000003e003500538d7a460000003300000053472d00002b00004a0042539b0000420000537a770000420000009b2b4e398d00000000390099000042953f3b870000008c00003a884d0000008c42957b00000000947a2c00008d00004b94427f4f000000823800004f0047000000464b3500008300008c00957b3f000000947b530000003f4b00539d42000083007b00008e4d00000000833f004b310000003f8c47428800008d00005300004d00002c46900000004b398d837a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x880051a0010020000000000000000000, 0x22a25bbc8800800000000000000000) :=
  checkBlock 7 8 12 0x8d4600008d8800570000009686000000947f4f000000870000874d460000004f000024962600003a8640a2420000004000530000394f9b00004000552600003a00009b870000003a997f007b0000002b7d0087000000879d390000310000003a9b8800009b9d7f2900000087007f9d00009640003a4f3b000000a2400051578a00008a008300008800004096000000472c4600998d7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x88005120010020080000000000000000, 0x22a2dbbc8800800000000000000000) :=
  checkBlock 6 6 12 0x7a0000310000574a007aa0000000009d3b870000003b00577d8a008d820000007a00007a828d0000007f000087950082000000997f003f00879d3b00570000007f008d317a8a4600000000378d0000008a00823b879d000000008700299d8d00007a947f0000008a7f000000003b29003d998d574f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x88005120010020000000000000000000, 0x22a2dbbc8800880000000000000000) :=
  checkBlock 8 7 16 0x2b00008d350000000095007f0000007f7a8d350000957b000082004100008a008d2c00008200007f7b3e24a20000009b7d00007a00003a00003a8a9b7f0000820000420000007f963a008286000042887b9900004100000039422c00008238000037290000002c00389c008600007f29990000420000a294000025820000003aa200003a8a000025822c000000398a00823e358700000000832c4d00009d00009b2b0000310037997f513b00007b0000001f003a423b000000001f95007f42004a83007a000000398700009900008a7a7f0000a1000094004d958300000094007f3b00004d887b2900007b00008783773f0000002b2c000086000000958600004a0041a3000000888300007f0083008d7a2b00003e007f004d7ba2240000008d007f7a004d00007f007b3b9900003b00007a7f00004a000039888300004d0083773f4b000039007b000000870000427b399500008a000096003c4200007b8200008a0042003a00007b822c00003a00823e3b00000000998a7f0000007f998d7a4f00007a0000003d4d00003a00823b7d00003e00003e5100004f0000392c4200003800518a00008d7a7f00004d7757 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x88005120010000000000000000000000, 0x22a25bbc8820800000000000000000) :=
  checkBlock 7 9 10 0x5595000000004f998e4200008d0000007a4100553300004d57350000003983000000399600004b8a7a000039004d003300000000394d7d4b573a00007b00007f83000000004b95860000009d968e4200007f7a3f0000008d7a00008d5700000000317f000000314b0040958a00004b0000530000314b7a00004b578d46000087008d0000424d0000003300004b998d5700004b000087004b007b8c008d7f4f44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x88001120010100000000000000000000, 0x22e25bbc0000000000000000000000) :=
  checkBlock 8 7 14 0x4e004800003b0042440000009d3b004399000000004e8a3b0000000075943b004342000000009d3b4200828d0000004342886800007d00000044007d3340000000680000370000002c37003e310000002c3168403b4e5700004e005400003f008d3e0000009400440000003a2848000094584f000000887a000044007a54430000003a7a0054005800000000437a00448d3e4b00005400003a000000473a8a3e9b990000009d3b000000583b000000449d0057998a0000009b57900000003100004847960000480058420000005400589b8a887d7f00000000003e7a54470000470087688300007a00000000547a4b9900000054004e0000004e000043449b578a0000009b57000047003f004443877d00008a0000005443004e9153000000000000373a7a4b0000007a54000000478c0057444399000042007a005700580000540000544743538d00004e008d00580000540000007a5447438377 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x488001120010000000000000000000000, 0x22e25bbc0100000000000000000000) :=
  checkBlock 7 8 10 0x5800430000384e00550000000089420058553f00004e00004e4277000000917a000090440055000000880000377a5400002c0042484347000042007f004700000041475300004700008d7a5500004600880000004b000047005346a24200000053004791000053007f000053478d7a4e0000004e004b000087883a0000007f00007f3f4b0053425868 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x8088001120010000000000000000000000, 0x40022e25bbc0100000000000000000000) :=
  checkBlock 8 8 12 0x484700005868000047000068588a00004e00000000474800003e583b0043990000003a3b0000008c009e3a5868420000004f6800003d0000003d40683b00003a00000047433e545700004e000000583a4f0000544300003a00540000007a680000008d684f4e47000000003f5500007d0038573b0000002637007a4b0000990000467a0000574b6800003a000046005543000000553e4b480000003b68005500003b007d00008d684b58427f0000480000008c4f004e68000000004d4b005348470000007f5400530000910000003a4f58688a00003b00004600400000003b4f0087750091680000007f4f0000007f475500004b00553e00008c004b5348000000554f0000004f55530000004f8c00008700004f008775966858427b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x88001120010000000000000000000000, 0x840022e25bbc0100000000000000000000) :=
  checkBlock 8 9 15 0x3b000000403b4e0000009d00003e0037003d0000372d009d893b00439900003300009b000000964ea300009d000082009d8999000075853b6800004400004f00004000009400003a4f683b4e5700004b00005700003b4b4e003e0000ab0000007a4843000000353b003e4b000000a200554f000000008e58004f3b003e4b899900000099007a4f000048000000a04e005800468900004800467a4b687f0000004000483500000048430000464b990000440000004f0043480000445824004e5377000089000000a24e68000048004e0000008254004e5799000000003a4f0000a14e680000003d4e0000480000544443004b0000003e57007a00007a4b0000000046444e3b89997f0000007a004800007a4e0000007a00574300000031003e464b4499000048000000344a0041540000003300007a3c484f0000004100437a00008a0000002d00004e293700917a4446537747 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x880011a000c000000000000000000000, 0x22a25bbd0000000000000000000000) :=
  checkBlock 7 6 12 0x3b000000863b4f00004e7f00004e003e770000003b4e004d000000427d7f88000000884d0000887d00008a00004400008a3e8d77510000004f00008d4400008c007d00008c008e814d00007f0000003b0053a20000770000770053a2358d00008c00007f8e7d4b3a00005300005381007f00005100003e008e8d7700000000009d3e490000994d00004e519b00009b0000007f9d003d994b7d8a000000008c8d770000810000003a4b8d53000096008c7d426f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x880051a0008000000000000000000000, 0x22a25bbd4000000000000000000000) :=
  checkBlock 8 8 13 0x3f0000968ca10000968d0000008e830000358d770000007f990000007f998a0000008e008a993f008c7d000000000094429d87008d000000498da14f0000007d3200000000009d7d8a4e2c004f5100000049000000008d9d8c42770000003b4f0000003b8a400000880000007d3b8a4e5100000000004e96a288553e00000077000042510085940000004900424b8d00003f0036003a004f0051008100007d498a440000008c0087000000a287007b007d8800008800008c94008e813a000000008100004f003b873e9b00004b7d00003e00004b004900009b003e004b3b9d00004b003b3a400000003f8100003b00003f7b3e0000003a3b004b7d4e000081558a4d00008100003542000000498100004f00497b0000440000854294320000490000498a0000494b0000490000003200004924a235428d00004600003c490083000045004600003f4d815553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x880011a0008000000000000000000000, 0x22e25bbd4000000000000000000000) :=
  checkBlock 8 12 14 0x274432aa4100002d00390000009b86893b00004f7f00003e00009400004e3a4b00009d00004f94004900002500009c000049947535537700000000993b7f00003a004b00003e00864d7b0000003b0000008d3a4b7f00008c004b000086537b42880000003a000096000000350000358d007b00007b3aa23d3b000000413f00000088a20000004e413f7b0000940036000000008d2f4100004e3f9635424b00003a000000003f9600000094368d354253830000003b00423f0000860000880000863f4b0000003a4d000095864f7b0000003e3b000000004900002f42a2354b77790000000000889d9b4100008700005342830000003e004e8a00002f320000000094830000538da200008d754200008d00008d75497751 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x88005120008400000000000000000000, 0x22a2dbbd0000000000000000000000) :=
  checkBlock 8 8 16 0x8c00810000810042830000003a4d000051000046003a4d3b0000514200008c0000008c4800499d00009000a2008a4d810000000046960000003b3a908e00004d0049005100003b00002f494b8a000090008a817d0000004f003a3b00008a00009d3e490000003e3b00494d7b00004d004200009600004b009800000042969b000000420049ab000049987700958e7b0000000049a19d00009f009b4d8100003a00003c4b004800000000353a4d8100003542830000420096008185943200003100000000354b3b00000000004b0077313b46004457aa0000354200003100490044000000009d3a3b4b8a00004b000000aa460048350000004454000088483e0000003c000049283e4200000000463a570044000000490046577700003c3e8a2b0000003a004200449d00004600004f004200003e3a483b000048004b310000460000480042253500000033480000313e0000a10000423e2f49328d000088000000003e2f32490000490000a735000049004f3e42000000000036358d42830000004900428e008800004295000042837b000000004800383a00003e0000463542a700000049320000003e4900003e459b00008d00008c9ba19d00003800480000003a8300003c9b330000833f4d8155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x88001120008400000000000000000000, 0x22e2dbbd0000000000000000000000) :=
  checkBlock 7 8 12 0x3c8600004f550000320035000000499d3e0000009132000075005700940091358e0000003800004f0048003832003aaa0000573c8600008600000037000032497500004200004286578d51770000008d000000554b003f3b3a000000773a510000000025770037410000008d00513832005500003600003655000048008d008932350000480000413200000096003f48553e4283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x88001120008000000000000000000000, 0x22a2dbbd0400000000000000000000) :=
  checkBlock 6 8 10 0x7d00008783000099790000008c008332000000a2879400008a796f000000004f8700007d4b0000a27b6f9d0000003f7d0000980000989b00004e004800003e4f007d3b00008e7b6f490000007d7900007d003a004b00008a4e6f57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x88001120000800000000000000000000, 0x22a25bbd8000000000000000000000) :=
  checkBlock 6 8 11 0x8c8100009900460049000047004b000039430000008a7d490000007d4b4d79000000494e008c000000354300000035002d43498d00004b4d6f7700007a00490000434600000038008d4a000081008d7a0034003a00008d00474900004e00000081000044003e8d7a000000310000364300003c9c8d4a47466f53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x88001120000020000000000000000000, 0x22a25bbd8800000000000000000000) :=
  checkBlock 8 8 12 0x42790000003e007d3b51000000518a007a0000009b960000314b3b6f0000003b4b00810000003e00007d4b790000860000994b6f774d000000000043797d00008a0000358d6f0000460000006f464b4d77000000825100000038008d514600003400000000387d8a466f534400007d00004d00009d7d4000007d00007d400000003b4387770000003c00003a863b004700003b7f000000003b4f9600003a4700005300003b4051778d0000960000470000407da200000000514000479b00003b005100003c47438a000000423b0000000040998a7d0000004300003c3a8a000000430000004b3c3a8a7d477f8800007a00003a004000000000407d880000968e000047005300003b778d24a200004700530085007f00004700008e00478a000000490053300000533b8d770000003b4d00004b3d0000008a4b4900008a003b00004b2c00008a003c3a437d9900004300850000437d000000437700003b00437d40516f68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x88001120000000000000000000000000, 0x22a25bbd8820000000000000000000) :=
  checkBlock 8 10 14 0x2d003f000051004200004900513e8d00003a004f0000280047430000008d003899000047493e000042008a00008a867d79000000004d004335000000004d3500499b000043997d8e00009b00000000513a9b4d00009c003c00004700004d9b35958a000049000049000043003b35998d6f7700004f00003b007d000049535100004600400000957d79000000009500000095009b7d408a00860000430000303500498d77000043004900004386536f440000007d40000000944000007d44870000490000494f000000003e4900000033494077510000003555007f00003500004000424977478d00004700008d33004400000000952d000047998a0000004b7d003c8e3a000000770047950000007f8c3a430000000000968e7d9b0000990000997f007700474300004200004200814753490000004d3a00004d00493e4f00009b008100004b7f00008c4d556f68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x880041a0088000000000000000000000, 0x22b25ba40000000000000000000000) :=
  checkBlock 8 7 13 0x7f000083007d8800007700007735007d4200008800002400883a00002e008100888b0000008e0000468100883a794d00008500002e3b0000008b8a88000000968300007977007d42510000007b0000428725008800004285530000320000408100003e0053003a0000538a8855000000008c4e00003700554d3a00007f00440000550000408ba600888a00004e0000007d8500375100000077007f35007d4b4257000000374d00810000468800004b00514200004200008a4e7f00000000003f4d0046813a55590000000000813d0000427f594e000000882d004200005700428500555300007f005700000083468800008c424b00000000403b000040883200008700550000888b8a00008700003d8b0000887942516b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x880045a0018000000000000000000000, 0x22b25bac0000000000000000000000) :=
  checkBlock 6 8 11 0x3d4000000046004200008700008a00393f813d4e00003f000081390000814e00008800000087003f3a813d4d000099003700008a00008a9d00008c424e7f000042009b00009d3d00003f00394d0000887b0000000000aa8b9900003b8a9d7f4f0000004d0000004f00463c004b3a8855 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x880045a0008000000000000000000000, 0x22b25bad0000000000000000000000) :=
  checkBlock 8 7 15 0x7d0000887900008e00003d9d00008e7d7f0000008a7b007f00003a002900008a3c00007f422d00000000324e8b3d00003a00007f4200004082854f000000420000428200008a0093009400008a9c324000004200400000007d004349324e5100000000003d8b0085404f004b0000420000423700404e570000008b9b000082400000003d8b00007d8a4e000088004e0000990000228b0000938249550000550000008b3d4e000042004e008500559900007f00004e853f4f00003d004f0000003d8b003f00003d4f4900008800007d008b8a0000004f88008a00829340000049004200005700004f498a4e0000004f004388000000438b490000005700002f498b8a0000498255513e0000009482004000007f000000497f7d4b00007b007f00000057400000427f003d8b000057007f854f000082000042000000948b49320000820000490000329c8a4051440000004b0000384e0000790040000000998b0000009e8b875588000000409400004e00008c948e810000008135003d000000408b4f000000384055573a00000000579b81008b000000573a000049000057003a4f3c400000810000008100573c8b00002e494e00000000995700498b558a00009400000057930094400000000093498b008755824d00003a00000000887b4f00007b00004381493200004f4d0000008249850000460000008249855553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x880041a0028000000000000000000000, 0x22b65bac0000000000000000000000) :=
  checkBlock 8 7 14 0x40510000490000008e9d400000420000572c8d4f00008800008200430077490000490000880000003b49004300007d3d9c40005551000000490000008a9c40000042008a8d774f3e00003e008d00008d008a7d000000499400008a000049003b000035579c40514400008100003b7d0000570037000000000094938236494400008700005700498d00008e0000003d3e880000003b0000003a8d0079883e4f00007d499b00005700490000880000888a3e0095000000003f3781000000363b003e49a18b39000049000057000046003e499c0000008a000033008d9b3e88554d00009400004600440082850000003b00009d328d0000003c000082428d00853549000049008d0000883a00004900008523424f000000008346880000350046495553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x880041a0018000000000000000000000, 0x22b65bae0000000000000000000000) :=
  checkBlock 8 7 14 0x42400000a20000a28d88000000358d3700008100003900003a3f3d4d00000000823b0042405100004d00000039004d37810000003f460000003f2c8c880000000093370000393aa242000000000000379e2c3b3c8a4e0000008b8a0000383a0000003c0000008c2b00007d2f383a88000000008c25a24200009c000000003a3800007d3c9d8a00009d008300008d00002f007b463b000000008d8b3c8a880000007d3c00008b0000838c0046a2424e7f0000008d4000009900004e00008a0082009900004d3f40870000008a00824000008a003700003c0082409d8b000000003c8d8b0000003d3a00009c8a9d7f3b00003e003c00004b004e00002c0000404d3c3a88000037007f00002d40000000402d0096008200532400007f44000095008800003900004e007f878c3c424f000000408700003c000087000000458c0046a22d00004d0000009e3c3a004e8a88000000008e8b4d00004e00003f000033003f8b4d000000538846a200000000403f00009b8b4d000000403f4e8a8155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x880041a0008400000000000000000000, 0x22b65baf0000000000000000000000) :=
  checkBlock 6 7 11 0xa3950000004277940000008200468d85000000428d0000420081000000823600003246000082428d00008d85354900000049320000004932440000883a000000498d00000000888700853223424f0000004600004b8a000000463200004300463a35880000350000433200000038008582464955 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x880041a0008010000000000000000000, 0x22b65baf0400000000000000000000) :=
  checkBlock 8 6 13 0x374e000000008e794b400000004f00463e007d8800008b00008b550000558e00008c000040a10000003946008c3ea28100003d000000408b0000403e4f0000930000354b008100008800003e958b55573a0000490000884b0000003e3d0000008b3e49000000573a000000888d00008b3f0000002e3b873e4f39000000573a000000513e004900007b008d4f9600008d000057003aaa0000497d3c40000081007d00007d880000008100770043003a3c8b00008b00003c002e7d003e494e00003c00008100573a00004000494e00008d0000498b00000049433800883e558a00008b000044004000000093008b00008d7d490000550077007d57360000004b40000077007d573a2400004900000057004900004b7d44000049398d0000a4000000573e9300003f00350000497d8e00004900008d7996400000570000790000338b49553882 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x880041a0008000000000000000000000, 0x22b65baf0410000000000000000000) :=
  checkBlock 8 10 14 0x42000000004e573d00000035578d000000883a008c008e000000000042a235578d7f4b00003d004e000042008285510000008b40005100009400009b00438b4f000000794000004b00008d3c00003d404f0000003a40572c000000510057a50000578d00008d00008b5179350000790049005100000000003c240042402d00004200003c498d4fa1770000007f8a00009b008c00009b00003f00998e008d7900008a00008c003f3a7f4b0000008e79000000438a4e517d000085007f00004077000000888c004200000000437f7d8a4e000000490000574000004200000049578a8d00004900004000573a00420000578a4e774f000000003b8879004f00007d49000000328a0082000000a20000963d320000004300004900578b77007d8a9c4000002c00420000000095008b57770000497d8a4e5100004e008100008100008c573a0082553e0000008d3e00008200007f8a7d0000003a57000077007d79000000827d4900003a00007f5700000000001e99000036387d32498a000000578d00008300004977358b4b00000040000040000032420049a10000490040000000578a8d3e774f000000002e420000008b774932000000002a3b00498a000077007d00005736820000004932000077007d8a9c405144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x88004520088000000000000000000000, 0x22b2dba40000000000000000000000) :=
  checkBlock 8 7 15 0x7f9d000096000040a285000000968500007f007d8a880000850000853b000043000085318c00000000007931997d8e4200000000004e32000096004e3a2e3b0000004032003a004b000000008b0079a232488800007f00008b7900009d00960000930000007f3b9632004b3d000000887900003b7f2f00000077000079318e7d425100007d0000008c42250000008a31880000420000002e4400002e8100004600008c4888000046000088483a3185530000007f00400000008c483e005300964200004b0000960000964b46000093000000a6368c4800004600000000858c360040483a00004b00004b468a0000004b9900009e00460000000099a2488c360040428855000000007900534400008e00370088463a0000550000004e00558ba6000046888a000000314b000000834b000000374e3b2400004b00009300007d8e46360000008b55514257000000813d0000003b00883d5100003d0000003b51000099009642008a9d7f000000004b460000008c483a88000000534800007f007b4b425559 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x88004120098000000000000000000000, 0x22b6dba40000000000000000000000) :=
  checkBlock 7 8 11 0x3d4d2e00810000830046000095007b8a880000008d37005100003500004e3d00004e0051378c000000314b464200000088003b5100003b00003a0046888a00000000830000003a3b00839437510000350000510099374b427f00000081000024884600004800007b00007b460000008c884800003300003f7b4d2d3a0000003f48004b003e000088534255 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x8800412008c000000000000000000000, 0x22b6dba50000000000000000000000) :=
  checkBlock 7 6 12 0x449000002c00468e0000440000850055007d3700000000354d5140a60000003b350051000000533b44000000537d462400004e004d008c0046883a00007d0055007f000000003700408b350000430037000095403e0000400000004b40797da6000046888a00002f0000003e8300004b773100008300000085530000354e3b240000008e4b00463600008b00003a00003a938c00003500007d0000003e83007d85230044965142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x88004120088000000000000000000000, 0x22b6dba54000000000000000000000) :=
  checkBlock 8 7 14 0x8a0037007f0000004e00003f40322e0000009885000079000079003f7d8a8800003500790000003d008500004396988300770000007700004000314843007900007f8d0000000085319900000085313f967d4200003a00000077003b2500003b372400007d880000003d2e008100000000818398888b00009900008a7b0000008e2e810000000040489800008a7d00007d4688794d0000000040320000443a4300003a4d00003a0048007f00000040004e3200004d000083007f963a2e3b00000048790000858300007d0000007d4d000036482e3a00004d00007900967d8a880000000035488b000093004385007900007f000096003e8500000096003e85007f3b0000000096003e888500003e7f2f8300003700003593000000938b797700003100008c3a000000457f00798e7d42510000420000003a3b00008d0000368c000032a3422500007d88000000a344003b000044003b00002e8100003e88a200003b0000482e00883a0000004600009d8c42000081000000399f004542a30000004800a2428843855300008b0000430000434b85000000404800000085483e2f003a0081004200000048003a880000000000a2483288404d00008d008c0000460000810000988300003e3148000024000031483a000046003e8a00000043480000438c0046004542885355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x88004120019000000000000000000000, 0x22b2dbac0000000000000000000000) :=
  checkBlock 7 6 12 0x6b87000046004f000093007b4d4000004f00006b467f0000004d3800000048313e000000879e00000000006b544d879600000045004b00008d0054004b4d96a226000000963e00002c000087314600004f004d00004d3e0000003f31000038008d00009e3a3c462d8a8800003e0000003e4883000088003e00384d0000480000374d004f000045004094a200003a004600004e3800008c000046004d1b3e00004000004f000053460000003f9b4d2d3c8a8100004e004b0000004e004b2300003f00533900004e00006b4b24000037000053393c38000000880000313f0053480000390000003c876b003f4e0000008833000082260000333c4f3e42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x88004120018040000000000000000000, 0x22b2dbac1000000000000000000000) :=
  checkBlock 8 8 15 0x88000040004e4293000000003a8800008a00003d3a812c00007b00000028819500003c8d3e3900003f00007b008d8800008a003a814d000088000000533b00003a008a889b00004e00000042a2008248930000000042a293004e0000000000443342a49b000040000026004d9300004e99000040004d3f3b0000003a00423953870000008c003c3a0000003e008e3c42000040003f004e00004e8c00000044004000889b008d3c8a81000040004e779d0000000042003b448d0000003e3d4e00000000423e4e000000009900773d4294008d9300009e0000004b3a8800003d004200003c883e0000004000422d3b3900004800003700003e3b00883900000000813a3c0082404d8b00008a00004b0000993b4200003a00003a0048000099423b000000423700008a0042003a3b442d00009400008b00009600883a9b00008a0000480000000087008c934244230000993b9d3d000000008c3a8800004b4200008b003a000000480042a100008a00999d2d0000993d3b8d7f0000004e0042003b810000008a00423b7f00000000443a81000000813b000082444000003a0044000000424437000000448a0000483a00423b7f2d00008b000000003b4e8b0000008aa47f9d00004400008c7b0000003e4e9d0000004000443f8b813d0000008b8100000000883a3c0082404d6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x88004120018000000000000000000000, 0x22b2dbac1040000000000000000000) :=
  checkBlock 8 8 14 0x510000004600004e8d8a00008d8200006b0000820000003e826b519d4000008d000039004e2e00004b000051004b384042000000958a00000000938c4e00830000519da20000958d88000000448d00004035000000444045000045000099008800358d4b0000003500834051000099004400540000884b00006b0000813f39000000005146003c8a008200000081a13a0000003c35003f6b404d0000008d93006b00450000354d000083008a8800008a810000006b00005193008d350045424e3700006b0000008d3988000000003c003f393a00003c8a8100000000003e6b3b0042405100003b00820000002d000081440000440082488d2b00008240540000003c420000003b428200008a00004d003f8100006b3b3800003a008a0000004237823e4e3d0000004500006b510000510038000000454b0094a20000008d006b4b00004500004b8d00008d9c94963b000000003b450000964b2600004b3c883a000000460000358b003a3b000000250000993d00003d8b0000250000358b3c3b4e0000006b3a00003a8800003d00009d8b003a3b518a0000007d8e0044000000889d00007d99000000002fa2998d370000003c3b000026003c380000009d960000870000008d968394a24e00008c008e00006b0000443a9600000000353b3d9451427f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x88004520008400000000000000000000, 0x22b2dbad0000000000000000000000) :=
  checkBlock 7 8 11 0x43004900008100002b00819d00003c5400004200004900008a4d814f00004f00850000004d4f81000000483c00003300003c4f000044544d000031000043358549943200007d004f00009e008c0000810049000049579085390000009d004288000000009482a900009d31490000004d88004900008c0000360042008c490000008c00983200003a4b000043004f4288997b000000480046310000933a004200008800003c00009d8231498555 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x88004520009010000000000000000000, 0x22b2dbad0400000000000000000000) :=
  checkBlock 7 6 13 0x7b000037000000480036375400007b4b99000043000000438b3500004b00937b79000087007b00008b990000990093798a00009600004f0000004b485400004b9600009d8ca2000000004fa2932d3a88000000320038430000003c8b3300004e40000037544900004000009382000040000082499d00004f00003e00388a990000350099830000490000498b7957 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x88004520008030000000000000000000, 0x22b2dbad1400000000000000000000) :=
  checkBlock 7 8 11 0x9d0000548100000087008b990000007b008b00003d79248e0000008b00008b00798e24544900003800320000322e00960000008e7900008e430000329481000000393700008b79573a00000000573c400000320000324900000043990000004932a28b00009900810000004932a2793b8a00008b000098000094003f007b9d4000000035370079570000008b00007b3224000000007b003f8e323800002a404982 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x88004520008010008000000000000000, 0x22b2dbad1420000000000000000000) :=
  checkBlock 8 9 14 0x8b5700008b00003f00430000009900909d8b490000000048003f00872e940000380083908100004f000048000000363700009b4f5498000000004900795400483b000000004979544f9388320000000054380000003c003f2e000054384900003d00000000003f4f799b8800000079004f54810000004f5449a23200004b0000385700003f0000794b320000008826000088323c3a8e00002e00002e00573a000088004b00008b009c008851320000570000370000aa578b00004b00003e57794600005700008b00009d0000468b5749000000003d323c4f9b8a0000790000988b000000518700004f3f0000487b9d00002a003200003900442400003f384900009d00830000000038499d8b0000497900009d00790083945782 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x88004520008010000000000000000000, 0x22b2dbad1420008000000000000000) :=
  checkBlock 8 7 13 0x3f8800008100003d00003a00003a4b5488790000008100000000003699a2008a8b00003c81883f4f000000817900003c8b00003c540000333f000000008e1f3c003d0000008a3c003d00003c883f4f490000008e2e000000463b9600002e0000008b004fa2378100003c0000870000878200812400000099008700823c00483b000000008100992d003f3c000082002e484f00003600004f0037440000442e54499400000046002e810000980000003f889b3d0000008a81000000829800008194003f00578b000000329800943b4900008100008b570000574900000000980094498b3b7900000000943b49000088000000003294a100000088329b4979000090008b0000968800000098884800009e00009b883a000000008b4900889b8a814f39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x88004520008000080000000000000000, 0x22b2dbad0410000000000000000000) :=
  checkBlock 8 7 13 0x8240850000009d8a003a00377f00007f4200007f00008c00007f8a7d00003200003b3500007f7d854900000082008c2d0000002e000036492d00004200813d00003f008100000025360000482e003d499432000000493200004b0049824000009600003a00428b00002e003c8a00003a00420000540042968500003b00423d00008c00004b8a00000085329400003d8b497f4f000079004f0000003d4f7f00000000943a00007d002d003a003e82400000008b0000908c000043003d963a00007d000000437d003d9d8a7f3b00004f00000035004f8b0000968c7f42000000878200004b0000795400008b4f00003d00004b00433694320000540000009d2a3b000000002b32002e9d4f7f00003b404951000000004f373a0000490079820000850000820038004249390000900000003551007d000038468a000000003e3d79000000364f85000000518b00853500008594824057 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x88004520008000000000000000000000, 0x22b2dbad0410080000000000000000) :=
  checkBlock 8 8 13 0x3c0000003f8c424900003a000081000048000048492e0000393a000000991d42a2000040004e828500000036490000394200009b004000003a7f4800004900484e3d0000007d4900008800493f0000000036493d4f00002800008a00428b003a00000000839c3b00540000000036493d4f327f000000328a00490000494f0000004f880000823d3b4000004000004f4200003b004f494e5100004600000039460000004f9b93000000a6488c00000031460000002b8b0031482d00004f0000008c48000046000040482da23a0000007b4f00009900002f40468a880000370051000000938c003700513600008b0000828c003c4f42000051000000007b994237000000008b828c000088008200435100008c0043423600004340495500000081000090008b8500008b9b490000510000001f8a4900003d4f4000000000998b00003c8800404f00008a0040460000009000938500000036420000004200009336828c8b49550000960000420000498a9900008a00004f49514e57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x88004120009400000000000000000000, 0x22b6dbad0000000000000000000000) :=
  checkBlock 7 8 13 0x4500004f008d008c3e000042004b00004b3a000035460000009d8145000000420000423900003e4d8d0000980000008a1f004d00423e9d4f00003e000000818e004500000000a62d3c003e4f42000000462d0000383e8a0000004300004f482d00004f4200008a3e5a9500003e003a00003e008e5a00009f00003e45428388000000483c00004638003e000000433c0000484200009d00009d8700004381a1000098350000004d00429800353800004d0000318200008c00002d002b48423e360000004298000081000085820043000036423e4549 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x88004120008440000000000000000000, 0x22b6dbad1000000000000000000000) :=
  checkBlock 8 7 14 0x43002e00a100003e4900004500004d4977000039000000003a00423e3945004d8100000044008800812c00004d000039004d8100420000004832005a000000398242493e8d0000480000009081000095873e0000003c42003a00003a003b4d00004d49000000494d810000008e4900887b00000000005a482c0000003c42003a3e87000048000048003e4d00008a3c81399b000000930000828742000000442d004d00007b008100004d773a0000485a004200000042870081a32e000098499400003c00002e00884800008842000081490000420000824900984400003c004400000088a2008200003b5a482c00007700003b004239000000483200004800395a00003942490000003b00883300394d3e8d9d000000003200003b5a482c0000005a0042283e0000950049940000818d85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x88004120008400000000000000000000, 0x22b6dbad1040000000000000000000) :=
  checkBlock 8 7 15 0x81a1004d8d00000000393b00005700003e5a778d00000000323144000039003e00008c320045420057a32500008d880000810000810057000057838d00003e0000380000008832005a00003e2e482d000000324b0000005a88483b0057390000004200005a5739000000810057440038000032420000008100005783358da300008d88438500008100000043003300398700003e8100544d00008a00457d00001d0000003c320000324835000087005a000081440000005a938c7d000081000043008200004600004d3c0000008143008242323500003900008c00430082423e000000938a00005a004d8e7d360000007d5a0000350000004d827d32548d0000003b0044000000433c328d000000948700005a8d008198000087008100004d3b00000042003b9b00000042480031813900003c00003931000000363938000000488c0082428d3e00005a003200003c817d9d0000005700828d000082008100009e5739007d8549 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x88004120008000000000000000000000, 0x22b6dbad0400000000000000000000) :=
  checkBlock 8 8 14 0xa224000024358d00008200003e7b4e0000004e0051000082003d48004f9c0000004e82007b38003f408b0000004b0051000000483d350000007d8a00004f323f407900005a00003f003d00007b373200000082374e0000007b3d000000003a37007b4b00002e3ea200004f3f409d00005a000082000000943f9d00003f0000003c243b48000000003679009d3b5432000000003b87824e0000003b0000003b9b8d8b0000280000445a0000003b480000440000483b543200003c005a00009300009b8d004300003600483b32000000824840a479350000003b2e00003b400000384e3e000000909b00003f79000044003f00008d38437d49000079000000445a490000790000004b004f3a000000793e8200003e46a2400000003d7900494e57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x89100120008000000000000000000000, 0x22f25ba40000000000000000000000) :=
  checkBlock 6 6 10 0x4f866800000000004f3a005a88684d00003f00009300009100933d000091424f00003f00550000860000880086424f99000000444f0000004f9300004b004d000000913d4f3a880000004451003f000088000091860000854400003d414f49000000858600005c008593000000004b0000444f96869142686b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x88100120008100000000000000000000, 0x122f25ba40000000000000000000000) :=
  checkBlock 7 9 14 0x590000003a597f000055000000933e4f6b000000009d008541000000413700002f435968000068008500003e000086008c3200880000008832008668000068594353000000380000008c437d597f00000000684f8700007f86000000004353910000597f8d77000053000000894f0000409168000053000000914300000091864f68886b42000000433e0000914000004b8d0000775c00003e0043009500004386008200880000380043000000435a00820088365400008d775300003e0000003832530000930000918a68000000545300000043420000324f68886b49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x88100120008000000000000000000000, 0x122f25ba40100000000000000000000) :=
  checkBlock 8 9 14 0x590000495c0000866800000032004400598500003900004132000082440095490000980000433e00864fa2000059004f00003e0000495c858c0000370089000000910089324f0059555300006800008c000068007d4b597f0000007d490000aa00003e4f68000000007d4b7f004f5900000086008c41005900003500004f8691000086008c006800008c00914f495377000000008a7f00004f00004e43000091897b6800004900008700000000873c913a00004f00878a686b00007f00000089414f0000007f4b5c000000403300004043000000990000684f4300000000553c9900003a00437d000000433500008d7d684b7f00004f0000008c4b4500004b000096007f4f687b5900000068960000004f00006859a28d000000853a5c00009f000000433e4f00595500004f008900004f00004f0000004fa19668860000495c00009300000000334f32009189557b5300000055004f590000000085294b00555c000000554f3e007d00003700490043000037000098875500009300005c488c000000555c4600008500000041009632860000004332554f0000860000895c00430000875500008600554f595300000049530000005c9100007b3f4b000089009300009100009c00913c00002496864f686b4288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x89400120008000000000000000000000, 0x32f25ba40000000000000000000000) :=
  checkBlock 8 11 14 0x38450000003f387d2500003f003e00004b00867d40000000933d0000862e00009345007d9d000033004600003386008a00003b000000483b3d0000004043383e00000082008a3f7d00003f000086335a4900008d0098000000388a8600004000002b00510000004633003a3d9c00008600490000410000463d40383e00008a008600008b4900407d00007d0000518b000051865a570000005786000000004d57004e8a9300003d0000405100490000000086004e3e3d5700008600008a000000383f3e490000008600003c403a000046000086004e3c0000004699004e0086388a574d8b00004000008600004e00869d4d00510000004e5142000000408e000082008a4e008649000000820000824d000000384d494e577d6b000045000000002e00453b5100000000938b007d404b42000000402e0042003e0000510000404b00000044003e51000051406b7d000046003d0000435100004b42454900006b0000006b464200003d0000444000000082514900423e0000490000510042407d575c0000005d4000007d00828e00008200005d005c0000005d0094005c409e8b420000510042000000a4a28b00006b0000380000465c00004694820000405a8e490000003a0042400000003b3e4900003500420000424994000000003a4d004b004faa007d00004b00004b00004b997d005a498e8d68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x88400120008100000000000000000000, 0x132f25ba40000000000000000000000) :=
  checkBlock 8 10 14 0x8600004b320000003d4e3500005a000043004d3253006837000032008300003a0035003e9c003f00003e003d68006b40000000003d8b008d684f007f00003f0037000068004b00008d53930000008d000093688b4f000094005c00000094598d7f0000006b00007d688b000091007d005300000040a200005a43680000004e916b8700008e007f000000958287830000430000007f8c0000004383465900008b688da44200003d00008b00008b7f7d0000007d865300007d000000435a0000006b8b004344000000435a400000324e8a6800004400000094329300003243000044005a00003e00480038320000440000000087362d32438b0000350000483b003e00007f7d00000044003e003b320042535c00000094910000007d938b688d4900000000403e8b00530000005391000000000086823e4000008200003e4d4e8b6b0000009100000035003ea28b5a000000874200000000000095a2493e288a4e6800005a00008a6800000000008e993a435300009c00004d8600004d000068005a354000005c00005344000042005a68498b0000007d9f7f8d00000082680000530000005c826843000000404d000000005a35408d8b00003e7f8357 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x88400120008000000000000000000000, 0x132f25ba40100000000000000000000) :=
  checkBlock 8 10 15 0x483b003500000000004844862d4f00004f0000004f298691000000005a00869d00009d43320000004486000098000044948b87000044005a8c00008b00004486000044008b008c3e4f4900004b007d005300007f8c00009300004b7f445900004b0000495300004b00530049005700004b00003553000087490057948b000000003b244b000000400000004300483537007d4b00004300003b4853320000490000005329480000005349a2468e000049865c00000000003aaa943b0000005c534900005c004000005349000000aa4b0000aa00008c94577f350000005a49004f3e680000004b530000002ca24d000000324d3d000000004e384d400000008d3a7f00005900007f0000820000404300008d7f00003500438b59000091007f00000000aa8d7f35684b000091000091008d43534200006800530000004e683500004e005c00004e683d00004d000040005c3d000000004b68005c408d8b000042000000003d358d00008d8e000000003b353d008e4e687f5783 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x880001a0008000000000000000000000, 0x72f25ba40000000000000000000000) :=
  checkBlock 7 8 12 0x883b004e0000824d00004200000088830000007d0000824d2b0055933b51000000408e0000914200005500007d0055003d3a0000930000867d42884b000000937d00008200420000833d000000b2867d00007d935100003b004900008251000049004b000000003849518296552f00000000009b86887d00003d7b000000008e813a00824d00004e00009b8600008883513f0000820000444200850000008800004e854200004100003e55519300008600003d0000003d3a4d887b4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x88000120008000000000000000000000, 0x72f2dba40000000000000000000000) :=
  checkBlock 8 8 13 0x4255570000003b38000038000000003b002b00334936323f000049004600004900008a4638574d000081000086570000008a460000008855575c00004f0000004f003f00934000558a00004f00004000009b883f81000086008a00004688574d2900000000420000404157000000004140578200004900000055004038578a9300008100960000868a910000003a004286000000559600005c57900000550000000055004d9b00578893a200003f000000863f004f49000055004d00004d5157000000554f000055004d005157938a99000000883a00005c00005c934200860000000088004d4f00004d570000004f49a5930000009b00813290a20000490000000086494f0000005146573d00003b00005700aa400000574e0000005791864d0000005149004f000000003d4d4057558a8b3e0000004e00008a863b00004d00420000008a008b863b510000008a4e008600420000004286008a884b000042000042400000824900008a880000008b42000000003e4286008a880000008b86003e0000445c49512f000086009b000042440000000086880000009686004e3e000042449f510000008a880000008a4000008a8b4900008600000040868a0000868b3b4d3f000000003840008b8a0000380000938200003800824d00003800820054494e0000420051000044405c577d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x88004520081000000000000000000000, 0x22b25ba48000000000000000000000) :=
  checkBlock 7 7 13 0x7b000053000051748a000000473a005342000000994a00008700004a85350000423a00000000468a00000000005434a6324a35000000324a000000324a543a0000005987427f960000004b7b008b0000938500008b000046004b9b7900006800460051000093798a000051004b00008b46000046004b009385000093794200000043510000424700004246000042007f00007f8600000046427b0000480000489385000000325400687935000068000048005132403a000000450000004342997b000000480000684593855388000000684a000000684a850000460000834700004a008535000000514a00008347403a57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x88000520081000000000000000000000, 0x22f25ba48000000000000000000000) :=
  checkBlock 8 8 14 0x45510000460042470000510047400000870000875100003a00003e004042474900003a000000a28c004600004745000087594253000000518b000032000075454200004200480000483a0000680000860093000051433a000045004800000049003a3e512f9f0000420000008a006891000068933a000000548a0068464788000000884600003e47004a000000008b00424a9e49577900003700004a3300004a0000a042470000005100003b004742403a0000000000898759425300008300005400480000354a870000540000460000464259000053750000000000425359877b0000004b9983919600000000518700000087468b8a0000003e87420000000087910000480000513e990000000087468a8b3500008b000048000087330000875154403a000000454600000048353a00007500470059425388000075008b00004a00003231420000750000004a547b47000047008800000051994a00003a54003b8749000049004800000000408900487b0000009900884087420000008347000049454a5d0000490046000000008b4087420000470051005d00834a5774 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x88000520101000000000000000000000, 0x22b25bac8000000000000000000000) :=
  checkBlock 5 7 10 0x4500000031875300007f000091004e00007f0000004700879c00003896914a688300004500420053004e00008300004786008e0000494500534a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x88000520011000000000000000000000, 0x22b25bbc8000000000000000000000) :=
  checkBlock 8 7 15 0x53004f000087000053427a00540000000000469c876800000091870000004a914e00450048428300009000008b83000000914e004a000000008a4e3b00008a000000350000918342480000834a4300000000009642834a00009d0000834a000040008900000083913c424e379900003a000043004e420000003c00000099408a4e3b000043003b00004e004a374d8b0000000042489e5387000000908b0000003a29534f740000009683000000004d35420000004b24000093357a4000008300400000003c3700000082004a004b83004d40420000a0004600000093378700004000003a00007f460000934087687a4e0000004f00004f8b4200000033877a0000008c4200009d000090997a7f0000004f93003c000000834d7a00005300004f004b99428848000000004b7f96000000004b00004b4d2699880000008396000000009983967f4a00000000353e004a004e37000087000090400088830000009d000088994b7f7a546f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block298 : Impossible (0x88000520001000000000000000000000, 0x22b25bbd8000000000000000000000) :=
  checkBlock 8 8 17 0x420000913e83000051000000003b8b008500900000998e300000903e24000037003e380000002f3e00003e004d8b49790000008e490000490000933500004638000035428b0000938500009c009900009385836f0000000000a49691003a830000009c00003c9900008e0000499d00000000a22751000038005149004f99408b0000004993856f68000000008b00008b83383700005100008b8300000000426f8b4d40000000353c00404974000000420000913e8300004d0000004f933e00003b004d8b00008500004d00429900008a009100003b004f933e7a790000008b008e4a007a00008300003500998b4d6f0000000000878b404d00004900400000404d8a00004900003c340000a00000423c404a74000000918300004000005100005100005149998a000000003c9949000035000093380051404a00004a83000049856f684e00000000914a00000047913e8300003e00004a004d8b0000004a003a4d4900004b00004000004e7a000040004b3a4d00003e003a000037008b494a3800004d4779000047000000004947998700004600003e4d8b00004d00494a74000000294f004b0000490083000000008c008649380000883e8b4d0000797a00000000003a3193003c38000000004693850000350000000036333c4d8b494a6f54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block299 : Impossible (0x880041a0011000000000000000000000, 0x22b65ba48000000000000000000000) :=
  checkBlock 7 7 11 0x7f3a00003500408100003500000035938700003f7f7a000045005300003a00004000003f8b0053818a000000937f000000934000004b7f8d00004f000037830053870000004f00004653870000350000404f004b7f00005300009c9583887a4e0000009600884b00007f000053887a0000460000408100004600487a00883a5c000000004683400000000040472481000083003f00537a000000404700003e000000998d0000879300003e8b3a4d00003f00003e5c00960000003f00004f533c8e00000040937a46885a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block300 : Impossible (0x88004120091000000000000000000000, 0x22b6dba48000000000000000000000) :=
  checkBlock 8 7 13 0x5a4000007f47000040004a00004800424d00000042008b4a370000420000887b000000004d99428b000000883e0000008829007a0048427f4b350000004d00004d00004d000095865a0031488800004240000000394d000033007a4a3700005a00480000007a7f4200008c0000837f0048000048000086425a8d0000007b4800005a4240473a00008c000000409546007a000000007a477f000046004888000047403a00007b000046004000008b007b7f4800000000359b7f4b0000002c0030404d4200004200004240004d0000007a40000042008c0000869588480000420083007a465a3f000000837a00000000348a0000475a3e00008a000000473e003f5a4600428853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block301 : Impossible (0x88004120011800000000000000000000, 0x22b6dbac8000000000000000000000) :=
  checkBlock 7 7 13 0x7f475a0000400000008b00833e000081007a00344a3700007f008800007f7a4b3500000048450000003500865a00000087260000007b009b265a000035833e4d0040000000000099832d00240038003e4d00003300384a370000003e00268800003300000000a699837f7a4b3a00008c0088000040000000883d7f00877a00008800818b0000880081000000873c7a8300007f000038960088000000837f7a000000240038960088000000887f7a994b4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block302 : Impossible (0x88004120011000800000000000000000, 0x22b6dbac8800000000000000000000) :=
  checkBlock 8 7 13 0x820000004b00003e4f314200003a0000003e7b4f8100000083004d003500004d3f000000004d873f9d4200004200004246008e8100000000478793000035003f830000008387427a400000950083000000478c0083a20000470000003d000035007b332800008600009e8e3c264d00007b004b000039004d3f0000830000354b004f0000393f3100008c474200004f0035005300003500538700004d000047005393837a0000003a83008e00860000837a00003a00003e310047420000008b86000035003f000087007b00008d9b000093007b0000958b863a2600003f0000009b3300473a00008d007b860000003f837a3e4d5a880000008800003500003f83000046003f4b7a2c00004f0000008d00004699354b00008c007b0000009b8b00008883007a993f427f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block303 : Impossible (0x88004120011000000000000000000000, 0x22b6dbac8800800000000000000000) :=
  checkBlock 8 8 16 0x8100004f4200003d004200007a333500007b000030810000004d008a937a3a00003f00004b007b00003f008a88990000008b007f00008800429300009387350000960000428899003f000000003f96008d00008800003f96997f4b830000003f8100004b424d0000000088997f00003d8700003d4f0000008835000035870000003e002c82007f99003f8300003f00000046a17f4b7a0000008300938800008b0000008b00a1008d3583000000957b4b0000374f2400008b00004d000096007a7f830000008300004200888b00004a007a7f007b244b0000004a3d4f990000008d8300008b4f87294e00007a000000423a00007a3f4700007b00810000954200003a3e007a4f000000424700004200007a33354a5a0000008b4d000000814d83000039004d00008300333500007b00004d813a40000042000000423a370000004642000000420083313a8800004200004d008381000000002c3a8a883c00000000004b29950000814d8a00008700004b00003f39950000003f398300004b4d420000004f4200004f304a404e000000468800865a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block304 : Impossible (0x88004120081400000000000000000000, 0x22b65ba58000000000000000000000) :=
  checkBlock 7 7 12 0x4b0046000087008d4200000087008d427a00005a0000009f997b0000460000004839004d9f8d00009d810000008a009d8145006800004800003900468a00004800877a00008100454200004800003a003e4600004200008e463600685a9500003e00009839005a00000000a23e32004600009800685aa900003e003a0042005a858388 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block305 : Impossible (0x88004120081010000000000000000000, 0x22b65ba58400000000000000000000) :=
  checkBlock 7 9 11 0x8b000057000083439f42006800007a0000003f7a0057833700007a00005a007a0000007a2c4700005a6846003f000086004600009b008600008c4748006800007400007448543a8800003a00003a00877a00003a5700000043003d350000000000464795357a0000430000540048002d86000048473a8800000000003a36437b00008100573500008700003500868b00008b008e00867b3f0000007a35004622420000810042000042007b000057000057428b350000008b007b004b423f0000000030430047423a7440 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block306 : Impossible (0x88004120081000000000000000000000, 0x22b65ba58410000000000000000000) :=
  checkBlock 8 8 13 0x3e008b0000007488008b007f450000007a4800007a4a370000004574004200004200457f000040000045000051403e880000004a39007f7a430000960000005a7f3e573a000057007a0000400034000000948d7a000000404a57a600004600000048390000405a3e88000081000000814840740000740000004b00400000404823000046398800004600403a0000810000680040885a0000400000907f7a3f2f0000007a8d00007a350000008d7a8300003e0042000000540043007a5a00005a7900005a3f46000000937900008c007a00688d000081000046005a790000005a9300438d9500008c0046005a0048833a88000000574a000090007900833a00004800008357000079009500467a000068000000799b7a003f003a5a8800003a00860046000000358e0086007a5a4200004200009d0087007b2900008e005700004243004b007b9500003f00009600423a83744000003f00004b0000429e0000004a3a8c960000002735003f7a0000420000423a0000000046337a00993500004a0000680000997a8800007a424000008c004200004200007b00403a8800009900004b35579f000000000033363a7b000000403a3f459b000088000000429600000096237a005a990000000045a19600993f837f47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block307 : Impossible (0x88004120021000000000000000000000, 0x22b65bad8000000000000000000000) :=
  checkBlock 8 7 16 0x4f00000000364349540000008b3500000000889b8d00860000884800008800495447000000334900008d4f000049004f8600007b00004f007b8648000000813500003c4900008800493a544d7400008a00000000998a4d4900002c00000000003a32003e000087008d954d4f8800494853000048000000409c008846000096008e0000008b9c404a000000493c00005700003c49000000434a000000358e5700000035002f00790000003e367f930000354349402400000079003f4000003c00008d0083400000873f7a000083007f5700008a008d0000008a7f00002d000031338d40499c0000460000860000009b00838e463c00005700000057008700007a79359300007900570000790000a57f00007f33499b00003f00578340884700009300004a003e0000008e3c3a4900008d0057000000937a37000000003c004a938d0000004a3e000086338b499c000000004f9b9600008e46000000003a4700007a79350000868b0000008a4700008d869b3c884d0000000000438600000036007a46473c8800000000333c2100009f4d0000350000003a3c47810085495368 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block308 : Impossible (0x88004120001000000000000000000000, 0x22b65baf8000000000000000000000) :=
  checkBlock 7 9 11 0x9300008100794e000035004b00810079540000000000352c4200544d000051008b00004d00008d0085834000008b0000300051000083003c4d404e00494a740000007f004000007f8c3e00002d0051000051008e00854000009900008c937f350000004b008b35000049009300004981000000499b8b3e4d00000083990035004900004b00009900009c35837f4700000000959c8b000035007f8c007a00007f0000400000937f007a3e4a0000930000954b0081000000884b0000008a99860000880040958b4d4e68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block309 : Impossible (0x8c080120101000000000000000000000, 0x22f65ba48000000000000000000000) :=
  checkBlock 6 6 9 0x4f5a00004a00004300485a4700004700004a0000474845000083000035475a5c0000003400003700875c004842004a000000869400009400913c0000009183485a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block310 : Impossible (0x8c080120081000000000000000000000, 0x22f65bb48000000000000000000000) :=
  checkBlock 8 7 14 0x3b4600003a004600009100009100005a53878396000089005300008300533700000046538788000000494d0000005a4853000000544d0000005a8859000046005953870000003b00008853460000003b8b00453200003b3a000000880049003a48000083465a3f3300004d004b0000002988530000003b004b83005337000000593300000091968300004600008859538700005a0000464800005a004d00005a463300493f42000000494a00000000003a4340964200009637000081000040950000005443833e00530000009500834a00003e545a00003b00004d49003a00004200490053004d21750000424b000045000000877588000040004500003a00425300008a5a915947 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block311 : Impossible (0x8c080120001000000000000000000000, 0x22f65bbc8000000000000000000000) :=
  checkBlock 8 8 14 0x830000004794490000003b008394890000003e5388000047000000534a918a0000004d00003b8994000000334d0000335300474900888600009400490000004d005394890000003e53880000000098004391004987000053004d889600000088003a3586480000830000003b3a004f4d000087008a00003d0000833e008a464754000000464200004d000000833845000083534e00004d00485a00004200009100958b00004d0000004d88485a00000000883d0083420000964a0000338b000091000048004d885a430000990000009642910000330000005a91838853870000430045000042005a000087758800002900830000424d00450000420000008e834a53000054008a5a914700000048940000003942004d9100950000000042489153000000988800009100004a00464d485a4f59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block312 : Impossible (0x488080120001000000000000000000000, 0x422f65ba48000000000000000000000) :=
  checkBlock 8 10 15 0x42483a00003a004a4500004200000000792f4045000091000034454a5d000000919600000048003b964000000099400000455d0046420000910040008100000040965d4a5c0000000000598d943a008800005c000059005488000054000054000054469891965a0000000047914a00008b0000423f000045475900003e004200004a00425d5c4b00000089380000000039873c42000047000000390038003591000088009187004742480000420000918700004300009691474a00004800000096914a5d0000000091968d000046425c000000943b00480000004a940048810088000000598800004500003f0047599100000000003e289888008d00000046980059915c965a5300004600008b4000005d5c000000004e408500000000373b859900000090358b4a00004a005c5a57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block313 : Impossible (0x88080120001000000000000000000000, 0x40422f65ba48000000000000000000000) :=
  checkBlock 8 10 13 0x9500003d00483f4d00004000000048420000003f408a81590000008d4900000000484f420000003f425c00005c00388a815300000085400000004f3b000000513b4089000079000081895c0000008d900089000040005a00003f005a490000005a860000330000004e0000494a8e3c8a95794d570000003b00008800008848005d470000003f0054434d5a00000000004a4033000000004e40428500000042483f8b00008800003b003d3f00008d004d485a590000009d9100004a00009e00009e884200000046000046423b384e0000009400474248000000a72800000034424e0000914a5d0000420000423b00003b490000004f3e003a8800000049918a0000000000354d914200003b49860000004f00003a8600004f3742004900004f4d485a0000003346000046420000003a9e0000424800003f0042000000423b5a46595c530000008500003e35005d400000000035005d403b890000005d4a00005a51000000004600005d4a403b895c000000404200000049864a0000493e0000490000495c5a470000003d8100004000003d813f0000004a3349000000008800004a49353300003c005a8d954d5787 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block314 : Impossible (0x88000120001000000000000000000000, 0x2af65ba48000000000000000000000) :=
  checkBlock 7 10 11 0x88000000004043887f68000000893700004d00894f0000898800004f007a008800008d6847530000005a40004700530000003b5a004e00008c00003b68477f00000000993b7f0000457b005a00004f0000004f5a00538700003e005a7f4800000068430000003a485300004200003b00685a003f7f00008700005a00005a997f7b47885900007a0000495a000000005a8636000059960000597a4200005a0059000000003a595a478800000096004900003f0000000068999300004b3f5988477f0000003e3f00003f59000000005993009189530000890000870000997f59470000008847797b5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block315 : Impossible (0x88080120420000000000000000000000, 0x22b25ba49000000000000000000000) :=
  checkBlock 8 9 14 0x885d0049000000859400004d00438d0000000085008794810000004793885d00008d008700008d000000418d9b9d0000887900005300000041932585492e00000000778d0000410032854900000079003d4700008500790000470079434100004900002f4100433200000033003747000085004d3293883a00007900004600007b3d9b0000910000003a93004d7b470000005375007700009d008b818d8a000088004900000047930000007b0085000043007900000043004185938da2883a8600004900004932000000858d0000003785810000000093943c000098885d00003900003c00007b792b492e0000004990008800004900008500a500790000479388260000810049000081000043850000397900009b00a49388323a00007900007593000000913977000000539d0059003d00438700009b00003900754300007b7988000049004700000049003baa000091478d000000493b0047260000490000498800007700004d879c0000002d8d75323a000081000049000079819400008100003a3b00498d46960000003b004900000085930000003d9b000047798d880000003b3700000000008532798d88293a86480000003d000088799b000048000000000079438d884100004d000051000000390000a3008593a200968841323a00003b00000043003a298100003c00003948003a00003b468d00865354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block316 : Impossible (0x88080120400000000000000000000000, 0x22b25ba69000000000000000000000) :=
  checkBlock 7 8 13 0x6b490000815400000040006b4900008100475d000000470051344e00004e008b54450000003b0000000032498634006b00004600004630598b0000000000442d3300007700002d298d370000008194000000918100498d0000008133444d5300004500002d004100003c48534e00004100008600004d8d4400004145000040008800818b0000002e3b00009181000000410000814d8d4453543a0000400000008d460000004946518b00007500008144530000007b00006b8800008d818b00008d004500440000813c00008d00410000003b00818d443a00008d4653548a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block317 : Impossible (0x88000120400000000000000000000000, 0x2ab25ba49000000000000000000000) :=
  checkBlock 8 8 12 0x8600003200683a5a750000009300007f680000595a00005400007b4500003a007b6800009d0000007f008c480000430086683a5a8875470000000059480054000068440000007a4500684e0000680045009549000000687a0000005a006893490000378b0000497f8d7700000000937a4500008500545a0000005968440000008500545a0000590000593b0000410000009d7a000085403b4e688d0000005445005a0000007a003245000000403b00003b000000328a0000467a9d93684e887551000000885a00000000863a004a8d00005d0000004d8d0051498b000000490000004aa200007a485d8d680000005d40007a000051495a7700003d0000756800008a0085009100004d00858b546b79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block318 : Impossible (0x88080120100000000000000000000000, 0x22b25be49000000000000000000000) :=
  checkBlock 8 8 12 0x8600009e0000440000403b8759000048004d00004e7745000000443c00003400003f0000443400000091940000778d00007b007786284842000000288d00008d77000000004d428d0000447b914a53000000590000598500778d00000000590000538542873900008d8a00000042590000797b000000599d77860000590000390059850000890000430079477b00008d77000047008d8a2e000000893b0000898d0000530000955985007b0000900000598d770000870000879400004d005900000059425300778d960000770000373b0000430077428600007900003c00003c7b4d00007b004d590000007b008900774d5300007700007b4d0000007b4d59000042007700000077394d53962e485a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block319 : Impossible (0x88000120100000000000000000000000, 0x2ab25be49000000000000000000000) :=
  checkBlock 8 10 12 0x530000864d0059000048000053680059370000003b4a004d00004d5940000000684a004d49000000684e0000445900004400680059370000003b4a004d005940000000684a004d498b0000002c4a00005a008b00000044374b597f000000483700000059405a00007a00004e0000967a29000046007a93680000420029003900000044004800597a000059423753000000496800006800000042007a6894937f4700008d000045000082007a99470000428b00008b5a0000003200004700003b8b403000000000004793009033405a4a00004e004a00000000403200003c5a82470000000000003b46a2420000002d494a940000424e8b00004a00004e0000aa0096000048947a2c000093478d6879 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block320 : Impossible (0x880041a0020400000000000000000000, 0x22b25bf49000000000000000000000) :=
  checkBlock 7 7 14 0x42004d00009600000096003c474900003a00004259880000004647000039597a8d0000003b004239000000394a4900003c2300004600422c000048000039002d00463c0000493a4700004800003942000046004800420000003942882d5900002e00002ea1005900005900003c477a0000000088390000394d3c42870000003b004287000042000049008c2d470000008e0000967a2e000000394a00003c003947498d770000887b9d000049008d00000049428685 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block321 : Impossible (0x880041a0020001000000000000000000, 0x22b25bf49400000000000000000000) :=
  checkBlock 7 9 12 0x3e3d3a7f00003d790000002e3c007b000000463700007f33000093007f3b8d0000400000003b9d00003c3d3a00000093400000004a96000086007a004a3c00000033a20093408d799b47000000308b00003a002e008b3b0000000000288a9b8b390000000000a2883a9b0000000000a28d3a88798600000000003b9d3a00009b7b8c00009d00000033a382007b0000930000938d793c474d0000008b00004a00004a8b8d3b0000000042a28b004d0000002e3b0000004a8a8b8d3e00007b0000934d000000003c004d933b000039004d000000339b93798d4777 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block322 : Impossible (0x880041a0020000000000000000000000, 0x22b25bf49401000000000000000000) :=
  checkBlock 8 8 13 0x7f00008a4000008a00962e3b0000000079939600009659880000008b820000863c420000400000400000408d0000770000778b0000592b48008a9c00008a000059402e00004d008c42000079003d000000008b0000a28d79864d00003d00424700008e00008e86950000007f860000860000009333a23e598800003b000085003d4100000037000086888d00008b394d00009b00004d00008a88a300004200003e00002d3b400000428c8b000000000042993b3d00003b0000a34000428d7f59573a0000002e007a003c41000087000042950000870000428b004a400000000000873b9d2500007900003b8b2d9b7700000000ad9b0000958b88000000002e3b8b394d000000393d0000394d007b00003b000000008a9b9d00953900000000009d2e3b394d8b00008b0000993b00007a3d7f593f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block323 : Impossible (0x88004120020800000000000000000000, 0x22b2dbf49000000000000000000000) :=
  checkBlock 6 7 9 0x860049000074000000794700008b74490000860000320086743a4d000043004700003c00003b748d000000323c003e2100003e00003e324d000049003e3a00000000413e000081748d00002d474653 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block324 : Impossible (0x88004120020000000000000000000000, 0x22b2dbf49800000000000000000000) :=
  checkBlock 8 8 14 0x59950000008195007747000059004d008100007700009b47004d4900004d0000008800493b004d9d538d0000490088000000854900883a8600003b0000430000423f000047492d00009500007f3b00004200950000570000572d3b00000029003b8d3e3a00000000008a9d2d00007a3d2c00007a00424a3f59400000003d3a000077000000004240773f4a0000390000003b3e4900000094002e4900007b0000810095a33a0086740000003b00743a00007400464900004200003e008600008d3c4900004900003b3e7a28774d000043007700002c0000003e49428d0000330000003f2800008800493a3200008d0081000087008d008128394d0000007481000046000074812c0000003b8d000000393e494200007b008100003b0000429b000074778d00003e008e003200003b008800008d8200003e7a008e39284d9d000081000086003e42855300004a00007f8600008800860000007f3b00002e00009b0086884d2600000000003b8d889300008100009b0086884d3e3a00000000003b00408b000039004081000000427a7f9d2d00004a007a3d00000000778b394d3f00000042007a00002c0042398d00007400003b2c00429d535948 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block325 : Impossible (0x88080120020800000000000000000000, 0x22f25bf49000000000000000000000) :=
  checkBlock 6 7 11 0x3d004600000075360000008d810000778a46490000008b00008b007b79490000007b007741000000773b00008d813e3a4d00008b00004900004377a2000043003c0000004d004939480000004d3b00813e8d0000490048003e4700004d3a00007700810000778a0000009d003e8a474653 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block326 : Impossible (0x88080120020000000000000000000000, 0x22f25bf49800000000000000000000) :=
  checkBlock 8 10 14 0x7700004a4d4900004a00000000598d00883b00004a00394d425300003200007700008879004d490000000059000041859400773900003e0000432b000043778d00007700394d532e000045005900004d81000047004d49000000007b004d3293883a0000770000008700009177399b0000430000594d00009b000081430000950000494d3a7b0000917747000000818b0000000053004d3a008b490057778d8a00000000004d4a5342000053490088000000004d77910000004d77003f0000770053004d93490000004d7b883a8600004d00590000947b00009d770000320000793e4900004a0000008900778d00004a94425300007b00004d590000900079490000850000008d774d532e000000320000814da3000053004d00004d493b0000470000598d880000005987000047887b0000009d9300005300598d00004990773a0000009547004d0000490075000046007500003a004a00004600499d8d3b000094008d4d5300008800003b3f0000008d8853590000003a470000005994000088003a47877b000000499d000000599d9b00003a4700004d00004a000042004a53918d77960000000096773f0000425300005900490000005900490000493b878d00004d0000539600002d370000002d4d49773a8648 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block327 : Impossible (0x88400120020000000000000000000000, 0x2af25bf49000000000000000000000) :=
  checkBlock 8 9 13 0x3325002d8b230059000059000000338649000091534800000000464900408b009d0000002c9d8c0000003e0046490000004a002c539196000000003e969d000096537a68000000684d0000004859006842000054000000464200003c003e004d93000046310000008e9d3a684900004200003c00487a000000594200000054467a3700000000964200007a3c00396849000000008c9d7a00004900009c7a54000000004a8e9d00003900003c00969d7a6891534700000095490000493b00008d007a59005400008b000000003e0000574a8b8d4968510000000041000000423c00003286000093472d494000004200004900009b00008b49428600470000004749544d00008e00000033000000453e40000000003c002f2d004d8e47499300004000004a000000004a9396000000420091937a3e000000002f4d3300009d0000009d8e00969b00009600917a9347498d6879 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block328 : Impossible (0x88000120020000000000000000000000, 0x6af25bf49000000000000000000000) :=
  checkBlock 7 9 13 0x5900490000590049530000005900009d007a0000594a53480000003b00865900007a000000393700855953684200000040000068000068530000480000009600396853598d420000680059000000590000680059424353478800000000479d00853b0068510000003d43000000430000a18668000000403b000000403b688d000068000000009d68313b00008c000000a1426888470000a151597f0000008c4700008900003e0000004d00533c86420000008c4300009100003c3d3a00003c534768000000004043000000004393683a7f0000430000403a4759000000a247000088000042000040499586797b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block329 : Impossible (0x88004120010020001000000000000000, 0x22b25bf69000000000000000000000) :=
  checkBlock 7 8 14 0x4a00007b3b00003b003e0000006b424a7a4000003e00003e82004a4800008c000099000087373b000037004000003b00420077998b000000470000488d000042009d77a3000000409d000000823b000051428b0000420000008c9d7a779900004000967b930000007a4000340000000082998b003b375700004a00009c7a0000003f23003c427f0000820000578b0000008c7f000034000037578b9d00009d008a00004800002e00373f8b816b4400000000008e00409d378a00003c420000007f99006b7a68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block330 : Impossible (0x88004120010020000000000000000000, 0x22b25bf69000001000000000000000) :=
  checkBlock 8 11 13 0x8c00448200008200000082a2990000006837518a00003b00003b5300005300004000533b9b8700003b00002b000000408700008a2b3b9b81000000684600000000464400682a8a0000930000008742a17a7f0000000024440042a200008a8100008c0000998a7f0000000082440040a200008a81000000408a00008a009e8b7f3b6b00000068000000873b4000003b3c4200003c000000879d0046000000879d00000034318c00003b000000873b31464400682a8a00000053877a950000003b2400004100007f3144000046003a00003b00394000008c7f6800006800008b8a007a990000003e88007a00008b3900007a7f4800005700007a0057310000420000877a0000003c4400680000a17aa300004b0093370000390093400000680042008a007a889d0000000000829d37420057000000a2420057688b1d8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block331 : Impossible (0x88000120010020000000000000000000, 0x22f25bf69000000000000000000000) :=
  checkBlock 8 8 13 0x7a00004b00003e8b000000002d379353440000004a007a0000000046002e7a9d4453470000007a37000053000000002137537700003e000037003e967f4400009600007a8500008553000046008c7f680000000000002e7a4453770000004244000000460000938c009d3b687f4775000037000000930000937aa10000538d0000003a000093003c31a27b0000003a0086937f6800000000420000003b8d3a7f68478800000000008b006b3e3d000000578b8d770000003b006b3e000000850000410094403b006b68755100008500510000444a00000000854a440000008d0000a3750085423b870000003a42000000343d4a6b0000002d00006b008d008100008687303c000000443c4a000086008d0000443d00003a468a8b0000750000423b00004a4800003c0046004a00003442445374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block332 : Impossible (0x88000120010002000000000000000000, 0x22b25bf69020000000000000000000) :=
  checkBlock 8 8 14 0x300000377f0000915300007a005347000053000000775342750000570000a07a00000075373f0000990075007a48000000008d578b4451000031008600000034420000572400006b0000463f2a00004200004200578b004b8d00007a000051a400005100004200342a9900000093428d3d7f0000930000004d8b008d00004d00428c004b00004d00533c39000000008d008c007a2d530000007a3c3a4700007a0000008c44427f48000095004d00000057002d95000000a6003c8d7a0000006b394d3a0000000042482d0000008124000087006b008b424d00002946000095007a513f00002d0000294d0046004b00003d0000002d3d345100003300007f515744406f0000003300574d000040440000004240000000573900000094008e42005740300000008642003a00000057863f4d00008d000000930000373c420000405786448b00008d004d000031005744000057004437000000003a0000393f2d95000000003c813a003f4d00004d0000008b5134008100003300515744406f00000042000034000037420000427786445374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block333 : Impossible (0x88000120010000000000000000000000, 0x22b25bf69022000000000000000000) :=
  checkBlock 8 10 15 0x3e5100005300770000687f0000683c00003b5175000046000046300000770075537400000040680000000040682d000039818d000000000047003b00008b001d2b88938d00004700007400008c8893006b3da50000003e0040002e0000400044748100006b0000009ba200009b998b004700008e0000868b3c884d6f0000003e44000000004b00004b0093869100003e00004b967f440000000086002d4491538d0000003b7f0000008d283e0000a300770000868853000000400086007f8d68750000003f8600003f46000000878600463000000000859194004700004600883b00003b00474453740000004400003f00442d8c000000400000403b3f0053466f420000530000003e77510000460000004d4240000000429400007700422e000042000042008700773f409d6f8200004000470000004b4200000000469142537700004700007f6b8800006b00000000002f7f3a4b3e00006b68510000870000958100004d00004d819400004d00530000002b2e0042004d448d00008c00400000908100003f005300003a0053470000003b3f40870000400000428c000000428c8194000000934d00009300002b2e4400538d9d00003f00460000008d2e94000046427f6f7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block334 : Impossible (0x88000120000800000000000000000000, 0x22b25bf79000000000000000000000) :=
  checkBlock 5 8 11 0x403e00000044003e3a8b0000003300444900008b003e406f770074000000008b00003e000037004100002d494485000079000026404d3a007a6f6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block335 : Impossible (0x88000120000020000000000000000000, 0x22b25bf79800000000000000000000) :=
  checkBlock 8 9 14 0x49000000288b00008b40510000496f00003b00007796000077003b3c000000006f3c77000000415144000042000030513b407400000000003d448b7700005100003e3d00005100427a0000850000400000823700004000008a00910000859337a000003700408b3d44790000009300428500003e3d007a0000004a00000000989337820042850000004185000000000093854128a2000041513d446f0000004600404200000051440000002d85000051440000423c404a746b0000003e00003e0049000000008b3e8d40517700000000493e0000003e883a007f00003e008595410000008d003a00008d008a00008d96403e770000003b0000008a9d3d8b000000964a856b6f68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block336 : Impossible (0x88000120000000000000000000000000, 0x22b25bf79820000000000000000000) :=
  checkBlock 8 9 13 0x7f000040003e00008b68490000007f00400000003e336800004900003b0000498b440000003e004049688d77510000860000463000005100003b004d8b0000513e40000040008600516b79000000003b2d000039003b4d77000085004d6b0000004d7700002d007a00007900003c8b000081394d6b490000008600002d0041000000338d9800008b86407700000000853b0051406b4400008d000000004d408d007f3a00003900400000404d00493e000000008a4d00003b00510000004900003b992d009b4d8b0085406b686f000000003b004d8b400000003e7700006f0000006f8d460000008b6f404d49000040000051000000004d498d003c868b00000000334d49008600002d00330000410000002d8b00853b51406f4474 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x88000120000000000000000000000000, 0x22a242200000000000000000000000) :=
  (branch 99 (branch 96 (branch 82 block0 block1) (branch 95 (branch 92 block2 (branch 90 block3 (branch 106 (branch 88 block4 block5) (branch 88 block6 (branch 82 (branch 110 block7 block8) block9))))) (branch 92 (branch 108 block10 (branch 115 (branch 91 block11 block12) block13)) (branch 91 (branch 90 (branch 106 block14 block15) (branch 106 (branch 110 block16 block17) (branch 108 (branch 110 (branch 86 block18 block19) block20) (branch 110 (branch 89 block21 (branch 87 block22 (branch 86 block23 (branch 84 block24 (branch 82 block25 block26))))) (branch 115 (branch 89 block27 block28) (branch 116 block29 block30)))))) (branch 90 (branch 106 (branch 110 block31 (branch 115 block32 block33)) (branch 115 block34 block35)) (branch 89 (branch 115 (branch 88 block36 (branch 82 block37 block38)) (branch 118 block39 block40)) (branch 87 (branch 106 block41 block42) (branch 88 (branch 83 block43 block44) (branch 86 (branch 83 block45 (branch 77 block46 block47)) (branch 83 block48 (branch 77 block49 (branch 82 block50 block51)))))))))))) (branch 96 (branch 95 (branch 103 block52 (branch 82 (branch 115 block53 block54) block55)) (branch 94 (branch 110 (branch 89 block56 (branch 83 block57 block58)) (branch 115 (branch 89 block59 block60) (branch 116 block61 block62))) (branch 103 (branch 108 block63 block64) (branch 82 (branch 115 block65 block66) (branch 115 (branch 73 (branch 92 block67 (branch 90 block68 (branch 89 block69 block70))) block71) (branch 118 (branch 76 block72 block73) block74)))))) (branch 100 (branch 90 (branch 115 block75 (branch 116 (branch 106 block76 block77) block78)) (branch 87 (branch 110 (branch 95 block79 (branch 103 (branch 91 block80 (branch 89 block81 (branch 88 block82 block83))) (branch 91 block84 (branch 106 (branch 84 block85 (branch 126 block86 block87)) (branch 89 (branch 82 block88 block89) (branch 88 block90 (branch 86 block91 (branch 84 block92 (branch 82 block93 (branch 80 block94 (branch 78 block95 block96))))))))))) (branch 116 (branch 106 block97 block98) (branch 118 (branch 95 block99 (branch 103 block100 (branch 92 block101 (branch 91 block102 (branch 106 block103 (branch 86 block104 (branch 78 block105 (branch 66 block106 block107)))))))) block108))) (branch 84 (branch 110 (branch 95 (branch 91 block109 block110) (branch 91 (branch 103 block111 (branch 88 block112 block113)) block114)) (branch 115 (branch 106 block115 block116) block117)) (branch 95 block118 block119)))) (branch 95 (branch 90 (branch 106 (branch 110 block120 (branch 115 block121 (branch 116 block122 block123))) (branch 108 block124 (branch 110 (branch 94 block125 (branch 88 (branch 103 block126 (branch 91 block127 block128)) (branch 82 block129 block130))) (branch 115 block131 (branch 94 block132 (branch 91 block133 block134)))))) (branch 108 (branch 103 (branch 92 block135 block136) (branch 91 block137 (branch 88 block138 block139))) (branch 87 (branch 106 block140 (branch 88 block141 block142)) (branch 84 (branch 110 (branch 103 block143 (branch 88 block144 block145)) block146) (branch 92 block147 (branch 88 (branch 110 block148 block149) (branch 83 block150 (branch 82 (branch 77 block151 (branch 73 block152 (branch 71 block153 (branch 103 block154 block155)))) block156)))))))) (branch 90 (branch 106 (branch 110 (branch 94 block157 (branch 103 block158 (branch 91 block159 (branch 87 block160 (branch 83 block161 (branch 71 block162 block163)))))) (branch 115 (branch 73 block164 block165) (branch 116 (branch 94 block166 (branch 91 block167 (branch 87 block168 (branch 83 block169 block170)))) (branch 120 (branch 94 block171 (branch 103 block172 (branch 84 block173 block174))) block175)))) (branch 108 (branch 103 (branch 91 block176 (branch 87 block177 block178)) (branch 91 (branch 110 block179 (branch 122 block180 block181)) (branch 88 block182 (branch 110 block183 (branch 122 block184 block185))))) (branch 110 (branch 94 (branch 103 block186 (branch 91 block187 (branch 89 block188 (branch 83 block189 block190)))) (branch 88 (branch 103 block191 (branch 91 block192 (branch 87 block193 (branch 83 block194 (branch 71 block195 block196))))) (branch 82 (branch 103 block197 (branch 91 block198 (branch 87 block199 (branch 83 block200 block201)))) (branch 103 block202 (branch 91 (branch 124 block203 block204) block205))))) (branch 115 (branch 89 block206 (branch 73 (branch 86 block207 (branch 72 block208 (branch 128 block209 (branch 149 block210 block211)))) (branch 137 (branch 91 block212 block213) block214))) (branch 94 block215 (branch 91 (branch 122 block216 block217) (branch 88 (branch 122 block218 (branch 126 block219 block220)) (branch 122 block221 block222)))))))) (branch 108 (branch 92 (branch 120 block223 (branch 130 block224 block225)) (branch 91 (branch 103 (branch 110 block226 block227) (branch 110 (branch 87 block228 (branch 84 (branch 82 block229 block230) (branch 69 block231 (branch 66 (branch 86 block232 (branch 82 block233 block234)) block235)))) (branch 120 block236 (branch 130 block237 (branch 135 block238 block239))))) (branch 88 (branch 110 (branch 87 block240 (branch 83 block241 (branch 71 block242 (branch 77 (branch 103 block243 (branch 67 block244 block245)) block246)))) (branch 80 block247 (branch 130 block248 (branch 135 block249 block250)))) (branch 87 (branch 103 (branch 86 block251 (branch 110 block252 block253)) (branch 82 (branch 110 block254 block255) block256)) (branch 83 block257 (branch 77 block258 block259)))))) (branch 87 (branch 110 (branch 103 (branch 91 block260 (branch 106 (branch 88 block261 block262) (branch 89 block263 (branch 88 block264 (branch 82 block265 (branch 76 block266 block267)))))) (branch 91 (branch 106 block268 (branch 88 block269 (branch 86 block270 block271))) (branch 88 (branch 84 block272 (branch 78 block273 block274)) (branch 106 (branch 82 block275 (branch 76 (branch 84 block276 (branch 77 block277 (branch 63 block278 block279))) (branch 67 block280 block281))) (branch 82 (branch 84 block282 (branch 78 block283 block284)) block285))))) (branch 116 (branch 120 block286 (branch 80 block287 block288)) (branch 118 (branch 120 block289 (branch 80 block290 block291)) (branch 103 block292 block293)))) (branch 84 (branch 106 (branch 91 (branch 110 block294 block295) (branch 92 block296 (branch 88 block297 block298))) (branch 110 (branch 88 (branch 103 block299 (branch 91 block300 (branch 83 block301 (branch 71 block302 block303)))) (branch 91 (branch 82 block304 (branch 76 block305 block306)) (branch 89 block307 block308))) (branch 115 (branch 122 (branch 92 block309 (branch 91 block310 block311)) (branch 130 block312 block313)) block314))) (branch 94 (branch 115 (branch 89 block315 block316) block317) (branch 92 (branch 115 block318 block319) (branch 89 (branch 110 (branch 103 (branch 82 block320 (branch 72 block321 block322)) (branch 83 block323 block324)) (branch 115 (branch 83 block325 block326) (branch 118 block327 block328))) (branch 88 (branch 77 (branch 110 (branch 60 block329 block330) block331) (branch 73 block332 block333)) (branch 83 block334 (branch 77 block335 block336))))))))))))))

theorem forced (c : ℕ → Bool) (h102 : c 102 = false) (h113 : c 113 = false)
    (h104 : c 104 = true) (h117 : c 117 = false) (h105 : c 105 = false)
    (h93 : c 93 = false) (h111 : c 111 = false) (h123 : c 123 = true)
    (h97 : c 97 = false) (h109 : c 109 = false) (h101 : c 101 = true)
    (h127 : c 127 = true) : Goal 197 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 197, (0x88000120000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 101 ∨ i.val = 104 ∨ i.val = 123 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h101
    · exact h104
    · exact h123
    · exact h127
  · intro x hx h
    have bits : ∀ i : Fin 197, (0x22a242200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117

end OMA.AP197

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.AP197.forced c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
