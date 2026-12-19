import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 99, 104, 121

We need only positions 0 through 207. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 208-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
automatic closing steps and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcase121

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


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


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

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 208)) s
    Masked 208 g pm ∧
    ((∃ p < 208, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 208) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 208, AtBit j (pickMask g (tiles g (low 208)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 208 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 208 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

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

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 208)
    let bj := Nat.land s.2 (low 208)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 208 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 208 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 208 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 208)
      let bj := Nat.land s.2 (low 208)
      have hvr : Fact 208 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 208 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 208)) (Nat.land s.2 (low 208))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 208 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 208 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 208)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 208)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 208)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 208 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 208 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 208 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 208 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 208)) rStep s
    have hs1 : ValidM 208 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 208)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 208 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 208 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 208 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 208 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 208 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 208 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 208 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 208 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 208 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp


/- One zero bit ends a branch. A one followed by the eight bits of p
splits on position p, with true first. The remaining height
is fuel, and running out of fuel simply leaves the node to be checked.
Every coloring consistent with the input must occur in a lane of the output. -/
def unpack : Nat → Nat → State → Block
  | 0, code, s => ⟨1, s.1, s.2, code⟩
  | h+1, code, s =>
    let tag := Nat.land code 1
    let rest := Nat.shiftRight code 9
    match Nat.beq tag 0 with
    | true => ⟨1, s.1, s.2, Nat.shiftRight code 1⟩
    | false =>
      let bit := Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 1) 255)
      let l := unpack h rest (Nat.lor s.1 bit, s.2)
      let r := unpack h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 208 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 208 c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold unpack
    dsimp only
    cases htag : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let rest := Nat.shiftRight code 9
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
  ∀ c, ¬ Goal 208 c → Valid 208 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 208)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose 4 3 g z.size rounds (Nat.land z.red M, Nat.land z.blue M)

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 208 ≤ 218 := by decide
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
    have hvm : ValidM 208 c g j
        (Nat.land (unpack height code s).red (tiles g (low 208)),
         Nat.land (unpack height code s).blue (tiles g (low 208))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn 4 3 g _ rounds j _ hj hle hvm h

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
private theorem block0 : Impossible (0x200058a020000000000000000000000, 0x8228240200000000000000000000000) :=
  checkBlock 9 8 15 0x40cf28d207053ec1dd033c84ed0a8313720e5a819e61e1f242cb443e5a10f1342bf5f623a8090b43c4ecfb199e88d909e422d0287119839fee978a6441a061172144c79089a0e5b22ca79d94b22dea838792d10afd3d5091ea1fb2d1024690a4b5faf541c4df69d08b7293a139429ac35a2e1e7d88b0c242a349978a947e90f1323fc4ce921df68283a4f699294877891321ca7065294fe1ac87a9cd32d1da17492bfe0a09a89c6df67891b3f5093c43f6268cbee764a4a520eed969dc3c50d43c9a1fa74bed05898f14b47b53a144ae9225e771fc1bcaa84a1e4b0346aa493887818e93d6420df0542c85c8443a36938e943642631ea4c81be5b2174a350a1e40f28342ca787a06f54e83ea649ba1c4f51d1f6328320e878a785a1482a0e27a8ec3e327f89ba0f190879bcae1620e829d2690d20ff9e974d6439d31946a2de21d478a241e255928a4c6e268d0de4293a0c26f0aa969ad1aa7035d2d0f3ecba25685a26879acfb37a1d52a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x200058a000000000000000000000000, 0x8228240220000000000000000000000) :=
  checkBlock 9 8 17 0x8dc3c4ee1e829426b1ea25a46c14f950bbc2361e12e46a544490525d22c1969050f69712e78a647892ec13b846889bf48d42e5b0f12d6091a7fc144ca1ef14288d183053f442d3a12a429133542d830f7a810aef49d1982cac3a50a2160a8c9ac2160b0b046a14c135a170f04490aa37c846a16912160a2347fa45d31b24e87a0e41d054665611a8510737c144690aa385bc542a7045b94d2394c13b88f8189d9eaa341c091349eb3b42cd6a78788d9169528d2e43c9594e46cb487a42f50f5839de1ea855393e4bb0491508970f54fc3d097d84660e1171985a028f0774050f1429f8392b2074b478772154e6b20e142379ad1e1dc8511a6b53c8485a028190aa378a94434495e3073589ba7e83a7c977d90a819de40c1a4d68d0829bddea310f96a5d2a12d475e2fb0297032e9ae0aef0f243a5c8281acde43c15dea3086c3c44c1cd61d4879adf69f5087796c42c6b89a066f3b444e5a8e825a9589bf4f1379dafb0a8ba5053f49bcb44aa8636973b84150d3da5cf10de8d10b4251b4151a085cbcd6829d28d225e226f1b3fd2e770f62430d41cd63f52d4343fcd63da360a0df0b43de285028cd28d25e4246e1e24446e1a850953786b7fa360a1ac1d66e869ff1b748894748590743d0b35a35e2a153aa42a6127290606b46a9e1e21df64251b0e6e523613612a911b548e7053ecee26a99274a31272a62621f3b838399e446aa5f69f0e6424a9468a78788d2a43ca4e54d64a584f523313a64e4a531549be0a21df669048c14fba59053ec84c1ce64252911aa7549de5a424378794b5de7fc150f8189ebe4e90c2819d3210ef8190f40df27492925ae990a44438f29d0fb1dc244ba96c14e943aa542ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x2000588020400000000000000000000, 0x8228242200000000000000000000000) :=
  checkBlock 9 8 17 0x25b13089c34f537c3c379630910a21f3b1ff2144d5246c15329466770f0465530d23254c3e761530d465237fc85da08505b3ecee519169d9cc3dea21c5b08e86c849d9379ca4e54c4c25b2734a06a311324cb68d86940d472303693ca93b8a329e5a2748b1b5eb0f3ee1221a84c84a30b71310d94a130f07f28c3fcb4d22748b4e4ee48441e771349c65ca8d15f9c8a744d1221d320899cc3c359624488d53cb5ea2249ccb44690f1914e2650e435628b1324e49986a15caa12720e3035486926489aa64224f2180822d3b39485ea11649c648d10e8593c17d16518449547126e939bc459528d43d5c1854654442e4a545278c984b1368a3549961248445c6495a3a8cc2c185271471d8cc243089ba270b236722350b0d72b9c24e5e4ed1d39d034390f4b62610e413fd1341d1d908892369339c4991e43c0e02217130e79388d22e4215293cb50f39e266b2062a48173a1e12217194341c63286cbc0e26f4691e1a4ff21212868a18ca1c50884b9d0e5388d39c7f465271372ad4849024c838c24992567daa4de265420e30923aa95a844c0481c64359f645c3c4de330ba5885a532d1013493254c744a519348ae95426cb5528d0ff81a1e8090f8cbb64248d1d4ac51e572d232e724a9bc3c22d3734898cde330b212046c24fa4397e324264b0320673c0546f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x2000588020000000000000000000000, 0x8228242200400000000000000000000) :=
  checkBlock 9 8 15 0x26c851311622c1ad528d2d676a724e22d1a42843e430d549ca27a791199dba5e29916a458f14c88c9e32107595c15529324e11b2107949c1552243055a91d0ba7911a8ea2de223af172a841f6859c87f5a8c5274b58787d91a991328508dad53a937e87ea748907f508f25aa348591a41887c64fd51a647e8a1918fd8c9ce82a4dca03cc0e0a256819e562ad2369585aa4c49b9e2608b8ca16e758a7441830a4ead469e208d829e32b404061a3ab51a4ec66060f71924e85ab485ac5cea38487890aa10a1498c54047da0c8da4d327910f86a0216a3ccec2730f464939da65fb13079465430503b9e5fa40cfd4e942b17f9f408b42c3ca31a47d46841a0a42dcea3588315073b22d0b05d9da4292a4e89a34849394751387bec42d2784889ced0b49e1ee711d41858a0c797d893c25ce7d4e90348410b2361f2d11b212fa1418c819468d87893a170f3ea7542f50b523606216e740c8788173906b10f5849fa429e2c55192604b3b606739547eb1424e327388510afd7dc4c20cf24588322de24ec8b878f17dbfd32206551fc868c64590b3fc842361e0d67dc4e5a43c86c4c1ae26f590a143090a4661e81889c2d191198ea4a89c9e0a7cad424e55878fe8293524e6f8586b1192acac4666e73a6a49cdf0b89893c3dfee521e95925819f64de1626f0b318fe0f28343c1bd1a3fa2c21e8b8cbedfef1508fb39ca11fa7dd24508fd43e7e4acfb43c7ec2cf2414a143e5b3706f2163dc3e072506b9589dd6e1e7dbfc2b4963a481cacde11e79225461aca30ee81bfd1a4ac6f39d270921a25a6b0a0cb53b86a32fb8784c94635a149da4dfa1dc5aa4c9db9cfb84c4d5287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x2000588000200000000000000000000, 0x8228242220000000000000000000000) :=
  checkBlock 9 8 16 0x60a1c8788792f3b3c4d273c2410b2d8790f6288498b0f48582f50469a48cc0e121031a51b09245827a9623d43c4d27aa070962cac529ea938296430d0b61d28cd464f099d8e73d4a5458729e284d6e1609784a4e969a4a112d4893a48c29487a3c6462c16130320a808a58c8a185882c24a162ac41423792578c743c48d2d8df0943824696c96128d08712f92a36128592af152aa6568f0f50739dc3cf21271cd5b2d214f546842d0f272c48792742d0ec15092d10929582930fa7aa842a4de0a98d91e5e18aa13d64f050d20ae694685898b3b18a86a9491968629e48d7a8485228d2c458bd5430f216234469f42969a9156843e128d2972713b46cfa39c650b60b9cd612984a3272a3421cd250b148492d214f57e8214f5a0bf421cd27ac258ab105b849ca7c8a11099db9e324b4f57e92d3d4a115b9c8f5a5c3d8ac141c4c46e064860a40cb139c40e5685aa418a50c0e0a0f70356a463a0e5969270520aa120ae7898ed20297045c9e02e7529213f42549d294a190a16c17abbc25e76859260e987a3497226749de4c952629313a485b151b2d18a89a142468d84a0278892aa4468dec582a4c0866f10554c4d1aa148858a848d0912c6130506940a4e89837c4c8525b0b22d8a3f47ea5ca158c3deaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x2000588000002000000000000000000, 0x8228242220200000000000000000000) :=
  checkBlock 9 8 18 0x1ad1a0e530c34f550c4c1ae321ac957885d254789ad4307038a460a528e6418f1414850c638a952e06b4894a4598d42037c2523050e212782c252242a3448a8412783a554a183197f81c4da0d67146a44a584bc58aa70a74694253490bb429c8d90a5c53a863229a76c1de244d073bc60aa23a86750a9e0a23291c1d1312e2541acee978c88394f4b8286b076d2696232929ae770778bfce60a135c4c21b3b9b90540e5606d78cae128f25625dfe12b8ec1606899faef43905212f10a182c4c424d61cf09899dc769ce12d95a848ec0e0aef1fe41de248cf18491325a18a359d6132b05d2267fa354262c6e0aa74885b46d091138d91e4ac6497081a3e1ae7051c8633cac0e243cbe57094784796c9548495925848de609ae0ef152aa40678ca0cef509121217e9742432b22d4286c154e3bc35a3cad86b89a0e0b25d7fa9ce620c9f25d051061194bc15deff0a646ce77788d9fd423588d94b20ce73c8e66b4fc4cfa112a9072c4e967ea0c3f50d05d1b6570954a3c03aa0654cac8b50c15013fc40e7645bf63a1f46b10572a8626ef43844aa4a59ce509531309d414fa23a3ec14f950bbc7787d4e8ef1fd428304f4144051331a0e415de6b8e9013e5090819793d60c9c1d612a9105909f272bbcba20a3e62624b21849ad1aa74888c9cf09404a108d11346a24a135c1c8da422430772bbc4760272a1218c42656a94390740d0104496e570935a3c0e6429764222485236261cc8521a1be128d35a9d4ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x2000588000000000000000000000000, 0x8228242220202000000000000000000) :=
  checkBlock 10 8 18 0xb72d40c56b9c1e5525d15256cd43c552ed20640d5a15a54b9d6a9116a1f4839cc37a0e73c0d5a4ec38bec4ae0a789035aa444de161192d8d3373ece740cba8754c244ebd423c76a552226e8f1c61211934bbc48919415de777f887043df6fd3bc96f51097d91927e8777bfd624148711d359628f5a843df6415de9113b9587139d017dc247d890ced03395deff56a5c152f13edce07d26ab5304244baa973bed078483c902fb25dea9f21e9d92e20a8c8878485630946e32979d9a5fe096bf56297235eaa71421224e9bced81816c739d9a43a5f6e7119839cf0384896a4272c4c185cf094f8ef13243a4448e76034c34f64fc66564b4e77dc24239f605092cf321274e53eddeff4b8308798c86140d8a1ce7d4ec241fcef90a127ebd43f496213191fcfd1197e9caef7f8849fefb398206131921a081969eb0f7dbf4ff272ef43a5c8983c9cc07389cec91bee32e78483998b5d1ac7e98a817aa7d6260879424a1214143354383f51240a1c9d93b9587eac5057d9a50384909023c26330328478a12fb27650a067dbbdfe970fb9f884a048d4393544d4242a7d6a3f4c528444942c116a4b8973c4861ecce4ee12ff11e4c834ac481214d67318a18b0f4c85d214a1958f51fe7a8853d4a189a34d69153a0c3b8ef286420f1a4a03073ec858809763639ca190bbcd621680bbd0e39c233073fddee5132f13d52a414951ea48a0c1ad4a9707a9dd4aa10d62450624e424d30f20a425d2910913b9eaa54687ac3cf112aa550b154e041d4e73418734b88f09712ee98ca16fb73c24465064acef4b9f60e64ea0c2472134a5cee4850d20afd4281f53ae943443b9542ff127315d2448f221e50d0c8e93b2708ea84baef908c5274a725e1208ecdd070f0974761efb7ebd4425f677895a128f3ecc52d9091eaa713a1f65584c64809caef4b88e90b86b9542a5588a72740bf0729d3ea10f15084fb9c7288778a85231d1014794e2864248483b9483bc45393b17d42968ef3edcf1d20e41de280c9cd61f6a14393b1cf010a18ea1ae558a942f86b4b86b23286ac54e09747a9420e7353895a9c834b9a65a49c829354bbedcf090ef52886ac54e112a520c1c61aa74283c5057d97c78a0ca710572a32ef50bfd6a8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x2041188000000000000000000000000, 0x8228640200000000000000000000000) :=
  checkBlock 10 9 18 0x16640a7495222ad07fa656e49a36107134acef0be424a52dc1d1b5180a52c56f1d77bfd0914a28d6e58c1d163f40a38ece616a523a4a62628c3ebbd0752b044840d31d83a12a352adc4250652894c4cfd42546ad8ca34568212ad3d9cc910812c4d63db0d4e5b89d24420e918e887899869959812ab1295170704a9ec10b4b899ad86a746911098bf53e458f583a26b10ff4cadc2648b588c1488609ac7b61a9c1f4b124416c769627ba5916c34e82dd231d44c89b0c8b4cacd070f08b30e564c4e9041a8d8220d625696c276a329d821cd5a6b89822e1216f094465624eb130626831065b94a28ca509fbfd06b18984ee6274a0ca588bbe4612ac312a5193b89a9428cb7438a761bf5098c83896e6095a08ebfdfab189a0c569225288c9627b61a9e1e9711a488e27ea3222d0b24e0ff371271334acc23ca7958b389b0c1dd164ac538fb1361a3429d869752889986a31861ad2aa509f255860e26b0f222d02e94889752a9d82166a5038a354e4b88d52a2285b0c29c976194659c4c22d4b0716e18695c9c43add2e3fc8730d1ae958c1410f3fd0974a34990993e8da0fae921c9146c74838972149195c156e5389d05b91a5b9b89577a1d620909ac30a560e5390742ddea511a4e90e184ef24282a148f52ac51620e4650523626a51ea3fc4890e758e89146add2641484a1c23b074251a21562f5245461fd0b03fa45d23c90f4250eb716e44d0b0511d43a642b50eb12323d50946442c165e4e4994163a10b132327f22c42c14416268ca1e1622c2b6427aa1562a559a844ac4652795c1509478a3898ef03ba4ca389921445dea560843c4428d1a52c255a24e25e2677c241470977a26a511e28711958a389b0d6213a754148784ec862682a1271052c16568792b89a132715a52c644ed4a28492a6a9125651a963a8483b9224650f3789c2d66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x2401188000000000000000000000000, 0x8268640200000000000000000000000) :=
  checkBlock 9 10 18 0x242a7619729d1277ea0e489fe49cff4eab43f53a938b93fd5a51a544ac8b1271b7f883146ef8188b3a474877a954645c760e24e950a39ca9456972236a71deb94abf41de3a4a953c6e6a236a92b52a14e83ce54aff8ca344ac16dde53c0e4648d2b2761ad1d52972ef88877c9c5197261cac5c832cbd272554e25e4aa4eb977bf427490a9e562944abf52777bfe329712a3a56e21d5a30d2703dab4957f8389ad725281528d254f74361c6435bd450dfe8e9eae9538619728e9eaa72dc30cf612aa52e4a745a348ea324a85bbd5d28383874a44b913ac313af559c3c29d8241c49526a7548952568f29d4a24f0711a24f2b60a9dfe053cae42c12cdea08d8ec349232d4aa9cb314e51a0e2447322e323f8a74b92b41d193051aa5095a8e0e074c6d2a6f2328da1e8d53966a96185b23cf524e4683d91aa90f2469529f47cac8c92b9390f49d4a21e6f54c1c3ca36459272354aa703a8fa43aa4deb35cc141dcd6235190d64aa7c976184ac85192421be1e8c87d4f895444ff4650f4bb0d521294661eff5687ea329f13587825d3a652963291a1c15329878ef07ba0aa62243c0ba9f25d3a45d2e32952221e6367e88dc654a3f48db0d53055c8549224eae44653a54b0d66fb1324744ad4e838a741d26ff1074f8a33792e41cfb119358f6a746b0d522568f20a83a8c83adcfb29c3490f8ea0ab310f838879f66b9092582817c8f8c9130751b0d4a4ac20a549d454a564b0724a7dc3c469033f64b1d0a73fcfb4687da1d4a294a94ac6572f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x6001188000000000000000000000000, 0x8668640200000000000000000000000) :=
  checkBlock 9 8 18 0x49e6e49dde95c245b9823047eac4d62c68629cb71025bac5d3132564ec529872b9083f96e3eac41f562a324cc30c15b9865b08d90a2e0e3a4b729cc124ca330c609262354661cac60a2e12266b10ba4086097cfaa31294a98284b0e1616ee9304599862dd1a27eb330d4b39046a0e825865211b4195c9c528a558986971627ca521f4a54bc243f9de28290a34a55b824cb77c94b1d0b74694b139c91d3bd3b23b2b93c1c5198208d5ba8c1169544d4ac312f528fab39c85bc1c8f30492a26b393c2e5aa105b5b82d96e4acec4696e8b58842ac425a8eced42b716252b0e261628d11a93a7c0b67d50ade0e0b9468469fb3b619ac5c986262b17ea6a7b0a19a91a74a0e8b5382165f29cc62772720658a26fd41a74a512f2e93b939160ee4756243c961621c2c4fa835ba85670f14260896a434b22d4a2268487f52cf425ca152cb66a2c452acc182931728389851b060e215666b09f5894e30526304a5518529fd672b9385190aa10a744cd62126b9590745a9445873146459f50222c9725645a9d277f88f214a322d4ab108349cb253893a9cd61093c90b2b47ae51a23a87a0c3052d5094b0710350acc24f07a593f0a35892549c3ecb5426094b4b899ac01acbe7f46927425033ea0d425282067d41a84935988e9f48d4250307d4690ab13042c4faa551cac4860e12cff95a1e8b5b884a5a9389f2e4b70c281b0e568f06b51a4f1307d23ca1968b793c1c10a459754a24b0324a89a1542b385c1485883c8420f2143c9546a7c18313424fe46a5d862428d3f42529ac851346a748584e90a4bb0d1aa55c8a51173741c21516a10732e92f0f25b130fe186a53fd1b21588851133a50244df20bb0b58a74899860de50cfd0f85a9566fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x42001188000000000000000000000000, 0xc668640200000000000000000000000) :=
  checkBlock 9 8 17 0x8ccec08d93a06ad2a4b18ca0a8f21eb315248d621ed5aef01454cc8d2ead2c50611d3e4ca4aa34234853292a9708d5892b05518429194ea0c0ee99a0bed055984e8433043e93f7dc8d5a9709754a4c11a56a0e621065b3ea16a31521f64b42d321f69956acd0f131de20aa35893e53842d4687162974e82ce3277c74f913e24a77cee4e7d8831f69f3bd2e8704ba3287a273b162fb4191925d467356c245688b4a8498f658a54e613ab10d6a712eb71522a56e93899130b645a34328ad106b14ac65deff14e4a88dbec3ed07134681df2f28b1332a35258e88e994950653c89f4a93b192ab0f09d4295a1ec8b4abee2212eef09789a0cb30a792c3c2764a226834ac6498a462232346c9ca63194abed6244cf13ec22d4e24e26465f68d045c651e89923465f69582ae48c91958a16254f12748293a235114152b194054e4149d3c5661065051d4691b4ac644c8b12a4b3438b14b8469ad1b53c3c282a9296a724ea33584392ea92c4fa59c162613912f2d9fc4d190b14789d59c6c88846a228725d521069d2a4875984192e9558c3df6c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x402001188000000000000000000000000, 0x4c668640200000000000000000000000) :=
  checkBlock 10 8 16 0xec4666a40dfe6b09ba0d223590e0918e91984a0c4251b8c90b1351adc24e914186b10e21293ba5228351b0430e0e7d817586779b828e3628c937490a6b12619cb77490a778991e2447b0ba0ca6f1766a1ac7b46dfec353aa407116e8ca36e93ea8e2608f389d2a329c11ea33ea0450895a0ce951ade120837490aa125ca77f87b0f6e903bd154e3e9c48561ac47d96e4d41ad168112b478ea45a4d3e41c4f92624d1e8796e5d16e4991e8554843e26152ff17e566b05f4265687a0e7b07b2fc6c10a694d6568ca2d4eb9049aa4a7899621748ca4eb112b4b8349ad1b28526a97f846c1c4b64e8c850cb51aa71feb10879748d3592d7d8fb4b837c1d46284e921e50c6d4ea96187d8832ac650b1268d14d46a4e85ac41f4de4b91aa95ca545091a3992e428359430729c8492a3fe3285bed8211a789dc2326f25e3a58a3d6e1f64d16e7d07d8394e429820e667305f68d5c91908545a345392a10745a34d62323fc743fb9c35a3542c120e234d611b1b0d70708d4b64f2b47aa52644c2dd1d3592d22e0e7d236959074052b4963a475114ad07495628f51825b4b93a160be4597495a4f0101fe7ea936c963af11161643f9526912b478fe439165d0439166d2c953258e88f22c85127478a92e50f49d0e45976166f0fe93a068492744e1640c53a1562026a464ab7087489165d8ea844290e9590349e3221ca322c8f2144590e4ae4e5ca265d8588f11f2b10144cbb0b3ed52e759885042c6d0f44d225d0fb48a272d0754790a44d0731c9c0cae725d1e898479752d7d86f599fc4890110349cde50cf4ba0ce80a463a1ce7da3c9722cfb1908ecdd2b1272dc1de212aa316639a2c213374fd272e884a5b3739a3cde0613c4ba8b08ebc503214ba8f035a44ea42a7d430b0b34892a4f92ea914e4794641c1f60e9f0d6a70d639a3c3e830cad1ea3a682130b9ba3c47cad130d64dc8ed254d85917070fefb2e88f41c29cd650c4cfb4290744c41d16a10952853efb60a3586a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x2001188000000000000000000000000, 0x44c668640200000000000000000000000) :=
  checkBlock 9 9 17 0x7729d829323ca314e47a2c03aae6568da4ca37791b19430cb990cad1e1139591385aa48b59b9c9d86728c8f8c92307d23ce630a062767d29cb923e9b192e80d6a33ea425cc1d824ecef22c2c4a347cad2e26e8ca42c304bcbe329089dc1e1e6b125599de870929851625d86b15084ee1621e32b33bdcf0911e11351c64d61ac4c982a3958959ad160a354897a432b61a3c1532b49916ef09122caa21c8922c5190e459be161114391e4cc2c44e5a23e565b54acdcf010a34ac4bca395c0c45861d2c61b9c973590e42e6e24c97b0c3e916a395c051e1ad4e02ec661e80d2c5c86f80c2c22e1622c8f0ba89266032108b9b9ce49e0281a8d66f11194192d7394a11ee710a23d3a835c873a9441ae602043a849925e4e917c843ce73ac4425a3aa1d422768773be40cae70d6972850e5cac43990b28566a58486510947892bbcff4bc64152972354f0f10342d2b4792f21d0310e9777b9c4685d1ed224e9139289f2649ea341e61211e732750e1d28d3e47ca032748cd423cef43a27252a8236569129c9d1114388d445d28196273a3c43893a747f589323a5de0f2489a4b12656e973290941c1d288cecb61f4b995c8c74a0e8989f358f70f1d2e73aa0c3c848c468de77d1612653e83790b9aa35254892742c731949391a8344c85bbd0e3bc3eb9c9587d8390b39dde8d52a8c4793a48842d0e9926a912961e244992124960654a168710ea55083da443da4e81a161d55291a1c4790e21d4628522a573ace3aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x204018a000000000000000000000000, 0x8229640200000000000000000000000) :=
  checkBlock 9 9 16 0x49e6e2c4e91fe57110529328f20d620f68d53c340b6835893e5194f131de49d66212ad4192e25246ab4a50f2b3252769a65a23446acca5a261fa859e4911cd1aad12944d1d85a124352ea53b859a744ae967785b25299ced2593ab41029d304995388f22ca352a5e2319045d0c88c9d622c43c94a9f11a8d84ec9e42a34d6a325c27e7625d62838984dd2b19236859438687ec6e26850f62126b89a16f55383da7491264227279690d4287b215ea8d11113af5a586b13a5b08d2fa2e768359c3c44e5e778ad294c211e5296253c2ce6294b14b83ca9c42e52ef14ee906f3e852a3443ea3133f45694658bbcd23b4b1254f274d250a182a52545991e43d06ad151899fa295df49056a45665390b86847a9447ab4a777ca421f3123d4e5985f43d5a589e45396609aa34efa5a571346d5a58ba65a0510f2ed53a54b3074cb64e7eac4216568d828d2c4acaece2971912142656ef3fcbe87ab456a5a86895a3c8b7690f22d2ea588c1442e5a4344dcee42c2cff5993e5181550aa760829e5f0b2cd0f25b0d01bd17215992e25b0d0a337c2d0b2b52bc41114090f469ae2611b2d91951c4c256568487d828899166b51bbc8d90925d2207f2ea24952748dc3445a7a3ac16568f5292b10a93c4c13b11414b2ef11a8c9dea32360853f9df2b49e222373784a1a8f5684587f23511416568310d446568f12e51c4c21e2622e1222d430cb130f241893a0d172b88bbd621134660a912328988d4661a1c6229910f3d8888ba991d441916b13888b21a5d2266f46a744294b899221c519479190ba8d45a9566e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x2040188020400000000000000000000, 0x8229642200000000000000000000000) :=
  checkBlock 10 8 19 0x85a142270b34cb51109dc86260bb490b7390a4d2cb645c84ed83a1a4ec938494b14609e5d2b4ef3b24f2d252853d61e52c9321442848c4e532d82824ead0dea322e76690ada58599c9dc29e0e828489ace247a4e328d12645846adc1ea2c23562899326d9c821cfb1910eb70fead3088ca0a2c66e2c487569fc8b9389c9122261e6b0499c932872220ff118687729d12b14150aa112b0a143917192a9134350527293c64e2042cecee20b2b4785d4996c38887489135190a6b23251a1242a2d1a4740be8b34c9c2b7394863b0d4243090f8ea13190b128eba56c96a3a93d24d6f504f21c779bc4e16e7090b9e1649e0a88849c84a744505838932528708d24cd27f8983fc9c2526b899fe87a343e94e1fc8729cd70b7a87f044e731d83a4d2d4463221c42dea4d17c44a9c42d0e3fc4cce1a412f89a1a6b415ce8729ce20933d65f07444874151eb5071469264c883c25193d5224648d242829ea88c2c738938c9191c483a1ea3468f50469132d83c4e164fa5888a4284d348ca127d13b3d4ba848e28d25241e42848b1aec34c2286711628d9fc52d094365e10d369c5cf1921a8c9ea0ee499b4e216d1e39cf551a348ca4229e1a28e0e1b6124bca37a87728ce789c2e7221c8290e8f10e9107392d0e0e32b29d1e49ad43892b46d0ba48859a4a19b9fc4c88591a5fa48e72866e53a2e4e41d0f3fc8586946c4c24eb139e9a4dc13cc71396c4485a0e4bcb10a3a4c2e270521e4a51149e16093d256251c2cbe42d27048d252996a3626f542b247392b133198590fa58ed0de73a330b3fc29685c9d1a7fa5b0710a2151a738215da64a348cb9d0b9d9392663b0d9082d8d68d2244696e8b21a4de0f2d08d8690798a141b6a24861ae7518854b4a139c544d30d046d25273250b34c1e0af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x2040188020000000000000000000000, 0x8229642200400000000000000000000) :=
  checkBlock 9 8 18 0x21b3b4461e78a644756e5683fd24839389978a8415a6b24f055093a13ae73c4a151878c750909e42c342b48550c15fe3145190aa127493192509ce4687921506314e74983165a7399c851ce12e166f51a66267d0f2428b12d496b251a1e44692d42ac5461fa833142e9d28d11ab50ea1e5134686323562e74e83692d42916c90e93250a4eac4968c95b9468d50818a5bac61e2272d08996a3592a30fe52d273685bba51aa12d4d20ea2266b64a8493274faf503492673b14f11067395443cc925824e79ae95ae785c4c6484b1ecf244d0a48cf143d16ff4c812f9dc9d192a88e962795b92c24e468ff13429ac788ce3f93752d0f5b9252b42b66f2b848677a90a16aad1328589c2c42c7f339324291a8b5086d10b1ecd20c5a5c3dea084cde5e7b42dce4f12b978e7858328beb1285ea850c584bc5468712f3a5058e9051ce998987391cc9415238488d25a739ea7b2127acec9d9eb0b8788ca468d414c98d84ed1a4656b0739c4ecee5a88d2d5cf0f4148594620c85b24ee41d2642dcf132168388d2dcc987bd69613a1d2b750c74498e7286127a9d22de3a1269d0d23dab6528d232ed1263b942c930879091c751945a340d68321d1a11b0596ab441d055a820d92a73896e4ca4c2528d5a992f502b28cc150935a168723d5a4990b4cb9c246874694f24c1da167f48d6ea19384c9da83216264ed969268d2841d48d1ac26a1d42498859071130b7acb546c942828d4e8d1fec92d41d31d368b746a841173b348ee428349cf1d85a0e20f3b7fa65e291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x2040188000200000000000000000000, 0x8229642220000000000000000000000) :=
  checkBlock 9 9 19 0x4485b4694203ea5e1f3b5b85bc144bc465683132508a158bbc0699dc3d0720e82942ef5b8285070542c499430760a44274c58c841a065227ca8a528d82862903194a41a4a139c934c89346c75821824f05b42d6234a149f942285052f817e5b0595a16ef1423f48d444979d882a5e563f4ef3143f4b662cec415de62cad62056912fd31443ea294a365a8896ca139d8283438a10e90349ae1e42ca51a1d32d39ca182ab48e90b3165a498ef21e829adce50b05231311a11d349dec508d62a440fa834b897314f18ca856e102e7444234d2829cc23c7d34a5d5a2723f52e8320aef23c107879933b42e22235ce7358c2418256cb4854699212e23a7d245cec10692151a11a9f4352e2128d12f1942dcead358f1112224d242a34c91da43c3063244a732d24c85468c1789926b8388d25d0939c10b2d469ceb14791d05b9a65a49a34258d697105425115890b60b9ddea502fc3d1a226fd29418a40cb50a4ba847e91162a2614a8d838174f274d65113148d53c3c42d1e11a6b8990b77b9c11250cb50a7e8949cc89894c4ce66720e29e1e899fa20e6b23ca785cb51ac9588474d24091a2148725d633b22c0d2a13261a84cac0e6b14183d215422c48d27242a849564c1c42d0950bbd6e28439c97449431111239e228125a4aa9582f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x2040188000002000000000000000000, 0x8229642220200000000000000000000) :=
  checkBlock 8 8 17 0x13e6323542235ce236234d69748ce73bc4c1bde22551a525132329550c1c127749d485489ea25d1d27d4a10978a329162a9c488c9445ea25e1241497235fe0611ccfa62a7c528b612b3fa58c5295ce6725c8d897cb5192d89fa584665f1d2352e46cc5235cec10a13388ea0a4b9a48d27d828389888b1489a0a7d2942969605d3ea94954681ce269f2558a6b07f3e88d48a0e0e25639c2443bd443a951e1f40eb238e9ce8711d47a8450893a0a43cad1ea525dde1ec839bc9723a4951a2872f20b192e850c15829106b22cc623282c7497778379751aa553ad420a7d7781de97a0bfc1fe7d4b9e31d4c8438f524425cd24163a87082c750e488c984c9c2d91d5a91d2349182bfd072b16a788748d6837a88ebfc830d6953e9230711a4163a4748ea1c8d9c83fe5691a36691fe84a0b1d4bbbd42b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x2040188000000200000000000000000, 0x8229642220202000000000000000000) :=
  checkBlock 9 8 17 0x2463282a34ee13505508a12352b07048e0a694b84b60a4b9ad1a1f511415ce0e7236328dd3c4660a88c8d42ef1237784192e73cdc87848712844689582c1c2860a254a164844672c91423bc8d0eef7f83261a3a51193842d049398ae9878c512a324ff4697e568310d12a4e98b3750885a1b2b738970fe9564a3c1d3274191a0853a66e8797d430711e49d0b425ce6490eef7a844a128583d02dc9c7ac912193a2282a1ae73fa3c84937255430712e415117388f2154242d053d447c24a693b1164bbd4ab10d22c486a7c9525dea4894242418b2788bd4435ea4ba2250bfe56216e71370c9939fe56a50e79b81fe56a550c245064e858196232724f0b9b862ce49716252c9e56f54781f54a4a9a43994b1114a4a8469cd093148498a47c9d62f514a849fe788a5314914790531582a1838f53fc42511739112c5ea9d16219cc13e8938e6e747a949c8a52451e0694664ea560a843e9fe7a8a53d5821f4a547a5ddeb51925a8c92d5ea43808534ac5eb373fc2c5277aa3c1f5093fc4450995bd56aef4b9221dc3a4c54191e41d0f3c4ee91048cf19d9a41a61a8541846c8cc93c4eeff4c81227fa34ee4a96b0720a5a895c144bac66e24434a5d2a8f07f8e6772151a2548f4b87d5abbd4ab70ee414b51dc78a15fe12b49d6a64cdc93a764d4749632783c3c1064bac61e112b15a992737a88d18a0e28d5a992f511aa1488f5414a10f5319115a8ef18d42c11424b9923d4c6214509ea9bad4c943e162964bad452cbac97784e542673d48546ac54aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x2040188000000000000000000000000, 0x8229642220202200000000000000000) :=
  checkBlock 10 9 17 0x39d1130a3c3ea22971deff0733251e23c21d92ef4bac4849117a91121686a22e708723685b9e6e83c2483846a74979589f27616f547ad450cef4ec78a15fe296429e446b2443e964a9fa62ad421a79878952056a2547e92ab1649cdeaa720a509ce39d111ce120959483cc4ca11fe69829da87069284434fa5b899fe3da652e314a10e64bcec11134c9c97439ac0e68d227119d93b3dc253e089a0f0f39d3e46cec2147f2387f12343e76fd89890a7f1341449d237eb25de12332676fd39bfc1d54241c9391a24f1177cacbe3993b10f429a41acba42889975ce734f87e9de7b23c9507f43cff2599288a14734bbd419273a74c23987e98a5b071314e64ec4d3e3f471088ab5fa38c4d2b050ab4532d8d63d9054244c95b1323a56ca4a2ef4ba1d622b41631d2570943a846488d2c53a08795ac542f5102478a656843b048f0a1439632d0ea7d2d88710ec12b48f2c4d6021e32699dc241112067664bf66e95bd4a1bfcf6970f61112eb150d0879688150a226b898898e2568f688cec56a86121c45d073898738790f38982479ac9ba0e7b7aa7d6a132ff3d44b887a0e93ac5ea429ac978c52153264846992f5286562042158a56a34d6915390f3d4ef41c48ca18392eff222246121a4f51331d0977aac61e425de0e993a3a58a640ea3eb2499475d258a848e9657aa560e2123fddeb11de4b874c1dfe99111123abc250e424e97a849dfe8e91d49deae9838ff77a84b73b1117783d56295087a4f413a5ea52dfea1839ac9f85891aa182899a849916a4c9da978885a9432708d50c1522444222872da5c3a4b61a4c948864a22694cc4898b1943a861216b0d4244bb2482a1a8516a6484aa1d2e4cc4464a4682869a587d998d648488a1a234c54390d474fb3f272565095ac9cb6a17f911085648889a4812c56a97121889119c89da4f073fd1174858a225b849094444692e58c3592a17acad6e83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x208018c000000000000000000000000, 0x8269640200000000000000000000000) :=
  checkBlock 7 8 13 0xa904eace1f1302cd32792563a08b59c3dd224c3792624d670343c87c4c22d6a56895c0d6727828a92cde2910ef60849de277a272b12782a271b226c149842d528722c4684051eb1415524ec0c43501ac893aa60af159a940813c9d24194a45a7566f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x6080188000000000000000000000000, 0x8269644200000000000000000000000) :=
  checkBlock 8 9 16 0x52acc60cac50e661625abbe56045bbe56599f6b58e845cdd4316249d1e12ab12e450b05df2b2cc21cc3a1bed3b110b50feb129494a35f622c4688d58a0cb30a8ca51d46cfe570d1272e44a4b997bbcb3a5893a341825d528a15a962ef9587f14a8d7dc149da5621a7496d2b0b94fbee6e59dde2933d27488cae4f1313e11b3b58858a1d8615146a4e0fb35295826b51892a269d28428e9645c9c0a143a44d64589d14a6b22d0a4d44e63af93d81f4de4b4d71351a349c96a13b4b928a350e5a93c2d670f27605f1fd16b12e64e1072730c1d2b193a2c7b1465cc2d1e093a7a1e5b28c619462966b3b49d0b89812d89cd6728d046a8d172724a89a4f0b59852c8413ab111e4bcca488a525d92b545c9c9dc4c2d4b1459470b778275665ccd41cc979089f25cb389a344de5289c2df709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x402080188000000000000000000000000, 0xc269644200000000000000000000000) :=
  checkBlock 9 9 18 0x20c45837c250350bbc4991d7883ea454642acc2ce121dd8612161bec0fb39d44a184a3c48a12b39b8619dc84ace26186499d4a177aa41464bc250243986b109387947906934f82ccba49983291664f877499d55258ae4408ef6196208f499471d44c4ddf6236fb4b946c3549213c4485f6c10723a8c125d863bc24a3d26a92c572952b2818fa80844e9685acc2e495b0cf3031871b5488dc3c21e6f8ea1c06f4b9ee3a899133bd4659a442151e2ccef81a1ec396851c3c3bd46910ef4b906b920651906c36081471b938e928d528f23685c4c81854a0651a3e164bbbc2a4f611e16b31134f9864b8a8a3c9726e89acc9b90ec354bee12ad2564ad25599de2b4ef2a41528f3d87da56a12b5667797424a95a84a9599bc548a959895c0dde9310b3d8459765646df617566778a12cd26918e8469f4a5ace261cc49d5ab323659c4c1432745a16ef07b23c38c6d134b9661113aa7c90a928f0913d888cdd0eb354bee120ad959e4f11531b4241753e4b9352a51d8d84453ea925e12fb0978d88d09280aa51e77a4c808ea4391d49929405274251eb35cad442849d42691f6285df095a884bec50a3212199bed0b49e12ef60849e3621d2d49d1b95a3c11c609dca98dc4c8192725a5cc0e5645bbd2624456c245882dc6d528f16211eb14589bab7094846b44e16ef518284772e92784bbc46df695a5c424ef35a8c40d22232919092b7891b3bc48bee128f618458f1468485225a90178c7495c9d13859a490c6478846a4e8f42c935aae48c9274593f859f709202469212c447a4e96c06561bc7724e58a3c968ba48878cfe1a14d035aa1e16405097daa566a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x4002080188000000000000000000000000, 0x40c269644200000000000000000000000) :=
  checkBlock 9 8 16 0x10f2a45895309084a3cf620c8b58a1c08b84a1e831327da0690841cde128f588474bb2111b1321e40d1e2351654ac566c31f6242612a4a3843cae23034781c4a92590e8f49837a428191a8f25d860759c90a8d4650f0614e66e4d5f709021d1e8d95a33034187b0759c92942a34468eaa942d1904f2d85b3b8f70f0ea1e513469630925e0999d9872b9088d42d630359ae42757207f2350a8f6188d2369d2a409a96cfb3b8984ea0c7b61ace1e0834eae44653a274a959b0e061ec97b0c3d992a915b479461864683025cca8330e6a54c4c30cc22771981844cfa8d21c469927b54acc468c29a92e44d52fb84ab41527b78a067d885a84a959843ace2621d3b48d1b26e0e69f2849745bed131399a8234f648cc97da1d52b38492112e234a93c91d3c4ad2a50e8f023d3e6b469529308f46847a2642a3552b35cad402c4c254c2497bc67685861ac4a309d96d46a921637372360d64b21d260859088cd65631b058c6496464d70361cad1e236b52a4a304b8d946c38988d42c4ee4284ac490a122c52ec37d897a351942c38a16b5069468899a616850b64790e9593144e1611e5d2c4877daa427446a142daa411a42c4cdea321e7645c3c2772f48c8b3ee3210efb548ad14719276a98ec240878493b190a335a343287729e8f2daa6760b14790ea911a54cb40a925ac51e9d95843cac5490a0da7728ca9968774ecee1703038a3281d46564584fe3a5340e161c485a1c8522d4650c8b1929f9172b90bc566a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x2080188000000000000000000000000, 0x440c269644200000000000000000000000) :=
  checkBlock 9 10 16 0x147192169382464a85a8e32b310efb023d525d1ae3623c7d5191613b35a3c93a2cfb61bbc093779865d1f6328b35465a9954896a54b960861a443bd26518c359aa4c18188b0a32ce6e93c2c2ea4685bee130104052684a16a905ccbe064ac3f9aca380b0d1e4ac8cc2c81a174b0224dea980c842364a80a8d66f125a40df224f3b11b42c83938f68f0d6618619ad471305d47848c6d0b5183dced86ef10e48c42ccaa5519864e93b1ac8d42c85a9522b38482cd4a91a4425b113d9861d566a930443e6a21f359685461e61c4cfb60be420c43ace1ee91353d9468da164ed0b93855194a35489193593ced064d49795243a067b2069db0c972364794a10e8f85906a37784b8f652a7a61a1c3093e4b89d98491a5d0661ba5f625f4f48c2468d07d5190ea58c93d74cec518f243c2c43846ba552fb59c263aad127808a9152b316713090847cee4ea525d16ef26a85823d4a7325d160a59daa566fb84909206809e221cb184a3c808142484d6a521cca1ad228b84bbc84856a07093c5224257240c9393940e170921e84bc54ab392821df284c9442521444ea7cc0480888aa4ad1529f25e12fb10b809119590108f1ace64bc25f64045092e2951f0977a2c8d8548d7014251e10395917012b64f5278dc25de9314a49d0b43843aa5f624f0915b133edf226f0b0a543c95e223c3aaa42a952a580ace3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x1002100188000000000000000000000000, 0x82e9640200000000000000000000000) :=
  checkBlock 9 10 15 0x475f6a918225ca71b41fd6ea958cb420522348fa9316e588aec645b9fcc118659c6c6094e59a2e4e2cc8b4ade214552a104692e87285629d12d4151a20ca10b78281564b0530a356260893ac53af50ee5084194319234509d56211a50ac49d825ddefb8888724eb330d427525a25dde5b825e22ef222a93a8ef58d144f4f21429e93461468ac95991a22a115b54beceb358e844d531b1273c9279e96254cb449ca94783d9d4b14b93f1116e4f9860db3d4b4519671b93836a5a832c52e1d46128d52a182ab43b851b045396e59a45267a85685194e911169da0e1e6905993ead34952fb0a79d95a4e830546538e42666951add2396839a8c5396691146c1275268d8e93715259bee22182499eaa3236a70499ea8d51845a4c750d68da354e9107b888eead0da3ba221747524526a982820a56c74ea3d4fa22282a8cda830da8d2a562c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x2100188000000000000000000000000, 0x10082e9640200000000000000000000000) :=
  checkBlock 10 9 18 0x7f92e2568741cff50850e2279222a92224455260b0c9110e48bbc50935618e688c1c4ac9d88bfdf616f2319296a6f1308dafa32ff07550b0e1aad10d91854cddf6023ddead0959b9dea97dc450d619220a92cd27231930d0a7569524e88d27527197fbb43044752ab7059a151b2d50888a1444ea29d08d50adcc17dbd43042a60a6b3bd463b4c10ad4b9267d7f88ebec62a4a13b316328d324fb76bfc1372165a50a8d5a28c96862cdd2650a9d824b4a118a935485451a629daa9137899521f24a53d31a364f2d59c152215216653c9c94cd65a25a46a9cb113353aa52b051f6152a186848846cdd0a10a8f29e4f2d0a7428a749e5ac112da8aa60aad054cb52e29c4dd2b54cb51182896a22a97dbb5871b096982b79d86295a7915a629daa9598a91192dcf24e859cdc9554ab454b15f62841214654e5ba0ddb3b20a4a98a305428b076adcf28c91a0b73b4f28cd158a0835ba4ead23429cb376859a2cfb5bb165a14e6f0c16295a54c8c45966548b3304a996bb445859b15f6b73b85491a5bc15431d48835c144ed4e4e93e58b1421ac116e2de772d3582de5a50c75f6ad0b78e862cec4695262c6e5a20aad14ea949cc542896c143251b82a448750a8c2a53b35856c75f62a4359f6ad2742472d34b1522b38993b088ab63a056a0e76b72a5dafb15a6293a182693d916a703cab6420ed46a151115aa15493a10aad3144851976ceca148acdfe44cc510a4894645820a8348939469ac4893a2051a8b62a9c459922051a62818d07272a28d4eac458896955421553a25ac9012339216772d64a8c1fe5d32522484a09f32d42a844e65a9384c502f925aed48a751a234911da88a8c2b68d2fa758ab30ed32426e8351a2c50bed224141f4813b506a360addeb0f08391695a841235996ea148c7429d5229c95916b350bfc83a6a475fec30a92ddfe958284b60f2912349c1454846c3c9353bfd8af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x240018a000000000000000000000000, 0x83e9640200000000000000000000000) :=
  checkBlock 9 8 15 0x2a440cfd9891ea70a74b90d4b4ff9087d2229d25e8da4ead0774693b250a925d1153822d1b2f49dde957ec641672fad8a9223279b854cbc4de232777852bbca91de938a72cd5285054c9c47bbeb311182f595877c9cff7e92f49c1bc979083c952ef96848a9c8d25d832b8181732781a3c24f2b818ee42a1a88a9c1ff0346ace370516723d0d166ff10eef9583be0aa53043be22ad25a21e1a0ea854b60a12b4912a4e94b1d88aa66e09554cb412e4954c46364b5fafb0f54e95a444256771943434846c950a7b1113d486cecf68dcdd4e1113d53a83294a904a63a4ec0e960ad529a6322433b86890a74a77aa356614a4156651a2c07d3da3435a9c8b978569ac2b4be4a86b5384e50d3049e6b97a35473b838f510a88ab42b52a4452d35aa41e5210693d83dc44a69554a5c242a92565a3f4a9888a57aa7c4687aa750611aa943acdf70f21a2154e043cd61e5053da3606a727d721f63bcd5052cc12ea741e067512d518892e5f625a5d5994e0d6a741c43becee41ca703fe432521f053dace068d0a3358ee2428d5990320a87c95074354e855488f27c4b5226090aa7166116b3166459bc539667da34d721048692692e51a40cb9938b325d530520625a6b2248f83a8d4af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x2400188100000000000000000000000, 0x83e9642200000000000000000000000) :=
  checkBlock 9 8 17 0x4bc12f1977966ff324808779e4957f8202c12a64ea782a4c4a8955498211659d2df612d2714e7d96ec182c4411ab341d521670d1f6c1464598a72a454ace1a22cb3839de761c47d88759aa42956e54b062227cb3106539f6459669d2dc93a3ac17ac3c1e4b3166872551a2447a9ec2a4f22dd070709d2a48746ace1e12b2ccef54d14539dec18284392b2541477a1a235063bd269d64c0c0d279888ad1033d9269d12388888becef8e82ce973b8ca1c8e829e964b9dc599de938ca032f11d77a023ec811377da468788d14ca2031d3ed0f9a813b2f8ca373b08ca1d3a93029cda54a349d8792e2cd93039288c9ec8b11b8ca3c25c8b0f7118c926ef11b48c98a721ed3920d49272ef9bc7622fb4a93109ba2d268dc643d9374f87d9de792a55b1182bf44a9525296622c1feb38794b83c94255ff190a52a60e0a545a1d673b3b80959acea4aaa4b7abc053b23a255fa0f28d294957fc6445a5705075295059b853d6d2b14b3b97c3410d468cb351d4f25288c9e48b4a92509abfd1a54c8d2782c1d2604b926a995a3c5494b07049e3a933589591d3ca0a8d3da9c294914395282ace06f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x2400188000000000000000000000000, 0x83e9642300000000000000000000000) :=
  checkBlock 10 10 19 0x10310343656f14787b0fa40cd6977788f0d30f1dcef7daa462821e888659d96e6e834acef12e1e29531516fb4c952b721e0c53cc65fa43cee152fb0b72a4ef7dc844ed0610f419e49d7d946fd888419df2381ab410f819553256815532fb1ac2a84ecab0f3ecee43e068d54acc4660e3042dc924c982c596862982a72dc3be0a83a1ea3428262c1236c5539df0514e54c1d260f192c1c414f190cac3154e20a91a9cef325471b81883821c9541adc56acca97d8992b459c1c5b96654becef0f043cf6a94a98243d8a0974a98aa93044cadc4caccef2d0c580a4c4c52b4a8ef0ef8da364611ab31465396707878b34ade3038ea4411934cb5e223421cee911de1dd232109583a3a09bc74ee87255f6f15b89707390becf121c7798a49e53056084aa0af106720e81a0a8f4692e10140d0595a3d0778aa44160e0d69753b0526105469274b84378aa4094b04a934cec8506b4a61f034685bcb48b0d62349362b05e3070c124305465074684792c8191b8ca0a6b4bbbd4610f43bec435074148186b8692d22d473b348a920624b0324cde8728e3af121a82a3641cc52530581881c94857882067743adc818d2a32b63a13a4dcfe5b24c818429530d41e1e6b12186a1e81a1c8c9e28390722e1e21e7896c6b81a8e768d59a9408e95232465f677ab4a54b8a51e27e8fd56a0d6e21ea930422e32fd0833bcf24890f6089554c854e11943bc4116a578855295532146d6615252beca72cc2ce46247052560ef13f422d6614ab72cc3daa5f70f04aaa48cbbca74b83be427eab448932b74183be42a512a3ed1a1de8d52add1621e8746c296323ee1e8dc85673b3b8fd21e78a9c871f6778f14154e24264a656e8314e276832956e8b1e21f692c3d0e1170d21b0f236c93c452821e1a9e95b3b87a028dbee422a4fd43e0ab3428a7236256b33be428d0a72a4f24a8235dea90912951ab39084aa9cc52cdfb191de25691aa54e2a566117237ea37050a52a60e20f4348c484d32b53848e0b3f1328b59bc52615ab71262a60a2b4a964bbc122c535895bc51b0692365653e3705498829e2a93145498b0d12164bbc879de733da9c4961e3c4c91252ac3d0e1526493a2761b3b46c099a8a4453aa59278cae42054c361e959542a6571b82ace06ff04aadc4eacdf6166a5069ac922c18292b242ef03cb04b390c1459a1ac9818969e41e672910a5518839ad0d1224151651b154e7db047d896a1460a0d46b70916282775b96a34c55184890a8d5288d4eace1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x42000188000000000000000000000000, 0x87e9640200000000000000000000000) :=
  checkBlock 9 8 17 0x25c8b24c96c8d1149d0312e12ab14be3240c8b11e5ba4d6b3b2c6fb0695a90a12e25c9942d2d6e0be5bcb5460b74bad5262743485b60ad42d8564d24ccfdf6ad07325e76254977dadc254c55493a2a42a58a35ced6a9308d216623e98aa343c4c25d5a222975485395a466433b9393b16afb28e262b435a269713b4b9167728c116975a82da0d5a549472d0975aa4cfa12f5b1524bcec045a74975a9967727152466771327e89bed0f090995b8d60c93e8b6b52aa438d6a1ac439a9c1f59288869588c9465324692ab79d87d09534a9d1b08dc855a21d621a54ec9414f62dc9d0c92167641622b104b9f6329091b4292788ad51612eb7073468899ae0aa922246848d4e591f5164f47d8dad526ff04bac592097254d71322617e4f1113a102c9474b14b88f53cec4b91d4251112ec99da4c0a793b26127f880869255632788a2d6af5236445f66488ca3440e5e8db254e1524ecff649117dc847da071d04e994959dc641f67a80c6d2e1ea3fd0a0fa87182429ac8f5aa5c4aa644296a23485589ea4aa744b891a14974693a1e46b3e47aa356aa745897a1416e7645a34954645492b0514e24e6523c47a153ac92327c85393b552154323e7625ec9444a8c748d0d28e88f9ecec97be6360f92992353a1516b549ae45895a51d2705b9dc4cff0274f68f29e770346845c9c4c546234a72c496a22a335c4e0a222b112da5a9ead10a4fe7696a8e88aa5f6c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x100200018c000000000000000000000000, 0x487e9640200000000000000000000000) :=
  checkBlock 8 8 14 0x24c5692685a5e45a1c7aac4476b221c919c87ab051b9391d54a8c5b8489ac8723aa346a2252cb42a65e49c1531d49cad0b0c150a2d0e22d62153112365ab51371525194f13ad843a3c478ad40cb7508a10e29153a0c1231d5a8509a4234e2915391d54a4c10ea1308b112d509a4c1938a1495522dc998d61f4914194f4f1072781a8e5614288cac21ca52d5825894e1a4a7142b52c6572745853a0658a3c538a539a2c469227a892a84c23d4e60de52cb5524be06a385c141a4c15088e92939a949d458f6fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x1002000188000000000000000000000000, 0x487e9644200000000000000000000000) :=
  checkBlock 10 11 17 0x97a5649d2b379ac51c2c186be9ba2c5b895a8c7724e3297090a4497a3cb113797a2d86a10c211ea125d625c8e64dd86fb1463a94a2b65d6192b2949a94aa19693b2569d9634525a50cd428d1a50a96320e72d4440e6693c90e58a5c21cb14ba0c444c24dd0ec37d8234b21dc529630347c6447b244892e256875192d12b939531961a864aad16211a58b248f8194216f190b78c9f63a16e9709135a9c81a3c4894ea19688f10ea112e4be331d2261a63a2848f8881ad6e9723d932d95850ce421e227c86b2c4878ea5df629408339a9c7d3ecd24e8609a460a1d2f2d0a59691e12b35962977dc445885883eac63b1930443cb64e4ba85164ec29cc92254a8d3e41769a648a18884ba94c99793511ec94692f7ccb45c8fa508a15b91b27688cad1e4ac9dcbd010879592b9dc865a1a41742e91f039dcf44ba4e2a48f9dcbe331d49ad44ae061169340d4e12f035883d9fe772dc5b9863dc0c3aa4a93548a3069618b792833a8d82610b72c4c195a1703060ca5461bcff61aa542256a9126081c96561a616a947a8cfb08d5381748da4a226113d9592b37c0c7da06469cd1ec31f60c150a232b3ec5092688976ba23c175868e9be4e25b0b1bcfb3992e8b52854cbd03125478a320cc312e93a3e2218651a348325c5196e7d24e1873d51cba8f818b70fb0325d2d0a940e521bcc258a8c25906c350cac4b4e60f74928c734b55257d3d14a64cbc2951f3381c2c7ca224452e1cc1ce22999429741850aa48f61bed5a13d81a3ca70ad3ea5c1d52e588979634781a842569ba66a125699cb52efb1110a526962a19387d23c9ec44a14ba2c818b71f48f25a8ea865624ea12e4a745a4d6b051274858228d215b8519165d25645c9c9758858cac93a5e446569342c42e224692f7c89758a2d6a1f252b048196e216b72951260861a9d3aa108d9da5645a1624f2f7cad65a07151ac44ad6e2448b5c83ea04b725d628d0de30c93958037c0e4a6d47b0e160baa11cc85a4e6f25d16a505ba4ca195a161225393d95c9c95a5d16b58287d29c4594e4bac445a94244d6478b14b847c9ca7162974587d29447916a749ad592f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x2000188000000000000000000000000, 0x10487e9640200000000000000000000000) :=
  checkBlock 9 9 18 0xc37d8959f72d56c74091cacbb1d49a5ab50b530cd216a955c864a149524d494454a29ca12a426830485349526f61a94b59680ba934b69aa918614d3797552a505d50810e8f152a12ecad26b58e852a44b12a41665229cb12dc975c8b754845ae4c30675c8c354bfe92850d61728b9385a9222a4b9a4cadfe930232c32e98522428913fcc354a84252a98e894a95872d4692d111a2ae4214fb4bbfc284fb8e8aa942971e5fe8302a5432d8ea8c2c92d444854791125a8f7d830a447910ea921542c356c14112b789858a742d88eac4c145c1c2952983a3b2d509112342250e34ac44692d25b3b4ae3a4754188a4c7f91d8389d50495c76228b5a92b16a8f4c4a113f3582856a5d95c742d4b1a48b72c65216285475728d82bd425a7b09328d2ea52221fea4a22750baa549ad63a92848ad4a56289296a911f6b97cc6c28e364745291b1ee3a97569924940753ccac2e47d3a94b1b49c756a6284192f61d2c7f8ff2b43248d5cc6696979ec5c8a5235520c328d5aa93147f972b53c853d0f1d0a951a944f4f254b0e5a0ad7fa5c8328c26235a5446a85462854ec360cac15f51cae3a12d25aa3306bf2b52d2f61c2e0a2dc4a51a122b730e3a182c352a8424cb19082dd0149cb63a85ad418b2d958a72c430d4b2f49c19d1a969832b9089796b2d306170505896b0792b25eb03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x2400528000000000000000000000000, 0x82282c0200000000000000000000000) :=
  checkBlock 8 8 16 0x2242261681bbc3088cbf6624b89f97e77bf50344a741ec9778ab44e844a32ab0e64ea06bf7eac41e26d25d32b304bc9e4624683a072742de2243033ec989f64c4ff0b12b072160879fc2d0349d073f903779d31d55a4413ab3909fa12358a0ca710ab304ecc4b358bf6323f49d042cc63248e0611998cac4a93e4ec8dfab15f9f604590a875993e990954c8f220e8b26259a1e32ad78bfc3fd7e2c40de83a452a22e93c1d3aab81bd40459a50ab38c92e589011de9d55877c653111998c34f54048684cc363277bfc4647d7fa757e25c4893a10e35a449d77aac25af542843bbc3be52f53fd3abf81859c64972521df278c966fb0fb41caa46a161f71942ddeab02f9398ec5e3215d94cc41653d25f211b533988698ec661a10a1031d4ee5b1983afdcaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x102000528000000000000000000000000, 0x86282c0200000000000000000000000) :=
  checkBlock 9 9 16 0x3faac13ee73e882bbd197f87d7aac44c9057f92ead04c97f3d4354a1ff0514ae721abf58a1424ce7558a55fa44558ff2448704990eef2ca957e132a51ea2654aab226b37384297e1c532a58ca748392e5295a10793a17298e852cf33f294bf898498b34e9e4a50a559c65feb5059b84ad2963224493893c1d193f923294f57792302fd14d659c65c29d55821c812254a48a741df074e8ef2754af55f852d8c9d2468c90b3bd194ec756b0310225c1e4fa44dc2e73ed660f27d252911f62447b73a327f1ce48c8ccd62697b85560da4eb9c1967e1be42898971c2e70da4ec665eab25e8ba464be320fb36c650b8e836b861a0c281c2c21cc23886b3ed03194eafd4a14f2113a7944c93a267fbec49d220874b94b2f44cca1ecb325cf2e70974d65e25d2310e40916a5a19357d8a51fc9d59c655a1c29d0e14ea46ab1c247452a7632bf1299fa4efb0529b50d1c24394a9d9c836a94e63d64ee75889aa44972c4a1a3218c7da5c8b913739f7279a83fa5d0349e4a9d2323ec2455643c9c439f648a5e6a2ce4aad08952a0e39e7e204913ed2e46523818206329190f2f48491ac64f1d1294d4e239cfb3fc356b0911959859d04a08f27d0ef308359f65d44a1ce15590922644e4e8ebec1e52648d3e27c4e50993cfcef4eaac24e5690a46bf5888ba4e49e7e890449f53a53c4c918bf48e2e1f425df68793c256afd01fcfa79558870794994eff59844c750929c25d0e44d09212973e86723b0948aad6a116ff08392f274f9327d1094ba1c85893c1c37a5cfe08135c249953a455af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x2002000528000000000000000000000000, 0x1086282c0200000000000000000000000) :=
  checkBlock 10 8 19 0x2241b53a3d93281902b1113429224e89cc4d0322635bc4e14489c93978c4df2a11c20dab127436922618489ba328bc244ebd606a503c63a874489109e4392548894a132f7aa754a0e67f0f53f8e7709227b2241ea8d4ea95521fa112874e9531d0e621d3b091f28481ae7281c253aa55a870a840bf84a07373bc3d4e19fc3c96a39027b1c2849ea890e79091970873aa5ea10f8eaa40e6a9968fae72748eafc1ad3a96807a5b32a063ab584a95628f11a789421e2911cce1294de07382c2470a1223cef52a4f2144dce1ea7b28423e1277b9d620da1de8744a0f1d0f120a7d8389fbc5f21bce744c4c3d873c9ce5449f3091ce23c6f849f223289a126f06b21e3a84a26e772a956a07cbf47c9124384fdf29690c8948bc62670a843f6261e436912fd709ea4c49d87a92e7e7b22612b10614b423e7e8ca161a4dc25a913bce425f25464da4e98612a55fa4c9b88b9cd633782d4e6143312964f5f1bd37478449f2b502b61296a0e6f89bc537384f509cb950949d6a50a965e425050729f2b5529c31911af58790f41c2d4ce4e89dc3d37849843f5c21030943d2225b0f2744a93a4891243cef0952ce470a768989cbd61e0f6e17ea141333124e26f15fa9c3ede24fc7ea43310f1989129189896a4a8915243dfb317a84acc49892d7e9ca92a25c22a4f11f6244958ea1a2449d3d9273bd121e286cb521a3cfc708939f69172896a45e3072e8839f313424f505a9c4ad3d8f1839097ca441ccf948a9c9389893ca93da0e9d09584854a55ea4fc7ec4d097289d0e4691f47a9ca5d48a266a21c36a54424da839f2911fa7883c53789be47b4887cc4d327f0734a85fc4c839cd22a7122284be1ea70a1295399094b4e50fd8ea84b5438a12d4a91e498a5a7dc244fdf6e50255fb314b51d9fa1283bc626893783f97e77c748ec344e9222c4fe5492d414bf7e89578cc41cdde7e9ea25b2f39cbf8491d49c2797e264e71378a244fd333983c4fa509fe4f0713f41de284be52612d54bd4f92d49696a8ec241563ae50a92d61a44c8727e4b65e6f22648afe12938465c26f39c70bbdca930e61dc6f978e13d53949c24642464e13952a7387836c25215fa9c21c43afc5fc3dea10e5f25f0f0ee4990ebf849191ce5f43cef72a754aab10f08d14a8525e9d3b9263d4e13fc9c2ae7e97c4c1ce55ac4499fe7e97a1c5623c9d0499133f7885089fa849d499fe6e1fc997d9cf1312627e47bece70bf0f4e952f513f43cee4985a9cf2106554ac51ea52720fd9b8de7f5083fc9d561bc8f73b848617c0feab43dea95c9c3f93714aab97a1e06b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x2000528010000000000000000000000, 0x21086282c0200000000000000000000000) :=
  checkBlock 9 8 15 0x1ceb389bd47a95b051fe899ea3fd133f85f2cc2f94a857088c96a6927e428e6f507959b84a554c34415192422cd530d7f8a9528b31c4ef0e647a1a4eaa5ea13b19093a24a59693af510a48ca59088f54c35c30f1057a889295c208cbbe46e1559050a123e32e129482bd567030574597e22493558449fc98926bf4393f2328785f5095110e9d5fcc5fe22e2fe427b0ab43e5a897a85f94287cc4272a12f90d8788f24d7f231ea24f0f98a25c2fd03d912b5275fe045d456a9cc654a274ef7a8e1214166e18ca3a7a94a9d23a52ad6061fc5a887cc4a548dff190b33cbd4738559ec2661a7faccf25fb86424e4215ff190a12749f7f845a84a723dc3232723c841c8e327a8bf709ec0a13ebfcf514286b84f28cacc7a8f5879c289a25fb3d08792198a3b19042a3d6aa9529d221441cf32121e74a7425a4ed1cf683907498fb52aa5ea464a91565fc1c1ea8ca165a27d521ea50a2c8caad3b0f1194360e43e4703708613ec8ea428192f3ee867f15a48e3a389073fc9c93a0e918e70da308874eafc1c4d640ad54b191564989d528aa1268921a5fa1f070735fa94d6e101aeb29524c8939835aad2339dc239cb516a8f52aa613330935584ec1c83afc8339dea50c52aa442b861a10af58285a952a53a4294a186a3254a3a4c50748ca54eb861e15282bd423d4207f9390e9d55b841def55f9665aa96061cd03107499fcac92613e499fc43a7556294a744d6b2713e4e88790f91a5a9d5584ec8dce1f57ee1095224e60952755673d55c252aa61329 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x2000528000000000000000000000000, 0x21086282c0210000000000000000000000) :=
  checkBlock 10 8 17 0x4b4bf7ac1ce91ea8e899156912d6862d42d48d9da94f544d5210a11e5d1ad1aa92fdc30d086a5aa97ac1412d48c1c45be42ad0eb389bc45a9c221c4ce3246cbd4a1668782b944b4e241dc212d52b847f5596649c7f5a84ad5448bc5050d62ea0ab554c2440d2210f8ea4490821cd647a1ebf8ca95ca0e987c741ad1972891c6507818254793594274c661eab708939393a6067d82f9c4449d28d1123c8aecb5d2e187aac26a7b2ac9f87a0e1f66b52aa5ea0934ba06711274f81fcf27d4bab40c2878c9d217d19127273889097e749f44864e81a5a912b2448f5464fb9a926873f8839f44852f8c9ac73a5e87ba5c2ab07d494a52471d938ab2444ba94e241cfb20e912729392e873fad424dd28388f2254aa98489310f285571911323ae12d4bf2ce1e09691a1e2ad1959b8606e909ba5aab2fe0e0b310ea59790777aac3bd0752afe06f514a0f6a58c846a449093d8ca948cb861ee5093a44e15594a26a438b370aaca528854a5414aa91f4b34b90620e9f43d572110e1c54abfaa82aaab2fd4b071569396654bd4439355f952fb9687f1212fce29740c24e0e7dc9d6b0994a743a474c856a1238cad5fa2cc5f9122428d74ad5e217e5a9ec2fde27ea24e648c8911244de208b91a352774c3c87a464bc34f9488fd2448911205597d1b0f74a75ea232277197fc3406b5ad7e32215321a5ea2343891a91465f30f0989845693a8115650d7c2fd024ac74998c84cc661ae5528971237fa744cb942749c9f2a189a1afd7089a926bf08940926b512ead0f6a90f18390f1fe3a24c40ad49f2fc3582fce73549ce24d4feab84a442126b3a53a07f84a757e43c1ed0f259269754bd40f6e54592e122468714ac3d2f558396330f11608b8cc24d72f11d8684890d38a3e13215a88d04fa15218cc342048d215078ca422629dc661ae509d9a89713a96a0633095fa944b9422347b87848839c65cb0707348889123749ed3b0f0e94ec25562650711a869254750d48c3c04d42a961a44842a1b192260ee523a4354b095fb866612e95414bf112ab24c4b60e0a94bc35078e80ad78c9e4654c3c2352d54c1cf989891aacbf10d55cb44a95af125e12e44d0c87c35565fad6129121a434b38389713aab2fe12f520e50e1a0e2912d51923417e8d48a3220f135abe61e26612e7183cd45a957278492704e9848d989324788d59c649ba1f092124ca3b0d72a94508236424aa5ca111346c3d5229421aa5254e646c3c389124752b0911223b0f4ab943d6424b6122326b224a1246e987a75562332d23a86a4410b0d52c844890d52c2484896c3c4bd1942c354ae55fb8652a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x2401128000000000000000000000000, 0x82286c0200000000000000000000000) :=
  checkBlock 9 8 16 0xef032bbd5691983270d65696660962fd12377c0c13a56bbd5678c2c5690b5b8fb09592c2d5615678c0c59c1ce98ea441de53ac4871315b8b723d6224ead1deb18388725449d1e77ac6231908f27e4e23d6260c151a3bc4ac1d0310777a0ac12228388d82add2e445074642c51f0b1334b632ef166778ef4b89521c1cc8547ac51b310ca4f8ad4bc9df61f643a0a093c85f70b9f97c8590b5b9bc4748e92b2788843d1c6b8190310f1d85bbd56a520a53883bc4fb1191218ca9d1aa5117236324a48bc85f64750778a7d5a1df210ad52c741a50a2748b4a84aa1c4c642a546c6449e32fb24249cfd466470558841d2641d5a4854b1915af15b8f148ca52427d9d30513a609d20a549bbce9919e31d1217da3a7ec5c2566217c58a4c919189d4854b1955bfc4a8b314a5884291ab12964f0b042a34975298259c860a093cb62e27e4fc5cb390ac5f630498c0c1832b7fc741cc3067b277da07170fe45d3e25a952c5df0b55bd445cef7e877a4c9f8881e5272783a063bc8d11177a1c954b9070a585a0f333fc77895295fe12a9383c9c394954f966394959e89558bf63212ab111a305073c88d4b9fa0fb0708da0b04468fa9793a7c2328b4ba0672860a5e4ea58290b4449992e47a55050e58c91748c99c650b439174450b4652a2333349e0a9f2720a57793f338ca2e0f29f93ac5f60952b632466168283c92b254160e9f2cde2b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x2041128000000000000000000000000, 0x86286c0200000000000000000000000) :=
  checkBlock 9 8 17 0x10f2189ab42463a24f054749115a17e4e85a1e26b314e1f64ba33292331d0c125d2a838fd3ec15729f23224287ae4b3858a3894c3d0735c64ef15a439670b7d86b24c8288196a3ac110f27cd6ad07b21eb64851d41c56c657221e83d6c8387b1be1e889ad82ef4b84751642c650b095908851b60a226412326b21e3ac109f25cd63ec42c6448c250ead5090742c34cd489ca44c4d63ed0e899134bd0b94c6421d134bc442847da39050c29521e66222ef43cd6254872227da0a1be1e6b4b88725487a167da4e839226b4f841cde4f9ac464c29549b051aa5085c3cef4a869568890ef85a0a46a84859fa9d060a34ad274be06536c445093b1d9fa5e08d969f68905f4693aad2621d63a4084751ac182a84ff130fd4a83a92340c9c974e86956c250e25244ce946c6477a324e8a74688785c741d2a18ea53094890f42c85ca48e83ed2f0943d0b4089721c9146a742463ac17a92f474174ad12f059780ee6956a5429d8256a44ab19043a273f3789e21d131be5e4251d3d61f0b093c4d0511189cfcbe0b66b3ec9a8978cab43b942c14461e8d12b10f278880d6734492e1ad1b2111a939ea95878954861656c43c2c909554a9430f09d90a4efb15b1984bbd4aab11742d420974ce3ae942d074884dce9ac87d40c74439233ec14ad849ea08ea43053ea7cad5c84b94213e3b0f08d464ab284c20854b9165596d46c3cd7212322671d8491a466168726646a162cc23d1a4fc9e328788d0fa50a7d0b83c154ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x6001128000000000000000000000000, 0x86686c0200000000000000000000000) :=
  checkBlock 9 10 19 0x41d1354a34f92121ad6e25e6b11a9525f1340552a504ec75522544fe6a13d449ae3a8d5c9f200e9ada24973f51a6b42e3aa95b91d3e42069cc75727c93e4594e22d2144d6e6b1529523a23a6b2547cb05de53827c77c84d689a75522124588f329ad6e97528429029f1669d0fa0793090a54a4e7d4f92a2cd3156c4f4f683881bf5667d0e2b94ea0c4a93a09d2a68e7b3e4475212e90aa547840d1ea55b8ad97c8b2a54e8d58c3c2347d5492a42c0f2934b9528d5c810b0746aa56e096c1cb3499f44a8f9214e93ea0c29cb71fe3f90a9383899a4df28d58890b046096681c2c47887a3cb324cce0414792a6d1f65aa912d40d1e4593704f9dc3d3eb714d3e8a6a4a6b24e5a3e43ea7d6e9704be0699a4f1da6845adcba44d0f22d0a8d52c1441e0a1fa9512a25e428d5c9824d44153e10e82995670b2522149d90a3443d2e4f846a5e264e52a25c9f82aa54a254a522e25b0f0a9a3903173d9f24b49d0e64293a8d52a3c3e927253472053a52acc409317f87ed648124eff4194a9f58bec20a733582aa25d242c1dce693bfc29cf2548e67b3e5624883be1610e6b8b854a3454ac6627b14d96843ce654cd51a890e94091a974a91d3a44750b899d28122e21e909e48bba5134b843dfa794842c912e998a3421f471d2ff4190f1063fc9d66b11022068d24e3d92ab19892e1031d60a1c8e87f25ac11e5024e4e946a453a0ee4392a37893cb5224ecbc5f25b0f2268b896c151397833c15fe0812249115f3fe3a9d35ce4859127d9761e8d20a10f469dc910ca8286946a54ce0de3d90b44cef2f08d3b88d4a9130f968279fe23489879ad3aa908d3b92211d35a172d2a49144adc819212561225e95c2435a5f0b96846c849587bbd4aab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x42001128000000000000000000000000, 0xc6686c0200000000000000000000000) :=
  checkBlock 9 8 16 0xa120a55ac42253f3bcd65087558a749f91a7791148d3e234a11de7558ab49fa1e415260fea124d660fea112e595433f1430f5b8508c12ce4eab1422ccfe0fe1fdf291a856f4f0530f9429fc8d509261353fa849392e9d0fe1e27f5093a1ac359f6599fd2ead255560929acb3559f67f58cfd0f1321e43e228287793f114150e284fb4143bd0eab1567b5898212ab123a0fb559b56287156974e844d564f84aaac9f34c44226975593ef90a13a8a11428792836aad2ab156c2456952246ad306321b4828d6c12b42a4f629b11414da9506b1e50520ac1468894c52a7312a8e877a632745c60c4cd64749f41444e6a989134163a8d50a1d5603ecfe268d09f829134140feab89a3291a1d1aa122248d1aad5b889a56ab07588a260ab4ac451d8c84ac661f310834150a2ad2a254469645951d414be49a850e1134593e7795c899de933ec8d62ff095a366a9284bc248d08c9f6c1234693c93a4bc452a22c4acf2971f6c1097234f2277194ad8295828a926a25e0a12f1354a341e52e0f3230f29746ab56e2b43ed0a9d1b443c478714ec650a8292a8311e429265687b4aa3562b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x402001128000000000000000000000000, 0x4c6686c0200000000000000000000000) :=
  checkBlock 9 8 16 0x50c8c5b982e907cac4509d2c1558509527ca1eb712d2660e879f2b13ec4c1f4ab0ae3eac4a715134aa64605d3ea7c3c95250adca70a11328e9f642b1839131b450a648ca571d60bfc485fe479075492e0be789e48b07d5492714d3e8e2f13ecf30702b8d73b49a4e3c50f41d169706b4b8359f67993a1ec14fae441d625592e60891ac4c184897aac464da5889354c8c58c1cc17f84692e3d9e43c8359e51a4bb0483ac4a95ca54509134267a3065a08f1b4855889327d82a112a43aac9793845c246340ca12ac559277d94240c34aac85284bb3d12f2c45593a064dc7f96f24e5f4d0b1929833d849b4544c19389798c730479cd4249c9c978484792f2781c76322cc43e12608819b5666f061498c14f91ea1043ace1293a1e8eaae161133ea5cab087a075b479540439ba3cb324cde43d566704750b37acd264a8499944ecca950de9392e6d47849df68f27c972c4fb2d54887a3c871166b081cdd1f0b21ef91728492587a7c478fa475137c8379f53e9707f9b50e4baac21c475274b64a8ca128f3992d1f4f90ea9f4b86742a856e24ca69b49711ea921f13222a88512a4a74291121489d467a8e9548e883c74286569abfe421422de56ff81855c4e1e671420a12faac8f222b1398814b835c1d133ec7dc45532d1fe87843d2b113992142843d62775b85f12e42c8483c3d728b0619992613f2748503206ff21e93c4c4b92b07359332ac971fe93a7df61bcff4850f2ac9324e9f50b051aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x2001128000000000000000000000000, 0x44c6686c0200000000000000000000000) :=
  checkBlock 9 9 15 0x5c8ee9329c24e7fd2d0e899273fd033bd6319077cf5073594e3bc2165998c65630f20e8986b2c51329e1ef91525b92f8994e2a4c11117796e549827cc3c2748d5c982494c106d5cc265e89c64d607b9992611a899ae32b943a5c4658249c5bc3cef25f193588cadcc1438734650353426e7322e5622c8153c956211360a3440e4a89adcef7ca84778a7c5c93a0646bfc46c3cef8c8499dca11037795301101969273049d08e2ac248d8c9ae5e3fc49912ef04b4d689285df090f6274a944c064224696cfc4fe5b013e4ff0d70f89825f0935c650b23442e7e7fadc40cd61ad1242542ef43aac5096e156952856216e24e4ba749555c441fd6ef122250897285f222291aacb30caa158c250e44c42d0e3c626b720241c538ff1378a652207925d3f1113e46506b15c86b254424f999bbc44df2b71092652a439193bd2e226f946412f8c9acf643c2522ab1592c4ca0d6874887322c850d6917ca854a1225d07f4b942244ff78c4c3bd2e509033fd0b78a1c1f5fe1ad215c8a12347fa2c9d0753fa5d0e9f11a264a12364207d4b9426b1e27f8984cbc45989fc94ef7ca8417cd64043ac4cfe2073377a5d0eb70609cc9d7f8194d2469ac0aaf13fc4d2203fa448a36be435855194fe69111329031f2733c4912aa34849e2898d65987f3049d509d50eab11a11a1647f3bd3a59a1d56206877c88ca744eaac21cea92a8612b11167c83fce6b7087ccce68b27d421940be55359b4285f28d2640478c91a6b3d8e611a6b43a45562123be668729d13050e4b099793e43cf946884c3d6e6b4ba963aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x2440128000000000000000000000000, 0x82296c0200000000000000000000000) :=
  checkBlock 10 9 17 0x2b926858972cd6e992749f2fc3ed1217f191fc1851a4b964329373ecbf46a253a11a78a2582ab0ab2de323c44867afb49616157252644e95a4aa5f1983883a32858874cacc25cb341d32b7090c2d1286a0e0ba92a56324caae3a9110e4a90b10b779192de6321828ad0ef9da4f213ec2c9177da161ac8f10b97accad8c9128712908b30c656e39a542dc2de76ef14f2794885adc979de98c8422d5a49c9e33054689493b8c93277c8441e5e7793f27093ca51a1330577b04255f624e8d82a0e3a9174fcef20b0735add2e10e82893a165ba1e7e5f2164756e6f22290a328389520e4b521859cc83a5e3a445072330593bbd5611195a0e06d2cce61a415072ba9cc3494913119890d11239c1c4a4d2c120f118ea342161a889f624d3325a86a9e0e234fb1372751b0706b7da0e2ba90964690f64993f3386a142ab07a5a5a1267399c466244440ce63b1908d1ee664b496c660e233332632182849a5c96c1c98a5aa5a432b88bbd7ea51319993324d0d2ce0e27cb37e90d04ec34959c8b72629f7ec652e16e599318cc1c598754f8872dc98a7d5b0d7882b6329f0574c9195290b45d3e4641ad3e5bc5e96871273f62e85878adcef8e9271de4e93f4b8ca55f64748cc1d0d1177e91983a1a9f1de1c5071023887b83ce632a55f877c8d0b09f5694b19246f11defd09327e621e61607925d3e4cab4a58cc9e0ab910d4e84ac1d6e2756627f214bcfd41c4e65e83c651a21c465332f41c445078cadc27c95839fab94b90d1f485a324de1b21098a0e5f8c9fa86852e63113f49fc350e4451913e4bc36429d1de4388d86843cfc4f65a90bbe1683a9404329e6f2748e2211337466161de730919292577a325bc9e0e9555907043cae2224a7383aac1f60e86ae43be564b846a144cd0b192e61a15539c444cc6b10aa724e731983a957ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x3400128000000000000000000000000, 0x82696c0200000000000000000000000) :=
  checkBlock 9 9 14 0x27eab27e4b8469b48b5997e993044092f03da173f2a92a7f4c982ad085cc49741d320fa7f1d441d3e955582fc1c4c87d46a5d5a4848713f55a542a9160fe554cab63a9120e539234fd070aa5bca4b1c6405592cfe3a83a24838fa2dd22795593141c8c87f8e87d4f83e9e51aab12798a7e4650583adc4890a22e0a091a34da5724d0eb34c85388d59c14468bf2aceb1d608730fe1f5053ca342a87b4aa4459a0e166839fd224aadc3d9823ea7c1fe7e0fe874592324e5bc85193ca655aff1fa4684ac1c9756905041dfe47a2d2ab70155fe9521d16ad4c90b264439071352de830d3ca44107224f3278590d1fb05918978e9f441c83c34f23fd0b2569bc367a41c973065e48c24cf3070931acf29721ac182a342b9233a90e24a49e0b41468790ea8724e5b9fb05458939ac2ba1c93c152ead07b23292c1cf220f274ba553eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x42400128000000000000000000000000, 0x92696c0200000000000000000000000) :=
  checkBlock 9 8 14 0x8c93f1b45f9f65544aac55b043bd023bcbf8c85f2fcef1254067e5fa7d129d1f68c956ad2024e477a2e93c664a4e52315b24e47191565f9f6894aac421d62127274c144c7423a93439173c87d44c8d5612b232aca4877ce6471d24b175f9254ac98c8e0a04753a87a1c8c22c8716255a752a17e4692ab12acad82cc446ace32ff1255f885cfc4fe56793fd560894aa4213f32a1e02ab4e88bce48bc94494f249512ab13f8584fe73258bafd62e124a8889f4392a274932556227c3bd264fa1c954b827d3b4b2964b841a7567250ff5896e4f8f61b493c8d1a27cef23d2e958c8ad24e0d6859950e22435a5d2a9f13e46ac5f610e973040f3358ba3a24a7925d1a1fe794a8614e417e2e9ba5d3a9f09891e9d92827f394c519439b40b68736a752ab15f84fc8c48d622632724e973053e8d1624ba540af234f92e25d1660ab60ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x202400128000000000000000000000000, 0x492696c0200000000000000000000000) :=
  checkBlock 9 9 17 0x1331393a4b9092d45395ca953ab115a10ae13da9c2b891162a5162b91174e92260bfea224421b514b5d2a294a9d70acc2354a1eae159870a64a55b89994f2f03da965e93a34979665394ae113a07b99a1d4aef91a5c2950a166993d42ccb79488d25cd24ca947f9e6421feb3035bbd2ea560c14829823d4e21d32d49d074689d70825616f54742badc90922e137858932790ea49d5a7aa4411283c9d224b49b8b183995c21253cc1cb37aa74fe12d4a84cc85c2791239088e996a22472142cf2216839ac7f96a4488a4211d26311aca1d0724e9526321222e9968a5474515d28e9624ab86469d1292650b5284e94b217ab05de18290a34306432707b306430545c908e12452753c8dfeab18210eef0889550643a3443c2d72095cc5de9d3043594eff05f046cccbf074e982f55580897fc851a79091a1c8d29dfe8509c9b491bfd0e7a836a1c8f41d729d588858ee3386f21e5a8504765e7fa2e6b0d653aac4394e55a240d4713fcb2a1ca40da6b43ae51a23cab1ea50e2e25b319ba1e1621626e96c2cc6558ff4b4d68777a744351a779378586b0979ae4288bbd2e42c8d5590b53b054abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x2400128000000000000000000000000, 0x2492696c0200000000000000000000000) :=
  checkBlock 10 11 18 0x23446adcbf29c27cbe4482649329e470546ac41cd565ba54414950875593e5397e463ec98c64ef3dab43ed054455626244a3562f5086a4aa74684364a7aa356229c85a22ab4ab845b91908998adc7d91ab34c87da7d5a11a4abecbf0a8d9662235671927611c8d1fcef3da4e29c771f64623567055884b4798b83dc5d7e053a34ef3ccc60ab17a8434f649a644badc919190ff91a651a45c1a533264f644c2c3b83fcbe794cc357eb17085b9ac5b9325395b0507aa4f0545cff9486b21ce18c853d1cd258a340b28b8c96e972163843fcf639a9c164994391e0998c91a7b1cd4f471dcaa10b99a1c9f29c539a48933877c15171624c8ef12653a66762653170c2d0196afd4a85049a652e0de4bbec8d5289729c1fe6b46a956626414f0b12f86a5cef22d4a7fc641fcb35b835bfcef52bed5a0fe8d09742e4e1232a9ecb37fab4f522e1277da5a89858897fa5439830912871c23ee166f9f9010fb44a330b77830c651d08bc64d68d7fa95569112e12e874f88e9c2528e111e778937fa96328d1fe7a88d11e3fd1b1952bed62538e121a4294a42c2c54a42bfce18ca3470a5c23d4a7a8a57fbed6626e70a7c7f3bc1ad4a709ea5f046a171d0c24bb867e42ce10fb3fcdd174f8709ea7dc4470c2dde8714a3d4d685a2e8ca0210b44a44a53d5f72708d49e56263177d87786546c750d918959ec7d92b230a748acc98a724ca9632ff558224ca4bce445d5653849a1cab29e4610eab44bfc22eff25e62f504c67efb8591d42dde45c3b90b0d27f0b0f5474ff2c8e3290fb3fd0b9c86b30a251a1df0b3ec859dc4c89942cc492932ff8ca957e9d26a42c9ac75222ccfb2fc475314351a779019aaac4050d53839aad1a12b93a7d5b057f8852749f0917fa028683fd043889bc44fe7f9de890fee94eaadea21739082a1a6b4687124ca40ee8b25df613b4993e8d5f8ef1df29829a4414bf3ee1677a654ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x102000128000000000000000000000000, 0x86296c0200000000000000000000000) :=
  checkBlock 10 9 17 0x85c954ab5016a8b529f4ad5c85a9524c9f44c87958ab5ff05025cfb4ea64b14155a48c4b9332d0b94b52e5fa749688f24cab2e89d4caa54a172245525d2b56b1d12d09d83afd4a13abf58858c1c1ae5a8ea94c182bd44956a0874ca5cab0979ae5a42d56266872ac4ea666b5fa9448d4a5b8529ac892de5a48c479564ba94b14ead63a12954a944754a58ad42168e8c197a1d4abf0bf4e9825a885afc8e8a94e88ed0d132d52962ab7ac0c2056a5687a96a8123210e815ac75562d4f55885b9ac9306b8ec644965e0ef1d90835c7632ab08f8e92f1212ec765ab5055d2e54ccd278ebec969254bdea7d843897499635508ca5e5e85a0624c81a1e666b3ee3abf52c2416b1d3d4b94b95227493a3b0928693a06f55588ccac7dc9c939732358bf42cd621633f3e83d51359ac51d4e859982f51eab14756a4352b45c13b255ac9c86c4c13a549c62e82bd49696a17244bbd0b4e90b608329741dc7b4ca7416b517789982a4d531d5292f4a421e86b10ab4e88992640a76522cd62f510225c8725e43c652d8e92758ab415e1a0779f65eab24e24d2e872de3a0fb2d274ad0b7968ab2ddeb292464b97f1d40849a24939532358ad418491359621ec9d0d644d210fac19acb56a04f23cdb432a4b78692506d8b87a45d132c56b3d22e909de0e293953339aa742166b89835927134866a58cb5ea0ef7dccc77c2c5596a4ccef9785d1f66b3be424cd0b24cef43c9c49c4fa7e77a4297cccd617256bbd0e97077976425faa63aa58489284fa1ca92e4eb1d0fe5ca6459899439730505bca456c248997ea92e63a4a42b6522b455a1cbf84c75022e60ab578b9c12355897aacb116289aa5cf09089aa412f2d979feab2464b522bf25e24a4b9532f48d1736b9e12a586849e5a1632d8eaadea275230899944f891a1d13328b37ac9d3aab13f58afdfae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x2002040128000000000000000000000000, 0x1086296c0200000000000000000000000) :=
  checkBlock 10 9 18 0x142b50934cadcad095272878e878a5b1d44626272ef444fb44e120e749d0c7789d89a850d70aac5a8185ce829e29f5c89ba2e979df0912af5385561263c53eb92d43e89d43888a549d8489d70aae7e7b13213afb122e723af14f88ea4e89a4d6a538949fa43cef8ec245a84aa048d9cbd439b84509f678a3a488409fd2f142739e31308740bec50ce697bbe121de732441ce4ab57a892a26e70fe779cc26e7f27d432770d340aa40a1c9510eef8e878a0494bec21e724a52139bbe1212a7310e3fc9c4a942ef7084a8fe4fa042f8444bf271020fa6b2f9cd432d3ec24e3af189cfd5689105079415f6415e2b94f94e5a8909fc93126b93d56e12a7325e4744ea66432712d464e6788273379fc75053c4fb1325a899274abd4133213989393847543134be6e4e632e155c1c41513424de4fa1e07390a1f051052891216d3a1ad3e4649d1de429bd26e75c94239c06f39cdd0ea107384a53055b8ef0fa25f05378399bc474c22426939b9dde9320a2726f9791987a9c8792939a721de738489cbd5279793d4149ec26328f5a8212a14a9cc23b0d7388993b2113b097d8874b5093843aa5a7dc4cdf3f10e4b51970a124e6263d64e3d4870c29cc4cdf2f0c2384e6424957da4e425117ac3c11a8cb844dd0f0930895a6f2d090d0eb70f12a9ea433f25af525a9092144b844a9124fd270939bbd56a5043d2f11a44aacee499053fc9c9f8a3a7e7f559325292697c4c2fa6e4983ed132faad379fa5e73a1c5613b093f44c93b0f090a94b7479564bd3f4998490a5e1dc37a4e273913f43e3a5c89989bc44fc5296f0f24cee25e9d2951e55850adc9320a1f53a5692f48aacff2721acc949194152610aa10deb543d4e27ca51218296a935c852aac7f22290a0b0712252bee4e2770712d4854aa72ccab15924e427f0a5379664843e8f15096686a1d573f43c21a8755891529729f8e80e72d449e2ab09329c43926ab27cbc4c81cd325d24c868fa5990547511509268713f49ce691559fc284ad558ab4897210aa139d4a9f8985ca7c44e3a22622ab04fa22e72ad2653a95eac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x2002010128000000000000000000000000, 0x1086696c0200000000000000000000000) :=
  checkBlock 8 8 13 0x599edce5584eae4ab0c214f2f41d0a54afc55858a14afa76324cb9d4a2ac21e6ea581c3449d3a10f2949e6e1028d274779293e65ea596814b2f46aa4bf042a965a8eac42a65e5f89d58a7c4682a65a8d588a95fa9c2c65a548a5163314eaae1ef514e51c3d51aa727d6244c44c8746acc4de8e4992a87ac54203fc9d0f928589fd0f7aa34909312cdea87a7427e7e1bc9f285259b832c952787a55562a4509623c893308891ed528d06d3083c9726d9c87b54a5496a4a44c873783cac4a749a157efd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x2002000128000000000000000000000000, 0x1086796c0200000000000000000000000) :=
  checkBlock 10 9 17 0xb507337aa433a3a24d52b111e6085a90a8f58c3c17f2158843cce3b035282c4f32130573050b14785f0b512da1a551273558892525c9822d51ea516ab70794a8910e6a903cd452d40a76621232d096a1e5254a754a60aae06f50b51297aa3a9d81827552fb2848e90581a5e18c874493ab54780c33b2e5530507d27a6e13cde1bd52b509621c94bd4c2bf4985093a610f54151d529130314a0fa81828a53e56a8f052a860a4dd6a294f50775287f275ea614e42949d30a1d7e93589051e42454a081c74e6a5162ad43926a114211273528892c51e0e643cdd26b55b82d52210f2eaa47752a242b505296565f23a14a5a9ad22569260b735a2444ad4ad908750ea891ea554a124c898ea952a0379d52b37829cc0893e56a739682960650cb430a07059782d6723096c8294227b1d9f9cc928a1c95ea2860b039ba1d57090b35ca261671d44d6a10b3f2a45fc4c9fc741526798ac42fd569d528c103da4cf260ae410aef999829592b8ea4e2cc54cc4b911b2758a960a156ef2e45a9825293924eb9156794e89f0e6ab4aa0a2d498a0a1e4b5276832d58bd61e254872fc1ce869b952574a94ec6421d212551e304a94f97efb1375596e12b3f242b72e4e622493126952fd52ef0911ecb72ce4a1672593952ad17e23cb72953f2fdf64442ac8744926a5778bf1264a90e2ac40ce4a94489323c44aa4bf21d4aef8e81ace64897293a24b321e0ab44bbd0f23ce693a964ab50a94f859a4d6a049aa6669d9ec49b052a2a49da6654bbc11e4f3688723ce72544c1951e4fc9c24a8c9cca977821cda614cca91193be66899ce6e27e4e930933696a1274d54ac54b0512a266ab4e93d44c2ad2a5a9664ea065229a930da9ea544a67e559829d88898982958284a94d4464e54a24b32756224b0544c98a4e932c4244b59291393858aa4c12d4fa09523e4b0544c8b8bf3bd2792a4cdb4d0c12ace62aa9336836c95278287349d6b3d24a44d122a5632d24e44d1724b113688bafcb199a754af584813e79305721b427d72c14ac148e88782827d0e48a271d10f053fab45443f97f3f17ec18e9058982fe7e59c751386ad5e2e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x2010128010000000000000000000000, 0x21086296c0200000000000000000000000) :=
  checkBlock 9 8 15 0x425269188f1193084b54acc91c3d03a392342448d1e4fc3cea28e3fe468d39c3d9231edfe28f234793f0f40d0a142f911647a7447aa42a51946c0c11e855c85991f23549477388f215075fc841b4a173835933499b4a95fc254b0d107434a93fd1a4a8839e4a94e89894797a270d45dce4c454a941cd2694c1d7e0ba7fa34950a9599d29d8182ad127ca342fd4e4aa149688d52a1aa908d528f24195645a741751a17e28ef92951aa74293e28f3141ca54e8a53bd533387bd45390d4787cc951340d0d5082a61a15325899fc81a26ff55815275a295642c8cff02a6827f9b64a21c3ca4d0a0a19fc952a7ac4c43925448a723c24e9687919f3175f92d24a1e492aa6622a52544e46495134104ecc5160da44c952755bfc2fca198879469251fe81cc5120792850b0d7ca9e1e0f28f254515253c972ff1f22249d3a92aa124a0fe8d275ea225094aaac3e436c4c3c8e71746836c4c92943094aafe7afd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x2000128010000000000000000000000, 0x21086396c0200000000000000000000000) :=
  checkBlock 10 9 16 0x7c9566d2756a09d32a7ab552c2422c21d3aab24aa1093a2d4221d7ea51120fb3f126a593a0622445a06a53e666b584c7424d4a0f3035a841e52ff11a568f2b91420ee498f68d2fd5223c8521c8b5aa9642222928f6952d422d42266499b57e485250fa92c7493cf56aa584c1427ab52fe222d4bf8388ec1c1528d339162a48b5aa960a20b1d1052fe62838bf2d54b2181883a749ea0654ad41f66e127074eafc5a852c9cfa7cc161248440c8590a344854a0ab549ee629d0a98e84ec944696a4ec751e12ab5275173307b4a91e10347ad4bf5285c9eca54ecf61ef520a1052fd0f318889512a2aa955153a878c85ac44bf24b0f7a89313a49a3410a9d8ca2227526bf5c8a6c9d2b4150f14d4164e8710a2acb54a84e8bf4acc48c9565f9ad0e414faff13a10995aad0f3d8234f284aad12f51264e84aa2c8f24e42a4d1a15c6b1f2935fae67afd16a20aa91529d086aacb79f886c152591ad5fe23428b272fa743e51a93ad4b711e5384b663473e92d4751259aa5ea4345a96705055a24f929d6a3fc51e5b0f0a6cb5258ba250d2cd5221d3af5818509272fdea9d0b75087f464f624c4b542b73bd12b51113d90f9193a0f69d0faa97a850952732868c95227622499ec0e63ecb4d68907d82c8d6b3384ba42cc11ab342ae53a528b324e5251911b2707d54cc666a58289f05a953119fa244150d44e8e1525cc151799a944ea5e12788a5e24ea982d1c9390e9347acdea16f0d1667cc14233593e41668d32d1e1a3e447a66a922e0aa508529442c64b72361a51e0ab910d90a5a2549da0852a3cab16e54accca112a9275d22ac4aa14a51669d08b2ad12b59e88d0e28514a55ad49d12d44aa666f58783693b0f3ec11952cbd3182a4a22ef92cc4ea95ea6107d7a8a196e895a888cb417f1382c64b7529cc1c4b75285bcb56a92ce424ca6a24a55a81e96a3cd35ea14aef82c9c1d2549cc3be4e3bd4a39c956a16e953e421cda3981b5de9296b4d4f64e54a960a07f39d0cef14d4494d5293b2714a4eaa5eb3313a2245bbe56a5690d12a5a9524ebd6ae1264abd4ad0a959a7444a4a869f2b527ca612e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x2000128000800000000000000000000, 0x21086296c0210000000000000000000000) :=
  checkBlock 10 9 19 0x2d42cc49912b53481568d78c14235e2b594bfc3a8b34c8ff424f95aa449e8b52747fa6a9c92e1ff2123a7cce44ccbe9787a068d55bd4828ea254893d88c9fa95285078e820e8d2153abf1121fd3a1e4891123cad51a1d4b5254e6ab7a84697c8923a10abf40b044348ec25073f84fc3d0941d022fce941c8997e2b52e59ca51aab16660896ca62611aab07789a3ab32328ea1ac187a0e9948884c4c96844e13354356a829c48e93f2725a17f1d8b848ab497cd417e819c8bb1d8489f2642166215a60932979d84b9b49989a4f2f113b4a6335055ada6252c40a5d3760c761e15b2f25e4793f2782c6411f2b5a87aa3c891099aafce21cc1cd1e45905409264bc8f3dad4398ee3d89187aac27e1e26250a5491214aa13e4e9ad4338afe3211d86a0ebf25e88a421172715a612160a071214d63dced7f1917e8946ccc5f8a9cdd0f1135fa7e6a2ac979ea8ead64e2fc99c349791d27e4f050f64c50d60881245560ba389832f44d6a4c50d5fc3e3243493c150f2a254502435052fd2717f0f3090f4885d122ad1cc648ca222fc6f8992f414bf99a3a590bf43d3a8946ca54ae508f4e886a949d508f521a7ac0c4ebf51a3f40f67925dfa465ca951032a935254ff7e93749c7fbf5037a88cc250d26f1372a744c9217a88ccbdcaa5558a514b091092628925d2afd1fa1177ea24974a825e5f0952b957e0f68d27c4693ef5021ea525ec61d30f2fa761a1d286a4474927818792244ba62e949e1e9d7a817d3b3125487a2497a1e39a945287f1eca599c934684ac652f484358ef274ec1dcaab04b61e85265095290f295ea2228909346c1c9d90f41ce6950c220e86c648942887a0e869ece6a572afe6601ad0aa94695624284afc11aab909095fc1d4b0d08d13e41dfe4bcff81a755607b46aa4a55fbd44651a4351126f1312e3d9130f2228684ea1b2f2361ea52122361e95558a6a62732449721287911214f54693b1ce1aa55fb9652e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x2000128000040000000000000000000, 0x21086296c0210800000000000000000000) :=
  checkBlock 10 9 18 0x5357292a5c534d60d6874b952bf0182874bcb65e2068724c5c902978ead4494ef5a83fc962249ca92ac24f253f9deb58e8ab2fc25d72ef0932e97ea902464b272a88f4742788735a5ddeb552b9c9a9214760687887a5c92afe1214a5f95221e7e60c44889725480e2469ae7ab94f84ba34a955825f39469de6b52c3c9387149ca98886096a4bd566b2fc5faa49784bb04bf9abbd4b0973bd50d084c75565a89ea344442fc3d0346982ab2a5eae904ee420fe87a649374a5c90a1eb900ca9774c3ec61e448e1ee9484be14b214250eab8684e54a4fc3c4bc952961eb903ec9e0e4851d818972b683cbc41d3193a5417e3a88ba61eab7ab8456810e898e9228d5a93205f7a90f3922283a63270e92fe223a48cc9cbf4882fce42260f277aa35561217d906995c909464444d64644792643c25deb506b4f92624d0977afcab11222519558932ac88c644851135a257e8d5284fc3ce71314ad4310e4aa86222046b8488793f4f2425f25e878fe4fc9e0e4643ca648c9334b86aadc2e523a0faab12e55606bf52823a8781a12bf2227f92d8490781aadea172b512207ba3a468d5ca3b0f0ab1125c97e54cfc9791eb346bd45696a2b47aa2697aac3d65e89a4cea2acb51665fbd5030973887c4c59875247033052155bfc4687fa343fd67035597ef503fbd51343d1a1221ecb386a0c4851af544d56b57484b926485134f891a12739d566207510411c51b215c8972a55610f90ae4a91335ca5c9792f83aad4b0d1215489710d9fae4b373852c35133fc7facc7fa4e9bc1c8e8ff86a0f0355bd5c22d43a4bf469deab1564f8b51eaab409327d08d5a87507da4f09464a2ef0833092e445128d55a1c24e8d5991910659a35561668d24e2cd1aab5aa44246714f9de24e8c9dee71133890e974cae449e3a5f84653ebf2d4e243c3b8fa35aac8eafdde2043b90e890874487b47ad447a3ab30f589a1e8ca221226b99a3abf46a9473a324694a21a0e29f87a5c25f3f86a1ee75c84ae135523488c6493887c64c23ea448887d84a048794d49e1229435a1e228955b85cb29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x2000128000000000000000000000000, 0x21086296c0210840000000000000000000) :=
  checkBlock 8 8 14 0xb505bbfc8eb9ca55ac34172a50674b54aa977c1408b5cbbd4a10d5fa95224b446a3b0509555b842cd0a4ab9d522344b95122d66e75abd47a81cd2d8eaac23b2d28522bf23a9991d54c154a17e54956a57096a1ea8ea541f27f49d425592e23d6e25d52b573c24305fe4a88d414416260bb251f51d84b9d6af117e12fa4a965a25cb3738a52d41ed4a70cb42acb57a877cad4a8d88825cbf4fae4ab099d557ea523a5bad612123899f4265665587f2dd6a87226779279e8b73be3ab92322632f27c8d93890a4e9723aab23497a3a4bafddea5828b32dc23556c11194c87d4fae44bd56b50306971d4688ea77338c8ab70a961ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x2400518000000000000000000000000, 0x82282e0200000000000000000000000) :=
  checkBlock 9 8 17 0x20e1f606539f6ab0e54a9fa56890c355221aa9244fd5392111990a36a93c5663f50712143d5a5f877a5c8722d623949d22d4e465210fe7ecfc78a2c4c96253b95673b3b84588b4e9524c52eb10d63f93221d52b342886aa40f6ad909fa54bbc4bafc3682368d90a4b2b4352e15b2ac950d54ace06ff21e17c7120ee95596212b0f02a269519ac9396acc2cd0b2fe0687ac50a1df0b4343a60e41ddf0312d779d27da0f0f4880ff4b9acfb9ca444acef4b855c5d0d83967030a73bd2e59c3d52f51fa2168ca1e83a34919691942d0725485a0e913b93a7a8ef043deb2d3c92242d0f72a5441e069d5587720c7f9de1de7e7b1031de1a97087cb52b07548a91dc3dc0d5a21ce91fc3b8fe4b9eaa711ead0d629c3f90f033f51b97886a16879a42abfd4590827c852ea959b0c27454a163224c2c6968580849a32a98688549c7b13245ace1613d7fa3286c844856616654bfe76851df2d077a45565996212e59ce552f58d811b175fa8c3bd1924d3aab034c652ea9096c5d214292646d1780853a64acaa632b37e8a328b2d024a953b9265f9c5565988ba4f2d1232554c1de2d7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x102000518000000000000000000000000, 0x86282e0200000000000000000000000) :=
  checkBlock 9 8 15 0x3fa26ad2644bac43cbf435d565394d5287f14b0b56bc4275162ccb52fd0e2d44cacdfe09728e42b12d4518751f532b36b84592eb50b33e8459f4bf1623f932b39ec84f1528112fd59a643d91635d464bac4b505102e9f4d33d908599f5e2a5a4a1410b219e93a11b5a841aac3e88752ace7e6f07d7e8ab295e32f14abf898534daab087369fa3eac425dfab505fa5cf1a6a944596a21cb1295662c49d2957f578489928cb10d63ea149d15658a1a4ec245994653956f10ab0bf97a26b349d32fd6ba4c14d369c5565194a588b344d170854492e598fb1b25e95c25faf50479de59cf6425685997e85bc6267a89711949e465292eb111e4fd0e22ca32c54a4bab40db4d274f152afc23d5a5a88b3c49349d4a4bace12e703ba4cab4e82acb52c4879ba0c2321acb13fd35570712742e5eb313a2763285afe1206d558bf5296259c25ea1570702563283a429d3f556ef1324bacd8610b4984853a9377ac4c328c4c94a0fa86a94fe51acc4e8154d68da76327e8b385afdaf03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x200200051a000000000000000000000000, 0x1086282e0200000000000000000000000) :=
  checkBlock 8 8 16 0xf1899ae892743d5de6b9ac3fa548493d1c65a395093c4ee3c50a7a878a2c729ad124ea3c3f9093c4ee5087f48441de277274a147ab4a90be3951e4ea8c0f937a8522415093952a26252a64913f8a140d3a12d87a06f93d4e510744e5a81bc512ab04fd0954a342165e993b916478853c4459566b1e512035cbd2126aa4ab10d3d46b9792590a94feb321a2b6127ea360da8f24249ca92ce127e8a378a344a90d52a0e7881c4bb05294a37ca443c5228996896c1d3714b9b895204890d683a44a33789555cbc295caef3b82465e8dc349d23643d3af93f5420daa5234fd16683aa5eaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x2002000518000000000000000000000000, 0x1086282e2200000000000000000000000) :=
  checkBlock 10 9 19 0x12183c1425a9383bc43ed56f916a1f2b5242b1498b11129923458a2c3c9ca5a916935983cbf4e53c42fdfa7886f3bdca930829633f2fdfa2cdcaa155853890c1c8955b94f912d978a32ad7ef148c4c12a932c51e3b8e77d82266d2052b2d0ee1b51e8d11396ab6622d489ab5f227673a62b113b47ab43e526ab0b54991ab33e91323cfb1393c546558969b5533113b4b503518a75a89340d56f948c249c85aaccbf8184b64a53a4ce74fe422442a4a7b296321988e78992525b0f086a457f1b13a42848cb5392161f3124a7dc9d137c93d162ef049cbc5f43d67190a724e5e22c9307b30926b33fc3483c9c90896ce41bca19cc665e09d55c85df13728908a929c8998a34e52b449d264492f4c52149e0e0d656cbc428b34c512bf89cb5e23c42fdce4ccf149a34ad27411f2b44d263ed1373b941ce7b24d7e5687729d3a4bd3b05fa351ee72b50399c9497a424e5035f91e998bf29c9b94e9d2cc2fc8f2ceb2b18c8539bc1cd624ea428f1624eafe5617e9315a6d131498d6f189cb612a51265184a4c244a26a52856614a296369315b8da06a30da2fd3d3ea1aab488ab2ccb112607f1acbf268bea528513599034c45f9670f58a1427286a06a549821f397ca9d135189eafc36a4c29436cc61ea723649cda81a255691969312344894a16647a9562294a79c8e72d097cc54e81c355224e8d89fc9c152a75197f511d66217eab2ccb13ea4b5d1394994e548bf25ea359a3454835a942a54ab3948950e6a52cd632d848549433f2c4509622c4fab37ebd42c6125a9ea7e8779a54e109989f2ad458989b40d72186a94868434fea581a12b120e4256252afd26112fd14a7ea0f21089a24ee41c48942f9225264587ea24a521b0713a7ebe4df2f0912a636ef12d488919093a274938487ca74997eafd564143d64efd06b1e527030de2850d086a4e421ee5b033f6be7f0993f5093b8a93f50949916212771328b1fa8908245890cacf2930da09e8d54a9cdf2f0855287e9ea85508894c886c844b48597bf41f5630949afd66d7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x2000518010000000000000000000000, 0x21086282e0200000000000000000000000) :=
  checkBlock 10 8 19 0x48415d1615d563bcbf49bf413ae94361e1b50d72897ce49ca25fa8708b12aab919261523fa54a321a933689340cf607796926a74ac4aafd2e0e2950fe7ea7423dfa3fa4e1fd16933e84a9b47e952831fa8c96a86cb47e8b323d5246527166a9969dc3b9065f8bf4b87f276a959a4c26e7f59c0d0f090d612e6b439f6086a9cbf4b85fc85253bcec4ba15033d89525c4253a29c9d9892e771ca7e92e8521a435124ba851625ca110a8194254a1c7d59bfc46d0f428710fa2ea1a7f849de12aa78e686cb552224970fb0d12d3dc25faf507f5a86d1669325c8f549130ff0d7281fd16434a94b48c9527740cf613abf29c8f49d7c8c840e327b17e9338919116fb2ccfe10e3faccfb549b61221e850b396aa5eaa50a55491949c127233ebbe0a0f5a89fc3490b192a63612eb31193d8a959bfc8ca0aef8188146420d1e8186b2328d9ecab4b85f9b5267111b3d9267d9fc20e3620c43a5cd67d92f55aa612d720a7a8f54164e1fee943425dae52ad6323a5de0857a94b2d21a82ad49d8783ec66423bc7121a434fe44d0577bfc09d45c3dde8987186a95ca08b5088544845a85667d12e29c8c86977966979d829e468b25c184fab350bfc59820d6717428890f2b325e1af57ecf4989ca3bd0713ae924e485de54c1425d530d7f8464d281aa420f1981a1ae96b88cab4fb24255632a6c3413b258a551a5e3211e4ac3d532d0a535d3a3e90d2fc86c1e7696a4c24c97839ae13a499acab5fc0c46e6e1ad7e49d197db9e1221487a1aa921a9690d54c25eb332420b374c3ce543841cfb3fd0c7dc9c25cda24ce21746d23d2aa917e3ecfe1cefb9390d0f69d2264191309728e7687c35666d54a1c39c7d9fe864164e7d8489687b81aa52124a24d0311e97126819f67fa1a4e077269b4951661fc8f499c5530910914e38c36864264e77b954a11781a2654cb425cc207d30d0cfe938711d553097a905434f513a274a97797f0315a4e9031fcfba18972548f24e4e12a933d52d54c25af29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x2000518000000000000000000000000, 0x21086282e0210000000000000000000000) :=
  checkBlock 10 9 19 0x113206f54148391ba6c247a8a521484a26829b67650cb4485138388dc0dea1af2f44c8328c909468f14a35cea9584a3489896bd4d7818a344c3b9068d11e89a9446c94418e2359d6130d1072948914a910a5489bce225420e5e226439ae83379b55220b073f8f5414e577aac4487d83848c250623483a12a547ad489837c4c13b869b4b554c250e4ad0d1ac84a364665f1305a9f4899b6128c85acdc6f2ae1a875290910997aa4f110e7f6bacc4351312584b5d1a8c872a5444cef36a455635c42a656623542236f548483bc4e50839ea929851a1c50d4948da1841d1a86984e53c66b0952afc49cff83a2e12624d7e479cea58c8930ef41e425fbfd192422d606d774855a84930ad6b907037c855c1d2b07f35b5c52956bf0830f28f5a8d754892a94ab5fa4c2d452c651e2957e2fdf6e784830e76fb05aa2ca31392f912ab8981228d5f96b0344daee90ee56861984911f689c9cc617f250935a97e1acbf55c1cfb3f84894aa32d4c3468959f73f4c4970938392547a9425eab4ad2681b5c2066d4a906c354c26529d24221a82a2c25c9182a1b1b5a86b912b57e84a94ad730c50e1a829e211b0f7ca465a2767293a48bfc4e84ee330f2bf0d72a9444de23f50d3fd13245cac33b8484e586a94fd11a78922d7498869fc24d7e8d1d261a742254ae5061984d2fd509054341c5570f10d43cc2fd7a8a92d48b0975aa1a435531b0ff35d1986c844655a9892348452c6497aa61b091f2909e243c54a545291b0d102548a94a91a4d84846c25ae2370d15277c1483c24f11e2f91563bd0746c972ad222347b54c3d872d11e06b28e1a4b50d5fc25220d6b521a7884b9ec911ce12bf52823e12a96ba4c4850574896b0df230e1a2ac28d86f94e861c355220e86a94ff72a849a8ff5f9de12d38aae1e0ea4b4f731087a54f68290f1470d4152f1b54886a444d57e4aa4ea512a24b3b10d9cc6d7e8d02568f36a8d0598851a352d0eb0d4b92f83aa612f59989d916911668c9077893b8685f22c434da83cee12a51ca21a84aad3b979dec3095838434db1320e09720c6f549b4b506d1d5528d9788d5fc25221cb0d12f3592a2a24b86148a357f095282cc95aa65e47c24ef6ba4c20e9182861a2687a461aa11221232d82811f2736a944d65a86a442ccc230c3da36bf4ba4e8d083cac7b9b91396a0aa984bd652a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x3000d08000000000000000000000000, 0x82282f0200000000000000000000000) :=
  checkBlock 10 8 16 0x11927c44c9583a06a5046a8489a94feb312d20f2722684a3483c665eab095a94894789faad3b11396c9c4a92f27e268d8392f1472b2ae12a9083a12ab24335388a1226a53f86d284a51034ad4a4cb0632bf27a24f053e65209f8987b44e0a7fcf50a14a609051ac389faab37cbc4ae128f113414953f5829f054c2666ff49889bfc94c147fa2644d2982a2c829faab50a9c11344b05463f5561134d5288c9ac7b146fb0895a8c1a6859c4d199e88c912b57ed250a29427d124a8852554e44d194754ac10f622685265821fc6f2fd4ab3052c9c7ecbcde14b193f57eab498a3182a5060d2d4a6b0c33054a599467b81c040b3809535749a5a08ba5956a51565396613b96a5d52fd045d2d4a4ba46958a52b449966a99dbfc558a325699956bf528a548d5256bee3210159a948ca42a9166a68a98c852afcab7dcb62e132ab07755926a90c30b635a4d532f12d2355614a48c9448d264b9572d54a54428935593e07dcb53b3f9ecab24d4abf83bb44f83ca3c4693ea356860a4ca15389693e49a34968f295285561529310513e954be5aab049c152f2fe5224c9f2aca17c84b65e9354c960e23498c14ad107558fb4a5172d0f229c96aad2a11e9340c97cb546524ab25296cae0b232ba48d5a12a0b2a7469b5260a749cbc9f8ad2ae4705968ad2a607258481a54a53cb50314e5fa0c1b57e97883aa542ab0535fb2b494304a55fbee5a1f6872ad422947b81a8e2e206ad3044590641d560ad37a2c9f14e1066d21552932acd72f04f6067b4787e9fec11a5075484965e8d24c83a8556790c12955256837d3c52a032f55a1c2132b21280aac4b50e4293e5e24c2f9f253a34a54782da34854fa8c24cab5086d30434cb43d94649bb54abf8c8a9152559469194a05f4a91aab2a445946a534cb42fd468514e0fea51294f8fead0fe4fa9d1627e1e4891c896a265657294a755a843593e4b48d2854a0d63f27c33bfd4e0a392825bfe9a6d20f2d06b4494715b98bfc9f60bf55210c890f23fb0460a5aa50ae398b6a35f82248b37cbc369461468941cf2bf55a4e26c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x42000d08000000000000000000000000, 0x92282f0200000000000000000000000) :=
  checkBlock 10 8 18 0x46c2cd0a0f659a0c974e9831900f661ace36854c9830512e7c91b22c8d8fe45c4ca3051a64f942c15661063f92c1d5324fc6c8b60a841cd12308934c9174e86f27d42ab07788d2063286a4297304d2045c65668150912b5090b0526254b512d9389942657055387910a50ad44c64f055981667cc9d179e9e496c841272f92d39a269a09d448d254d36629555843acca707ca8567053ec45966b53f87ca8440cf6b52a51e06f89a36b30c3599827acb428450a9c4c9429359c140dea159ad41132d3b91615250accba28454accf949846cf59ba5a8911350a5af91164e9ea548a91848b5096ab337aae5e10360912a10ee4483ca1c3ccbd264dd174e87f22697a2e871394e8f29350acc4b51224d32264285667ca4cf2184f512611a61509eb394eaad7f0b049a257e0d275224932368e91b49d12237374bbd5562243a8972fc8949aaca711b539560ee75214935facd3212657e06b30aba4d66bf3ecab1374b96625d7ef54e8b30a381a74819262248da169959afca73ed8223244a5c4187b13d409fcbf5987b4bc0d6b01096c5d7e11d448f32d24d5645c49e168d9191130b49aac146a7106938c9562624ba4d7eb34c8bf03bcec9323435a5e324b48ca4d7eb31394c5123c91b17f0b3b85fc2d26ab4e84b656ab1128d92efb2764b51b34a3a20cab2348559c6552ed13e2660a0be779ec9f7d92626493508f93040399bd26c14cc14465057c88b0ea45a4d82a153835b051b3b443a16217311134993f2d46582a1077a1c9f51bed5225685b0430495968794b50a7a885285034c842bb53e2648903ccad82a11138cbe526a35f896a549d09ca552d2a62686a4c1dd324e839c4d1914789a4e6f50844c5fc2cd2950f524e8e4be16a936cc48d8734e49d0ee99969ea7b1ea34877a8c39afd4223aa13d4ba1cc79184a91161428ecb53a3c8e61dd534d10b93a3a16c5fa8627313788ea367745dda127329b4791134757e9392d779cc505dea949a2422e8ca84de14297a3313077a64a12767b2749be556c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x202000d08000000000000000000000000, 0x492282f0200000000000000000000000) :=
  checkBlock 9 9 16 0x2851e25af577aa50930416d8248a1230460a9436a12b383afc4b8b530506284b52fc971425fa8e56107192d48cafcd62cca11d284ad4548749c2839ed6a8f1ea8c9d2ef097498a5285433f845df226eb38491746deb5146937145499075286b74ced2b46e32bf94a7459877b04b34b824d4a4c86b4ea37195f877a1c7b0872d8a596d1b5991911b48d1d3c90ee13da741fc6b4789d46d66a55ac04294813d84ba0f3b1ed2627505126970932da856614423347258b697246528939ad2ea314a9309320a79426321fc56d1c4deb70941c91a752e51c496b683c0448d3a4054b1914a91b856a7b478b54652303890719a39ec2963209770cf646931214ac90a4a8dcf6324860ab37f827a79909194ea5c4ce464cc7f4ba0c13d8eb850191891a7448ca54eb852b8ca0a93080c851b237194b9212754282a8dde086a773741d26a19fc8387f4b82760e4b94b3b0e32b498246714f53ae941509125a5c0567195fac491812384c155a4e94a7b2fd1e3d41ea9d0489aceec15f92aa5232a917e112bf42895afd0584952b14984cc93919f252a3c50a0aef13a46e464c87d1dd4a09a809ac57cb73749afd46c50424f98294aad212809092755a13786cb49d52ad48294ac347862ac4a9182a14984e943194844ead40f69949c14285053793d07aa4cf2a125a4dc8cc053ab516b05af9fd66182f9414892c47aa1aa514a468a110aa54386f2127f498a50b552932878bacd7f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x1002000d08000000000000000000000000, 0x2492282f0200000000000000000000000) :=
  checkBlock 9 8 17 0x119384a91193695b2541425556549277d8ab5fc2c609551e55659893a8c3ed23464da9758c0454887518870da9524a8c85fbed253ca34a955b142f9272a60e44df6588839cca91465893f5592745a47296288f2fc2355a8b25e5f91aab8586d2b4b52cca90ab4b952254ad234892d4a985a52a712a49d47385234bac491a4e2aca345952c534828d7efb092c9d563d9f613a54aac7b91a52b110e49d5a5f952246a32fd622475b13193a474755b14414abaf8ab2cd7e494f9978ab3ee4f0b3bcb42572558851b1427d6297182599294bcae46182598b14bcac3065f0b8c8c50918582466d46c9d8aa72cc369661b52eb18287087b62d6c9487d092929cd8a4bcac42d014eacc4750d95a1607098b233dd6c7098b2b11d9cc2c9241448e1a369e44acf29d07325cdb490c51dce64e9334bcb64ab15f8549124898a6d23438a745898a49059a7632828a9a4858a16a93152796c94f92160fa7113997c2d014e844c2d520da95274464da93aa58a6f0929b47d589124891a4d48cc94f92350b4e8309b47088962924384c55896648c9462be67208d83c94224e21b48970ac4911f212b92a54f9224dac539afd56930a949d6294824c6f449397c9014bcbc236b6999272354e9f10b314de12585a7492ac4c597849d3a58953293153f2d5588d2368bb144a50b4eacc8388d1c53a4e47362aac274c241ce64bac57e0ab85a543c8fab114e24ea71f2ab46962c582855c2c4155617f2911b5f9533551b144b8ba12e7b2ae8e40ac5f6f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x200002000d08000000000000000000000000, 0x12492282f0200000000000000000000000) :=
  checkBlock 9 8 19 0xe10b1314ed8cbfc465526094f2c50b5a885acca3242975fc3449c975a982232b549d628598b0520a748b1254910f64c9660fe9752b0602020ca959859a7435aa52eed315fe89a17190e97f8c542e1abf18a59963059d9dc3a50b12e7da16ed8c81da52a5e32b142c53a327daa44654e85b041ec9f5392358ad61a3ed2118abf05654a3ea267a90ad45fa8a77852cf458bb64208b2cd4b3d5a854eb33d14b4d60c66024049189910645c6582a710b3d946b1829190692456a12eb5588a785c14414fa464891627d163213069a28cb32c4b50995994ac12422956a5d0795894a5a8792d5827d9ec06920a79197eff020cb553cf4c50b15395229c53a0d66ed7fc644f94e14e25e4260cbc48d065398a9f8c8e94bc9f14ab142d6a29459ac4a305d51b157f0d0349ec97232b35a84bc6582243194f56285c16768509caacb38c84dd56ef0a3a0c54bbe32fb769d217e8908b97846a333d27d0b13b22c8926860c667b2f42a9c4650b2b2e13c8975a8a509f2fe7697c650b09751b850a14a9dcbc9f54ac4459622ac8b97848df646a14ab4f84c91a2790aa327cab5fb161a08d09174a15279ea16a709949d0ba3ac491a4e17e4fa8d82c582cb42c459c2e32166a709d92a3ab17487f1664896a49d1942d82a72425aac41472760b160aa11de18aa911d4e89d2447b77a4e62c049c89ca75de54c2d56152b131422cb3978771bcb30ee37a948b0911e4a6a6289a59379c8979dd52ef55c2e5a4842ae72c50b13d93a59bfc529c24e51d1569d62c045093a18b2d2521dd379ca75570b5f854ca427d5628d52ed10a4e8ab54ac42fe5a28cbf9c8b12fe52c57d82cd42a742c3ea4e85ac4c50c32cc9f80b060af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x2000d08000000000000000000000000, 0x2012492282f0200000000000000000000000) :=
  checkBlock 9 9 19 0x7a9d30715270c34939df0523215654a4c2ad272917eff74849ce95594a5492d2a653077aa7413b8c92e9996ae93d5fe2a44b5520eaa9244a570842ced2b8ca5cab23254ad61a122ef49e0aa7013b4b25e773d7f85597f077a84ed262b4d21673b3e896d452b26228f373cced0a0f252ced2d5ac649d8086839da6434a3a7a834cb4d6791d4a54b96a4bc9f55aa49d89909932a4d7e27cf55584b2ac1ad07330d2754b83fc6ba3a5c464c2bf4289dc8ca50caab54b861a0fa86a320b32acfa56c643ebbcf221a972ad6b4782ac42ad52162971625494a9301aec645cbd2e2c4b32957f3b8c8a93bc2c44e916b39d86b22d23026a16932b15a5289d5889d295533b4bc6412b5894a8516649a7632bf7fbb49a88bafd37135abc8cf61acbf20a5f9fc464bf4e87b0f24c9d5822d5162323c96b3d0b18cbb505a4a142ccc107d609624ea5e320fb274660a2744293b195fa4c1fd7ef5a58b12543292a1c5224ea4c8393a769def555c042943bcc254a75263b4a91cc1267786cbc3d94a274912a5daef968b322c52cb42ce5ae14042cc8b52a156a508a72d4b32aca48b397a4e6f03cab453ad4f60853da9d8226442a856655d1c838b1285660dea760a4e0a0854cac442a9441cf24e92d3049d5294293093285224eaac508932848641c264a5869da650b1499562028519d327ba5acd7f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x300050c000000000000000000000000, 0x8228af0200000000000000000000000) :=
  checkBlock 10 8 16 0x83a4c39cda83946ad10f42c8292a74c1d16a70a2a343e57e935188b568449bc7f13d44afc4692a4991221e8d59982e755849aaca9156568ab2b4a936cc424d521fa9355a24093aba85561555af915220c93518415ce5d0a15fa4d56c1046b9d561a50f5183faa4bf49acd0e126a309336aa483845c1d1a0d32d12b42e5e9336a9c4692373ab523130ab28ce625e5fa9d221dc979233b843cbd4693548113989f2935f89560a8c44e8a3ec36a4c83c0d2aab3e840d0f3e90360a8c7481c50b979b49f49a9c97859a0e7d49892c1e06ab468ab0ac9c4791a55695049cfd0755a3424cdaa91464a851acd1a0e66d54a1c048e5e3fa2cd28d0da85a4d4e1067b1266d54a465a2348708792a4e9188f2cca321e760f691969dc82a5e1667d5187d0f9469e4a94787b48c0d5b091196081a632848c12248389a4e3b8ed079769de0e935495a143491093d8bf608bf2845fb04e62126d48a4d4e23410e6d3f4ed49aa4ad59bfc2b60e22d1e29c83a1280a172706f538489166f83a4c53aacd6084a4d528f11655bec549164990173acd0e1da8f29c95834a354e73a2c25b09478939bca12360e0d28d2854e9314e24c37cb60e22c9594e464a983cb64e48c83cbd2d84aad2a2164249156884c0c256164b612a995a3c1bd0f3b88cc9d1727e5afb069468692348737909405030d2808ef0b478464cb3b87acd4612f609161a54329152739421b51609349cd6539b583190a35987caac36869609127d0c194a121c5f28d4984ac4fab6330173d14244da2127c9c48946853a3445ab54273c944682f8fe8d225561ad6645d4608b378913f93efb4bc4ed1a8bc1e5211643aacb3126598a122e5e6f13e172d8981a65284893091819270939e4a5447fa26673069a6d0499a4899491384a321832945d199a840cce60c669a7d08f34865216694892a077399469320440a549a42d170d223d031910e49a171307738889cecd248c24db2d252928558c9190b33492707988897fbb57ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x4200050c000000000000000000000000, 0x9228af0200000000000000000000000) :=
  checkBlock 9 9 17 0xb32aca920a2c502859193eddb3b25e93a1611260aacb32a4de40889112792cc4aaa4c176cb41d55280895c1454aacbf609129306b1566f3bc8124d1225649a0cbf60a8451842d66990f2b1429562cc09e9959c14378fe0f936d047cc15deab15609ca649d9eaac4e982a37cafd26044aacb32a4de40cb4152b37d97e85132379022a4274611e5566f205122adf2276464bb4760a8428c1bc833aaa60a2a4b1508a907559cfc1d566519172f08996a0a7cbbd56142589cc855fa4d0f13095a8d6221d525390b156095369134728f23589a42ac87aa4b337a1e5a254538369134721b2396ac45f9565993a589f44e8b3549192fcba25aab28ca937a1cee44ca72c429e4eab09555962bf2322acbf5183baae4e7d2760f2a920e0a25a82cfc9bcbd563e57e8749c241a460a84ef0d220c3cb06263b92377c15260a92466d0db1941942935884ace6930d28307360a854e2149909ec0e9e9321c264a79dc3c5481f632794cc15662064ca0c9f2622123c9a43c9ce46930f612a589cd26a71030a4d2d0395a46736093aa1046606429f53220695a267d49acd7eff0c1518ff5989f29c43aa428d1259ac5060969cd2710b3158a2428d52c15081bc44a7d82a32121474144ac45890e37889a053a54acdf6183091e460a849889359ac4438f610f89a6e3b9de8760966a913187896c3dde44c84b05032ccba2067d1a4730d23e8e6549671309c975272a4989453a8737889906598752850f2f23622e26ef49a25560ab59a6260a7460a8424ca13c87984ac57ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x120200050c000000000000000000000000, 0x49228af0200000000000000000000000) :=
  checkBlock 8 8 13 0x2b42b66ea312b979d2b326e608a311eb1126ff5989b8359a566a346c64305060b19bc8d1e0f65f1bc8f1832b518ad0aea5a693c91d54a4ca31468d59c1448c3e4379f4e1a784168e99d3c7f2fcdd063a4b126f2f839270a3b85d258d3c20c932594a4164f2f59aac49895a166f237230c13e65e39a4d460fa0ff599a5071f4f29358886cec3bc6c36a549592535a372f03f24a6b46c1c95a1a0da48a364aff0e2478771f42ca35263f838a348f1fc808e2934eacc4a49549a664952d22616236931ad0b9786b42e2ea35287ca4c83a74c12c4224927c8f50f5466b291cdc99c1cbe7d2867311299949859263f9632674f978469fe2e1fc932867383a9556bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x100600050c000000000000000000000000, 0x249228af0200000000000000000000000) :=
  checkBlock 8 8 15 0x2750d2c452a1a4e84ea251a3cce44a50b899632710d27506a922e2531342d1712989963272f873226519632745cb4588e928ca51394e91e5392f49d46b34684d58246a8c2451aa713b43aa4a3ac50609ba1d0649e0e53cbca3ac4a3a2ee925e2a739434b4cd68f1355c3c0a72ae4e6d94893acc60a4429cab93a342b33b3488343cdaa996c1413a52aa452ac53e0899f8912254aa9048a94ca4b61682b054611a0c28d37a8c3da745196228c54a1e26a55983e4c19c887295533714f96a529a87cca4949fc9f89c9c9a889ce64e51d3596c3d56fb25a0ab1ec93a3a0285cde3642c48c6d173082961f2d15b96c4ce611b308e64b4f24c5228d1f43e8f20bef94c451acd1a11a3c97c9196a7446eba8690d468469649196a9672bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x100200050c000000000000000000000000, 0x24d228af0200000000000000000000000) :=
  checkBlock 10 9 17 0x2cd354145295a122a72966b0d0f282c745688ea62b141847a0aa72b43ecbe8791ea311391acd1a294a711eb309594e4b2451a3da8d7f5d23a23d4a23c46afd4653841a3ca7569cc4156228df64d414ea39aab51b2703da3c953c89126a8741aa49b846964b1225375284797f0f0952355656c1ce623c9f21e87295522acbf234559232953e5fa1f130ab43e261cd7f0708d4f90e4e4a949d4afb9489fa1ea32ac17e7e47a1cbf17e58b8428df64788921d7ea585894a173708755a170f17e45a0e2b4a70da91ac45686d4a912ab16223d7ea5879cc539621e48994e8d05f9fa1efb518ad11aa55988711a4394f0f20e7d96695a2d572708f419f60a337a1ca52ae1ea934cb426f1d494919ceba26f1b25f234643c8d71d9c9191164a966ab06f3fc7f42e3afb938fb0ab928ab3eea23ee171d08782ab5521462756653a0c2455a12327539273a5668d1624fd0f5195214a6114aa959bec439255296229cb328c51966a59c8ff29ce6bf9d852c3d231f72909ba94b392c2c11291c3d075891a42c4fd3112e8e91c3d0755887beca741cb121ebf529cc1f7479189fbecbf9b95b435373a65e29cb3112439c2ab0dab10a32fcb244922a587ce414a8f458a7558ab2c4b37d855962fb94887bed3185c9c20cfb9d84394a85aae4a1f66f246b12941cd2a4e90613ce943aae1ea9969dc5282365193e6e915387959858a1c7d2a41654a1b479599828d8c824e379fe6d48a9cb307d21c733cac444c41a4659c940e4b121e4b2d3689130443ace3aa982841e4e44c53c9ca952877438274a93ba949f2f14a246779c87d2544b4daa514a9d9387728c92a9552399bc3a4e64189b9f4a521ca926e96a0b27599fd5624a951ed1b42c7cc4c44e570707d5894a4893a40636ff1568d90e8584e9223fa951a2173b44d4621c4b4da4ea9496a465e12489be52524b2d9bce43d88d958ae8a51e4892dcad4658824a4b2b44d562ac9112da28b1296764b2c61ace255a360e06d2451aa50eeb17f9cd7e93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x20200050c000000000000000000000000, 0x1049228af0200000000000000000000000) :=
  checkBlock 9 8 15 0x1051dea32b48f082b9cf64997e1015fb047b51c74969520935f9dd822fdda4650f23249afcc17c855a74c10979468d4ebe41dc4b4ee9530556ed93873aa4c104caacbf4e983011124a9822057eed8ea94086c64d277aa4c11824eafd2610d54983193a566ff060c35263054613aa9294b19682f94a3b5d2b33e61e162b308359aa4c182849a2459a34a10a5155122cc7329526a91297492d599f21de4b4d659cbc4b5dea352a74969423b4398fb39449272572f49a0ac15581468d146855994252cb42531b1390e72996a8d4a9107d559297c89697d01598234b240cb44de7211a591c50796ca5013e54a9d1464ec0d6a3285232f41cff4987d28556c15fbd447891cb50a20cef12314674be44be9f2b4191d12b1983828ea3233d4e924652c05de9d5581635986a329923c8913b0de4097e327aa3445c4e51e3bcdc3a52d28d399b9fe838c84de328ea027902f907199bba496a3b2f55817c8f8ccf52f25f0106f1ec931de6e23d06e973a7566e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x800200050c000000000000000000000000, 0x1249228af0200000000000000000000000) :=
  checkBlock 9 8 16 0xe93841feb341aa449ca9948a521ca77cb044755a5384a63ae93e53a21a913fc1a51a51a95820749e63a8708759bfca5549dc4d4ed8c84f5324eacca7385f206b2fd0f39304a8982ff3861a851052cd029a8a9152e930412aa944982ed8e8214c189a9c1dd1a20b27569828b1524a4a9829da21dd23b476a64ee42a8d221dc2666289b0489962a9093b04a994a32ed5284293a8d246246a33cac4a501e4be9927d4652afc12d1a4c91d4e94aab70cb41528926aa3b06264e44488560c4d22096a2e72c1529fe226c10c12a652913fe0a0699ab044f50d45a95f20a748a321195897c892fd0b2d08ecb5569d70a8425a2156260a2c2953a54982ab8985695222556e91830577854982264a989a1ca559b9c1d2b3469620ef839668d559421d2236a17ca9c29d1ab3142224a3588e9539352b6ed034a35d2a759cb50a28c11b317494aa7488939668926213d122ad4a0f2a094e811027d12db691d8994ea559ce411641cc54e2250755896a3429d0a8159ba48d88b0be2354ab30a744cd677aae4e28a9ea354128662f94e9270ab9390a24eab28e62891da2863a10ea52448586887204f20ed2d8834fa8c21afb3bd4651e263e8a3226599de4f43aad1339042c9e7a1431b49d3a08b559134390aa12961a82be5821127321c2688921e26a50832ccef4388ebbcb329d464743686d48cb60a224ff295633113144a0e59ba552f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x200050c000000000000000000000000, 0x9249228af0200000000000000000000000) :=
  checkBlock 9 9 16 0x11aab28ca10f54661617f4b86b847c82357e5f1315f87b2256259cb5ea20242e5aa30919128cc350b96ac5c27fa143a65a3a5057392d1dca15189b81a4d6f552a4682a854e20c1d33153894bd50d404404ee1dc7f3287736ce54a930a58093148c42dde48e964f26224dea74a165a434e940442d0144d260b27752bd672a35fa442ccfa3fdd25282ae8a9308d46526a57c850be4ff405c21174fcbe0ba8d1eca53f9fefb39c7ca625290b405130e789a02efa58e73ec978f97793f139c90125a9cacd311137dbe64eab10b988a326aab24df217cab24d6625b290ee3f9033952afdea9d1262fcfb126a3272ab7c901415fe43420e0a20a935fa9c3ecee499055f9421429389876bec3bc14a193a8d22272bf0214d2932757ea727c2e84e4791a5264fa457e82a8c49a8427a4e4c43f8f339509392247d4eaadea098a5a93a4bd50d4a44de6a86be429e7b5f849bfcee4f9011134366a8cbe4c21de89aac8ea267f9f224c9d7aafce727d2c0fe55cbc95538ab4644fb9e261434f132559fc3fa7df605096526469330d0fa40bd489893275eaf95fce446942284fb39cd64a9261f28d1dd4609e930be77a2c7d8f9406267f55c9d4ac10a8c760a28416713559ce0eb1d25b298287f86a4dea24c13b36c15268309f86a8522126e7113869f6778899fc278fe897aaad4aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x6400508000000000000000000000000, 0x8228af4200000000000000000000000) :=
  checkBlock 9 8 19 0x86aac1fe2e77a1a22e8d3bdfebf098bbc1de9598854a0ca78688ea16aabbe0337558123272cca994962167291672d2a5d3170799c8952c662ff7dc6c49c3daa4a59b84bcd6748f6a983830dd2a91fd660d64891ea977859a3493a162cd074dd526f166244b1054cb62ee9839fc306428e8a1c95291476094b219b89595553e36939ac8ea0f4396bbd561073c83bcf29790ac42172d42a944851d1df29528ab2960e05f949d28d42d669d0ab77851c5e16c15fc0c12549e0e9d558ef588a360846a74558b34e9632d077a8ca72ce5a8eb0512146bf07da2522ab10b2365a48a94156bf2cc599865398e16938ab778a32fc3bca7a59665fc951a9d0b329d123c8b329e1628ca777b046184ec940fb419de3bc748f3c8599f67b96d650e27e730d647c947dcb52a085a951a4194eb33bc869064abed464de5ea99c8850bf4b8ab609e49a89b97ea5156794692503ea4582ab29ddf3911e6089128e8ea94c128e359edde15186954c15382142aa361b5b0c341c9486a9d66a990907044a165ab149c2acb3166439233920ea8a4e439232d167214ea342873f475f629d1d4360e2ac9722e8ebec8f15635acd0e11b7148aa5d30f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x240050a000000000000000000000000, 0xc228af4200000000000000000000000) :=
  checkBlock 9 9 14 0x97c84e51cb0b41cfd15241d2e41cef468a718252bbe4212e90aa44bb94fd8cc3c083a3aa4c19482cca387ca42ce1f19729fafb146147194854a464b341d52f104c616ab7789512ea92ace98390f14627c974aa9441d0f449d24aaa5f63ed0759851b042452e609e2a71f623435946f18587d92f294661ea5046ace1683860966839aca787aa4d32d21613f85bed197e8fb156255f70b3fdca25cb31527da95071218c90793c2de246c2965ee51cb0b41c2554e59bf47ebc442d07788b328dcafb9d8939f7190895581a51ab33ecef5483bd5272aacfb3c54b0b14f07969dc20e86a5c8d10d60c3cf15389707e9765e35a756611a78a9cef1e22530f3c44b52122e7a4861b19469ac43df610f8cbeddea35284351ab341c4686b29d0612a6b96c3c4b61e2373f7ebec26b0f4b5f6294b38ca0ef154a148391e41d6606b94885a8d82ef12f9dc1c42d0746ace1e14a8f12b47c1c5692541d52b37884ac1c54852aa49d3fa164dd2587a0eb3216129879ad4a83894c3d2160bbd5703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x82400508000000000000000000000000, 0xc228af6200000000000000000000000) :=
  checkBlock 9 10 18 0x90bbd0f41c72853a34152b346c3cbf90c3429d0d87856a5c7784aa5c8d538971068d59aa4bf90877ac4a77e8a92cde3192462fcfb729fa2474b2ccfd3c5278c85695253966f18382b52a3ecef5897e46cd69717e2952ea71f641cfb5688cbecef5897e0a986c3ce52449d0a934c6d4e8310e232f1232ef1278cbed5a3ed075888d25d4e8b0fb8689d3f4f18c82364297c34fb1164ec661e23274a34978dace76770ef2257e0694aa5c13f218c9fabf58952242b101333b2ac863245dfabf234f15385493a48a9c4acef3ec8da9cbf9dac5063c4fb091a0f3b20e978ca1e395f6b1458fb15b3ee2e464fb8d97c3f9c48c8fb8d89978c04242f13f62e2a3211628b8cd2443e1a8d9e27e8f1046cf54a4b93253c84fd1328b09720cfa9d1065292f1b8cced6685053c351b548909a4a53a5661628da9c599ca7e94f2b06958bbd074b859a7452aa454874aa5de152692954e234a50a521aa49d59c84a183dcec959de9758841a1c8d59bf6320a525e322971983aa48ca0eb37888d13aef0973c8b32953b1904ccae921ac3cc8ca4cae32fd0f260bc41e69283a1ae55fa4c25c8ebc5525881ce421ed5a6094a58a5dde12b909fa92a34b13a450d0e2342a33b90982a98680d75146aa497275d30f12543a42f1599214347792b7e8ef256fd49ac44e84293b2124260c351a2746093b1d7eacd7f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x2400508000000000000000000000000, 0x8c228af6200000000000000000000000) :=
  checkBlock 10 10 20 0x5fc2c729fa78a162b4a92cdf64a490bbcfb3c43961a39567193a61e119242a987d6c3ede25fc2cef3b0e52cca98b9493ec98967197e8fb0ab78afcef8587d9cc255dea90b12aca97da5caa9d33f152b33061f2d0b19792e4bd6693872cbe1a156fd3c60228c5988977aac9b9e2589debf85a4c1528f25e1e2257e1fab12b4879e20d70f86a56a959887acc55afd830309743c96bed4624a973c48d035a5cf181a169354894c1c9740d5a42d0725a1ac9350c48e02306427d77c0d5621f212a4c129c54cb43ec8392e3dc3cf15683dd05520da95969dcab1074b8ef4b50755a4c83a4610787a5a97256f15498241c4847d91bbd57038ea4442c8cc3c4a9670723221e8721f2159982657892139451bc411651ca4d2c110f21b29908f111f2120683a55262568f51aa48190b9783c66f1987841e972f1522425f059428d2a78ca0f0f3c4d621b1940cfb2330f4392f3ed030690d3192fc3d46b34682528d86a0f5112f1f70f7292111e7da1a90c3d631903dc0e420873dc3d07948772c632ef03491cf628cee06d1a65a952c4a347aa52e20e305df290539de7b968b34ec644a53a868435272960c0c4643dc2c1ee6f0d1dcaa42d0313781a1f3d9689cc2d034e8ef11b0d60c844860687a1620f2d8cbc44b533166fb8c80d35577ca45390e2b66b5188521d671987829e528d059c866e4994f1986b957e12d1335fbbdca78c6460899466421299d91249a345f94e14e8d26ebf9d8a749c65cb0d04ed7f2d8c8950d2a188522f2d24e32bf78c1c45d5607396aac9692d1f50d42afe4214f5127f212242fe760855fc5d0796c65e30b98848b94f1264788ef3ee1e43b048cac41cb074b90b1acc129de2932322329743dde43c5493b194041dd8256bc5f6a31071f70b08cbbe1e8388597d0f195f72d3b90b0a778c1d2606b90bbd0781aae4e1398cb948c9195f8ca21f1917efb78829cf67d9469721e1ca60c3df6f11f61ca4ec64ef87afcef3b0e52a6b62acbf7785988929d1f2b039952ef3baac225e2879debf858972fc5587f07334c657ee58385492a9f1464ac3c3c50743e3285afc588a1b94f15f9a483a165f92942d19879ddf72d20e86a32464ef41d49022eb26f85cb5560349132d83b957e11e5fcac1a499a8c05e29320e8787348dde10b87acc50e5a0ee9391bbd075583f9de44a5a9d3057e0a9a8c945f9670178c0e3aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x302000508000000000000000000000000, 0x8628af4200000000000000000000000) :=
  checkBlock 9 10 17 0xde29b198d9191fd5650cfd7a87f0874bad4a326649a8e0fb4f8daadc210d709ea73d3c475fa84810e89a3aadc32f95a0c1fcf625e973c497ad52661884893987212120d70930d3a9537927979c4465094a9624765ee11c28e852c5d1d1e327978ad12ea52649d1e2919087d589fd5707121938157274e96b3d709ea27497618972c4ad1ea49dc261a741b49d8c855a1de221d6aa53f8e110e70837c2c7f6187e93ae1918c31c21fd869da0aac9392721dc2e724e1064b8fe9d709265283595697212a543ad65eb308e9ac7f7881fe124ec6448a1251b9c4a4aa4c8c33c885cbca384bc55a10949ce18ca5c70a12e758841c6428d4af1085c9d4a42e1229425a162fa75c2e759842d3aa510b48cf62163fa32ad3c844a953b1d0972a824d668ea0e7922ef94eb84125589eeb64652724ce1958ad85c256a8f1c22b4294e18cac52e13970ac4c17384bb8413aa58e84bcf43e93a3cac5c2935a9862428e9ea24307225862d5c27924e7a9c22d54b1b11b464c3474de265212d4895284a6433726f198391d07d90a9428cbee191a7448ca59e899244896184ec850b7ab0556ef09d60941465621828955917598a3126448d6ef488f115695c6495c2c4896a484b535bbd4a0caa52662ce361cf4f4dd5695c642acb3438b3091a6a751d52c2e122acb30c12ce5e8d86f8bbf490a3a1832f55849a9636ef26e7782fa94c15196206b48b044bd1735a95562972f59c2deabf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x102080508000000000000000000000000, 0x208628af4200000000000000000000000) :=
  checkBlock 9 8 14 0xb52ac2d67aa515659859d656a1deab182b5488778ef4ea64b552c74608c12ad3e5990b4d57f131822acb129452b067a14ac12ce3a0b3aaca4599e53af505f9668745c978e127c7f9cc4c4e4bf9192e7bad9270b12d6461633949d4a27d831325e478f6b34591724e17d0d5294325e3f9f5831324e1c45884f4e94ae197acc22e6b06d52c34fe2c4958c89570afd561627315a58cdd1310e9396f49d1eb315d0a55991f393685293c872453a8eafe164e4972273526e5ac2c8684aa269d9ac8c4b8fe1569528cbf85c7417f0b2ce6a16339918304e64bc7667191664e8b356845a54b328e3a58c9df70911e598ad2645698c7f16a5195616b0b5fa441ac7f3485f9fc934c8599ac7f304349023f926bf8ca963a2acad11942d16a52fc519262acb53e88cd344cc754ac12ce260bf5590b5192ac12264797e10b46583132ccfa1563f93f4ce16bf8ea944751e5fa26b50528f7374788ca962659ab612f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x106000508000000000000000000000000, 0x2086a8af4200000000000000000000000) :=
  checkBlock 7 9 14 0x13997c4c1acf22253a58c5c3049d448fd2c429cef60a94a0a76aa304792744ea9b091de41bf6864842867f384fd8991b77ce43bd821219ac260e7cc9c2129d2560e46dde973ecdc0f33d60877aacb130643051353be3a4e53a0d2a51822442f94a9d779c25909ccbe167f891708b10f2529fe9d13a52d55de6b21670ace3609ca9495859b49a8c12ce169d8482ccbe9d2549091b26f1d484f284ac5fabf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x102000508000000000000000000000000, 0x20c6a8af4200000000000000000000000) :=
  checkBlock 10 9 16 0xbf29cad1227f8ab1f69761825d567f29d4ac10ab4a87f25d5a21c2b52eff58830cff82ab52229c9ec648eafc52aad832107f9eeb6539390d61674d8da5e321fca724f0b1c32306d5288ea4e6d5892756c655604ac669a6d0e71d5f91b48d270b33064e5fc75f7090a725e9f97eab4a8608c161aaca70e130cea3854eb34cbf43f62615653c4cff4a92227244c1a4da60c661290d354a18652a4438c645363309102558fe7956bc41169708b9ead4f15282967a86ad4bf1665896a16b27529231b03ea94a759946f1028f233eac5161327d59bf6261deb10b13ea1ab521abf04ec6499adacc1f4fb588a51f56a49c4c93d4ec65671b0f617e9929aa559bc5fe2d426486ac57e12f395abf5c21c204ba9632ff3869a6d1220d65894e59c648cad54b3d0535f6b19c8b360a0a3856a7d06b1fe5296ab39e841ac4b53ec8408952d350509f5a94659cf62629452d353d7fbc4598bf70bf692851820a745c667a0a59ead4bf89a1a12349e333d1625a9f50d7f8378794b9c485a46bf29b192d6121fe48cf497a3284913465fe939b5e22c44fd66b516221c479f56b0927e13f4cc357e5a859aac9793b85fa12f78c4c0ff89a0e6b78a9483025e4f0548897a5d4aa7107828539cc8729453a2d2eb107ec4d099791b7f848632ff21d2e21cff1fec12a2a578acc3bce61acef52dfe89913058c3656e17e88711d52bfd13788389b49d07e9aeb60b343bf4e195926123850914b131de0a6a165f195292270bfe36bf1fe4a6427e82fcb33fc3424287849c2fdb49133fca50e1899197fc6c3e83e90e52c64898ebc40b34bc750e24739475c2fd3091b2168c8224ea7d7ec4c52c978db84224b38dbfe7a1f27d06f3ec1c41cf93ebbc1131d48844c754aa70921ad2e4388da154ab393ad6ae13d5fa943fd4a9124e5991d2267d48844c9d1d528589f4b370ad416b133e885a6eb548cbf488538d6ab0d6bf2d54ac10ff0d25296ab323e7a4f42ae7f131054656658bfcfa2acb31fe43ac40fa9955a443fa16c1093a7cfa2447d2c4f2b58ec8408b8cd34da29a38646ab0ab45c64fa5a82ae6e91d748c8ee51a5c3855625d1b465235ac9e3b091133fe7a14b4d368528fe48aac3b9665594ac113d89a12b53ebc45588925d6a1acb32fc30499558b33056a7d8985fa5425c3aace4eb58489911b4cafc44e6eb570bf69293 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x200200050a000000000000000000000000, 0x108628af4200000000000000000000000) :=
  checkBlock 10 8 16 0xc112a509bc1dd0384845a3c17d1ea140de254ab48486f43d521f682a3d32214257053ecde87a1d42b30ef3986d22cee2549110e4aa84ba0ee83a069524407ed2566a9959074a8fa41cef30522a137aac1e26d20a848fb23de2f95681dde313097c24e53ecf146a3d4a22c7d87d9a4ba37aa40bf193ec1a5ca8494d4b5e31346a95662b4264a99f84c96c8b529dc20a89cfcee7abec0733ba94c1729ea81bbc1e269458e12b4c11132e9eb352267a95aa546acd567f09bc3c817d90f778ef0eef143c4b50d9fa1efb10f3bd1aa35481ae26f143c25aa13ecf135a3c950a91528d7d8fb44de2a35287f1f61fc7778a94990c12a479214de4961ea15983c67e5f3bc7f081b05ea708a986843df72d848f525b094368e5d0f5878f512b2d848fb4ade223ac172877a8523350869a5220494897479508f5036d35f7090eee54a9bc8192d46dea7c8f512543d5248cb6124bc1365b1314291788f11133ede32d72a95568907cab5de0e5660f540e1e8f10a1ea8f87acd1a28cfd10f529fa7ca144fe2613989cfdfa2cc8787bd5f641c4dd2b59c0c09e54c3d097da0e1827ca3b0f779073ed0f59bd55643c55c64304b3818c12cca987bd47d966479de41cef2ce5a28c8760be42ce72549f2fd50a7410f34a1b2d26286a1522478c146ce54252a224449bc19522449dc1acc12ccde47a1e8578905119a5a4e2cc6f43d5217c8f4bde32d091359373f8b329489bc50597872c65de7710f4150d368f18390d094b9632789ad4a1bc46e332f23d0f59a1412a51cc4b33be1ef54681bd0f39a448d0d6979de7f1e206952a34890e539a565a77112468849b49d4abd55620a55c6ca30f1414a32ce572714349e4307236788339dc859a852cb51b274c1224828852acba6728cdf2f042a965e829fa29451a351d3f5e28f11aef0c13e6320f9828429bd2a51cddea25af92247aa0ac177c3d42a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x2002010508000000000000000000000000, 0x108628af6200000000000000000000000) :=
  checkBlock 10 8 17 0x43889cb526890a547877a25470f03b91250c7444942a37792b3d42429328e3aef47b9c7784291252cb50f05d44a8c4494a935088c9caef10d4951e294e577a8c40d0924a50a951e898e577a4dceb1011ea34f66f034e8a921ae50be2568744cde24c21d0249c4cfefd0fd3965e12b9390f033944394ea93786f09386cdc409267295313294ff2d1624e83fa5f3972c65422423961a7aa133f05f272877295224a45dbe1206990cae4e09d96a4249c6496a430d81a3dceb309d1b6620f587a9c4b61eef4488b26e7f598773bc539de8941c509524eacc1dea91df3f44889cbc3d53a549fd67472e82ccfaa12127e9ca8787e922549032ea849996a244892aa71272a4ee48877a334d3e6063f50323681cb47c8ef98a3b0f7a883c9c7cc0c43aa5429d37826eb393a0e095aa50e89acd079f9bc4b62607da5c4c7e9ca5895287599fc9f81cd530307373b9512839f2ef49859a0f271ca4e89308989854a4c9d59cb4df3f10e4dd133b8e51ea9d29cdf2f03966e9fa1d275992f839190fa59c243b942499cee5899fc7a9424ac3c284f910f7ca329d9690f46d529092d39c51ce6a5c65caef52aac4588b97893142e5838a5099a42932154b193e412e36728a53e526a1778b12748cc0d0739c5293a2947b58a2c5080b196cee071941e6e3e490c1e4a41c8ca94f977a4d1e41c22e5ef90a143d165584690a8f3bd26a5538978464f33741cfe3f439e570347cec1bc486068f9592183c9c50837cfd2624ce7928389fe32870ab4684094a7f5087ecdd070ab3fcfd2673c4d66b508dcde7687884cdca7132b196853a444abf5ea242ab28cb32d492c25ce4dc52a0f213f458a3673c252608ca4d6b1b07b4c8935889fa4d6a48c843d6c60ea6589bf426f3b8d8b341c52a0e9110749966b59090f4dc4b66f137e93e9646449519a6c24b5083c664284a4cfd262f50b13c8112a546c96125ab9cc2264465ce1dd627aa94a71fa48a8c2e8de2427f52aac2d4fe21ca3a6562b31ce9fa6e4fc3cacca59092b036cb6631304b662b33e627377e93713789b9e12939c82654a4b61e4ddfaa7119528a69ea86cee3625ab129dfa9313b49a1e908937ea8d0abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x2006000508000000000000000000000000, 0x108638af6200000000000000000000000) :=
  checkBlock 10 8 17 0x379573726e55cbc82acc2c66e28d2f1379c97ca9558255828b2a425a8c574be54aadceef05265a495f25d434524ba86b04262951827c846a4d4aa797835a8c930499567d98cbddf39b1885035a458212a53b05425883e52242cb43e4bac112a53ce54a9326e35a72a30c197ace76bf1822ad2724f2d08750b05121cc8d274c10529cc9d24458a26a260c744e86f0879fa951239cab588b182cb552182ab08e9bd56a91de28d524b53512a1bd5260bbd5649566890ef5188754854bbd56262609562354aa321d7e042cb51dad9f65f2b652c95669d1662551254a9e7229c518a555a44098a95569153cb498857543319c85f95643ce47dc9c8596a7424e9d9aa722fca796b05f30f0a93e51e049a851252aa487b04035a265a7321d52152286532d52844cb582ab778ab4144745fad84ecb5f250e4b0f59877a4c2f93726e77cb5269124a26f391372ca8647cb6529d052aaca34889ba1f390479b54a122a1519572d4ebe41943fc5d0f96892a945f4eacc17c4e94a87559464dd26c15fc0c5383ed125fd355614e896092d1461126f8ea6afb5487b06b3ed0f092a127512ab21e1f650cfc3791e49a250ea91137d9565f8fa07dc9d0f9e97c49df7135090f54ace72166a91661628912ac12cd4ea11279b858a9e1eab0a32c455a564e8e854cb426a89519633715651a561efb2361431d9ca1abf98bf45494e07ecc52597a3566023ce66f368931ed1aa92c42349354962b3828226c152a2c43c8f4486558a8c1033989a565251393858cb61eb37d828e4efb049c14a31264ea551e89aa44b47d448fb44d4ab124e07da4ac4a34782265b314961e89acdce24e49d665393949c2f9377da24b3899fc28713226b3968f930449ace0b2f15b989661399bd64b1275277dc3d56274b10b392a36e705d4ec3c5289d5991b023a94da4ec96ba61046a9d2a11b309954d0611e93f36a3494cb54a2aa3ca8c529f260aac2f8fa9da26b34ece48d89d93b5b519625589bca4529672597852aaca38bc0d7f09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x3002000508000400000000000000000000, 0x10c638af6200000000000000000000000) :=
  checkBlock 9 8 15 0x4493aab1125886f51bec3d96a568872d5628f26e28e721467da25e2bf162599462c4b32fc3ed12a3318a93c4b50c21fde2bf3d859c4c78afc44cbf3c6ca94a9c2fd6a489e2891462256a5fac65a691195581172fa6c4de2163272633f7d939226f15f853c645891346bec2a512f10da46d6651afe7614eab21e97afc9c92f789524e53a58c642cde20fe44cbc9d55878cfd375fc4c4486f8984aac49d8786d244f15fbee5a771190879bad51e10e9bad51925eab59859c944953a4955613a58c95673745d7f030b32a65e2cca72931313f958929ae272d22621ca997c65564b49f91910f3797acc1be5ea71479b9378c8a9274892c64a8f5a8599bc5192a8f4bc2d4a74ae5e59c64262358fb2f4fe9a1fc35cbe5b1378896c4c9c848c9513969134ade32f25692a069896f257039d840e4a652450e1f36f4ee27375fa4c4856a588b19b8a32c5215984e46d25d1d0350d330fe1ad4659cec3089181a1d7e1ec549633710e87acc2acbe277434dc9e23c8724cf6bf8c851eba51c98a86ab262a3146b39c88924de2bf8989f97c464c2449275890e11e26559fc254a3ac9628f15f44d3f9cafdf6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x2002000508000400000000000000000000, 0x110c638af6200000000000000000000000) :=
  checkBlock 10 9 18 0x1333144c9fa26ab10a60842a9e63190a79da26b514e9da3a10a9989afc2c4bf9da3a132bf89b9c4c65e5993726f2d39d1d08ca9cf65985665a8ccdd273b5fc6c25b370909fcf6e7478b539d6625a60cdd7e4863b03045bbcb39782266e779ec9b9de979374bd0da5a72935f80f73792ad45aacc5a8930b396c966ebf8184f65afb13d4285d2d53b19878225dea304ee6f0d2265a4e53abf13d4e89d96c3e62147373eca741e4e89be4998fb938a13049ccbc50afe261a4a94a41f4ad4fca93f8935fc4e420873fa2cbf304215429d9cf31116608a13065e29c9cb05215fc4e323ec49c652b4844fd0f9491252c4acfd0f2528946cc44a54d304fa3ed2b46c9e6a26e4be0f2917e3ed164dd67190a3afe322fe0e93224136424386d5f96526f194985960f212fd4e44cc451852c8935d24a729252652958388b2cc8928df7270ca2327f5682a51a4c916ab2fc34acc21c6f988d65fa4ca7268ad06b50aac932cc4581ad56569fd42a1cbc4dd07aeafe520871748d3facc2690a4c546bf2a49144c4e5a26e8bafc5fbec45852d572d8b8ab2cca99f8ab73c4c4797e8c896cfcbf89a4c8c82fe331744d2796a9c2529128d7e1173b11e5fcb5f645c4ee633f39c96a7e8b9cebf89a263af104adce87a2c937784e45994eb59693f7d9ce7f868c129c1dc871ac7f9784ea52851a61eb3043b05161fd66a118259946e709e41ca73f87324ddeb58c9073ec87acde21495992b2b2425249515b21839f6f19389ca4e78a84e706b7386b50aac93056cde5a90896bc64eb3044926f19692d0fef190cfc166539124c86f50ce65a27a0999e9fd4259ce6322524648950cb5e32f008ba19cd56135432d14b96a7a4f5571912db7a964b532e790bbe262265392d59bc44983492a4d1261fd663bd4e4aca48d9de8996aac1f4893492744d073bd26b5090c1d172330f242ef35859264155562d56677a250e1deab4a81fcef23cd34907f898185167f7dce562a1035becfe87861286959cdde26e8f44c1ce92ef5a89ebed822746b59b9e3ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x3002000508000000000000000000000000, 0x10c638af6200400000000000000000000) :=
  checkBlock 9 10 16 0xe74995a1ed6213f49aa4ad16ab195a3c12727af892cb61ea7126156779f9cf130754a8254d30f589ce2b51644c44e7e2c61e7712ae7558879ce47a2546fb15a15ab1234bf3c5460eaad28c5597eb108d56817546479e4bf58cecee0ab6093759c66062fcb11394eacc0feab28d7f130bf2c53a4a84e9624d255461fc227474fcbebf55bedce2d44ed82bf2cc59982558254c151ced7f2b12b414f19f8b120ab53c47c982ab156b39785a98259cec4ebe57f13499f4224ba28c95408f105f3f9acfb0895495a12d628f156bf051b0495449522d562699681bd5625a7b0b132c9c599562249d37c4df73f0449f2ab22e26153052ad672f1662c5f62cc5893afb96c3c4a93abf3b8174f68f092cdc37c14ab59cbc55afe061ec162ad47a32b31592a432c9e7efb44c5593abf7380a91acf9559de5e3fc4c4ad52152b539d127ca3c39c3eaad62089369faab5487f08f93aa56ab31e2112b1328952c49d2d656bf49a1c5683db9d6a234932ad4e11ea3262ab5f8bf2d4ad1132d0ab44c0c93a5e14f3b21d7e93958608c1539132d05fa054677152182a75a9562d451cdcf15fa4c0faa328e9baad7ee78985fa8cad078aacbf2d51254cb427546569dc2a51e0f6ad4588944d465642b60a899fc94a26bf55b9df691 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x2002000508000000000000000000000000, 0x110c638af6200400000000000000000000) :=
  checkBlock 10 9 18 0x588792256a078cfc73a26569326a7b54a3c3d87b4c61efb1569b852d1258cb47dc9d1740c3ab9d1e1ca829e25504d37aa4309530d9f872b9c4b5fa78bed1987acc81a0a095acd43371569578afc90a065a93f274a12c444942b572bbc83890cc453b042ac932b643078288923c98850aad12fb0a124c6f2d55707788142ad459570709bab5160dea155bedf2272bf4842fc0c4a4a93692140c7517e933d92d24ea11de53a4e93839210ea4994f2960c1429d1e39d035f8770bea17dbc427e11359839bd4227eef73907112ef498893bca701de795095693a4c1d6a03e9bd4273926ab28c49a9d82e58ea4427f4b599822cc22cc124c214deb35093f28459a4d573716616658cfe62126ab2d5f3050a4c9c4ed6658957319fbec2cd325586f28c9aaad422625260b3f13a4fc9d305424fdf33749afdfa14241d26b53041ce8960a8ca4877ce43ecef9ccfd121379fd248cc860e12177b9c9360aac378a15591d0ab9b9f7394867e3f49ec6505979ceb3728ab24c1bcab508ab49acc4583f926a12656605fa389537a843b9662ccfe9355cfc0fe935a946112a111260a4d572f040a8d123f8c1255560fe30a8444932790fd9893f8ea5295b0526bf7881fc9396cfc10549aad6609d2a5567714624f2d24e9aa85565f0549bd562c4a49024dd26a12a4feb39f82ce73570779ccb44b5667ca6305978a4a852d0429bc44cd542b30a14b672428794b4ca4153910b2d95a4d7efd05f559265981fd5a8b089378fe49aac1bd120ca7f49ace7e284a92ac24d521bc93559de5e0797c96a4ad82a112619c931fd42b325650aad7ef13bc5896a24d560ef5a9ce9312d979e20dea14b67e4993f77aad120894694249aad822ac9307f2acde49cfc82842cb48c9fb399b9572f59b950e0bf3f25a12d39cfe0a92a4e4344b65e77b06524b43be9673b0642e53e45695224d56152932b40be6f1212f9fd4249aae7e28c5aa4c41d4249aae5e12d21912a129c3392644a8c7385d0fa6f50926ab5fbc52313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x10000002000508010000000000000000000000, 0x2108628af4200000000000000000000000) :=
  checkBlock 9 8 17 0xe987cb50321a74c4c41c2552efb9392d2d55309083a85d284825e772d549def5043d3b454b6327a9ca16ae74b61229c0b351c34db2d2d5524b49d21eb574b84729272a56612d39df72721e8296a43c87bee5a819cea9848b310a84897939fc713bc435065590d2752ea97a8bf1cb311560a142c354e5fa5c4348f46606899ca2aae72fd2d84acdc347021efb3da56739cc39a07072261239c0e6a193cb4ef11341e4e9d25a8693b097a896a1455aa439e122fc39e4aef87cfc4ea1243d16285568b850c349dacc1c3d53a21b0373a325f942b370974878731f62acfb2713e47aa61214581c649d88b73a5b0921e22653c3d521ce5f92e859082fcd33b4b61239c3aa5cab72c35c3231058192121d07899554b49712d2d6867f0ab2d60f2720a5a9ce12b052d50ea98481fd2790a14ef0a13ea749692d4a93aa97a84b895a26e7729530d1565f96b0710627459b9ca12d51e5052339d1977c0c2acbf1f6aa9687d2756b0970a4c4acfb849ea3bc849defb20e7d9df0faa8428db0d24e84c1c3dbee5a8c890bd519232b35087aa150923a84a1a1c30d96b9411b96bd50d4293a385ca4b496b855184a4c43509395433fa320db0921ae570acd7e27e41e5b3b39434a0654c242328f8190ae112772a12425c28b20e26f0344e1a728e12a48984a4d6aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x200000002000508010000000000000000000000, 0x10002108628af4200000000000000000000000) :=
  checkBlock 9 8 18 0x394112a172a068120a20a9781a4c14e83c850f3ed5211d77c8414e83c850386aa60a20a7d43c4ec0dd20fb41d1727106475f67f056c8e0a8e90eef72bfc9c843e5a9086998a14b58c84ed1eb525d522731d2730d72a948690d12ead8c8835f814aad4bc652783883c6527475f614b191fc11e408fe5f9cc22ce629cfb2fc953687b5aa9632971f614a7da3e1ea9968bf4b412e419cb515f9fc1fea74b96a55c9c4ec9194b39308e629c30afd2e14a9d14f1d93c645a95641893c1e7612ea72ac8f21ca592aa5261fc5592f073fc95883a5719414d64ecf68f097232933588755afe062327d2868f11252843c951955a36bf0791b4e593a5a2949712f0548e32fb73c249690d9094d4352d3ee1210a5d0f3212064bc2425d03909d284a744f53a9088b2ae127dd0cfe1f69d13aa69f709939217784ec3c87a124ea5c0f23f8e6652751e539124352f4704163aa74b9f61de83c149d21efb41bfc25d0796841a5c85255078290973a4c4791d0f68f4b9cea554bd47291b84a0646cab8793e17e567f884a4a90d345589dc0e3212e93849420fb217aa742ac979090f2ac41a5e12285cb0d83890c8d074751903e90650a7633031194ea4a3d63b0f778869fe972d4ab052a5c9894af51d30d9692d20d522b72d5ac3c86b94919fe27d27095391b39c4f9ac435ca8487923ae51cf093590912191bfe369312a4b932425fe4850a485ea424ef0b5399cb071ea4347d90bfd267b090c350f3c90d728308e69384aad7ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x4000000002000508010000000000000000000000, 0x210002108628af4200000000000000000000000) :=
  checkBlock 9 8 16 0x10f415ca81a0481a4c4861a4ec43e324ca844853a4ad191569950c8c4983cce4995096a8910a2327f2fd260f3390bf91927192469950acdfa4e4810a3142937ea2420ae593a322143ca0422cfa937eacd0f132061c47f5a81e5665fc6642207198288dc64878bf206972ce328ea749187b25e0a9291987844bbc4bafe06b5748415f65387121e38a1d672710d475f67f0fb8e88b25e0a4750eef7289f21e5082ba9e468b09329d060fb235a9315f9ec4182dc4ca72270f508a11451f672795f89320ca75aa2486a065aa0a24c9091b8c9a54e2367b2b7032844ea4d7e247310d698c648777a5c3c8832fe32107032147b4c82074f8ca0cbf498890f29911641a2719508712843cafc830893aa5d0eb37ebfc9381270d8d9fd0f1123ee9243d0574c9d0a12e21f2743566779e64243c43c844b5f681859c9e1ee93bd3a46d0d040c3d0d0beb39687fa5cb3909e45992b45d2d8691b1fe40c3e62897ebd44e4893fa32090bfebe8ec656a7a93a3fc4983fdf72750a1f1d05d15aa12d4ff0d72a94484f2464738fa17f1b8cc84127593c8a0b9c8da84ea52b961a12e5aa73193d43e83c93b3b1065f83bd4a7d29d6a938c9eb2101e526b521abf90b95fe22447a32b30f624c7392e8f3fd67211238e9d23bc479de9729523071479fe12e8f3fd06b38ca7404ececa19ba3c52bbe32b58187f97f1b0b3225431712d2fe362262ef509ca86461e51224cbf24e48e727fa85671317e4b88192e0a1919d5067944850c8cbf1427d4cc35fae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x2010508010000000000000000000000, 0x4210002108628af4200000000000000000000000) :=
  checkBlock 9 10 17 0x2a6123c93a2fc8c6d1034783290b2d2624254f37879fe21a794257e9717e14eb5039c8e12bf528a72fd2e93089c3d064784b9428553a8c17f2189844cca7f9e44cb952d86873a3c51a0c8ca1a978484990d7392e8f81acc30881bbc84afc435ca96a0684a241cd7e50a9526206435faa15184251e5f8bf231b4779095f84251e77ad4e7212bf52a4c4264648d42a30a78493a5081194e9528381a3dce48449c257eb325cac9d842c8c4ece925a5c955f873907134ac89a76295fe2326d0fea51d87ec8c3fa9424737869fe74a5c96bf498739427708792e6e89a0d4625c8309372afc498e55081a4fe9320d7e3b59c6c17e1e10abf4b9122630f07ec3d12a12947925c43d12529de4bb9d4610d5f9068908f44dce3fd1b5fa944ed7e97498285062752f1939c3951b8687724ce784afd666b02cdff21167090892872d919eb0f4190d23c849feb34b8112a787cb49d10ae521a89bf542226fd4256a14177c3c21f1390898a43132cdcb0d07d4354a9185f5991f0973a2c9088ccb44492ef58782ce4287bd42856677a1f198182552d3b92681c8c1765a3ea24970970873f97e93368fa2267722674b9c934eace120ee206b38c94617e4cacca325e42790613e92e1b50325ca33cc241b5064bc7f59aa4226961b4a74bb961a27e93285033d53114e13736a4ca72857f0d08b36891ce489435427ac4dfaab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x2000508010000000000000000000000, 0x4210002108638af4200000000000000000000000) :=
  checkBlock 10 9 20 0x1450ff0d1270511610a835195609d9cc6499077c64ae5197e08b9093a5f55c8c89509052d436a2cbf28526fd1fa1dca1989191c4a9598fd2cd023945f9563c8b544bf5268703f52f2748c86bed1e5f8ad4348cbf61e24e45a3c7f2fc3f5435397e097389fa54d6c54a55f70f9684192e8b0549fb2d8789793bec1c4da5687dc9c3f54e194e97dc3e5aab3ba062ac972fd2621e3fc4c55afc5343f91f2d9393f2fe46fb73849d47051231234eacdce0f68f499c48989ca0cab24e6211693599127f0832d4d2414ab2d4bf49bf4fa1fa9527459aa423d664bc0c95a329395a12e8328c8b968551c4ee81a04418b34b8fe0e212b36c95532f1fd56124399c47f5fa4d0f0921a4e5fa27650c4cef3ec0f6b541a4e7e12b424ef829f68784eced0543dfa8321a5693a027676832fa2c937ea84395de55dfabf98822d424297c7ea1a1098ca4b3b21e3f50d8cd0c499432b39a9c1a6128ca1afb09d38919434a17eafd2e12ead054c6612819ca544adc64bf90c34233091f67f06d419f64baa4e5868e556a1c9d07f86899829f566ff0b58c88da428511b40e3244ad4fe11247b9c9711eb5548236893fc35ca047becada4cb525034a5d5a194bf21e5fa5c34ad65b1920610d3bab5034b96625c4e92ebf499c41f67b4b8459a4935a83d9a48d8f6935f9192d4931cdce7f11e2cc937383bbec8f4b96aa984a949892e13b3155829d0a84cb474a756621f2d14b210734494a4e89d4bc248291655c9ce202ed46368521a82886acc973cc8444e4225b1b74a7425d059b89bc6d7e7d8e7226ab3ee8614f2d39c25ca52749596bee4f093f89d77859a3c9707b47966a50832ce1e4d0ab3d92e59a743c8714852e0e241a5c894c4e6242973a8773ed0a12647b9c38a5d4b0d5484352f2d29e50e1e4ad2d86a240794297e54c352f2115249d1210a892a61b310894c50625a837d931152895587b5f81032d39a549d4bc25faf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x10000002000508000800000000000000000000, 0x2108628af4210000000000000000000000) :=
  checkBlock 10 9 18 0xbf20e255572d12a7705fa54e241d52930691b4bf9d877137549b6262b43a63677182854c9422149d0d6418f95090a8d5193e1747f1073a64e788591c4ee50a351644c86c2444e8674d147789aa3487a42ef89896c1c484bb0511af993a85564851b093a5cc1828e94360f1d1ca23646d57272a65e305070755aa2d3e23672a357e395df132365584950d25d1ab5131829e2a9978b52353e5fc25269108d2b44a9572725621e7322d57138387b2cc4bcb48c91996a15ca20f4314217f3512f2fe5b199dc3c2fcb54b68625b2f12621e6d9da3abf8cb961a045cee1e3c42ce7693c3cd72f24e0b559a84ab8794578c4c0d33b2ae1e499e2bf7c88d2d486a3abf21e4357e770da7884ecd646cd4f149c43e6a939de0e03597f434b9a61b2d12e5f855cb4f13891323c9512778cbc50cda4950d48907435254bafd1a9384a9416a938e91a4e82352ea9394a1869f22a446ad4529dc9d10d729164ea140bf52c66aa041cddf2b548dd211a3daa61b2d11624556a18788d10d46c3c4aafcb508d5994a091cec7b46aa61b2d1462351e4f9134ad0d08d528975ac1d7e9384b840f9304d63dd1ca525e1e82836a5cf112aab1f28492f43e1b47055a44a9569093a4f146cd4788f6879138d8c1225566f21e25cab84a327c91378a965a20ae522683bc47892e4b556a38973c4ab52cbc5660aef3b84ecd70f25c1fce14b905468609a49946c9721e8da365a4b086c851b828a978a1e0f70744d0f1671b969bc13b35c3e1a4b835c1d0f78a950a09a8ec3c87c349d21a7786b2ac234d73b87d1c11b0778878b069695891274f15589391b058d9bc1d2f12760e868215664e9ad21236a32561f351e210d429230f1079691af13592aa550b0c968938a177cb62649c2152f30d66a98283bd1d50966a50a570c34968a959a1b051052fc5f9eeb6958969cd2727557079093b21a227352565aab091274959a86b26f3925d1abf059a628d54c1612f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x200000002000508000800000000000000000000, 0x10002108628af4210000000000000000000000) :=
  checkBlock 10 8 17 0xff3bc9e919549054348cba56a475830f21a3fcef464c382c842d4ad2fe321d32325f0f2fe1a465233a43dafe0f09048aac8d1024d0e928ce6898482d4d6973c48692ebf22c43cf9988f122612ab5283a5195a9530f1130970882a1e732a482a3443cf6970c190a1225e1eab0e98ba42f161cb43a4f11de54c14262e94860a839213961b3b7f835ad44ee32789fe4648d20f3b3fe1abf0869ad6a8b5284b61e4ec641365af912d8787b07b4cc84e55fc35c20838e54854b0d8c9fe3fe0a4b41ae32a520b0787a347c9077889d9ae1e7f88c953593fe0a8308f0ff74a1b1b2587f3fcf69761a144f8715f88d077c8dd2b5212bf1824c50d54c148288d84a3af1097549052464bba56a1dee52d4c15f9cdfe48472c14f909754890bbc4b9dea93060b1d276a18978392141c9e2d48d4f88d5fc24243314351b82895c25e26090d12ee95a87791b1b1ad7eff4882fdff0d29a86c1c86b944856a4b95612a73244975fc25c210a1c27f9764241cd6b511238aac465ca7891d7f8c111b1b11241e32e586861232e503d984da4887b4ba3612bf52a4c3e61e2349d83a0a41474c363a0a98d982304e64351d23522930ba1fcef609d28b7f8435075f9cc41d0d484d6484869fe879ac43e329560a2c1230d41c39afcfeab5282293a6b22c4eaac8ca0e7f8bf86b95c220f0d3fc304ba20e67305ff05121414f94f9ff1b03e63221b2f4160e415df3b35840cb4838d89d3052d55c3c3fe0a182ff3e50743cd611b0743d0555bc586a10c13d92f3fe1a43430cab5093ae925aa9838952848d09325683bfe1a12e83c351aa982937074a5ca94ae2e14a7f27ca39bc34ff1d23bdfebf086be582468c125d53058d83f9348909796a4eab1274a92d54c149a84b60e6b45c9cc6cab46afe1213146a0e8307792d2e469050e1adba5fe7b29e77952204779ed2e50b04304989827ca0e0837c9532d77cecd6274a5254c11524ba3b3b3d85092e41aa636c314638451a34a53593e08d84a941a5dec13dafc0912549d35cd4e2294528ea9117e17dd29d4695122496a629d70aae1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x2000508000800000000000000000000, 0x210002108628af4210000000000000000000000) :=
  checkBlock 9 9 16 0x142fd116f12b42464b96719059a2d1a24c8b909218dba676236931268b50ad41edca56942112932a2232fd484e9459cb3b5a9cc3a4f93c61e09355982992464bba43be1ef982850c34f10e9939df058e92743478a2486b043054255856a2de2f98985ac8c890ad4c90d23526977fa440858cafd322333b26289cb61e060cc61e2b6857fc6410b195fa66422fc10ab325cab35855a657f2d156a17c850c8425d0a0d68b2ad431909990bfc224993f885266330d72a94045c656a274ef3b1195aa4dfe2fc1124ca965b0d729f2112a1095275565f8b35a89d224f90fe3792748e5e7facd431311a558f950c35fae111a8292e43d8212e528ab7ca44c1969e22442b53248a0c1666b3fa344b65e7fa5c608f13942654ac196aacee0b34358274c144496613259bf4f94e9224643bcf99dc3c779330560a0c2743fd327b9887b3fc8ca756643d4a8d10d3490d4150f3fc97ba63643d0d3da5d0a046c15e2708690ff90966997ecac8687ccb49dc65fa1feb3304f9788a5232305f33b879ac4661a49cc18286092e991827fc65fb1b060a0c89398f94e8e148aad42c322e0d2ab28626868ff748b30839ba6b0d3fc77949349d2bf416362548d3e425af946a94235463a4893e446a955691061acc20547314482acbe8d74893cc42ccab2951a418a577cb5f29d04595741449f24e64e12d7ca726b2733177b061e156a11a4c10c15089555a25faf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x2000508000040000000000000000000, 0x2108628af4210800000000000000000000) :=
  checkBlock 10 9 17 0x2a606ef16a06b77ad4ab81843d2b454860f1903ee32a55f8b5090ad43bd7e55a9633074989dc7470c654214afb385cee508939e1e47522024dde7d2456a5497f210bf50c75fe20f21083818938384bc0d078cad4a32062330324e0eab70ba460822cab708ef41d870f5092611f3714a709870781be44bd5630ca347843aad7e0c151a0c51afc9a16a558d67d10e1fd561228d3956a8307d2956a8f13940d227f90e1fe714dc23ce32552afd260c13ec64e905a9ae4a2b2749ee6e8f028d4b0392a361226b07152c64e955afc4f8be2ad7e2ac93a448774bedcf0901c51e77c3d1a046d070f779f6a36082894a8f09c9c24b1f6ff43a0c21d4273a4c20f0f3fd0677b0d5240c40cfe4f9033e4a91c243952a187cdc45e5a3a61249c3a68261cbc1ae6a9f908a949425e6b4f8be4bc9e1f070f94c61e84bed56212212a58da4c2951a1addea30a5305073f840e12a546aad7ef512d87855c1d2b818838e777c0d134990f077aacb330c0c286072d021cc28f81a1e50ad63227c77a32ab049c1e42b511349e1e81a1c24f234b60e2b4e72d41571341dde93a861e81a441dc89b9ca18789190eef2470781823d1a23d2f388834b6330359830c0ca108f43e0615617d67033888348c856ae1748529c31730c245262d4ef24f19a28c14e477a6a91384c350a771308d899c22fd4a18652acd0a49c3e8c1619c248cd542146771662fdf6a530c74b865b0f05f96b0716a41d7f19059a8e3327529076188f041a3d6a4bd66e90499574574c1dc3037c8bf4745facc5fa56077a866f272a4bf55c1c9684f64eab2ccbf2a5f6052aad124bd672d055be69efb39e271b152598b35090712730e0e59cbc9693783bbd5625a50a867f1258384394a6b8ba368d0ab838874ed4aef5fc0dea23451afc74a1412eef5595a59b9c14b0f14a858c8167133ec65cefb24dca12271061318e335073aad22529eb27156e10b32fca57d887385ce51073aac7f10e61aa52a519073d4e743e421442acfa529c426a5f5594a439fd7f5526a2acbfa1861916ab24ca559849e06ab12155a264d57ea512e0d65b55b0e0e44c4bcd41671325557272a5ea21f352a4a7a872713925e6abf7dcb4818f50a583a6f2d25b0f39e5e4dc23e468793596c1c55966f5908c128649a627d848b04e1739397aaac7a8a521e929eaab3b8873d4e141aa42a586738ab48dc27aace2618428cc335089b9cf59ca06872061ac494dae73d50355a4440d561c5264ac81c94f536825ce289a4e0ea55fa342262641d4a70852964912272725d2644c973edce0e149e0f2120e95cbcbf81ad61329 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x2000508000000000000000000000000, 0x2108628af4210840000000000000000000) :=
  checkBlock 9 11 16 0x28291097aae4ec10b327e4eb525e52e32142b52cc9793ec193bc496854893a854a59cb4e78dbd4e50838e88d7a839e5f1d14a25b2f54bd451e6f13a18234979b91373aa5c20e25fa9473c4ce172c3478826567273bdca49c599fc2adcaef1de27e479472b78aa42acb5938a92fde3134388dcac3b953132fc3955654bbd2223a44c1b63a46ace3686aa5eb050b54f9de14a672fcc10f5294e15491d5a9eeb60b5295c2829ea7344e56105778bf709ea731831313f8e9ea2551660c9d562ccc1414968a92fe269112a958bf9da42255212ae4e2568b17e9793ec111650cb626a578c1c74825d0595cbcbf3bc8397e77a463a1672f137969428f2fd1d12d41e329291993be459a5e0d637896ced1aa92d51e10796ced7ef152810777a8522ab25a2872d97a3683896a950746ddebf0ef33877a0e59aac46a865a3bcb382aa5ea0a99ba0eb30e75496a8f08d9ce96c7552ef70c0c235c208ba1cbcbf0a1afe4a45a3492b85562265fcd41c50548883a264353744d7ef922d1aab09722d1ab36088392ec112783a2644d66f10f1899270e26f1fe0e1fc3850e359b566ab1551039191248c9495cdd1a0779dcb4559fc928f6959568da184bccc1cd1b073c66a24b2311a4ba5b3715d4cc309227325d1b0770afd4a12f37395270729a4fa1f5227f1273e87d48b849692535886cdc8390a0a4bc9f20c2949eb3898590919ca06a507d34912975fa356a23c714148296a830839b65a10d90a27234692d4748d8288e9342951a41a55e209ab323c3da0d135acec48c89966e746846acd6a2551d7891310659a351d829d401b51ea53852b2344d1a44d6a12a51d9c2792b5293150d232f7891d0f548a34b382c955309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x6400118000000000000000000000000, 0x82286e0200000000000000000000000) :=
  checkBlock 9 8 14 0x859ac23ce935c3c9522e3a61e20f0320f0f61842c7b8da0e87b0d2aa707d10fa1ba4d7388bf43e160be6b35c41cfa6b9c5deab126524710a0a3e1e81c951ab1236839f60e946cb410735cb51b0f5f939097348c2a35991742c499074b9fc4bafc8191e107037490b49e031b08d5192e08f518f70708951ace8228dd30f58a1411b41cad0f3ed6e2354e1fe3f9de7b09ecc5df0b07f2de6249d4e10b5bcc5de83c0c778ef4b92d4960f0f558831c2e94942172f82cb45b8d7859f67fce45b92529e5a09746cb5d208d3594f2d21642a0e29ca341d1b259cc3c87a2e82917a88e9386360ff97c6d0f9c8494879789720ca774a365b0359a449c9059484b60282cbc53bfc1f4693fe02ef1063ed464348d20b4f4ed1f3f3d84ae0a6bca4e106bcbca330e730d1ae26f0528c952392f28c9570c052e10ad70fa61a030510b35d1aa32c56625e1ad0b2d12e8383083d9aca72aa356725035afc8f0ea4aa5d0792a1ae1122618bf23c4792a9741c21c6b46d0ab392a4e1f49788d2ac7b5f9ac47966a796ce61e2447d29c3ac352515620aef2fe1e1397fcaca70f224b394a962ef8d85397f3986a5c94a024a50d9c92596c1c4bdc28d88730c48a14053ac6a255a4a364a8689499d1b9c83d922850359ee5e588539bd0f5197e8d96ace06a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x202400118000000000000000000000000, 0xc2286e0200000000000000000000000) :=
  checkBlock 9 8 17 0x1f441a0e87adca70992de62262ef41cfaab09525692ab48daa5de2a5311214a91269538b104786a46a91219992146d621f552ef0909224b3c87f8d93377adc4e89754afc1d4f6469123993a48a9d0625c0e6a74ce464525648d1b779ec4cca7918ef4bac5562442ae87254ac06badaa4ab0f146a464a15b90a52a98682652fa2c8c1232b90ba505099428549ad2b4686b4acab48c96a2550a8cbca2c84fd4165615190a364b1b59bfc4c89921e2ce5e8d9290d12b259c8496630b28a4e61a11b339328314e7b92a342369394bbd3a414236570d1075b81ecf2a746967257885393a29d2b2fc9d4b880ab49d2fe4659c95fab902a64299099418e953a761a12159a343f4338793a43ba1cf74555a74ca08754ca50d3f425d525c824679549ece953897932a93f44353321053c851b48ba567453a84c946b74284ea37390ff1d2b74194e548a6aa49587998aaddf214052ae109bd3c1214a9a4f622491256f10da9d98851a632b1bc7f4bcbc4c6560b298cae3686bfd0f53825491276627b07b539565ba242ae630b43dde4b43ac349514e2e4b729c97cb52a4e49d4b5620549ae769394e6f12d9dcbd0f51c960e12b7e9e209a53cac514ab0d07fa16771eca72ac95528d10e878777f9253f88d53956911072d87555a5d66c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x2400118000002000000000000000000, 0x20c2286e0200000000000000000000000) :=
  checkBlock 8 8 14 0x1061f5de539d30507d8283eaacf22adca74c1c86a0a3bd3a25c58a2c790a792a34979622471946cf64ba75fa2cc24a869e51a5fa9ca310b51a55e2216a721616e97599f43bd625b898a8cb183a5483a1624719495fa0f67ec651b42dde9d72ae4929259b877cfc892ce1626f3b27a5192b01152559670b8da0e23cbf45c55946539670b12a2ace65c85fa8d0b2dcb39d8b72aca327699afe322973386c1dca13f90c2c59c5c85c948d8b385c05fae11563d9251d61a122b329cab048dde93cfc794b50ab182844ac4ab2a410aa9978fe5face160e23fc143e81e54eb94697e3f9530d17e415665055628c92a5553077880fa42cbd6719042a3567170979acbf59c2dfad7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x2400118000000040000000000000000, 0x20c2286e0200002000000000000000000) :=
  checkBlock 9 9 18 0x828fb5191eb702bc8c6b3da0e1a43dbbd0707b7d92e3f5de8b568830873da549d10620dd2970ae0af27263192748d7d92e0ab21262e51233ea7474a5dde8b5890724272cac4cbec82a333b1ca449325692e8b5b81ae1e78954419a51b095c64fd034c6642729fab108e9ca34d64ad1b3fa5c990973eeb610f358fe789cb630ff1b9da4566ff2624488f132e98786b7e90f0d70772890bbd070d6a35b841c8d07015c6b43c3d7e839ed52e1070a664245d197ea0e0da83a8d521df213f4f141c4e84ea54f63fd054ba2c8f1fa12efd82a2e83a8d5a48c405069720282a8c203193bd2e25431a3c3da0282a5d060d2989f7192a54721588156771903fc66970108ca5d624cc141bcbf4cc2c466020fe9709990c64a97fa171b07f83bc48b825b17a2a34ad35846a36973f85fa6616fd59b5c3c60e41d0f7d90f4b4458ef3d8ef07745906b744c841df2187a164c60ae52161fa87a1cf683a743ba1e838fb43d0747a8c0fed73a48f82a1e83a5d6243d1b20a87877519067b14707548959ff2146c3ecff416428da1e7b0a378c1d5a25e8d845c3e8e46cfe9721e1acb12a8833490b105909fe879ac20cfb908833ee367f48aa566c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x2400118000000000000000000000000, 0x20c2286e0200002040000000000000000) :=
  checkBlock 10 8 18 0x2ce370d046e8b4186a32a90913896228298c351951b9454846a8c30e56a986bc41f552488974a844a54b3414ba28c5388d59a447792e599ae0eb0d46dfea9b084b895a1a973aaa4892c42a5fe3bce582a569a28c4aa9dd21069735ca30f6c3123539de7d8a2a356628dae2cd86a956c848da4209761aa4b101e5ae9748e42ad82854c14e58cbf44ca020b354c951a1de80cd53a15659a65ca254f1083a4e955590754bbc24a83aa51ab3618051ace4afd54a1658a347e844aac80aa66a1628d92a7505045de271202ef42d562169d5891742d52956b9053f4415527d1522fc8920d46186fd174e95383f5c2a372a345b94e2a5ae20a80a4211f0787a9cb11074661ea961a54d32d059a1e4a82a3211a4ac95c207d7796f050898592ec30ef42e0ad70a8afc91beca7384c33d8ff30cd74b84311ac335ce159aa642054bbdff2f20a928fb93c2c14e47966b949c2fe7ee192c3c458ff35d67197e921494485f70f41c90883c9e16c304794e59c3d0792ae415a5995255c960e90b5de2132ef48c2dd217d94f0f0ab92c1c5384b90744aad2a0faab232b34cb8414e8d8c9620b129e42892ce16c30fd8c8ef87a0e232e149e16b972894a32b31075c97e5161a0b99cc1e329d03ac3495415197f8434f72970aa45b89953861a356222ca330d5a112b7027a64973a8993eacd2215b050fb5995482905778919283a95a830ad6b8ff385672586cfc51986795483db8486a1654b5c3e87d5894e5497eff4ec840faa92c40f6d730dde7dab6428792713759c961624659a2c1ed729d123569234ec9448cb356953058cbf42e61e85841cfe4bab425d867f9f66baa4bf1259083fab60a5face7e30ca33c8b70b9479f66bab43fa16b345bc41054952a4eac44bd325894eb37f8a7132b708b4c922518994bacdc20a74a963050a728e5f0d1670b618b30fd87a16ef13342cb392c1c858995b89d29c9970c341c5223e92a42c9c9fa8787d779ed3b195cb967622ca329c097c656651b94bf2a6164d44bd53251565b94ee587a02e11fa1f60a8382634b53a3472a0e9585b0c2ce168092324a559670778892c2d197eb5e5a77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x102000118000000000000000000000000, 0x86286e0200000000000000000000000) :=
  checkBlock 10 9 19 0x10940d1105352b092965a8f25a40cad2161569741ca597cb6127f972b508b16a935c877618a508b3e87da2c9756a15ff050fe4e96a2752629c9d2141ac792c6228b2064b89d0f644ac50a224975aa4d7244586fd096a9616126a52ac9684bcb4fa0369ecfe49cb54aa92222249706ba8a967a14b2f96ad63625cb1092d36369e93d29a7d9b854cbcbf2de5a9520e4bad4928c324e6d24eb59e8949b5252fc92aa65aa584827e975a84bad42152eb193c452504b9f65e5f89e9f5625c96b1b7ebd430e5a23cb37885292e8f0754794652ace1213747921779670909d4b51e5989714aef12eb384885a3d73255a8c344c85859b0d52a5052acd865ac0c3e8b75c8b3618a95a88b22645b0cb952bc423d351fc07f97a3c932a4a39b8a52a5667bad81f4c2ad294b74589bca49ac8df7098684bc4cb33bc93a268b1ec7796616b2d2a54b0b7ab9c0eab38190322c2fcda2fd527b16654b9e122942aca32e50653c0c558a54d51354c253a00d711b3aa34d3687d2ce5a4b606a97a873c241e442cbd1e8992f44d6642d2725c22d1e599cf2f25e9fc4e121674b81cb40459ae96a5254979e88f2ce5a4b606f55a8898891ea81895cfd2388ae546444499ed52851434191e086a0e0689995565188991f1140d722a430d2e91c4491c0d4e9d09323e4629c41c4c8f4b812740bd54e8f11138a5c24f0b1ecf243a269359ad5fae11c2385352a65a1865c946e14950b8184865a81a740bf58d16064945fc0c3b91e9390aa496849cbcc354bc54a247270ef5594e42c8425aab388fef112717219c58d34fa48e5b214293549d0d1239a92f30e4f2d78a960a24c15d2f4488dc45033dae428cd68592642c1bcbf85a24934cacc88966a90970838da3285a157253822aac852a4a79692d49454d36069d7e85d494588972ce823dc6c918972765e48d6285c2454835cbd2efd0368fa972425267aa5829fa2a42ccde3d9629708759916a596a14516323bca996a1a4f5fb1107f3d8d67783f9ed4e25d67035a83bd0b55946950bf5285f58a142bb113684bcfa972a292a94a796aa44162223c459122c50aa50e13d962979e8b10fe859ec5292e54a9e5ab507d94824d625fc2c589465fc6e5b0311e589664942374d3d91b4bcdc92a172d4a84bcf41526b9789758cb56b091264b9662a44be3643a22975abf5ead7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x2002040118020000000000000000000000, 0x1086286e0200000000000000000000000) :=
  checkBlock 8 8 18 0x50cbc309e30f21e1475f20f4b0b192c3e5ef51ce78a22069235623fcfc4f64b0f7a93f28cafa7ee77097c518a383846cf12154a70cdcfe738691ea84895a94f542ac448512499466f0de7d9fe7e2842e50aa31165c8c2a702950725d2ca324cee20ea524d1b0fd5c96235a8cf64f08e284a59b9fc264a3285c24a51b485371467114b27a9d4a29452a4c8b116539269928d726f97921236f54661f3b0ab709627a84982c5ea5d559fe561dc8f7d8559bc2dd567f23cf50ee478ab3fbee7e0b149aba8d1f41765e222a558cb44b5e30583c9c28cee3595622493126ab28cde13945aac0f27721885185274594e519be5f1313f4bcee4481227527cbc87a2c414f5a49122928558a3c2572f238de4fdf64644b4ba86c1442ac66e7f528899132ea2c992c4915581132fa59dd0f1399791a47bd54ec3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x2002040118000000000000000000000000, 0x1086286e0220000000000000000000000) :=
  checkBlock 10 8 18 0x359f653d25620952fce47355bd41de5fa590f3bce6e1089cbce74990f23d1351ae45194e0f12e9fc90bbd56c3047a84b544cb1498b92125cac546142fb105618b784bbc3bd260939cbf5054354288a5b135581cc39a4deab1384a31c2ab07aa3cef4984ebed46b93d81cd625aa4c444969fa857a92b21afb44d72a305d28e2608697e2677cb489c45860de1cd46222969425f4cc4c88bbdc2ab44cfc1cdea2233b0e6f55390f077a3e565392c5391e630ee53a121752d2150d7a9ec48529415de4ae1210aef898968f488a15eb694584adea8f21e47bed1351825446a1af5426568f11ea744c22c8e42912ef49835962f508d25e8f7aa1ea71121373f9dee74794e8b0ef1de37a9cce1c293a9c8ca22ef47a4d6a12177a4c14394975ea3d54e4650912a7d4588f44d4644ca73bc9586f89827a15de7d49cf4428ef44d26738ef84851b9c8b22677a4c3bd265191e858ca749794645897c4ca7498e72728dbd51f0d5c91305d1cc993b86b42bbc0449ad0da597c6f8983b90d4493a5f1bdf6a324e105464bb3d1f48d4292b132ef20b2796a222236d12f94a22ef3ec147379ca1211651cdcef998379cca39fcadea8f07f7784ee5f0d44ca58e6ef3b839c349507f33a344a8ef3f8e68f7aa9d860ee1f49111151a249d2f84b5e27797c4c2272149e7e87820a733a8fe995086f1fdeafb12a3fa4e24c499dc891bca1077619fe5e1eb5b87a9c385093b913889294b5117a83bb84f53d81f4a1276971324c4994227622e14cbbd56a50a57a8e124a86bd54e042ae49e4aa94a121a0d72d4354a5cac411e4f5296e43477a75725b0779cd4e13d135284cc150d25490a264a9de9d5c9bd262222228d02fd2e832d7aa26b121ab95189312a9089982a941ac1f4a12fa24b14be5a4e92d025526449ce5a4ea65df1322625f139c8ef1fd333985d93bd427632276227aa4a4fc9f9cd2f86b855707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x2002000918000000000000000000000000, 0x1086686e0200000000000000000000000) :=
  checkBlock 9 8 17 0x7c8f608d1628f3cbe622819670914e59896c864a84ad426a6914b2f2fe5a2fe2212d92cc42e4a949c1c9689959a0ead25a49822d725597e770c2934e8930fe479272544d52a5222b59081bc2956337599fc49afe070d14a2c4a109152acca7818b10b196c1c4ed2d40e1a42a9493a068396642ab6420734792a1166d50a06ad2ce1211681a941fd0348acd6b05091559625a8b12fc96aac55aa66211e3fad48511ec30979ad055aa2c0d6899696a5497eab52813e92559ec8b0468fcd63d8a937a9c48afd660a5549175fa4c41424b5f96ac4fe4b57eb3818369633d12582cb4589528d1275594e1268d58be42d5059797eb384bd41ea795397e4987916b2f2fd5611e4997eb929c3d97eab09d4594e2149d4351ead7c82ec8493c14ac85cc94f53e64e7914211a45a9c93286be7f1425388d215261123ba64a72784ca2c46942890f546a9c468853ea4cdf2f07f264a924d0a2a49346afd66fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x2002000118000000000000000000000000, 0x108668ee0200000000000000000000000) :=
  checkBlock 10 10 18 0x212f925a1cc92be424e5aa584ad40619cd4a912a65a5a814ec321f3152cb4b52e6062d4a94b4ad4c42c50a5a8429ed5ab903cab4858381425d53cb4ad52b0e422a492cc47cad4284369fce623d52495f2ad0619ce7a56847d74ad2a4ee1dc0d28b23c9139a9ca99682e9b4ad08f569cd42254ad8181f6762ace692d745aa4b2d49a9613050989f53d9c8f94456a1569bcc42629155942f914b488b542952a596846a9429d522d51617d571b139558ab4a8c316a7327a5fce4a953cb61e27224ca71565ba265b3116a29c3996a9396a960612d49aa4b509da3c73549ec2727d4445396e58cf52d4a84e4daa72dc3daa4b146cc49c9425882c526a129d1a5abe450d31488fa2448d23c3e91a96a4ebe24aa92d494cb53d9989791b4bcbf98d74ae8a994cb4daa584bd406145946a50a577859a964ab58490307f92c84f11222fd03485524dde3310b59c88c8a5519673b9085aa253178ae513868b125424d62a528c2c5165496e254b149bbc26e7f9d92651afc294b14796e5189cc94276a32a6b72d49d670f14628cf62dc5faa4b1988779fc8b28c13d9994737478a92d4b144dde227395fa4d4a44ca30fa46ac567097ab9c89849bbc38a6e24c9d77a3c2749181926a7528539533b49c53c4d66126a727a2429346a3c49c1c8887f23d26b3928107a5a06b930e42752624dca940e5a4bce714e49826d74ea992261269940d729d1324be4a2fe26a990a961a29ca3226bf2ac2fe562a4ea23c45c4d0b3f2d45f9218692125f552fca0a430d133133a927172931272aa864a0fe53a348f04b92a26935aacdfa2944aa4ca330c5a89fa4d521225f55bbc3f848a95261ec912954655afc3c95b9794625f3b5facc4b4b553c3c7792d11aa92d54e28c98a1a96cbd6703089a4d52519125380f32f538f6479172a4bf51a3424d5211a45cbd4eb559bf5eae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x10000002040118010000000000000000000000, 0x21086286e0200000000000000000000000) :=
  checkBlock 9 8 17 0x4e8db09414226a5909ea1f755494a6bd6128d0ff7a8ff3d6221cf3d84825d867512e4487347a961a42489afc86bfc424fb4351e4ad1744d0d3ed7e0ee539f68b1cc9721a7b7fa94868e7849097f8294e64bc245947b0d1a44486a2ef50fb3d92b4bc243ee127fa2e24c7fce49786a944b474a36227d89d4e6123d496a2273ce492906388e652a5e1ac33fd0c4688d8482ec267a9684c622c33d5d22ac4b4e7459572f1d30f8989527485212e72ac22d2a55bd5f72704297d0f5191e30c959f66d4a8959fcff0837a92b22d865ca3d2e21af512e499117aa1423c716194649a3566b7042a268b5297210e752949305cafd2e6192624cc352a1422d09529725d9e8c312aa5038c9eaa24e9573c24fb18617e855289724c61926e784cf4da21295035afd2e87111369113d54ec310a7a9492543fa8a4ad3622a546827a857fa1f21272499cf0922648e62848849ec3690b316183f9dcbf52c453aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x200000002040118010000000000000000000000, 0x100021086286e0200000000000000000000000) :=
  checkBlock 8 8 15 0x9517e8d0daa107b41d1a9396f3b1318392b46c44e709397efb3bcda3da1c4267a435420fb459569529c414da2de1a46a84e612784a1afb2fcef43bfc12a733fe867784792a73469114344349e8710d10711469cd123bd2708324caba194346a4e7383bd422e4e20ca323c935b89d22c9377ae41567f419de0b7214fe7fa0ca73be6211e7f07aa3d2a518f5444ff43d4e8d21eef3d88323c9c8e693a9cef44b0c4a91e4450d499170889ece63edfe2228f29d87433f898c1d1725af52421f74d9c9eb091211769a3888dcee730d26e29c50afe560bf49a1e6b1ec1854e8ba1c451a1114151f2b12b53a2c82bee4e09ed26470520b2109393c25dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x2040118010000000000000000000000, 0x2100021086286e0200000000000000000000000) :=
  checkBlock 10 9 17 0x4441b5de9d0ef88a350d12642942908ab0a191956ef156bf88bf44a92b508712dca31267b262939b67612789d3495a342862647bf62222cfb7387e92e752542ce2250a34598b328d423f4ef2ce22570ee2ccbf3bd263bd2b889b50f0905fa5dfa095c457e9722612a8d98a2c7eaace6095bf52ebf09d436628b1de939faab0a14451a86acd0eff11a86839c24ff43ca689395a63110a746c34f622c45c9c2551649a14469fa869cd120eb0d0b7399095061a2056a42bf43d8a745a352e4345265a8514e9390a5f92e2149743a3566f512d88a124e61a2224ad2186a2f433f87dacc3191e39cfb29cfe8b939133d47da26988da7ac2424c484ba7fafc3489822d4f0da283d97c46cf645cdc59a9cfe2567b4ac451a41442657111230879fcae2293a129310f90a0a2d45d848a492736d3450a344796a9d88a2ddea501dcdb094169a07739e12ef4e93909736ade1a0ff8983595e4292a14f50f615d0a49a75fab9166298ef2dd2a112ef3f55616f0d3f4869fb2d11222477a3c975287796f4d4b52b11348ff12f1324e52e27113b887c841ad7247bf42cc9523cef3484a92e6d12a9d236624ac1ad16ef52c44fb429254b42868f95a2614a8b4addf113ec45a364e5f70911e4b84792f43468975bc35ce14b46a9c534ba5b87346a544250fa19de184730e28546a941ec891cc8b469fa424a52361a977ab0c1d30f44dea505398682d53b4bcbd2b84845a150f21e8da0a84a3c7aa0a24e127193836c250507345d2184829e567f9cc25d0653b0c53a42a586d0c242fb8ba0a08b23d4a5d84c9cfe494495277ac3d130fb89825cf66187b42cec439164bb9e1f211fe9393189a1f0508db9d31368614e4f646caf9852707da2c93939b54a4ecf516a369c48f4bc25de10a20b234aa0ca3098a54a124e0a5c8ef1272b1df31849b4084a1b2b36b0cf53f8851b5fe0c33d4eb0d479094148b2129377a5c25c933c8389d2693d443a84ea2e8525252e5eb0f12398c150ab35b93b0d30d10d4b966c310a5a842accb587a1af50ff8b85092696a1c96b0d45049d5d0ab989ce4215fe6188bd3486a9a9d5cc844385b9cd42172933d4f61029328450cb79da2e041cde370d21f4316e47c5dea752741d4d27aad52e10f7a9427559c25fb3d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x2000118010000000000000000000000, 0x21086686e0200000000000000000000000) :=
  checkBlock 10 9 20 0x4b91e5288f25ca189d47c45031f25292ea156c243fe462067d548549f446533a6a5230e226d84890a0649986a908b2a4fa534a79c409dcaeab29aea62184979ec44db095287d9b449a063888322d0a7d5a87b052666ff91a2c22d727930c52894a326d5091e0a145a94f906d509f64e8192f0956c144185460aa12ad162d52622c8311655a4c1b5173b085416ca20d6aa2c450e10f3b92b889267b12743be612106285573f7f88510a8b03d95d0a935c9394443a90a929ec93a1ef961850d72971434b81c506975a85392ead0ea9d3b81f5069d42cec5a8449f285414fa1f4b58488c919257132ba15729316a1433ecea4296b1316b09438856184991b3591e855cc467afd08d9ed1a0a52e91b2527b115a830a94a1254174b55292b3d0b59e83da2c479e43daa4b5a69f47c94a21ea93d8a2c6d272627ca9b259989712e610619baa6522949712e539863d9e4b59ea361214b4fe9b1143c5354588a244ae2284895c442e48f092228522284ad52f3d7ebd412761c14235f2828f99390708359a0e7f12ebf818389028d87bd65a1ff0d4e90f06d1f60a8688329e06ff0933e91a25cf99389725a8d49cb78787f3fc0ff2996c1ca781bd56ae908b1465999612117133a43bc39a3e123e54b255a830a064ba4b091192a61224a8d5c8f925d869d047a34fb84ad421271359f60db092763211659c249d13ac32d4424b5af8da9346847bed52a509e1728d4e81c438a344ec8b599f71936c249b89322ca346a754a425135acf4153091f4b94e9099296b298685fc4d0d21aa921a899de125529de8f44d26b5113429522956b0f087c4cef4b8a11c48f073499461cd2e8d126b57c8a90795196e8d598a912749d7caf96b3d08f9ea4a5a88dd352d54ccd4b097ab9c2548d274790c32bb434b65649cef55c4499c0e1223494c0c4687f05b95a068d464f6275572d03fe530392ba56a0fe5fa74b504ba4d3a5a8bf81c2440c81ccd3a2424dcb99ca754a13a5292d4bc6d0908d53c0d6b1920641c9792a5240cea1473312e47c6c61966949fe5fc0d4a1114b91e835aaa61a08f56c6c4b91b42c9c10a7d1de1fcef42ab50da3c8409755d1ce204ae0693889b5de1424792f6f1f44bc0d2d56c2425e3212796a5d0655ad60a49c46883939deb5088acca52d51a96a1aa907d29cfe0d71746d0a1253fcb445d0d99cc47f97e77ca55221a8d9de975ac0c4795225282cb4a94a8539254b9ec5d28c7c9033d8932fd2e59984599462cc7b5392b46c7b4b9e428d2e59aa51a41c434e24091a975ac25ead7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x10000002000118000800000000000000000000, 0x21086286e0210000000000000000000000) :=
  checkBlock 9 8 14 0x1ed529528d13888d781c248484aa27093a62278811b196bba60611388a06e1037c0dae275c2e996ad4122b5485fe619356b851c3c1531190a125085c987213a6067525a9097e2749797f0983a95c30d055cb52230d5a2456a07b4bc2455a44c30969ee124892d266444db0948586a505923e1254ab5de30c98c9c61bbc3d8f161a9430c789ee06ad12e8ca4e4660697ad5af0514a25aef978ff4687fb5d5249c49e0a7fb5d6a22f2d434434d68da343bc952fca346aa470ad6061872d0974b4f661a9446d7e0d645c4e5a8d2624b52e1532f1ed6a1df2b46d1ad784bd407178a0aff89a3217e9727a46acce94c61e4c4a525e8789d2952e7b21a1ecda4bd4a46acc11a6d10d52a5cf6bf1053bcf6c39d8599d31312f61c3425f134ba4e70c3e5a04a9ecab4e84bd35312247facd1ae1086afd0f0a5cadc2ff1fe5f93aef3d87b2cc30a1e7fafc9546a94071a69b52a09523dde6d2330d5283be427f09ea32363da5d1a1fd1749cff156ef2264a9464d4eb0e2211ae116a1095f9c4ef3685fc351a9116ab9039afc953d86b0e288afc9546a95260aacbc8d77c6c52d4a23497a5dd212797cb567130ef3d98612b4d1273be363da24514e9a69851b1124e9a9de0da5ad567a24f3746c244185f8e6a599c35eae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x200000002000118000800000000000000000000, 0x100021086286e0210000000000000000000000) :=
  checkBlock 9 9 16 0x103049a5c45a965ab51095abe41033d9ce124884865a849ed0761848487cb58691093ced259e93d96c254a1ad0323c935a90930c54a5a40d2d849ec8b56c14989050509760b254b612534a508f4ba342a662ff3e63615c4257e1cd527b1521ae5ac387bd40f7031212451b0d24e77c15fe08da1e6b488f68d12e43d0346a4eb57a877cb4f543482a42ad61ba4444ea2a497848a18781527b9d8e97f95491146c381884cbc979ff2109784afd4a2347fc450f12f84a1e8890374cb56a06b22c3bd527b46c3deae11f28191140d6a14b2114a5acb48c8a990c44931867fc0e1a1530d3fc435fe77c0c4a836a5a95186499168d4b9f3097ab5c24ca32ac8d5f89d0ee8d619723fc3fcef39b848883ace5ea212f54452a4dd3ac30ef498817aae45f87f3bd867081d47a78b0d1a4e973313d91b24a96c3c399453849ca4f3161c447f8f53a4a36197244461d2dc30d4491128450e2250bfc4a96af5089418498a5a35ea7f9ad7e1ea7f55a441ae22498359113da357e2549d2fd56e11ea4989d28c933d4f6b98382fd2629e7f932a124cf555cbc09135afc8f49a342ea0a4990525ef524d6a4a888bfcf55587a9fcff126735f9ec97a127f8ab3fd0f8883f91b2f11a957ab0d4ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x2000118000800000000000000000000, 0x2100021086286e0210000000000000000000000) :=
  checkBlock 9 9 19 0x3e6225284d24c1166d34926a55ac2413196a95225696a07336cc455a5c1f210f3d9cd2e699da22ad126b512f43e769587b22cad1dc934b44c65696c44daa584c1420a975a8970ea49d137cc241166924d2eb5398ad275862b48d126b55cbf47c92e3d8fd12f095c898c24fd61861c3c911393d92f094a8af9225553123cdb095284b4d6479269722223e1287a956af5025cd3055a89d41420b3b34ad5fe242ad61834c3c0a396ace1e9120a93a1eb57aba40ceff4e82457ea58482ccf2349724ec444b92611a5292eb396c256a7a85997e752a245bd48892692825cd71712f0d445ea791112866a9d2467aa260f68d2752e2345ca4c40a22444f2f559ad5fae1097829199084bab44b912b57e807e9ecab4b9e55b05234952127e90d424fd2b52eb59688c9deb50e12b56a86c845ac24264ea56a0a2244492eb35abf62207b23ca37ea34a54984689d3aa0afd295421669120a77a4eb51de25cb34687b25d6b090f61e48b1ec97a8d6621a890889751a44acc975abf5ead721e8ca2649d254642e61e6759891294868ef8789749e5e25cf6b930c28c529c2973dafe7612ac33844350597893c151961a965a15c4ab848983be5e4d5a84257e713bcda91097acc975aae436a1a8284b9c40da39afe12ef3da952615c4a849dd2b32acea910ea4eb84067559667f21ae197a95421569130c11e8184a1ab911e236ff1570f4250d489864357275087b0dde70a5486a3610da6ce4e94488123c7b4b838572791569159ad4424ff43e5e868425de7fc6d0d3d889254ef61a95eae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x2000118000000000000000000000000, 0x21086286e0210800000000000000000000) :=
  checkBlock 9 9 15 0x9bc252d40c81a3440d2254b5c212ef368f62e448676a51e2d73a65f0511e59897c4dd244c23e132570ad41c3392d51a73a0a3bd2f1525a97ee7898b308d5acbc48afcef0a94b5df1b8187d15654cbc7b25a4b4f6a516e5c91313739a55528d0549b52a0d6a312a51aa4b346b5c227391665aa5ca9ad8a92d636e784bd43bc559672f968b3738709ea6d1ec5a9ea70b9c2fd46598bf52a3622254a512f39e267789108340ad4b32967a6d127b29e2919ce7d039922bf5189dafcf15292f24abf59a361249c55bbc779ec9382cca58dcf632132ab77cbe0a156e914a55afc52a631911eb72562362e73b861ae50e73d92e24e4bc24b97c884bbce907b25d06e135c84821ca549c25de3fdd26bc956a2344ed528485195709498bf17f191fe5faa606d706bcdc50a0d560ee6bcdc7fa0d521ff2143d72e1868212ef445ce8f14611aa33bd4a7fafc8397e508c388884a1aa10f661c45c2ab1c24188f3bc8494a70c1d263bc3be128f73ad45f8ef4ec83c650a17f074987dc64479de93c25ceb97283d92ee71076b88f70887c4ce1206d7748e7048a0dfe6bba64ab51fe43c87ae481b0c25d725f83d9ad6a2fe6a07b419f67554c25ce42446987354646197e25aa58cc0dae226419115c9d481903444f61ed5244572a570c34264ef1ed720a323d86a51137f9f68cae50a44cb93843d8bf496470949884ad43a47b77aac77843bbcf65ab842357ea5083708989edde44c8f52b0e221167d848c24e147ad48ca1a090cf4f70f12e4e45d3dc25de24287c35c2b973b96529d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x200190c000000000000000000000000, 0x82286f0200000000000000000000000) :=
  checkBlock 10 8 17 0x414ae5f0fd1f711a3a66ef60a8c3e47cbed16ad1f211d609f2fd5092b46c7b0f6f9037a4e568d9063db060aa712a4e8691cd3226a9192709096bece71106b888712552705468458f72f2540f6739188b7c8489bc45a85830553887106a3548f1029d1b193ecd63c50e8b07897483a132326f1146a8d5a9f06f4f8308ce4ea342352a82bc54e28489a7e4fbec465f63e542234a18d9841f2ad4be26f14585392ac11161f49560a341221bc7781c1582a12a43d9164bc9f54bc5263bc56bc5051e23e50560a3546a51e22552d2b484a362224c4a85d4251a5f0789a51b4a90946bfe0a0ce751fe88a72445461e55a8d0e62354644d112171d7ea647895a15267889b6623f44e8f234c6c4091b3908d2b65a733c420a952349d359014740f52a8ec46722128d309e33f12a4451a4e888bf533313d88ea6489880c74f22649d234a151c9c20d4643aa496bc4409324b52a468990873c67e7fa34f2103014e88310e41d1d3310e2349ba649d41a7ca3bbd465f2222b2a12128d8295a6d10520b09ae9e211b093c4ef2b88da64952747895e8e236992748d21278a554e7b918389097a9e28d12d8da2e22c4c5de7389a6442dea4e445953411ec89a644ad372ea8dfb1d0a94387d8a9a0a5afd2349c92339cf52a12d91916ef1164995243cfe2608d9ca4f3f0fd4a8fd4753d2e90946a7c1ac938e85524dfa4c895bf53d2471d2e82f9ac9346bbd47114481ecbe3785f45ce4224932354727077c75468992a96aa446485a4f354e89d22d1b49e3a1ec54a1c8b96c0423b2d809fe4be16f512f278958d88d24e4e2549912a499dc8751917052261174d809fe2342e91b1382bc54a48d110874fc2c9793f17135468a1234c21429f1f6ef39c248482669649cbe16888408f3418b89c88b29c939ba0b2f25eef89bf4424794689793c6b4e9051fa8e9e42471d3ca753222273569230cb11294444d63ca344e9424c91a2349d4f9de830ee9351c9c8b84e4ce56867519172f89bc5f2ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x2401908002000000000000000000000, 0x82286f4200000000000000000000000) :=
  checkBlock 9 8 17 0x24e4689512a92a6f278888da345891b27828187314a95b1124e30c6c4e9324a91b177ecfc52857112fd8ba3a1d493a549bc762224b212943d4914c5122b54a95858950e914a9554c4449d4b05a79bc4e94e2228591a7922246dfaa34a95924f0b45d5a24f0546517919193f50b0f17d9fa85c5cf611aad25a7ec15194b8389d2a92448d05f155fa7aa743ee2e1549788898a749185a55129f051a766a1ad4a098a54d65393128289939531b7e82c4ca3aa3421e464bab411b7d9524b87b20cfd4dac893c8caa2c49b9629998a548d93721e3a1ed1aa588821e4b4b0999894a1333188a5415937cdd314a87b58c6c1313d912774e889133314a95a274a952c8616ef24205697d1b333f446952f10e9ad92641952539df238e8a713a5294f238c88cc84fd14b4394a4a9194c642f18b8989ea7ea325145c3d53545d1a29e3277ce47da468caa636ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x2401908000000000000000000000000, 0x82286f4202000000000000000000000) :=
  checkBlock 10 8 16 0x236548c37ea4a14658c960e9d09f5488dc453109d9dc1d62850a78d8a323a5c9629383851874a5aef49cec7b24e0839da9ddf1b8881feb12b6aa6514e58a14556229ac8c1319da156254973071de4e50e13747ce5621adfe2b44793356a8cb924e96ac60e15a54a8c99a5a8dac622a58ca343be4203dac52a52cac9382c6764b6569377c8e2207a92a8d1069589335c9d621fc931eae91262953e6b54cb60e49c96cac8b1250b193a1445a969624d334b67707098ac50a27435a2d4aff24a5690afd8ca5c3d845855428fe9f10a9692788a3446a4e975288dc2cfd0992790b42a956620e9f25ca506b4f9473f03da7e6a1f4a58c8a593c6c539194b966fd5c8a8a228d42c10b232cc972963285c848595148d0b27d0b1b1264c849c1d0a10a47a4c53a8d1a4ec519ac28c939fcad2e17c7f27c214fe47ced1b41c9d630512125d3e4692a11aa50e2225069f5189512e8b12a22c3892a793d911267074ba7c0c29527d161168da22ef51a955a266870faa306b7ea1646a541edfa8dc1412b1146505458939a49f51a95724e4734851b10a9f0ef28a5a9713a4a9ea3989d3da0a1532d49e0e0f24e97d3e445192329d4ba0c2f89741c870be5ca951e17c9741c4cd0a52c64a94f93107946cbe8529aa5445dea358842e4e8da7c8da8c42d12222a3839194baa442e2290a3620e8f4e9521278cc1d46485193fd2eb111b49c6f2368d47911232b14b91111e4fc6546a561bec5295a5c8a32a4ad0c39086751916a58c8ad056cfcf61f6b944967177e9213ec7e93250cfd568ad2a4a71fa52952b995c744f9525694b08ba5a1c3495253c854b197f9234960a0fe06b8ca8d056192aa524a8cae449e4a0a345a9632ad24a2569f6182365a934a92d1268f25a9f51aa60ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x6001908000000000000000000000000, 0x86286f4200000000000000000000000) :=
  checkBlock 9 8 15 0x52cbc2756246c24469621fc8d30ca952c1c23b0b40d4a2068d2a45290f0b6188dc0d091f223d870b588c31868d09749e0e8da120e68f24a4aa4cb385ac44949583845b048730c61a52952c616a596a848d8539752a3a87f22c3f8378ff2585a8490a4e474fe1432d47616c12354a236a701c4ba6f53a548d12f8591aa1236254973f9032a31b4a51a52c4fa5f1b40e16a56191b14a4291d212f9294b33ec9c10a7d50c2c24e39a4e1649d2d3a63a53ca7a96368d58c144a9295491721642d1651b054a252a91074164213f3528e36a56188ba428da3ca1a5c4a9474e95222f430bb272a53e1ff214ba0c8ba428d890a367f2368d03e4a5b7c5e5b0b47b0c41d022051a5484fc9ca952a8d62fb0ce17d462967b25a28e4e39be497588a354885cb5090e2469fa77c6c174e27ea7c17c7b4687b58cc41533546a243f48d84a5d2a26a0fd7fd04859ff398ea34a91292c48d849fe9723a7487b28d1a53cef27d63310aa7ea5a42d62b3024d472784838c9c9f8b89f4b50910f3949e16f94e8278ee93cbc0f996c2c4752796a37059791b7fa34598fb24b2d4a88ecb546a924e8d82748b1ee972d2a6167fbbd4aab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x42001908000000000000000000000000, 0xc6286f4200000000000000000000000) :=
  checkBlock 10 9 17 0x2541072725cbe26a8d255dea3020e269d4baa41170b37837c2c930929ee36a78283dc5de208b97c4d3ab311d7888f7d83e68e859cc1fe26f14588ba26f159ab41550641511359263ed3a2224cbec84c152a09382a554e25c85548888973060a78a544481ad27054b8fb1f6458446772b49c15828d5c842e22fb4647cbc4468ea3e4ff444f23fd0e8b1f613d95a5c1e4aefb88a8d5a9f0ff3992e3c8ba15c89518973e60a0ba8925d5208e9fe6d9fc1432a0aa35088d42c4451aa314788846a7e16991531de85cc622109444d25f256ff829b413f2d8d87da34998b839a734d21731889ec329e23fc9317451cd51a1dea322c98a1646d1751917354c88d1df0909bbbc9f93a7254cfc28d1a3a93742d333188a24495028285251b35416261c40d68d2fa8e22974a859912512845492e49d031d26228e8a194758e8409ec2831d424ba13d02892a4979aa3449ca98d8b32262e23444cbcff898b311aa30ca0cb394b8aa09f2f59a63139a815b7f99525a08779965b131e498912a38ea6493897c961627c938b9411399bcbcef89be53a09f4386b4b9d44392a21c98a54eb111114f9fe2233f3fcf64647fc748ea27114ba3412e7305f9892e9f3c8458e64fcc52a991134c5113a8ef44e6a10e38cd49912e4590e6f92be55aab05f599e27d81be1653acd422cd520a37dc45055c8ab28ca107953ae4559721f75598a0a6d0f1415727b07953952424795ca5c22cd62327d51b051a1528d1329aa8445d1b3d9134b87b1a498a228d27e9996aac15654cd51a608ab3053212e4fc9f25d82a312e9faa42724b97e7eab88bec939253d94e2232b495134b86f4b4b924e96bec5194f1360c152a49ca905540a9ca125eb325432a6a44c4faad3222e85c95f32d182515258ec6444c8312f35468a34cbed3ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x402001908000000000000000000000000, 0x4c6286f4200000000000000000000000) :=
  checkBlock 9 8 16 0x1f68ca0e4448135a7d06c102ea4c0733ca4e4f07212970d6859191ac8349a362044b9449384b053eb902f9a68e2b9fe41a1625d1b3e54e28c6714eff03bcbcff2e9b4859464cbe542ab1465591b3d8f93983d9474d2643dd3c732591949c0faa3a397e4624e5c97c539067f13249e0e8f8885f23c1ce128199c13c8f519f50225c35a272712f09142418fa7f20e8f4983a474c66470341d3f1193892374c25feb113f84842656b19685ca7cb191884a36ab0534ba7b5592e60cb47f0ff1024c9ed565c8ab4b896a12a360a366a0832f926ab16214648cfc9fa5e809b5572305b3ed865c8369c556970c358947070934683fb0d4e13240cf52d18649a3546c1938ab2e49389358c1c46b0616952428d8fb9683b404409471d4b483a3627df6639389729ca110ab322678a06286366d113619f452442cf6367891352c27d86973c65b3518224ca1598f11666f1f64f8b69761c9cfe544499f621586c10d2509821f6670ba4fa2cfb2112714e3f94285a688b14ec32cc59986a10599b522ab9ec6c24d6623d862c4c130d424bc0e3224c8b09560a067f093cb51b37cbc10a939381b582599bcfe5586d08b968fa6f9791c8f24e1329303098d1e3fb0cb9126429163faccde10e599bc8da5a8f5092d2448b55974174954747d6197223ac107d45846cc65d42b0d429f8589729c81a5a9314947a8c19d2645ae451c6b9f889bc51b2567b28c5d979feab09391c8c85f519165d08b2e91e9f3587d27c9512a12e6e8f3f8ab2334d0968d957375388f2ac9690a8da7e16c30be4bcff89830a2c7f24c8750836a0f11116a12052a30c9da4c8b5cb051aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x2001908000000000000000000000000, 0x44c6286f4200000000000000000000000) :=
  checkBlock 9 9 16 0x9328c998b12a4a3969824e5171908cae4a76091623cef44c45a9e5a971165196653877cfca791a323bc4ba2e5aab146608d64b4f645845c642764e29d2eef13f4385d23296a4cee28d12a955c04a107d608931ec1628d1fe0f2d4b8589829330c8b44d42234888a393bbd1355be43f87f8994f28d21818979ac870a935a432b25f191199c952484465163fce4ba156a94cc4dfe054cfcba9330ca326a4949754855a59ac318fe7b0b9a196653a2c5383a8d24c9dc8954aae02f104ae5a7b22d320f72d22d4a12b41cf72d5881ed2796a32b1848ef2132d7c851a5a91ac449c7f10e3fc2d6639885cb50945be5195091948d0b48425cf327038a16955887142c9192eef4c87b52cb44b5231d62213c24e7142e5a9511148ce28ca5d63090acc4497c251338893c4453c25de2227349e16f955822e0e991191fd2983a26a51133fa06558ab93be5e20398f66558a6a4cd4a53a8c28d072a88f222a35888b52c6414e6588a46114754f84b6227f8539ecb391994755892d28c44e5a8b035c1e5af952a5c7c8f94c94a48c4388732c95463e43fac4a559a8407f3dc0d1322ca2bfd3240c4652145bfd4af1078916558c88b0f69f858909cc39a168722d27109ad87953a5dde0bf232224ccef29dfe3fe8a6505f3bce95151388848dd3334243ca26f13bdfe752463d9137c8614b4994bcd44391635946a546aae3aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x300090c000000000000000000000000, 0x82296f0200000000000000000000000) :=
  checkBlock 9 8 16 0x9520a7f8794b6462550d23c4a8f2ff3da9c43517406464482d947414bc1be5e6b83aa448d1a0de8d5695210d48d1ac1089a058211ac1459233dad4a9095768918d68d60895539532d34860a3453be42fd463d916ed42841582b529c568ad7c9023e4c141e0a8b5080698296c8b38a344ace62548524546bf12a428d63051648a9c76aa5269f1223053e12b035388ca1a60cec1dd223fcb57e105435833b18209f60c4d19349132d12d29c27e527cc1626a1458c12fc9797e770a934929468182549c4d69f2d87b1ac979dc17d224791220f1738982695fcb44792d3e4c15fc0d461ac910a3958779f8979dc4786b978ee3d8492453ea396afc4a9460d66f9791328c6b4faa48b22e406321170106bab916566570796846a5a1fe6d91ca444e52f982901202771177c9c4a786b0526a5091c147da4af98483ca34a910246a9632247613f42588925284c1e6a1cc5b1b41de5e2f9e6468d20a09f51a548d83837c1ceeed11a548892a4ee12a5f2248b34a965a29a5390e22695cfd2d1f309389b44cd1a7c9e47c8a952a8c505da06d82a54f92a445a965e6f152129369faa91e65e27b292944ac14fd34820b09368f2710f23694a6746bfc448438ef3f1f23b9c4da3c834a241a65aa551afd264247fa0e4f52584ca492a9415936c4e7a92a5224a6d84c14fd22e2fd1313f89c14da4d494c152d12934a128d8386922d4a45c89d5c97a9df2670f99797ea3079439162525f3e4a546ab542ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x3000908000000000000000000000000, 0x82296f4200000000000000000000000) :=
  checkBlock 10 8 17 0x9d92fabc4c8bc0c297138c86b22cab40cee15667055aa4ce45974286264ab051aff107559823f8ab4696624a59a3448e5a27f2346cd489c9d4b051460f24aa14215fa9311a8c9fb033d8464f6102ad2d51685116a124d3e264509032852d82a34379314692b3fe06ad618a124e7ea54b52b55640cf9011b1d35b0e06ad2d40934b519979ad4a5a899296070d9986b2543fe26a14b5030a53d8ff61ab450ad44b62623b2f15681c8c968b349c4d1a2468d4b66a25a25aa524d174b2ae4f0594a9c2cd324b5271fc4c92d40e3afd4a89f5a8535235266a939351239aca49996c142a51936860aa4d6146772fc6d4b84d4eb4b1ec358f6c1ab893ca429cd29a83fd4d83192a249aa65a0929ee8699c5d2781c74898224b942a4d2d9a92f4d4c312660a069a9acab3ec35a06559f71d54c354b01083549724590559841e6aa96182aafcc30f65f932b328c4150d61932235728b5281c48d3c90144aac4ee6a2773520f25469254aaa48b9526191980854a32939ac7f83a0aa5083b0c8d54851afd2a127a69ac17c8b2ce3254c0517022e32a33592a12e4793f195fc1c91c154a69968235572312555845cbd233fc45bed4b191663d9f6458fb618459bc82a468cbfd570717e3d83dcfd66518a33c81fe0e3d92ead2cd164150d10759cfc8c91a3fa2d4a49d0527f0d3ed0761cec08d91acd320aac354849e0a1be0e5fa5556405050ff0752cb4ee1c422e324cc570f6a73cab444aa424244afd46539669911950d7e459520319ad7f2d5185191669117a18439fca78c9ec51a0a8d59a9483a1a1fe869acfb28e321e41ad16519313cc655a294fd16651c3451c1d52c34287d1fe5facca723aab1fa0bfa0c1cff12d8ebf40739899cf28d55a541fcff4156612b1eea27f087195fa94099a8cec52a2cc621a7d46449d2e33a94e215732c75174149da2e957e886a4a7ec145d2541d54e4a9e51ab91074351259889255077f83cbfc9fa5f0d0929e68297947079d88925c3a94a518794fca39dc342e4f21725b4a88f51c1c12533a54a72cd1a25572ff9591911792a32ff25e4be2e13e890cea52ce970113e224972965f0d0a3338411a4f30735883a545963a2551aff55aa526ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x42400908000000000000000000000000, 0x92296f0200000000000000000000000) :=
  checkBlock 9 8 17 0x17e82a8c28d865f926a9117969173fd261378e9c29531420a6593a56ef88aac3160a22227e0a952757213f0556811b119fa8d7e49c4a90b4ccb425685a36939e52a13e795689f17f0b4cc455628c0f2952660aa713a1e52a13a772fca724d32ab36cc4498c35387d558ab4e83ca5449a7ca72757223690a4a792228bbec8889cc45f6b912611d88cac92c5d46bf22e12a9c9e462a66223baae7e314232c5a590b0507fd660a134957dab412b117d94b82ae411a4ccad46bf0999683cab4216733ca5485a6e9988aae627b1115c88ea228324c4c4215324fcfc9388827e997d97c938ba8d7e1314752a4c58a5f22c56e3625b5f859dc7fa2e1e48b85a4c4dc1df272ab2b8e849cddc33f04c97c7393cc52a2362a527a289524e95a5aef8ecfc1cca0c9d473162c4556890ab4c83ba649f568a9099adafd273ecff8e8a713b2d095bfe9697a4c2934b978a92b677250790f28d5c87756c145395a858c93b0995481acee4694e895593f2d8d8ad2e4ab0a72b5162b4a90d69555c9c5c92d0b949c14bf98856cc4aa85597f554ac7482ae67f2b055a24e19f896a9c53aadde2b53f1b88a5c8ea362b449a22b9052d726b21d272513214e9930d2e4685524e4a858c80ee7529e9624d2e42c93234979fe4bcff8da9d0a998282a643171333f12b49bfd561258ca4c4695642aa442cee13b0b429392164ea149749a657eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x4200090c000000000000000000000000, 0x96296f0200000000000000000000000) :=
  checkBlock 9 8 16 0x42d6a7b274a90b53d9433f14285cc4224bf284d28c849a84b52fe1680b042fca19e8952362568dcf67eb53d851952bf4492b226212b52fca1959cc5a9f65fc2d01202a960c44518ad2fc39896cf67eb53d8ad254a10d204988cf52a1273d50c2583050838c82165d45a9d4228d7ef90f95389ba9c8713ea360843a2281a0c93083146793d87b7c8499cc7f0f60e66f499e481a0d82a700e68f349ecf2ad82813f3b4b51151b05f611d96ab41ccf253946f922440cff498a3c9c88a26ef24c8751b0542274206c13ca4c7b0c13e4ba23677214a1a39010ef4788926a35fa64779fe111a495a690889a52a3fd43098291b42ca321651a849d116ad14e42cee0e6752171d12d39c15421ce229913d42ea615b271ce0a6d9889526482842cdf314ccb45abd45684252b2b264ff12b0b3984aa04999cc44f6142550bf4c9265187912a7b28c3fce64ea66b627c932fe171d1164b434cae7e54c3ad06621099fcad2d0a35fa5b319e89f2fe17114489914e8589e89f859cd02a101e5325093a6f9789383ca660b137788ba8c3ca649d5fa4c8c92785c45f2ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x42000908000000000000000000000000, 0x96296f4200000000000000000000000) :=
  checkBlock 10 9 17 0x97226424f6b35aa344280de8d3e50ab35082756656c947ca3646d66858c83cab449b04236ff819422232d0ff3dc6d0ab382a6415b051ea42ad4f620aad7c91215a499430520c1a60a4ad1b88ad49d60a7c60844cfe854c8a3a64e1444f95087cc94a08f91ee7606f419ec3fd06b325e36858c8989f260de4509824ad3420d32379724b83dae4854b47fa651ab382b0c709f24c4b30e64b8ef3fe62950ff98ab455ce68d937849c259ad622498891b4970e11e8e64ba5a7b1c29d11b889c2b57a8468c27ca742fa5542ab1662cd6a0a73cacc933ec24eb3498c12cd4f054c8a74842154e45c14fb618264e11ad3a5ac84568fa7a8895a9e45383495239d351215b4749e629555845ab4a90875981eaa72a51346acd6ae10a72ce0ac33f81edf6ad2a4a11125a972e1053a865a4164e415f2c347821532b324c4e93270b0c2154e1bc0ce6f42a9d664585c8b3429bd2630450acc60a9d870508759ad4469c21128d3e66a384b32e8f5408951f29d2a5262a50516608d9ac4d127ccb4811471094ecd51a1669d29dc2f52784c9ec255c25aa244e9163854249932b31354ebe4deab9784ea54b925a8e93a8da2e2e65eb501c52a79274a955a243d84caac93898ad2763a2ae364144e91156aacb917289938ab4165f3103990a4be261e64ead8283987953ab49d55be47a92a4ac5ca541433137902ad8283494288ab5f61a4f50e71129629c539a488ae64e8b5ab053e16a9f13a428989b4893049d50a4c21c9350841479445268510349a7532b303aa64a924d1a0f23095275099968f24b552894a81dd268d07796a64929355089949be53aab5fc2c3d509275565a8b92a45f83cbd56b3f0f53ab044bc9326a4495249cb52a5a825cd34d25a892d49d0d2a97aaac4b69a59982c38e82e5f63ec9342d7e6187525a8b9378dd3446d272a4d22a421d13411ee3b3f55a548d92e08322c739ba5a79608f527eb355ad6222acb9044a8ca95f8890da9355cfc28cee2a4a35f926c111d304ca156652a66a0bf4b994754985f92eb3306069d135445124989d0cabf4657253952116970871ed1124e16bf59a1532099599529d2141dd35236f524d3a216f524c46e9a9f84753a9724e27e36897a927374aaac51952112a311b4bd12ab4aafc4f95640c444b67a90a9f2ad2e09d1e4a996840cbdeaab59ad5c301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x20200090a000000000000000000000000, 0x492296f0200000000000000000000000) :=
  checkBlock 8 8 12 0xad1621ed4e0b3a286f42d1d3a28ca742c23d3a7f952b152c342943dac4fe236b103d66eb13f8f52954e7b478b121c09d86a3cff58946a58ca5c1257ca74096c2df28f3be4ab156846dc21f2b1296168f0b190a16ef29e2944b384539630b478a329ddf2d7aa84469fe53cff8c86b9394b1bdde0de52a3c95bfc0f6956091a52bbe52295092132958829566539fc4854a988f90b142a966e8f0de06f9da9d820959bd4e5d52bbe1705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x202000908010000000000000000000000, 0x492296f2200000000000000000000000) :=
  checkBlock 9 9 19 0x69a086d7493b2d429324b080c96127492d569ec2e8414aa52a34b525cf6a721c4184c4a5339332d50885142a5106c58c83db147d24e85a1425d0b212564bc260a9309308552a865a03dd1d1a215064112ead1254e95250a96322b43e54a4350b49a145694b2111a5692f0982acc11b2194f2328909275f2086a14a97a842cb56a4e92d2e314f904dcb986a74a952a0e0962dc344249596cf2c591a342358a21685217097c94b05039a34c584812e5af94ea85260c5499cc33a950708d91c6c14b370c5a3c8d1a5084694b2d27413a519194b2b4992e4b0f914a314e28d18aa14996c1ea85318295265b41c8315f52a5e3208da3a5cc52960a6b519051254165aad1052368e91926c50ad24d2346891a3449a468598a3150b569e60a12d46c150d25aad4bc24038972a586a4b19468a392c57e5a8ea0ea548d2e9d074cb43d6170928e9d29e9a4448108da4907474b88d88d1f65b49274494b64bc754a0e1314874f91891c04c583ad4f68f048e128d41446912b53d85ac6448e1ae12a435a1c4ad6a7a929288f5a19ed2e04ecee10b3141a751b0d12b84b142468512ea5868849b47b2958b193d423262cae13054984e815c934eca51b0d47414b510235729d4294b3b86a3b193d446d2b84c1566ff18a4249d7a9013a64614b1d8c88d93a975a89ba4e958934bc24b582bbc12a6d2233741c4b9e413741eb27f25a767616a9722e3fe769d358972b6ff1fc4495e36105465013a4da4b9ea52a144692d25b013d4f9629e411e85a360a216f925c957a882cad0b11d95a167962c244ed0727b2b0d6258b952a350b8683e5079d9fc35a350b7aa752620d012164b1f442e124cc14808499fc54c950186a0aa50d69da3610a6b46d1a54a0285bd566bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x202000908000000000000000000000000, 0x492296f2210000000000000000000000) :=
  checkBlock 9 9 18 0xe928c468f69742ca287f3fd0a5163a94c642354612b9495d66498b385afc1dea74b89d59ab415a7b24e1611b1b1672d304778b34695b290f659c2d4f0500f6a78cc3453be4f251828e9b9ed2398a9c56a447f9de858ef51b060a1072b84acf24b49a8d7ec510d06b46e330124296a2e25b052766f0b5a98a10b4cb043e53a82a341ae328588f42e0ab55390d3d4ef25a415de7fa9c4a835ad51e2e5df014b8306966b1fe7790e970f560a840a79b8a73e4953690b48b148e93b123436528d4758aff60c144888503f9310bb0537cde163b8d6919682e51a11f314ae170d23a42e52f511a2349bc2dea4658af94e91d232247054351b294044693a4886b3bb14414f543486a1e6f0b60afd2611e930c17791ec50ef80a5c1297a9128c86b7ca353a2a51b8083043f469226b08d47a4d8abf5180ff2d85a140ba8690f199e94612685a460a8d1055383fc152185a843f90d2370553889087484de9b8877aa0a7f8588911d9090e7f80ad4969373d496a32f94e835d2d1b808468eca881b61a829fe5a872622460a9309bc9602046a525d96d2deb1785afd66a50a70ca428b928cb30999ed16468d10623d7259a5c1469d29d1a85a961a08f46aa45387f859290934394674cb552a17a81e5327b07b42e7a5183fcef4f4f27b91a3449946a162813af5529014b92d474f53a453cd6a5539ec0f6a742d013782ea3501294fe0f73d21d018e81d27f94a741ed1d46a16a70ff017aacd6ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x1006000908000000000000000000000000, 0x2492296f0200000000000000000000000) :=
  checkBlock 9 8 16 0x7cc148280e6a162c154ec1142314a37daa4284c14981c66aa34e84e8fb46d1aa32a58abf0de4dcfb4092725e0a29c46b1622b51252fcfb4e89729c1ee5e5f96654c2cc54689892e254b527503370629d49d4f97efb4b47793e24e9d24d4625d2d979392a57e8d94808985d366e6d10b53ad4c518a0939bd367a5f9d28d88828d1a9329c94a668b93949e164d41272f38a4a8d969297da7445d0e9391749d4645d7e7db15f249c9507b4a96b0b077a5d2a25d6aa70f27c8f95096ac582aac222829b54e42ca354825a7144aacc14050511a235564d65a46d0b82a9d2a4dcfb2724c49755854a1ca396838aa5f72910b4f65a7dbe53ac305b4484ea4df24b854a5c4451b4b9ed6a0f92a49e50ca924d2f2f0814464e27616629529f10e4bbbd5641c2a4e71712f1b12e858f92a5562348da5cf7375f90b3141ed7e1534d559f224aa9315270b592c2c97471f20f68d42ce6534f9939747c8f94698a3a53a11a9754a4e5a0f25a9272d0859cce249df2599d27d04dd1f0b39847956f92ce4e07ba3a364b4445f8f2934ba360a12a7125ca68619064b4790d4a4f925ce34707b5a89d38a043161a8da160815ad344e946f99397416b0b3167a17e4ad1f6f25ca946c45f6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x100200090c000000000000000000000000, 0x24d2296f0200000000000000000000000) :=
  checkBlock 10 8 18 0xc12266a91a345a8b511ac1459a4234735f94e54a4c1057db056a53811abf398fe2db04a91824897f0b4995a2346095b0521c5a94e5d45a8450a46046cccc2a35f8fb11a615682ea8c2554ea106b1f64b4e645ccd468d0ea226fb284a346ab5820e6919ed0708b5092a22d1ac15a828e671d2b5531124644488a344892a2467b092a34953c87148cace69310b498518ba1763a2466d46a4c9f39a857e1113da7d6ae112515a8f29c9f96830a344752abf12d4744767e83a16734a94eb58880f69527ca9ad9f72d13d414a98d82ecf52d2a5f71108f246a78da8506414fb20a4fc9c95b237dcb48d08ea2454a0df607d8fe7e779b51b111122251e0be36a0c898d8ef7da85464950548c448fe85a84494e24b48d1f4f608392ce243cac3e8fe7b39afc7c8fa4ad054964e16c7b48c4152395bfc226563dafce6792a526b1048d6256a1c9ea3a89518e12ab1d2bb054a889246e13e50523a829f27946808597c8b38c4d059aa3491b84b1105274790bf2fc8d1a49c3ca3444a75c25489891225d1c1c495368f25195323589dc2b4a39389f49d16549a65a20c2d53e1dd16ad099c74969b5468908926e6d06d39c14b59f83485f589b65a0bf9e87b5acfd078ea540e25f4a85697d3e3d85f4585fce49cd1d2727e9197f33518338ba5f1467c8e250d62ef20aff369270954486b2d8d27348c58c1d6a8d16248d078eaa6223e4e117e449de8d25a24a715f9deb124a7c889378e123498c153777c9c468694952a11246bbcb11620ae7fc94f946afce208d2bafc87519cc8e92a7086f2c498bbe4e1c2829f28d1121c57e7cac48e91295399e42fe0e41dc248df22346f25aef93a748e8369fe77ac64a3aaa526222fb4943b916498e70513a2573727293bee7a1df3727254bee3a890ae9b60a2ba54d6d118ec8c4e895a563a92c1c4d4ff222949b5059892544c2d93a7f9f6958391120a650da4ea9df2670953b8ce4e50e5484d5f682975234442e994be0ee2fd1cf913a43a4dde0da770e689274444e68d0da3ca4d7ea310e20e5d45ab542ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x1002000908000000000000000000000000, 0x24d2296f4200000000000000000000000) :=
  checkBlock 9 9 17 0x17e89ca501094a343a52ee15595228e082ab54c9562770a911719468b910e2a454cb64ab14b8b15f858ce44cc96cd5259ca34e107f904e29712d9288e91b233aaa556930b31b55612f1106755966a153809e9ae4ec149ae42adf259982a18581c4e696a4e4b52e770e636891ba4c2a103dd964a25dd21f250d34388f69387b28d2e1c4a339c9425c7324f2d92942e936838be44b8e63fd73253ca4c28c499cc51a5e5612e1c5572d24e4e7792b0929867e98bbd1b9e89f92eef94c456230446aac444a1619261ed5622225cc150b0c93097939deab94a9c2ace6988a713ea160c2c0f673958979183692f2502d9ee57119e849aac48e272923e4e1ec977787b85ac52b051255084fc45f60daa18287b20a47427af993a570596a22c3284fe11d93a84284bac327d3a12782b0c3e652ab20a4b8971f2829a5571153846c95190fb051479292a1f2fb10e85aac3da34e6234fb0be1dd2a4faae4e08cc34ef4707d95677a394e99c8d2f2d1de7da668582672d4bcad0b1de2da462544b9b493a167996aae4a1ec1574796c9cef82c4449c973be661f25992f373a9191274ac979bc441567332a564bcb64a184f92cc6d1f69782a8562ad1561ecab85a0209d55a470142dc2565235884f956a71563dac4d2112ab3843ab04b321610b399ec1fe5685b053e3fcef0e6919663bd2e6955a9c828a1a5df64b495cf496a3a475f74324b0b3d8538b73724f051272f93f2d13d3fd1a54a1677c7556b18890b25c093c1516c153a7c919124b88f7dac542b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x200006000908000000000000000000000000, 0x12492296f0200000000000000000000000) :=
  checkBlock 10 9 17 0x62a9cb10a56092f0a7609529f619630b11d77870c04295130b4884ba2462ce470ba44bd1d7098a4bddf0112f262ef9cc2d3a3b428eb628d4b01445330cf0b54aac629013fc7fa0285c743be027f98ae15590142c4be1627494cf43f9531d809ad4a3fd010529851e4b9ec3bd2eab58812e7f47b842561662a7c42d1e3089f1fd0a4bac4444c54f87b15925a023da5d6283121889d252a2c31672445129395225f01444ef4b885a9d4aab9bad474959528a9315622c43cb15c214a59a2c4f93797b0c528854f91e14e29cef35a951610a54a9566b5022e934d448b129d661dc1253a7b1124e9526f5284e67a979627b2a53e14b52cf4314953d91737112274a952cbddeab85858d1c90a5e77bb449cd228cb14855277a945881672794952778a9709acb152ad49e870d1c0f689a88de45a965e4dd274bd3e13949ca94492eed2524ba4e48435a8d52a577aae032d23a27c4a51a54aadfe0913fa941fc292949fd227b52acc8693e0ee54acc9c952a54eaae162a44eaac1228f2144e522ab122b3858852ac4893a3facd52a513e0d6b52a44a442aa4d72d52b8602080a228360842a22b53da7c03d4fcb48d48880a443eaa546a50814e446a953a54aad8a314549c297070a5c9f1e4e94285254a8f27c975a9ec2349d2a662ab07f4e87fa749754acd62bf14e2169511ab131425d56629661674b25c9398a5f92f2952a4461826f0b3f89753d254a0f3493a5628596827cd2a54d6420ab94c9c11a69529564a4e993a9c0c28d3d874a352e93ac413e5fd25295287f2ad670b0613db156a05aba67aa710b49cf3013148098a85a944f54e85b0d8305139106a98e855c9cbf17ea926a5f952ff9481fe9d9aa4eab0a32ac4a946c34489f3fd2e254a352aa5da2247693a5fa5c4e92e42a34224a58bc9c3fc8f2a8fa3b4ff4a43ac452e28d4aa95885fa8cb10855a8b1448912a54a4742fe6711415829f0ff4497e2529d52aad8afb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x210002000908000000000000000000000000, 0x124d2296f0200000000000000000000000) :=
  checkBlock 9 9 16 0x2c60a4155a41412f272164bbbd56ed4a812aef42d5658bb43b5dead909e453e320b39bc2d7e0bf4656253c34e1629190ef58bedda3b50590898ac50b11a4b859c2cb15fa9493c1428d4a5984fa9f1942d6277bb429ca14c8ad4f85f2244fa8c5f9ed62c596a142665f8bf2ae160b1a29952d80a961a1330d13e808bf52a8c9690629512ab628c50e991a344cd3e27e7e20dde970974c8c5589862c4c327c9729546fb0754fcefa2885bbd2a1124a9558a1bcef52aaddaa925a29c8594ea5869192268c94b2911952c060a1ec8b17e77a8c1327f9c93f3bcbf5194ea50bf21666858fb2fe024a60a9f62b0427a869198086962b0497082b150b0539e50b0160a2c27329404c553a167b4f9013850b0b92260220b371fe77a5d4e8b07b858a7c650b49d4eb35284f92e4fd2a44c043be4659a723be4e3bd2ea712a48e4e44952c55589b92ea723c52c2c9cb1412f474061a20213e4b93633053bcc504bd1d338c89f2a58b0da290523262c34d20a99fc063a83145469521de831ed2a2727b4f8ff27cef4baad62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x200002000908000100000000000000000000, 0x1124d2296f0200000000000000000000000) :=
  checkBlock 6 8 13 0x85b151d0b15aba45a8b33f8a888559a945a8c352b04234a542a4f2d08cb05134b64e294b54bca44f9213065f0b53846c8ca548431a323ead56213ec109f5a94a1328b28d8255c9d8b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x40200002000908000000000000000000000000, 0x1124d2296f0200100000000000000000000) :=
  checkBlock 9 9 18 0x4bca52a51a70ac41063da7c8f8694b82b1454bb44a8b5709232958a156ed24ab1295530113e20aed5584fb147dbb501528b3294ab27c97a02ed589ac41562384a562877bedda1c276a7cb12525fa0a49e3aa5809fc414b54f986234a549cb54593109bbbdda70a2445a95570b0950ab2b4f6c53c829e0a76a94ad04697e7151b152229c2fc8d51b158242c46bb4c116242e0aad09176a9476a46488a727d82c503fa17052542acf6c53c9350fe53c14ed0bf3db152214ea52b451b15824f2d696162fb1da2ad8b0105a9572948a46a68a7404b1598c530ca518a20cc353a169f60c164e4bc4f65f053bc24f053c882ba56a70ac427e0aed12a414ed17e539dec11b54b014b90b314b123a264a562c04e1216ed0a7146b13161a89ced526908d528b14b952405059383b4c57d957010c52c6ba2a7471667f93c144160258846a3d8b0da7862ce4a91bc4c9621670b529012c60a1628306b52a82a32ad8b475f876c2d131522aca54e84bced6220cab22d8b0d0912754a434ed54a322c4a52ad8a3b4c517e558e14152ea5a88529bd17019785588caae16ed3a4548ed558a9216ab52c05de770a55a8b3058a0cef8cbedda14a45b84c529a7d94a24e979c2b14bbb6027489f1234fa745389f4ecd4c515292a1627cbf9a9230bf60a473562a644b8bf8582cd7f0b9aa02a51318c8a52fd522d61648d8a08f628c52357e97c8c5da0ac448c91a5c91b15625483dafd4ae1868b32a214b4f0999194a8d1d3272930b9ea9c2fd4a4cc0459bb453523259da5284fa5ca548e4e3b4a585ac60a85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x200002000908000000000000000000000000, 0x4001124d2296f0200100000000000000000000) :=
  checkBlock 9 8 16 0x4747fbb4e914a6297e464c52fea229427ca55fb1582908a508ca5c893dac56b0d0b38594a42c528a54bbb63214b629ec9742c2cc7b53a9425ca7254f6b15a825285ad53e6192952a9c89b15830505d25e99548fb2fd826295a036a454b012c4c5829d21664bc340a95983da94b14bbfdda1062c54a62d3c9705cc2d4a62cbe1b1918a244b3304a303f95299588b1599469d1460a94ea64b141b161abf0a530c4898652bb4b190983059d9dc04ca03214bc645895a232a0a6aef51916fb768bf10142cde5f8a32a4bf628274a959a34fb76a641ed2f4b9314651a2166b5a8549c3015fa949796612e5acbcc61fc4665e3fc84bf2d4f6b117e2c4a92fc58ad42c6462eb1506304c52d5161173351a7e1a404c328c6b186a72468093515a58933197684065ea585c8480a1607b53c649e973015291920d62b529e27e165f85aa7c25f3d8c86345a9602c182885b850116627d6a11a48c7b8cad56224227cb15ac66020809bd4b2f04053f2f23cbf52966b585c169221674c94162162832a54e458a52c567197fbb40a2993a476aa51a29429e7a85a7c7698a608999daa946d3c2961699921315db2f8c84ccd6a53145392e2323e9532341ac56a28ca51ac25ea559c2ce103da8d324fb144f827e6723419661ed4ab15fc3430c833f91909f2fd06b55892f2fc2fd4a59ad48cb061621a14f2f3fe332176c167685 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x2400908000000000000000000000000, 0x2012492296f0200000000000000000000000) :=
  checkBlock 10 9 19 0x3d92f113aaac4154e11138c9c444f61ed130b08287b266167325e5a7a81ece644d6409939cae7f1d3d622ef137889fee155a540e224d3305919eab1077c152e464ef28d62415860ff050b15193323156973b80e70577cad0b3eca184a90eab77c8c5592377a5e22ad1c24154e4643db842fc2964b348ff3da9e32131a5cbc4b696bf85acd3213227d870525c8291922499112a307f8ca16b32a8b333880c6485acc41501aba16932021acd242d114051224c7f4c9ee5abf52821679829ecfb1054652e7da94c35685f49414eff3ccec778ce9682565f5194e49c8d0b093988a7859de7b3cc14464891df3f4b5464b5060f69f30c2264e77a8cf2fb24e2660a779c216701444aa1f7193865a3bca330c930c63bd266b0a5bfc9f8c86b24dde7b1defb3ca5c8892b2a2fb3f951295250c282cad2d123829ff3b3ee3224c3bc35c22549927c93296b385afd628512e0d24350b0525d4a5984b9ecb30dec30c37d8f24b9dc855688b92e1de7b52bd556910ab85a2e12ea52c5f60ff5894b1912e146a558bec5194abf055d2e172d3b821ab130e764ed2b4042ce7691a56ff4ba171915a0fa51a65391e562fb1463fa16216a52c566bf4287b25ca58e92c52eb31fe3fd0b77aac27e32466028584ca94973fafd262022adf670c5c3fdc27dc35ea9d08cced067d89d05588a555628c155069f09f9b9fe9fb0c28d3e58afc0ee552752d1bc444aa4e9227a9c488a02a34a84ac44773d4eaab4484785b44844c04d6bf02aa5487224a28c90117f0b96aad4a29685093294de24cf57faac1d4854c87a90ab11eaab4e9013fd0b0ab7f8fe86a171952afd66099a489d132a52b6327abfc4c87d2967da9633010b13b94a4952626ebf071288f2fb7ac34254ad296561d477a555612a5694aef7dc452ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x2000908000000000000000000000000, 0x2012496296f0200000000000000000000000) :=
  checkBlock 10 10 18 0x6087b2ac0fe9760afd264a44bb043ecab194ee196a2a99689d2aca1749c31d025c5f22e525b23ab196855c45d20a596a3a59c2d070a596848d2a4592eab2954f1170ad449a3a156a3c2c7f07d9950685956a907f9563220d5285a142e485858fe1571d4a50b54a4d3228e7f926971472e47f42c642fe8e49c2c12e77b28938e8b31d4faa958899994850999965a3a92630c1ecf21ed3224d72b142a5c1dc9332aadc213a99029c967fa1632b125227cc38591942c2e6328558bec44445a7d2f85aad5a13995c2c8098685aa44ca52838b107796b0c93548a92e5c229c2165a1c4b92153ab18ca5c42d2d49870a5c70a4d3a1124ecb4928670ef2f37880c8dfe9354aac2c65a09dcb652b32ad01549c20859b972b18c84653a60ced1109992cb44ea7696cbc4b511929730785afd4a47485c4488aac599161170b03590f0babd350a21499ca65a25a83c2e22a503890cf63c8529f67196842cf6891e44b94b192a50a42e22b15ac3441c4fcd54a939de0ad48bbd0d538599fcef1de8c8779e55a9691986a14a488528632b506938a2329588559327123b27048cf32d55962ef055d242ac9a9796a1a49c4bcb5821f477cb50d42a94948f2559622c52d4350ab58092d0b9429ec1d4935597258c1c1332b4054e5cb04509560b13d9cc6149cacc1cb33c86f0f241cb337b0cb14285ca2c42a5a50b0d82ad15626a50a7cab83837a6a8b60966b504a4bb4b968509fd5a1dc9d9861a22c53cb4a124c4752622d43276082cc8b9d9a4a15a84caccc12e434a7cad28e29e325c8a74cc341758645a844f92d49966bf10d3488b5cad50aa585c1420f2d4354a2955209f60aa4e926a3f9de2fcfb54a94174a50ffa0c1d1d55b847d97e43427c972fce254c1d56072b525cbf093bee0e7109a2acbf38aa4ef52825ca9868ff24d2783aac3a5feb570ca53a14a8ead455860cce3b1104bd3aab709522a56b0d1275aa1b05538c10f6bf2d4c30853060a5a9352a57e0c134c14475524eafc8e87f59841cff449fcf6b5a5a944b444a754a2972f49dde1d49693a8ea9552ab8082eacc89070a5e5a14a7f49df64f50d5f93d4b50d3bc5fb84f2284a0a22fb44a148390d4b52e4b4176867f384f641c434e29755ad41f64f49c86a5cfe2adc27784bc34ef38425b07389de5994a7424e0e25a9741d6a1fe9710ab35f9113fc448ff83a227128d5610d38bfca54445290d7fa23297daa562f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x200110c002400000000000000000000, 0x8228ef0200000000000000000000000) :=
  checkBlock 10 8 19 0x6d2b43c4e65190e8d0e6e7a389bcd51d1119c88793cb4f18589d4745bcb4f10c143a84308ba4b53250916439e2ad39cfe13a739f260c9c789f256c5c2b4d2445054685ba35827c888cb5273c4f98b8609cdcf4f1124d5119395253c3f91a5d828f9415e33f06730480c65053f89c93a449fe367884765a8951cbc17512468c10da548e6390e66543c3c879e2ff35c4c44d11468877ca2e7390927499304a393939424f110e21ccb279f81ad0b96c4c39c249584153532cfe17273790949c8ba2217e7a870618488d93c1445cd617c96a4e6bab88dcd47387360cb4cb133f821cbe4acf4a39294d4d7138781746d3ba548921254a36789ec2549fc467a899ea12b271ce0a78a35fefb1112327f4688d09e9382ca3672814e93743c2348b8ec644991624c8b8ec040da771fc9d22e6ef5067174426327a9fd1a1fc814e9ae5e4bcf919496a027ca64a123a1826b4e942810186325d23696ab4f13fa34930613c47f9784187a2e261171311a4c982ff0d2284338678dc651a45d34458fe25a8dd352511b0944cce22d82113349fc814ccdc468e6459021165d50834a4d82f58281a48d339dc7b0693b8f67304b97a1e8b4aa9c568448f53a2b42664e9d92893a3a4ea1c34a8c95aa8a344c40eb289c74ca0be87c9c81a373d09d4fd1b9ea271d469135340e68728e1648e274b06b5189d898ad92a1f2710b92aa65a04eb9d2d88c9c22ca99789321c8b51c760223a476270f27a304a14389d304ad8988e99435a3547277c8304ad93a5e872541268d398eea312a43a2647451c2c1a48da7c4ce61124992a4993cb421c9e2754e13a469aca789c3c8d92944c5186589cb4e64b4f91f33d93bee124748728c2482354643c2e9a46c4e9171360cb496a3b0f7abbc448892053a119939eb011126b9786d204274de8905d448ce224814e95a7f0184cf393c45db7a2e260ba6d05d549d47f22c0ee9354a660a1524d21e78974ad1514b50927845a1325308b7409130d6671dc7b549b50eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x200110c000400000000000000000000, 0x8228ef0202000000000000000000000) :=
  checkBlock 10 8 19 0x929079dbc41fd2a4ae0277b9c0ff2f21c9173ab4479e211d82aa5071053592afb37a7c2549d3786d09e9ae32788f5829849d46a9c8992a0cb137386b44c2f94e812451a2273721c8786d47582f54654244c37a2656bec44c8732a322372b3ec87c4e0ae7087c4cd6077cae2282a543ecef2f90943e266b6086b5688da1283c650f1334451346d0f33c154e8d11a4f825cbc3fc4c92c15f24151d4248da3af9608929755aa13090f25aef1014792d475dee710539e8e2550943e166f0ef358ee488889855a4a835a7c84bbd828d0ba43df22053e3e5195692a27cef0de4f8fb77c244f9df2d60a84e615a6b08d83a54874145b92f39c8d4955b1378a2c8189949511968752241ee4a6d10547a0e89cb5e212d78a3a80895c9d0182a3c77738731ec34bc48d8828d68f3992217516a113d0ef052e91e3d84fcbcef459228d5387f9cf1312a1ac954691320a9550c1c3d85d0379de5e6d50a9d829306b898771f4475273b8a79dc8b1f4d72d8383ecb51e1278492d889f2ef0444be39ced820d73b548859f27d21c919389124e39ab6126f7d81be9e6b0d7073bc10c8b899de4b48b02768f3e984918ea27098c9093e49ba7c43bbdf6ad043d3cbe9783ec648ea0a6b8383dcfc48861849bc2132d83a4e4a95a9f7d9234247da6af977b051a0ce5d0950fa8f224921f69a92cb483adc12f85cb522ad78a8c1fe5a21c1b5270943c9e0d2409b487264a3938424da33a4c8128c998188ea17370ba4b52736c941f533132264ae4f015491621c7b10b8892d7aa0b3f13543a5b0f24e425113e6263e60a7f11222c8728cc21f485a1c89275526f7d92d1f24b6166f08b37896c2d1ea302b5f75342e5a7cc4c1be4685a1e4b525938174fa96ca52589c15e244449e032f20288952328f113c859f6a937a1c4465a0ce6f4991678819516f987c4c8c880aa48b8e853d0e45cb50f8985d23c4392647aa49193c15ceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x200110c080000000000000000000000, 0x8228ef0200400000000000000000000) :=
  checkBlock 9 8 18 0x16c23546284de87aac930e68f15a4c956b30892b556508f93a61eef0930c12ce561fb0f414798da0d3223446c153f3bd461ac8b0609fcd63043e4fea128cbe59aac4986f8591614256bf4284a38592617cb33fc9c7cbc5573f045acd323586b55c3c14249aadfa2ae1eef43c4c10b2fa8e0e4791b1132b4182067d82a6566046cbec182a0d072cc23649a174b2168dc9cf182cfc59c3cef8988308d4c90e51b9451856a2cb387ba40fa9911951c9d0f83846a0d82047a1f0b22cf223d069959c163a910ef0baa3558a34881832b82a0d070879cd0641d16e913e9593f89a0e77a8c89931305de3a42f87f43cd7131dc899133a4c187bbd0eab468489238ca0c48cbe1cd168d1de7caad5a0baf915685a344a51a106c182cac07f1ce26ab46855a1713aba1c182a346a45430911a414416568dc8d3248d3e08939cac873bd4220c9f3c41ce26419de4750ea1498891b43f9cc0fd2f9fd323f5264386b24ce6235e3131137ea363f4e940646ef55bfc1f28d04fe0e3d40d1aa32ce0a1de7322c0d31d77a8c46c3be1674a272d4251244c84bbdf28d558878d7130ba46a1c46839975f21f26d60c1423e6e779221cc7f2450e930419b47c9827f9fe26414414f960c4ce61827c9cd0eab09b974ef7c88986f1ae0e5f07355a06ef46a8d42f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x200110c002000000000000000000000, 0x8228ef0280400000000000000000000) :=
  checkBlock 10 9 18 0x2848b2548d12a449bc449052251a7f08294674c8cf911ac14194e9f12a28d1a24c893784491b1311b053f84aa0c4f5f68d4fc9c74846c4ce9918714492711b137cc3c4dd2d988899d28d608a31f7137cbbc46a2612a4ca9cef3c8174ee8d29c1dcf13394d98a54ad36816cda54a54ad0fe54a0a7da64f62344a95a3f50109e29e4e81c75327912a49aa6462271123a2268d2f9fd1203fc4dfa992b40e3057d87f8991177a35822229523a88a242654e778fd13246c3e273101ec9f99c14e520a74c25f677a2623aef498952b41ed1d3ca654f230995384ccac46bed01829de1f677a35d209395a47412471d89b04e6ff11721848eba7ca7e5f0ba569469f2230f9984e9bd26019dfa7554a4d6615c74a4c0caa0a24ad3e6b3274f41524ebf64615c9309d56be64f011399fa5b0b13a48c4ea24ad749f30f7790f27ca308d8793e610893e61e7307c9bd2699a1e4fc9c48d3fae90520b23224f993bec4fc9ba8e160e630a34e987a5e304f93ed2d11a7ccf52f93bbcb38492920b2722e7b2241530599c8c0bae53f4e9918c188a12ef7f82985756bbca58e651a0c2b49d236ca1a44260a8d1164fd46579197c4b622254a924a5d82a62568712b6466d074c266a0309e49d729525d106a38e89d2827d93f126ef9197415cda308fe919c44fcbe42c9377a8e228913a3f54224688a34fd3890b3bc835189ac9cf11e34f1672bc8c5091a7356be47ca721fca30f94e947275687f508234ff72c750903f8ec6d4b51b114487f20a8e8ce50984733585189e146468e67e5f43d0611b090a2b95314f445cb50946c4414ba2c9d092b49d9a9faf977b040cea920526b389a1c23a8908382912c106f36be5422731d24e81acc1463ac1060a0c89898792850251be53a09c974a35363a89033a9cf229dd251cc41c64e9c84e9ad051e502f94680ca5d519171d3e41b5121c5f28d0b349aa4d203ac158208e9d64ec17ca8481051ba4c11f23d0ff89946fd8e8da8907128d1228c1e509939c5f28d398475de97c2c47582469667cc4c46c3c25a72d35127c88ea758259c9c1e63a1b5f22242268e49dfe6d0891edde3b9e51a0518eb04175128d3e53a4f1261b51a0838eb04f9509cc3a8b382aa50ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x200110c000000000000000000000000, 0x8228ef0282400000000000000000000) :=
  checkBlock 9 9 18 0x22c8591d488f911e872456693152519821530510185916e75981fafb24d82a304149673d3cbe37882d1ce71be1e0b6859bcfb518e713a429ca6f49acc2f9de568fb5488b0df0520ce7083949fa51cde25a939be7e87bed668729e2621eb328c16645c3e3a7dba4306261235683b9e52759c75cf010874181ecdf0754851c1c1366ec15383b926419f42464d9684993cfb130930fa8da1e4f1272724b033c881a04538fb2324d071d59c152220a11d6092283c15261fb053da9dfe99035a451a7a84ace7093d50611a20a9520a88a34e7093d5f603ebfcf644cac21cf53da3c1057acfcf644bec11d489011c4fb053789150c1d520f68f0f94188b093c8e3a7ca8d1a3ec51a0ca14387ca0ca102eb04f9418c15186974a34e70903dba41acf6fb41bfd5a254a10829ecde4186f20ce6ff0d241942284c12a60af501acbe8d45a454e9f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x204110a000000000000000000000000, 0x8228ef4200000000000000000000000) :=
  checkBlock 10 8 19 0x2361193a4beab2dc2163655a7e66236b722c4c982ab3f8ed2dc222399fcff4bac41ce1cf4f88a128d3f4be379fe0c267224991053a51ac13faae568303f4f6b142e1e1adce0409ed6252c3dea25c2551a4ba963221f3122424632a50b19892e52a2c4488d52c2e6e14a2556311084a5d4a5bc6416e97589460e70b12a0da42cdcbe4dd6e8d073259169752c140fe95528a525d6222293a3290a960ae795a3c1194692e73b05464c443d063b91697588184d6182614a90a3ba341f477468613fb9c41497a7e6b4686b73a8c28d193e88b3ba5d4a0e93fa350b0c1294b642d466b1d2174a31b4d6950550b274a348292e7f9f9ce18485ce51b237270fe97978c125dfe770d607fa3672679893213a5d265121313a4fe35a349960a0d571307b88a261374e8f652a34c10818b87e9da52cbcf6978c88c9ea851193da5c12afd5884f9aca793e8519c7b46cc41ea81358f64192ec18788d304971ec5298214a8d25dfe5f24e97cec2451a122a5215823d92f190d71304fa14956092ee9828c10915292e4ec6450d321ad314e9132272d1ac84c6505529fc1627a9ed2a25c4ba053a4c982fd07f1ad4a7a9d217c35a94ce4b9213a52f0a58c32b4c4beff43cf64ca3556a71da2c453a749111d97a26990e21433dd2d1b53a0ca587842d1e5391643e2624e6d215d229d069908547a960a08897e7e4786f97bf4b724e0609bcff3b97a1e5b16e7ea2d2e1da4bd0f1fe0a912c4858754bd0f7ea644fd2f4642792f0f7e82fc2d113d4474912e92f371db193fa749391622c918590b4441765a8cc4d053fa9556036add632b04ec94a597c2411635add1949e569bc143790949e5f130ab4644651655c4e8e44d19294ab35c3dceb30be379051fa994a8a39da4497c9f9ad1a10e3f52aed03f52ac18293a0c185c9d1b465da9f05d3f60a42ddaa35c91b41513097226c13fa642633949d3a26482a4276a35828304ca364284a24224aa15f2fd1c519ad1a1279fc148dbb4997e876a2616955589909d7e932ab147469da46ced7e8db310fd8d83f91e7fbd496bf62e0d68d3f531879ec44dfa11c532b2830818ba0a51c8189cfcfe20d17484ed4151e22e7f235277f898a352725a98bf61e9758893a3249d3f14d4aa46166f2123da3424e76c1519489fe0ba7d23c6091e9546a7c42c6337817d124ace48f0be45d3e479cc8546a8c11e3b90cc628e954683a9f48f2c4414ea2fa54fe9707f4c9054688487f9097446a8d120be8d0a39f8df0b4aaad4a49c7683f4fb055c8ed58a5c899da424fd3b5629d21e1e61625b0b8291346d0f7ea6496a320de7713f559fe262147f2460a58a9566fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x2041108020000000000000000000000, 0x8228ef6200000000000000000000000) :=
  checkBlock 9 8 16 0x50adced1234dc46eb30f42ce78e8fb4a52f42c9793f4bd0fa4bf60a9904cc3d62449422b6b70a12656f05445d28c87489782a8424e4e1b52e3f4932de46b1848ab0305571d3aa84ad09ac150f7d91624c8b3edfa0df053ece785a643ecab156ad9388ece61626450a1415d2e50ab5fab189a1c07f10e89c2ceb1d09705d2fa1e3ed133ac9d83053b556085a1c50ba4eb1d3b412ee98e85d04a66ee941ceb1d3b583055b8246650e255cf4da5152f3e87d43c368fa5f89c14ed16e43ce72ae1610f0b3a5070fa2827983c164e02fc167e87add2f1d4ca4424aa18781125093b0f8e9d55625c4b9f650a147d892c2cad956fd87a7562f50fd4b93a24a899d505738e721441487bb4fa42a5d6e16e9720a24cba368fb415fa851d448cfb43ced388fb39e1612e511e5fa9d58ae4498931fc9e0939594e6d9386b1fc3a94e9927a3eae50a21f1949c8990e878238ff3b3da4e24f0528cb995c2df610b0508b35926488852b51d2ac6449d1e87890bed1937a270b14742d1e244a38caddce2645b88756a442b4c20fa56986168b1070de07d8ec2e6e7dc4e7221d6e569fc1f485962ad90a3203fc4e922c4db3d1f60a8550844d054590e116ad48c6443817d0e37becf59388710f2f1bc8b89c2c21e6d4390f45adc48897c6485a32fb3092f1422ec4e7241443adcad939fd56a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x2041108002400000000000000000000, 0x8228ef6220000000000000000000000) :=
  checkBlock 9 8 18 0x10b5691914946a3273ab489988415198e9ce7f043c75214167f0b5088ca1f431263fa848ca16163239167f3fd0fa18ad1fe62264ad5094428e8d2861e8588d7fc84ee1b491087244ab1905d829094165e73c2c4fe3a225177aa22568ad8ca0a2372f739fc224ba285822870921f29568c136850ce4308e65d28c7f87318542c18ea34d71325e8e8a7c747b0f72f14248956320ad8cc24ff1429889bc75274be5a8cc4c8e9423dc14fe0c27f116771acf52264447f3089ba5f133fe72671fe7b042632613fab51aa70953b9ce0df4f03d9cd5a60a4f0f8c89cc4c43c9c184414a148c9e7e6f242849ea425274ac3e164e4938e65d0e6a330449c4ac2642898c182cfc57e4289c3c4a5094a843213331ae4249e0aff469094645095a870d61fe569746b2849a10e2e93289284bf211ce1332750c1417c8b46932859ce2729397512234acb05421ad5b133fbec8c91d4465a182f5147093feaa2172f0e693c844e859468514b5324b48d60c4e862134d28c3594646a27111fc358fe4b91ac124e62183191470911a4c8993fa17217d9114240de9da58e65149c2264f28c7a768f5a58889fc9193cb41ccf613c4463a7351a35123eca190f42d11969ec24e627d8d6a312d9084b4e645d0e22994a84a88d89c45093fc8992a9887b234d70f53818612953fca30da4891a9696411711899fe2548b2448d84d0c1ec8d90a1606d94c4e321194a91a61848fefb568234d6c12dcad16e2455a8725542ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x2041108002000000000000000000000, 0x8228ef6220400000000000000000000) :=
  checkBlock 10 8 17 0x8d0da4c5fa4ad130f651bbd1b111379192e879d3050ea0ef8e9d46d40882946fd3a51aa10a3468fe4b8954f8fd48c9787ac41df0f3482de86971ed1a3ec4fc8c7ea1646c3d62ad0f24c50593823646952b4c2087b063a88a0a8d10535a461272398bf6260993695a7f0958289530487ab6428d7d8fd4749724e29a9530490ab6571122624d137e81b526992248d8ec8c898952b612fb7782b6629187ec451d12b0553cac05f74927230d70f4693124c95a47052630f7ec4c1d290cae223f444d213a5331d91a12ef10f4a844eb68d49d2b4cd0f9088d12325cc146c85138285d284ad0ba485d256a3612fb39bfc2353a6090f13a46bf54209f8ca34b7748a110f468ad5bba6124a52312a7325c4e91256c9c3f893c150908390c5d1aff7d835a6274c4474c3d0b21e28d06b1146a113f85839a253f87a5e0897d9764e2b52f09074ac4a191a1288bfdde1468d1f69d1fa7791aa10aead0ef3fe72274952b44192a56a3430946579197c1057d9752a58893ac55a6d084a8d3a0ba8d08d51a863a3a474a76228908d05f1adfa15c7f3eddeb156a5c11d7ea84ea22419d05444ca6b112e91319a8ff8ea851a0d643dd28d2855ac189a1c84a2687846a0e463fc7fa1efb246ef3d913608ff43ca73bc29d1a1831977a1713a581b60a953b48d07b46ab4c243d0b11a234fe77847646ef2261f1316e2361eff2622b456a364644c24e62b4778997dc8c07dc152b3f2e932569b4890ef7fa167da262351d8c9134dc4dcbe378fefb0aaa70fb20d1aa182b064e1de82a544251a3eddaad0e94c90956982a74ba444686b1fefb4a9222748d11a28d431d4482863a4a9d452dd293a721471d7ea3428dfa3f9de10f7e9deff3da4eb19881fafb3bd2a539eca32dd2e083489420fd42e6e87a84ea53c7582f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x2041108080000000000000000000000, 0x8228ef6222000000000000000000000) :=
  checkBlock 9 8 15 0x4150b739732b528739cd0f4ba3c2c4993990a2e4a5828ad294399fe774685694a7f9acb94bc1c0c17fa648786b90962a546810f399ae422350958a94917381f4a65720e7f9626b4bbbc2851e12358a34970daa109f82ae60e1fe972c43a91a438ff74962a177a4c0296966b468a10d6979f97c15d0b2f8c10bea5359bc12e6b3ea7e0e294c1035c760e84883c65729700e71d3e972a585b9c25a58c1cfd7aa12a177a8c0e66b22d2e43c16cfe12f5b87a473b0fe8b09f4cd7293a12162a17ac6e6e2848cae42663a5cc151109ba867e918399fc8f4bc24509092b8974989115b50c8c485428e972489629782bfe562b4a110950a1f313fc475fe88a1f232121626b879fe97305de246ff1fe5ca4c5190f4b5623fcb9828a3264ad2128ea85d241423af55098256ba4a32dcec242a17f874cb474c744748d87ac4c17a9ac265fe58848cb4ff4b83a51a40c749912d7a9feb15083a4919f4ed4c97250bfe0b2b099ae4f52469e3d4912e67609f5cccce6163057fa2e0e83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x2041108010000000000000000000000, 0x8228ef62a2000000000000000000000) :=
  checkBlock 9 8 17 0x22ce712e499fc2866e485277d9ce8f1423f52a246972855a9f0ad469fa91849622ad4760e2352724a989f6fd4bc3c4187ea0d3e1d283a0d262b441856a0df67f13f9183cc8d0589bf4116832b9267dbbd2e25c91cac4b8fd82822e868d11649bf64713099a2c9346a4e234ed82c1c24698a551a49d3e15a7f14384a352efb39bfc9d92710f11d7fc8e6225cd60bf23106458d69750bf50b8991e091a8e7e5f43cff2461ec6d3989f938939452f097d81f71344673311ec4c90f3d8ad519261f713446729703da0ca18e8930fb7f9d28b89c8dde870106fd87d64967f846a9c23d3a53bbc8589f2968f8b8854c61e7fbecf60ef4ea5a832344288b409fe1268d39a843fc9d9082051a7349e5afb838ef08587bf43dd1c0e2fb41c7f4f8951d4e68122e13a71216422361e7ea3aff24d2ef515a2b53e4e883a7c83a9d1624676bf50741876c1e0a13f230d72725611698a0e26085418f63ccc44ec74ed87a0afd049bf51d28e268385729ced22c6b87bbd2e03dab51e3fc859fa7b4f8ef3f5467913e15a9f938ad9db317ea0c1ea90d0ce244dde76884a273145d057ea5df62861c5f6899df0943d0b415ceb90933f890a0afb44e1629b097787f25284887c24f54843d91649a4711aa8852b4a2ef4b8ad1ea84a3b0b15aef0da9350836a54ef0b28f047829de7a896c1d433be1ea7053642848e52a538e748cff12a509844a942733389521e82a9cf629cf520aa13b50a0771cca21ec9729c7f30c8430c441eca19fca73092f0956a2c458359852a4154e4788f50a4c2567d9cc852890223ce73ecef56a8d1aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x2041108000000000000000000000000, 0x8228ef62b2000000000000000000000) :=
  checkBlock 10 8 18 0x12e91a23131464bc2441e1e738222e94194f3725d074685150621e9741dda84beca77fa7c24621e6a88a5c1f61cdd32343a2e2610efb1071554f4aeef91883a2c3a66a77a5df7213f5117fa6421e8f4a92b3ecef738539849146835bec1acd29529c9d93b3f94eef4b9191448cb9c21f133ecd61f6739fd2a8d11935a844f9198594207dbfcd60d65f4a98491469cc2266b4692150a14308958c8614684aa9dde974591942cef10744d098c9de9711388885245118cb9c1df339484d1ae223ec5f23c12afb99919839acd220f19425228d51a94428913d43da553e0a182bfd32048a231945c4c9f56846a447787da7e5f3bd33133d54621637a54255057d90f3fdde970954ba9c2b505077cee16957d897a1e85c4c8cbec8ca22ef7387784d7f9cc850d22ba76ca51d309f412390bfce61acc248ab41df2b3fe221fe6782a551a11a511647aa168c9b41ac9aa17138e86b10f1d8ca0a610fb378914f87da35fe06b468fb213d5de7306b29e428c8ff44ca782a15420ad4292a8e8fb1928e44d0735a3441d0f4bc8d3594eef4ba2c1ac42d424f91a95838a103ecbcff468ff509ce6b07f7384aa2d1a778984b9431953a4c1ac97414e789919097c650535a360e08d82c641bc9f9d9eb0b7d844cfa4aa3490a22e708611c7335a5ddea352b04424f625e4bc9583a17197688cc1cef12540a0ae75194e16c466668b07b20e1e0f675465ce82a3c2b61e82a9c8581ed064bc65da2548592e939f60b0708c9f490a74ad9488cbf44b8818ca1648dfa7d82846cd685bf48392e20d2a133a7c1d47191193e8fd4ac15dafb4f84fa5428a328b1078c9de4850985a8c3185d20e85306323ed071f41cc8b839831d3b617050fb9aa0a1f66b24c3da9c4f8de21546638c884bed0743c22c7bb786f28cfa49c65de97047a8c9315a519563223c13f1942546fb44e162429ac251d13a216a325e3b1977b9d4ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x240110a000000000000000000000000, 0x8268ef4200000000000000000000000) :=
  checkBlock 10 8 17 0xab2dd3b3fa3646c973060a11b2ae7f333061e46c4aa3213f32a74988f69530557111823064e11b551524f9ac909f44b93e5596ee99fc148d9e246c978281f4bf311273ea5e32ff95a0c1e289414a325c85a1e9d5c8256631943c09588cb44a91642c1656975884324a8cc2c2a96f2b14682895c14a337bc48791b1395892b0b9b89c90b0f7a828e16f111b19d0a88c16568d11608d96c4445a7f0595a5d4a8f096a5e3246c4b8c127d57278884469f37242f181852a5a60cac13e85609531b06b7a93b8c89520642a94c18dcbc5588da3d4a06b95a149160c9e0a0c18e92b2b2564ac6c8e8f2f12ce17e3646dea74c1411b312629d3d92e46c8d9ec469e24ba154b197f846a8650c952c632a513ac187a9c4e94a16f213f60a788fd153058d82ae4282cae162331b02ea14a98d9e305091275564b8294feab25d527896f0320a415570b9b8a91fa82a5e5e0ea912429d2c44eae455a94538a78d89d55d3c8da7f1d04192eb14853a2ad4b1913a8596e4b8ab13a8325d52f587acc5463a095749ed524ac8b3a56e93816295162a59c8a54ed528d25e9da5c23c9f41a5e25f3b4bccc4bc46a3cd7278c93311e11a379ad4e59cec45835a94a90d6a79da542328f25ea7097a9cb74689d419ae7625459a5c7b45ac61e27c4a94a8f0b94f952832228ca5c4455246a172d0174dea723cd613e47c46560952e5464fd0617270b7458aacccb3152938a93da9e770f8284f92ea908f22e929294ea509da566b22d331318cc2d4aa3023d3f0b93a4a2145bc950b52885c9d294b4244ea1550b2554c15e3070a9152ff27f279585491b5b0a52a52e598a5609fe6e25b071624f854d45fe1ae0e2752d52c9e3250c4e57298bf416252cb4fe1fd533741e220a323ca5952fd27e7e2a454aadff5b037aa62293a32255197fd1c254f598882cdc955284aa953e2249fa6249d8283558829c448a0c2460b37599fe361565704baa49d4394a05f55cfc4651ea52a52a14a59cb52716625d4b1958d1c47a0e559821829f2ad4a6b878294ca2950715298cfd2b2d4644c4be2cd824c54a1e331ad851a150511e4ed1aa5a4898aaca92952b2102a67e9510e47ac65a50d3b90c3c14b4909d44a564211e6d7e828c9fa0c1cc1484a582c9e16fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x2401108100000000000000000000000, 0x8268ef6200000000000000000000000) :=
  checkBlock 10 8 16 0x9d3c92a8d1461e47ecbca34e87fcd51a20c4ec1d2b1908c9f60e1ed070f69525c9591e83a355207b41cf33b22d4e59c14838591ac8d08f83a55521ff354154e59bc449a364584c52b1923249d2afd0f21e4974abfc2a4ea3591b3ec16564dcf121e8290b789ec89478830793d916ad1127aa35055392512748e4a7924aa33d4266499ee32468f185a544682aa54a92351e43d1949d0b3ec160e4d47513a56899c44ea873d42e92e449071fe879acfd42cf69507946cbe235824ccfd27e839ea7fa35160eaa93f50b233070549ae36ff3dc1449e0a20f29444fd464794e8794d55a41c78c2cfd10b1aece0f2912fc9d2aa37da7c23c9f54a162a61e28e4e2161df0b43a0a8b1dea308b27d2a598549171b8287b13f27519bdf60474593b190879ec839f6a39f93aa911d446464a443c761e28d0f8cbbd2e20aa92746d05490e7e6093a970d6a71f615afb439113060a4aa2c4e4958c89dc44c182a4d1a152a312f28c9554c943b90e126670f68591a34a2d2a22c458fb0751c650578a942b413a6549c44fd779660a58ebfc4b93b49916ef4684e93e8391f253fc1ec6d7ea547794e24c8b4a881444ad52a34839de3fd07938957ea5e32494f51ea53a347e93b294f577a5c56873469074ba2cb3083a54b38c89d3f64a475ea8387941093a0dfb1907b7ea5497232a51074f6224bcff12e8f8ca360a4c421d3a4e4ad4b96627c9706d4ea0c879fe8b4a83191b39116ad52c641069d22c45a1e731317ea5d2a13932a631942c3da354b1110ba09273fe33053d5f6b112e598ff9aa4a2668b28d4a25d070872c54aef0893066e83a0c1d506b38788b27a8f10eb303cd2e4b077884ba3cc108d608295169747cac499164650f4a4fa23442c46ac4f29313e8b47c1c4a4fa52ace0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x6401108000000000000000000000000, 0x8268ef6300000000000000000000000) :=
  checkBlock 9 8 15 0x93952b12dcb3182272a916ec1518f25888d2a4b774c74a884f9cd5252d2b5bc5c12ea929d4a14a4760e53a342a60e495de97588a514ab712eb14588daa41ac83ba552b705bcdc90a3aef4b8a0cb4274ba2349d74a4b1d83ac50609d41aa421d072c52eb7295670f12e11aa912e8b528a92c4c14189f93f4baa425e42b130425d5225d6211a9fc854a8f9584dd624ad045496e16e4faa452ac51f2508d588e949552495275bc3e0e41c9713e4854ac104291b0f8392710a90a354ab153849a149790a8390b5baa42368342ac4495525ba16a559c140d68325a8925a82c1c4b4fa8791a4ea5d5248425e72951394aa8c0fb2751a0ac1216b352841c5c49d3f1b2370510b9382cc9527e930b1274f95228d1a4b827dd28341d3b518b8950e69397471141838a949d2e59ba61f2d097294b38783fa3c4f835d251ea304793f3f3d8854ba0cb38b95125ca52ce0b2158bec399de3c8aa43859cc52282820ce6e921c59c15521d2890fb40dd20e2774bac51a1f6748589c52f5b10b58a7292881a35d33113781a1e45df63ecef519d2c10feb308bbecef5188d749669121e1131712144c3df61833711260c3dde874e87142cef12d7790f74885c3c1cd1a9a953217d83be172d40d1ba6a24818ef85cc43ee2e7786b3ee1e974a81ad1a858f6519824484b672a94abec1464acb6167f88748449642892561eef20a272674690f77a9c7d93924aa912543916b787acd4aab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x82401108000000000000000000000000, 0xc268ef6300000000000000000000000) :=
  checkBlock 9 8 15 0x1050d2930858c9e282a7c3a52e46d194fab490a3a13125eca85262958c82564274a32691f60ab11621e52e82adc3c923818793a49541522ab03dc0d1a04ec7682912955625e296431d7886094b1b49c304a535c860a12e932b44292ab1098aad2a21e7b0e2ab56842cc5627309892e954155649a4424c7b4688d4288b46d5a4841ed029541556a58c841a14952648d24c41ac4486322330fa78aba19cc8ea1e25e324660a9174a9c1d33b0d65b89d295262c45494e9329677199380f3411273b8cc9e0a052ab49397852ab52b19415e307099a955a5882154ab14991b24ca51ec52a2d4e162930a5a4a96979ed073f4484e95686558c752e16225d5b1d46c24d2a14b03909fa2b4a509398c84b115a4c93a8dba63b235591b090a5562484851cd4a8b16252a4c4a883a62852556241d6e831315887b1628b2b54a10eb12964e194957ea5c439219a874c8c974c4934a87b2b54aab8cbbc08790c149d3d89ac855a608953bd4a20a52c8420a6990a32835884aac41bd219a87f8cab40fa4b9ace2a906b3e87d4b9124d490aa5191219fa324ea5d5a2543ec1562834f81ad1b2113e429292961e8388512aa58cab412e9543c56a963214a8d4660ab145878a7c8d3a44a95274c6c25d0e52846cd4a549d2a74c3c08d2f9fc546b7238b88bd6c7f4cd0e12a2555a3d9828d3bd4b21162236ad2766a1553124e90a1e91a1c8da4e879d24fa452a2b48d8812b51a9552c642a51a49ca95288d4184ae33211219fc9d1b27e8d94aa94ac1556fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x2401108000000000000000000000000, 0x8c268ef6300000000000000000000000) :=
  checkBlock 10 8 18 0xe987cec0b744ba61e7eaac27e7b15af14664a9ba3c0fd55a1e43dd2a93a8751164ba655ab31235690f5b802ca0d2f3b91a161ee1e65588504d6749d43dac43a4be3d874c8d061d32544a741d49d87a168183ac3dd2ad55bbc2b52e20e433054e41c8ccac82c6d6e1253a90a85842c960aa90833f93eb7498f11830542cef11923e7695a170704fd158256bed464ad1943c496068ca0aa70609ae1e8cbbc45e528c86b0bb1943d0b4a87f0ba38a560afb559351521de7b25d5a2645b8d653952ab59c942ccef438ef2cd2551c2c48cf1a2891966992dc3be4659aac0a72aab6c6f192c0c25a97a29190b73cc3e4b078ea448c88f2cd524645991ea99796e26e7324a8cacd0785887a562233749947192221ecad43e32a7058c3e224bc8f1170f4b63212d4796e53c44c182c1c818a788890a3c8890a8b8787b4b447a14b707d45ab632ef46896a0a81cac8c92182a0687a9c2b4d612d58a347f5388896e8ccb50f22d1f0709092b2b968b74b60e8189d4848706535a2e1eef4b81ce570542d0f21f1908d479194955a28d6f0720a8783fc160e48451c6616b3788ad0399552a3bc348aa955491113b191399fc85628f304778f148439923194a8399ad821f4ad21477a5d628b222548234df218595b4cd0b83a8c8c84ec852d2428c93f51a0a6f85acdf6040cdab177c44569630711e23d0a5685bbbe2223cef4b60f190c1778ef818ef464465632d83a5c8c887778ef4cd1a3be062424b51202a9cd3248cb5034abbe16ab24223cb385822d2aad2cc42d6ea383bc4889218b91727a2c52b114692d0bf2112b078c91913f9ca972d3c49c88578a5a085b2cfe2f218582350b194448891151b0442e2290a36ab77bee6226412b054690b4ad0778a3c20a8f46ac483b048c9e23c60a0d64ec6435a5c498d660c14f120b0b8390740dde214c11219fa5a11a7d60d243793f46d5a9515aef7da8c878fb0ee77ab4b71de828fb56b051a09d3064282bee16ab93853bbc2c451ab5df031de444ad0daa758c1c7780ca8f1f4a796ce60e16337162a73be231904e952b12b51e15aef29d170f0b149d3f95896cad237783dbbca78184ea762766b45bbd378793927c6081826b3e91f5b24e5aa325a4588f4eac60e9712f8c8a31472b4de1610e51c9606f105bace1e4450390887c44ad044adc564aaa987c950e5190f07340e86988d7212161ae224451243d0342d5a8725a91a064495aa377aae3aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x6001108002000000000000000000000, 0x8668ef4200000000000000000000000) :=
  checkBlock 10 8 18 0x419de3ecef7f9ec97096c7477a1d6e891fe1de8730c731f65d0f2811d27e8e6ff3d8a70e67128d2e0552fa05f2b11395390e5889097d6e5185f1133a4fe2a50e21c3bba4e6b7089adcbe1cdde40a8d12146588d4899deb77ca84186a7979f620b1b7f92d7788bbecfd42d3e1525186b3da3433854916ff3dac6620fb389d32d0ef27eb6a30aa3c8e6518711e45d0aa40926a32a66a8d44830d0258cb4a9162ef162fd090bfcf61df3551a352e951660aa77a0c3b8b32866a143137f9fe3a0fb9c92e8922e8787f43e3a3d91385acc4762674b05021fa1ff4174887d049ac74813fe724d52f5b07ba0a6a19dff314694b27d2721e28e7f3f64eb30e297588790579a8df1328cb1038a350313e799e88989827d3d62817c88d2a43aa7c748f9819530f09c9751a49d0f7c9524b827c74f925d831310b40cb2305424a48ebe65a1ecc13e4b187bbc2425d4682a4f651a343a5feb19892e7cbed0e304a0a1eb311d5382fc2c4b63a7f59a0453a7274a348991360966388539c4934688d29c35acd02f9488a109cc7512609526b0389fcc12264fa5889cdd0f9c83dcc55283135468a94e6620a6714b98242d0f45df2fb03066a7e9ad020793dcc49746a9c40ca59532d152fb3f84b4fe812c65e1531d216b13e61eb361a74474a392685897cb4a3c3e867704ac5d43a791d50ca8d6d253065e0bb2f3fca4a560a4748912aa9304b7879ac1266d3f81fe6e87ce4879fe5d4686b11a7f0ef0f3fd6ea18985d2028489aa3a509ae272d14305098c3e7282835a04f62440a2949dcda48a84ba8d5393d0ff1321616e7f93833c4d53170439ed132028b93949e265d3f892c051354cbc5b8fe1b52d0912e9fc08e9333922a997c14414da244892755225a33891424672a64a8722c4392245c4d6f0f5981479ccb6b30f0ff89a16304e64b90b3064e7f10528e4e1125d1eca13f8f987843e727b24e9c975fe8d08d3b92243846ce52a272953d946a97d9274751b4844250e90d0c6089d51cc450d272e90e1a4731dd4689262950369ce1225e6d0ba8d81a8425f4d8e92b49e124d4a114329476260ba770be4a62621d1327d2c4952a8e8c152d46899cc1dc6b3995944aa6172d095a18732448b508871dc9529c21e86549acf62a47322c3995248a2439922a15b88b2749729ca160c3ddea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x26001108000000000000000000000000, 0x8668ef4202000000000000000000000) :=
  checkBlock 9 9 16 0x2543e91a4b48d25e0aa913a8288b46ae421e4bce52a4142726f8593f2d083cb67242a354624e4bd34908a994a741b52a45a3572242939fc8789fc4d161bd470b60811ef9a3c9c13a96be64e7f20a5188f22487274dea90fa4e843a267f23d0f9695b1fc2ec144d67f1325a93a8cde0ff1321d430b59a947e8a13e843e5a8dbf52a0fee943c259163d9668f10f46c962a4f62151611ea9285674f21e0953dcc4f94790f44d2e73a3828e8f28e9642cfc425279492756642284950aca3e2f4b49e5b070851f41fd3a8d2865228423d468d0e29d96be41294297d4225a7f42cb93f53ab32e828e4e7d2370911b236a225cf92ce4e2349d13e9784ca420ce623c9f518a11ec97468730f6974a859bf4973a49393e4bca4f94ecb5020712a53a8322c0e67b4688bca5214ea5dfe23c32a8c599424b9fc1ce5a50c2c4e90aa911b276964b952428954583e97d468d52ac42167ea8405d2162735409137ca7566166fd07142d3b294147f8839a9079490725d3e8d5c87fa2497083c853a20f392151b29083a36423a65b055488f25c9688bcc4f9479315990b09723e5a8dc3c97470b32268bd2c41cf9479ce5a08d83a3cb3909744253f9494b1cc4693a9796a0490bfd622373d4252d27444d174b83fd129f194979a9fc53662829059089f21e8fa182050b499aa345189728c9225513226a39c89d2350aa9046952a39f852ce71747846a8d2b4153e8480b139cb52a8f87c2d4ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x406001108000000000000000000000000, 0x28668ef4202000000000000000000000) :=
  checkBlock 9 8 16 0x3a49e92aa707d3d8349fe7d1268d83aa485824e9347c1d1ab911a12aa728d820319750ab329c8d508851075392e8d5c81d64a969fe6d4741c485379fe106972ccea7d07b9a91d3a44fa15fe8d54b0c59828e0e5997c204927c9072ccba30dd31310217c8dbe4b32e8fe0ea9724e96c1dd2835082365d51ae49f2a49b93f43d668388dcf521608b31cc92a5694b0cda20e5f0f99ec4c2ea0cfaa14284191e4b823a89d25d32d4a52183aa43f88da0d137c8a324c47521419fe0ea146adc1524b9432d4aa3a0e20e32742df259a4c11b5ba4f377ca0e1f3272a4b3166b742828ca9968b78ec1dd28313d8984b56e45ba4858388559a84fa27e499ff2b0b7958b928cc3538b728e2697146508a323a8d90a9347893cf51d216261174f53be493a1e3a65a49cb903cd7d1e734981cce321475fe08328e7f2722d210e20f47f22dd24bcb56f0746ac461a265396646c24e0ec110ab39388393e41d1ec33044790a45acc1951e8391d5c8a3215666098e16095554d6a71f440accfe23c93059c6e5a41c5ca3cb38ed344892a59849a168f08f21e9eb336c94484fa85548204d61acfaa323c3e92b47b0c10a5d85832a05f245986b35b889c9c619827f1258392d1f5461ec7347aa422e0e5c8459cd1eb74b8a744cb311360967271f23e9fc3e9076092f43c9f12d4766e83a3d86091939741764a94a15670b085cdd1e89836a443b8fe8559add4214661cb49ba0e12e54cb42a51e53c6e9224ea784d345b9090fa24269969174b25683a1e731374794f036197440e521432b4d642899131860ed2624e568f0b130cce49a9e362263b94f2f45a151aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x8006001108000000000000000000000000, 0x428668ef4202000000000000000000000) :=
  checkBlock 9 8 16 0x235071d09541a0e46ae44a85ca0d1aa701d506a927c1ad6685a863a2142826b46c8da16b33ea85f201ce82e91f274c0d4206b44c75528346adc8193f5c896cc50753814ea125dfa42c8525d3ab30a74a84bacd3ac111e8994e8d9a844d6ea11424baa442d66548fd42d029d11e8983fe72a72de621526b29e0e8d8e844d6e53a8444c60ace6a85a75f2c3107549351526094f3b778304ca53bbc1accab7458b7254a96187b13153a26c318630e061ce421727b035ae51e4c54e89b0e731d3e51a18cef0854394e25f258584886b43c4d6eb3089214ba29d1a12d2352a8f8586b44d6ec350a943e5071ed3e2068f0713f51ec310b478c6b34e8a1d1c4b4ba54a9410a7fd6c952f94a54a9c4aa2c29c852de622751d29d4a22e0ec34688530c52846a0446a3aa58394e1258ea9481779ec428d24687fd0c53bf65e3f52a8b4b88394f2f3bc468ba52a5410746c4d164b92517d071fa9547898bf54ec310a496167e892a156eb35087496ea111d838f69f0a19e8286b7412367fcc5fa8515219e068d2963be361534f21eb6474a7d1c8127c619665d1e84792c812e4970f947a1e067fa74259fe1528f3d92d838fd204ff4ba5506b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x6001108000000000000000000000000, 0x8428668ef4202000000000000000000000) :=
  checkBlock 9 9 16 0x46aa429d2a4e9520f689a9d1ac303f552692463a7c883a266b23d1ab71024996e1074251e235d2814a93ab10c1808479de7327e120d649aa4b12dc2726b979863ea3ac18988f0f67f2343d94658b0c1ad461ac7f24c9d4ecc33daa4358feb71f24f98649c7d2de3ac183a945487742ca711b424fe7791385a2d4a3e41fe3a7c9f44290e898fe23b0744d0974a3446e3a7c883ba51346a4c7c8ef0def93e842c7a8197c476568da16ef46a8ca55b889a0e42521818b702fa3cea979582fbe6364b04697eb60be3eadcfe5b02e96e4b3e85b9f49d495f24b80f4fe8d1747d25d4a930778be4b838872152f2168f12585a0eef7c92ea311a23b077793342616399fa3bd0b3f50a4ba2d6244c22e0e0764aa3d4a2132b2129aa3b1b53a3489a0ea91079d90341d139590344e36b70ee8393e06d2352aa51294251a3e53a8eac51f0b6185f1664b825ddea33a4858d7138eadc42e724ba74950b3858ef10646d0b77982a35b93ef91264e50710e51aa58628c3997c41cf951bbc44cd69082f9070744dd220c22c1c4489c9ae0eef518f44f452d1783ba513419fd6e8d04691e5f5188324cfe22ef92544192a1fc4aa3d1b07398358b7519260b73fba657070a72ea4af90fe17d3ab39387ea552eb1046a3ce64592e217134744f9cc970958383e9fe2653a4d825b90b10e899fc1acb13fadd661ac4a845a561611aa70ce8b2de273902c617374788f27e0e539cc2056e9761a965aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x4200110a000000000000000000000000, 0xc668ef4200000000000000000000000) :=
  checkBlock 10 10 16 0x44cfab727e97a161070f25d4eb31f210f135b887a6446e26f90928673594e550d67d2ec1566a1089bc4fb4c8599424fcfe0a264538fe85c149f8daa47d92e14e54947191464bbee2228c972ce0ab908f4bd663d87fa2d174b853acc0f24bd64b759c94989665392e7fc4e1e12eff10f8993f25e56b71ce0a26482a84599e4977dac42148282c6363ca16627b0b13d95697539824441426d9f835cfd830505f4c4da3dac45092e0e297589728f0f1415728e86523285989092ac7b4ba9e5623aa926455a16a12e44e4bf310ab3b87153a5c4754655852cd650aac972e4a39a8a12e4a382b0626424b90a92c5099f9727b113a08429633f8887b44e6b310775895217c8f5ca5c828445279fc15560359f682654149f51b05f68d1135583fac5f6465fe1331323c42a16fb878828835897250850975571323c969625c9394ad275591efb0a1588a70775591ab13fc2acb129d1b114ccc4da20c2ad0638cac55839aac46c3e62a723684820d625597c758b846a1c9faaca987becf611e55cac4b48b9cc4c21e7b262ab968415627384a9c2b88790c9f0d2a905f9f87147a1eb19684f956451c4f221e479cc9f84bed2e102fb0a10d68d25e2613f469325f05d88a4e6f21635a7df6a30466129740a0a50932a760a5435a62608305066b4c40be6d9f9f260a86260f250a049953858a271707f12e5f89cfc4c8cb2f598609f259c9ca90be10b9f97cc1898939527f1bc5f5991722739166609f32753aac20ca73c8a713f4c94f139c93e979684093598a7f4312f8e8aca3a794c90b58acc439f2608b12e52e20c549ac97558459ad6612f35234990ab9abe54f13878196624ba9c8f182831313292540c74988a720c8f4b91329d821068559c4423cf62228f4b90f11741c4566b18c83ca1eb30a941823e2e879ec979aa342acc14191e59855a0c47a1eb39a946990b34b90a549722cc899242555651566515725f8b89aae4b34f42ea561f112729882e92f47204aac450a20cab26287972974aac5f69d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x42001108100000000000000000000000, 0xc668ef6200000000000000000000000) :=
  checkBlock 8 9 14 0x879f6810555684dd2b4f495c06328311948ede85bed2b1112310efb9a860a0d2a8d05d419f60fb39a0d824b81027d24e56832228ca4685bed2b0512e28c8188a0a43d1d569193bc21f35215531312b4192354c151ab715a0ae8b2cd0a15c5191e59c65f605f918a759c660a24a4c42b49daac45f6274539ec6d14622e9347a1eb38ca142465f1ec3d8db118ca543d92b054190525405f91a9d0a8292a8b24c538516228577853a1632879f622c814a84194f2b3ee0a7b46811f19b2a3a3ca74459270512b4196649847359f63d9133ec89829ecb1943dff4312f539661c46b77a4d16041c64fb2cce224ce41e6627d967234ea141ff559fa3284a0a5348d414f62334d2350545a552eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0xc2001108000000000000000000000000, 0xc668ef6300000000000000000000000) :=
  checkBlock 9 8 16 0x1114aa0aab1314292ab115a415562144164698a5562731325693a3c42766aab9e8ad0672a69a40d0939aad2a29a9528448c9750adc2dcfa39aa60a141989314ac648488d8e919429194ac8c4251d4467e11b0991c15623049520a991054bac40d67925c78a2d2aab04c9c55a828c120aab182992c52a732754f2b091ab52e262a949916050a160a8b04aa2c938ccc4415260a14397c9329d17232464392639850a1d169758841ac478a64972840fa5091ca5a467749821e62990faa9285068d0fa3594245ab56e09f312a46b11d918771ae6a82b04919124ba544c6464bab424e46445359893148c226833541582044a648da0963311172325d2a1239ad0ca14c55a73060a34ca4a92f12a4ea249711a56b044a9122349539cc4d602b5826b46a47352c505255428755c4c569522651d2268d5b829e722152610a934c5171308b3ac7562234549428501f5314188b50c8c439164ea5d0a20d2325d2ab18c85d1e46b282c1132505230999ab06269e9ccb10d6419522dd2330542870658ca7422741a190e50ab41b49789a4e46d3188898c4e46505118ca5556ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x42001108000000000000000000000000, 0x8c668ef6300000000000000000000000) :=
  checkBlock 10 8 18 0x13b12550aac3d8889ed3e589524ed0b9ba3c27e87adc3a93258d3e4a8088095e46b31565484b942559d56207b3aac41ecd619542ab4e8990f645ac440e46ab56bbc1d55a60817e8ac1519264bc2b92648c3cbc63a7cd1413b39b29f2851270559848d3f3bd1b450ca5084492e60a368b1d3e47ca14509323e47ca84972a51b055b89ca848d0919f28b2dcb3508a311651bbc9310f5b926b38ca1417e4659817d46459272346d14950b724e8217e462dd235982dd264c9468d7cc15621de8d12a3ea167daa43be767d89712efb25516ad10585916195263ec8b42d5ab30974aa0a15b2541420a972351649a547209c92e8b2ce7e5f050cdc4c67efb4592e499feae1b42167e4961e53d464192607dd1c9342a2ddf231424a84c4be77c8d5a972464b9422149756ace82b1126135663b8459e56254885acd422846b0be77a8c8b46817e7e77a0c6b42c8b56adc3066a0aa224cac12a4d67d84f4aa32cd460c15421825492e6b0a925e6a88962fb1f23a9252633593952a14e8b31352de1e608a1779cc7d96643c939e2a12cc25ddefb2bc8d5a0af230d642c6b7d9b488a247d8d6974aaad0f1301fe0aa12b56e20ca31e4246a324e0a2468b1b52a611064a889c8cf92ce0b27588ab27c0fb3ca7ceaad07daacda60a5455877aac9f608a35886d08b2fac4c14a984599de2ce160a341966b17d810d07370951fc9d3589aa74955095a59c4c12a8d2249d3595a19542ef056a556282bed57270ab899667d84aaad120f65191156bed3e974390f28c5d20a1572395adc4ad133bd6e1431313d415069f09ad1e269ba4e9ebbd56c1095d547d3a88f4ac47cdd0f82ac41acfb519421ec7910f77a164fd0c87a26fb28443e7a89a349e9f68994d4c5df1126e87c1556444459572310f919b47d9ec27ce249d174451e1eca787a5d62950a38e8970f6fb889f21f63ec77c4cea44d1b112265391377be55644d2311a3aa5c44e6af95b8474f92864a469542232395a267d9d4236229558ab4e709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x402001108020400000000000000000000, 0x4c668ef4200000000000000000000000) :=
  checkBlock 9 9 18 0x99245463fc9c3693b44c7f146368ff270999f8fef19692739c17d323fcfd0f8ec2c08737c9c45bc67e44d0787818e4e55a44feb70912644cc747a3eaa444e1e84853a664e19c40a3c9907f1ad56910814588b1ec3d9fd224d9688f256910f140507489342a4ea22d020ce5196e4d48c9449832a44a38594e998e892c7427f0b7887f54cb50943c3b90b478fe42c9c0859f9bc22cdf2f43e1643d4e3fdecda4706d4790e21d464284bd0949c8e6d1f6321e28f0fa8523241c9a1a4b1369ecfe2928882ad2325292998e90a3d20e087219268f9b89924c870fef10f64caae4a1073ba647f216266d1f68c821a6485898855c9f5521524391640922244813fc9452eb69924e8384cc747d89be442ac4458fec312d958a32ac8b89b9d6f4f07f10e4f21e850ff0303b25b2521e1697aa4de4852543de211653a154206940e17214650f7388596e7d11e49aa4049a4c6cde855c813736c2e4a4f60283d4442eba25f25a6a7b3f12536880cbe7a3ec6c2a5265183eaa46d29d1e489013ed0e24c870ca913fcb64e21e78ca51921e78c948d88d9bca1949f44bd0a2de1e3e455a664f3d11649c4c90e48aa4a19780fb5978cfc55cbe1642c43926a973cb62614e3d8fe851f61fd5650a44488437388537a3c21f0b78a2d863c44fd13405e30b40c2794281adc5ca0e0ee932462680aa51915242e4293849cb99fa430b78819d26459be0e40e321b47f244b92a44fd3785bc6034d037956499b4b21bc8f156935494245849d0e45a84f12ad2325023c86a9ad83baa52641c5191621c8b37cfc22dce8f43e1653a663a5d02ae272708b7cadca9a3849c85979631925e1326f8e962a94988d9572722c489162148b97c654f23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x422001108000400000000000000000000, 0x4c668ef4220000000000000000000000) :=
  checkBlock 9 8 16 0x5c9cc61088a342367f214b6768daa4277218587f37a7c2233f54a32970fe236ff426321ec4fa1447c25138587fa843bcdc10995c451b30a42951fe44d3d5087f0c28d4ac644fe5290a5a2429697c9ba330944d430b6086086b42a35728b07d2f87d25a93a128d4784f6321bc9f8588146a558244c4a93e4b51f3b548850e78c93f4261623249215527d5ca8c4684697e4e548fe4d4a9133279f8a9081339528d7f846612e749c309324bcfc42e7e3d9bc1b632548a90e65499d1a4cbfd2a3fc8d08d1fe127fa167307c90f3d2a86097d1a1826d3fc9d42ab084cd51946c2e90a7f93ea9ad8e741c7fc24466564ae0f212be4251e41d3e55c9cd612eab1327d035b04534f9329524211bafa34979ba322550193890d7c3e66e80c9dce8f3f8908909767e6f0deab1fc848612167e4fd090999ba032d93a3c488b6cfe424fe121230793a7e16c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0xc02001108000400000000000000000000, 0x6c668ef4220000000000000000000000) :=
  checkBlock 8 8 14 0x1fca314e553047fa4e19cfa23c8b30493952778ec8412245c74d653c3c458a9132b724cfa539271224a926a92dd1f2d12549d1e26416e6b3b94e49d1f2536821727548a761a3e5a09923c8b61c2c7f11ea93ebc41dc8f8e89f3e85b8fe7d152939865ba3e5a172b74581ae4f1d1fcb760a5c24c762c43fb04a924d2a25cb72269311649ae43387b45a9cb229a7f885a2d874912d4bd171306758a5a54824d5594985829529cd6204b92c41ac2fac4a95186b5bd34338f145835b0ca996974fa10b9daa42aae45494e5c8ce9303b256764dc5f58a8c4ce563d87b5390f3586b28c589cc8585b0d1e8d11a08d3999c854591d4b47f12a89a34969138e81b52a6b46a4d825b89396f2b0de87873538951f4399228d4f9ac0c1a8a328d35a2c4ac771acde18527214952769b9cd1e137399172b23a9691a914fc2d86a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x402001108000400000000000000000000, 0x86c668ef4220000000000000000000000) :=
  checkBlock 10 8 16 0x42d525885d2a4b15183fadcb94583fc6c8b12223a913a83990a5d0e649cea6d50c2d8611b27d351d08dd351ab11ce2a4672151ab90953e93b46a3a09325b9c975c87d2128d90a88a3562a31331fe362373b11b0985b0c73a9a4cce64292e8b8c91d2dc2da164591b22e3ab911b49cf185b0e020fb1942c96a120fe93096a3a792d424e68d13728c928087b1ce4a4b51b08592a8e4e0869328c445219b89fc85114acb676a90534c31d73adc2d8b73787396f0b2a63a4b84baa4b73e8731099da4d1ab92325b901938739fc88a328da3496a7e81a4e8dade9a2dc7f25c19cd68ccbce727f2790856ce68d2dc234b7ad884c652710939ade66254fe4b1338c9335ba2e6e08d84c9d3f24e472124b64e9f9bc5be1299a4e5265a9fcde16c395a3c4a455a172515d94a8a8d2371d3b9271568582a4cb354f4bb2f0a98dbfc11e5e2332f4fc49a93351e219c9b294692915260a332f8ed9c24b493c50b558f15181b5566124488aa4ba60a549390b8e8931e239a2d1ab93588b2dc8c96e3c4fe4fe16c312d85a4e25d6e78885952a310eb72484596c971cd0a14645b0cb92a4852e9ac2dcb1a49e20f145b0ca9146b92e8a322d0a07f2da16c34c9dcfa07f3387f6098625b3f85a2c3c4f939c8d1ccfe05d9f8e76f85aac212613c61630c78aac930b6c12dc87a7885a2cab24e8e9565ba1cba1570f21eff1fce66b0ce11a7fa4c976096e1266d1268d06d2e9826b55885aacff2dc97619dd431309bb0e4a8988d9dc479224286b226c1508c6c310f9baae4e061c9e6e6d24a4d656909ac1ed2e8f12b44d56a13f885126c10a69ac97a4e8f2ea3ac321223d161031d60a5c369371172f23a36bfcb20ff4d35aac30d224088b4288b24c9f10ac32e842ac4ab3684de4a671744589ea133748b063aa18c921142930ce4b9fe4292f5ca2c8e84299d2d90b0c9188dbfcf1a68ab30e6f35157270c384a36818670b235bfcf64788ecdcb39421fd86459734d2e8671fe59e6f1b8885c99c2c6369306b1eccec325e4f9fe8b42c640612e90aa19bc4d1aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x402001108000004000000000000000000, 0x4c668ef4200400000000000000000000) :=
  checkBlock 9 8 16 0x2464b84fc8c977daac41d321f66d25c25b0748d267d589825382a9ac2165d509f69109193a324692736c8c234e24b5229755c4c12d46922fb0dea74f81f727968e924efb4f8fb3d9743ecba8c93f859b427cbe44e1e0be4fbeca143a35561267d06d93814267aea4e5f27e33230e67b24e9758c245385512e4667a6d20e48e32509527d14526707425164b8974381c6468b12145c1cfa8d5887d9c51902ed3632549ec971f6808692c6324acfb549b42a5f60ce93952fb29ce9918919ccf64ba3556ff0933d92e41cc1049d1b35d35f62ac6441e9b0b01e51f0749a353e1067d08f39a349758ae47f86106f7dc9d561133586f7daad52256e71f65397254bfc0de3faa5f73f3d86d1fd191f43e86996aa407b47a9cb19692d54a352e1cc46a3ca3074c9e5a8ca9c0fa8d7fa5ab108d11a9720e7e539110ee1ace951906539be5aa98393d234216fb41cde4f90b4c8444d6fb1f683cb51aa310735919508f64ca9d82c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x402001108000000000000000000000000, 0x4c668ef4200404000000000000000000) :=
  checkBlock 10 8 17 0x49c6d827481c4938cb065683083548a3096835bc1c06f73b049f518609f291a5a5f0be3f91948d82831c556fb29c30460ba5060c12a5d22ac992dc465d250b065683041a655210b50a8c8b0fa4ae4e87a0d6f0709955a9d231d156548a310f3a58254aad06083b6a1ec14b523057919831d5088307f9b87f43d82ab29c428d67d92e41c9774aa40e94b4bf233e424d2d93b05561bc931fc4aca94195649cfd0f5ba8522054cb60e8d8a17c82fa0ca90fe54a867e20e1eb721e10ba8c9c2dd3228dd254cb60e4f4519c50f146997cac4fb1302e9465f919f2081cdd062ae27233e56e11e3dbec879c47dc4405ba869e5f9191e3dba47d88f11ea33885b94649c8dd27d12374891ba47d284978991e445f6875881ae560dee70e69f51a0c1ac5be6e9fa1ee924efb41aac5589e986268187dca41bd0703488a31bc7f0b741a7ce6a160c242de7e03e9c56309918b10a19f891a0e1e48de2b71429192e23ae921ea160aae2603ea65069f11641a3a3eac4c107d284d61dd1624e6b4ec475233f22d06b78389f2c4c112e609271d8a1142c13384194289cfc9754aadf627c06d50a46464baacb153bfc20d4258893bed13445560ff899dc2234f5b90a835480beab4194f2b0ff4467efb3d8558b17d9dc3ed628f256899d24b556a74b887835aa4dea72c44656229d5311041a7d5228450cad4eff03e97c7723eb62575b4ce8a42c8b0d6a325d6220c7754823ae95490a78a335b50ade0e01c6566b212e94fa0c3fdf60d674cd41ce93cacd67dc4506ab28c9a90f2561ae27353ec7da26ff5581bc9f95a0c20d23070d685c4d6ea160b0c23e568988522e0e11e16f29464e25124d2e0e72b01ad1697388ce25cc320d82fb23c2f92b22cfa0795b9cc4ad0b3ca4d1e2671942c61c9df7074f84fa0c7b25c20d6e1dc8361c1d5213e8cc8d130a2499869707b3cc1d4eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x400002001108004400000000000000000000, 0x44c668ef4200000000000000000000000) :=
  checkBlock 9 9 17 0x119a1877cee5a7b0a77796e43d2d8ca2c778c14b4fe05932a331328d161135b9de594383fc4d32ab0ef2cd0e5192d89b9c0ab909628b3090760a262573729c51962ef27e91a1f212a806145a9dde89c8c77b9c6091719a29130aa4596489946692c65a8d116246b128e0e7792f2c4a72448702ecbc83ac4c28b081d6cd64ac42e6e8397d1e2672b42c8b77a8e324a46b2c447a0e779cc4592743acd42194a104bcdb252e4f651c648594628c878cacc23cf642d46ef73843916b31220359fc8b97c651aa71214692d438910da398ea87a18874bc7f50bbd5614e22e0e3993e6b11a496327786d1d516b121c119ad9ae0e77a8d2f0915111e3ea8c8b2de5a13e459ad1306b348faa38c84648ea7242ef44c8716e12f53a5d1321e326b09122e32b355821ca34788728c8b77a266512e28e12182ab938ab28e071907f42e963bd2b44cb74bcb5cf010ef2cd0e21c87a2ca32265388777aac5ba261175d1469777b9cca49cef146ab03fcbca3839de97968b128c0e65b87c4c28cd210f434892358bbd1a234ef1de97093a1ddeab0871fd2245acd42f901fe5e43a17011012e65f2b23290a2c8591aa34783e49f979ad4e1b4495012ea4445c84a3598264919887f21691358489550b055358ee7f50aac4388742c7f48acc464b73594e1323ecfcf910eff3f82f8a13fcfce785a2e26f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x400002001108004000000000000000000000, 0x44c668ef4200400000000000000000000) :=
  checkBlock 10 9 18 0x41a7c4f9225baac0a77fbc5119190159a0e9909991966b11de40c53cad133be464651360848d625bc260e8d08d5592308f236227358897088c843bce6e946aac4862210c9d74a649093ab17f858a22b309d1fe6e43c9944566e912e7c96e0bc889f27f95e4639bbd0e1ce8d11a43d094bac572083ba5069124659a5c2dd2e0e95ba5cb348aac425fe4251144dce83844e2297227075ba3478a0e11e9741e0241c16e97919e2ff74a644e9464440bf0951c8d1a48c51c644eba4464f24ec252e09788a4659a1cff55ac68a650419194b556694893a13f4b9a448aaca14c87498545091284a92ecb51a1f23d88360a3444cef468485d32343d322648d34bfc27c20d3e559ccf21d2a14c93710f399531315639bbd1a8710f7ca0207b84a34a1308285f2ef212e94064e54a44aa1a44ba44b909707797d0f4ba6259a44d244c50bbdf23e4ff0be4b9428712e7ca451aab021c4f55966970e955966913489748d1a405137cadc5393a1dee991a1e2ac43e26f92cce948880ccd0b116572750e9932cd45096e3bd5621e4ce46b7046b066e43ddeab749233a491a1f0758858a84589d28d0b34c91658887a0cb35b9e3133e841cee972022ddd28312e234e68b16f0f226f12461cc7f0be4bade260fe9712174c8ddeab7f83da3cb3021956839b893c3d1159ba44dd233fd562ac2a93ae9878b71234696e85aade3131165b88b73848c9e4bcdc8192f4328448d374bba556ef43873a3441d1eb70f14050683a7d727505b9e4ba3a88f12e479e49ba1e83a85622ac156a13287b2acf2f903bd46ab3c9420f655a5c8891991a745ba84cab11423e44ccaa7b42d1e43cf159a641cf0b2dd37479568984b964e7212a177887942b739c50aad6675438ef285230fef10ba226f119556b70653c8ab156739e5f229d1323c56d6eb378a652220e0f28f27d6e7521e222794bac57325 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x2001108004000000000000000000000, 0x40044c668ef4200000000000000000000000) :=
  checkBlock 9 9 14 0x254878754c557110eaf92224183da547f22d5607f88a325bd0d2d4b84a4eb2b19542b10b34c877a7e9748d3107f4b9ce55ace2239ca18ab22d6ef17c83c9561c4793ac4439d3e4b93748c9f55be43a9230e691be491c44ca23cef3dac612872121cf351bc7348cf18990b2ac2ad2343c24739e242d57135b8b341c3c90ef14d4788b355be40b3a0aae4e0beb322de3134ca441d48ca0c3d946e725c41ade2240c8ca0c23e3297106e710648d112dd2e73c2562b906d3bd199690f28683a57193be1208f77a3291215462dc25b09998952c54eef12a3593e4b436c25631945825ac44b9940bb2f30a4445881a1d22b30ca488fe244439fc8b59be54210b3692e06184d0cfe8f043c251eef02c4c30977a562626b212a189a2c21cee89884d548f77a8c464aa1dc8b5b858a3d0f85acdce0f66d11661166992328da5b0103da448b599de51a26f90599b50e1cd161fc8b22653916953094221d0b07f97a9c286868cbbc43acd2309558968979aca345c1d031138390725f138c96f290b3939468389fadd2789be5e2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x3001108000000000000000000000000, 0x44c668ef4204000000000000000000000) :=
  checkBlock 9 9 18 0x25e081aa4f6459872f92824a7b54986459741e87330d352ec8473a1e02404f912d22d470b9b89ba4ea324a19d730304b5494d618c32a64226f0b0ba92aa5470195a3c273197f84699e627c9190ce4fc0503a68ff40642a710b08b85cdcb90aa45c969623c6f2ae0202f9767e739730b08b73a2e45c85cfd2b4dc7d27e96d34ba0faa94cc050f9086f117218b926e93c06168f51acc22410eb935912b728c1868b28cce7d090aad0b186499527d284ee25ea32ac25b43559468d2449321e22c932ae161fcb722e033f3e4d64dc564de909564b6033f39d4f1170f59976ea28422cce14e3baadff431565c81ad4e244a750aacce8d0ff45a5a0772851aab33c64a30ce4586f1667f09b9fd665599e7e51c2c242599fd564586722ca5cfc2cd170f13f45bfcd62ac8b2ce16b79c8b308b4c67e94adc4890e4584890e6b5486b5bc3e4a42cb708785926b329c1fcb75587f2dc87859dc97a8d3313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x12001108000000000000000000000000, 0x44d668ef4204000000000000000000000) :=
  checkBlock 7 8 13 0x3dac4b70b7328b177c3ca587f0feb128cb7839df2d0fe035c3e26519952d5b9370ff1126487a4e96a24a777aac2dd6621eb78991b13d44e224c92d44aaddee70d617d4687891a1e9bce447c45624dc0ce775594f0f898e71568982acd70f9ec45de8d043963099b84250e7f599375382348b9ca4ab12de0e24ab17789cb9c0c73527260adcef3588d53c3e26a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x2001108000000000000000000000000, 0x45d668ef4204000000000000000000000) :=
  checkBlock 10 9 18 0x7741c1733b22c7749bbc116ef58a9c839de16251cdc81a5aef478c12c49d22d720ff9e9ac3d92d45ac54f1914e29e0e42ca70e68b77c3c4b6267790721f252562d917370b7358feef47913126ef1de83c3c8791e4e94644d83195c8c109a46c843fd831308c91946a2cf6b153a5c1319697e7e919fe48c5190e918d687a344c55293cb5de11a22cb796a473f3fc44d0e908fe51896a2d2624e7a0d6a34849fc4e16ef3b88ca7448dde9bc8448ddea79ff1353889d3d2712d25b0b25ab72a62692cfc929255bc3d66ab22609328e16a922caca428990346e7a27f434de16ab21611385a8d6e09da690f98a342dd5293cb5568911b5183292489065909d48d49ae5de2e492cdc2e64298cac28d725bbbd1e07554a4cb72428c90e89c2d66e710e58861a861e12f3fb0cb77389ba472f24eb15386b0b13096ea1047a1e165bb9d66049cbb2f618a158c943dae44b50f49e7685cdc8790f9d93a22f4d5585d182a10f63b8fe508a698527274d6ab25e5e1ac4597492a5c534d625d16a158a9c55845cf4a321dce16e6d040cf4d6ab12f5190ee792ace3224ab12dc2c4a34bcb46194611a5d58c644dc574bb19979279089748c91a3562a71622326b55ace561196197435b0487c841827d8ca8c45a468790f88ac41ae425b86b24d46286a728cb70ee4ea5a8f58a5c9089d9171921f213592b2cc96a1e4b9ac464e64ba2d62a18380fa6b21ce68d25c9583ea070b7392ea30a34b8ba11b218784e8e68d06b9da5c999274e92e9315b35a3685a8dceb92843092e1fd160184ba7d9bd344dd26a12ca978c83d96e972861eb10b7909462425d2dc49a1e8624c8d1ecb728cd639c879ce46a5b4344835a1e5d53845a072f0cb212dd42ab77c2451952778fa44d72538b72a45bc443b96e5391e990d23eb065a14ba1a0e77a564f9ad131112de5a4ae121f582a38c86b0a332865918d64be5aef5544fe4227f4396840d44752dc4c893518d63693b552462a47321d2796d0dde7725e898a8a4aa698343182175221753a6b3f849cbb2f485dea70b790845e7a89c6443a27373f83f95293cb67e1744494b40d1949cba7f24a4caa65eb355850c5b9f65b132165483f9ad865b8495470b22cc39b92d95a3c9090e4848723d2611f0b519210771ae1645a8d6e25ca88ea93216888f6a35c84c8da4ed545492e25e4e4854d81d0c19497cb6868955bbc24e43c2c51adc5190ea9aa823e174b13288aa65a24f2f8cacdcf01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x205010c020000000000000000000000, 0x8229ef0200000000000000000000000) :=
  checkBlock 8 8 17 0x246899e5ce992a91a97c3451c2c49c2424e9225f0d969eb1b0859ee7e28cb5222ab1332d3788d0de935f873c4497899245cf0d1ce97c2d1b41c9f4b1094e89fc44e7559840da591ea7910e17f11308f27b558e209697f3741e227a9647951897a343c87aa225d46aad6a0fa7921239c933d4f28d22239cf5424f2ab4e81e52707424e7588ab39d0710f114cce44651a1eaa711e9321d6a44495a270b7381e4ff2c48949844e2292d3485c751a3fc5f4e97488a655727 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x80205010c000000000000000000000000, 0x8229ef0220000000000000000000000) :=
  checkBlock 9 8 14 0x232ed16e53932a33d425e7b0d6a342842a8d13888850ee8b3d61e4983bd2651cec42c3cf558a3446825a65464988ea541e52a4890d42a8d6e1271d109264e642c3562a11ea4454e254b14f9113d4a14592529c4763284a5442e3284a47131238ea12b149ad42d53e2968d3b4f51194693e855387b12aa1095214a139922a711d9c842a25093491d23a8686b84cecf539ac5262563dc8c3dc444ecf234912ed111a59ea2b66b4ce769f23a8ca460f5399ecb18e66ba5873213139593303d9e51a50ce49124a8e8adc8e1298a661224691257359cc98a66494a735a16769351afc2de4e4241e6724cc64e612a77c9c9ca4e7dab844e328e84a9465fc651d2fce42663a92a132721a29c8d8e9cd425343da74ff21ea309f2f9febf1394cce64e64e1cd461398ecdd1989c2c0e70f448895f8992252aed889332568e9cd270469425fd349d888811424696452d26798ece5eaab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x205010c000000000000000000000000, 0x808229ef0220000000000000000000000) :=
  checkBlock 10 8 16 0xb104ac2d1e425deb5212bf11a2dd4210a3995c84a4d7ea3085c444b622849ae264357e43d0b12a4e8955b87721d47111119bc25deab0ff588b121a7fa856e44c89a1ea7458a71624dd6ea10ed46afc4451a439630f51887a9c29288d2e1ebf23627f4729e969cc4c4466e7787aa234b87886a851189a8c509feb75581a51abf1192544190aa31e56ea12744a61ab12265fa7217e41c35114e5469390f0ff419dea15baacdb310b75093a17ea12265fad4868256715f91e7384ac5262844251a42542b11134a8959cc34a148c9e50946afd4629293444a0adc418ee284b139a8d562fc3be36b710610a8d44c86a85625fa8c438475df0f425628b111a782ba86261db4923b113fdde1cc285114a91aa35faacbe050a132b46d1aa31114ead44f52a20cef51adc3fc46a8ca18692543612b1095a4a1a88888d2c88ce5465056eab36c8c23e1a7f9de04fa1e6e7fa0c0ed4693a8788873c6d2d11d969ce888ed13b1143cfe167fbbd5623684bfc9f0b11e6168c87384a3d6a1eb0b4351121688ad496a227fcc54e10a232615589c965468d13eb51192c9191e5565389348846ca5630d09fa4c4ad2686ac4ab91c242acb186849bd63607149ac612ff5f9ec071889cc4289205b89cfe1a84a4c1a6224990d3b50a9f518931dc468a327cff41c3c08547c3509919fe1b48d49a844981ce268b11e4fa4e1ae71063b53e50869125869fe7349afd6227e91974bf1138eb9c9b9fe43c4ea649f9374f8f587a8e2625a4b6167fa1ef514625a6939e8e309da4fe17117786d1ec24e1a29e6b1ee22a35fd2c06146c457e06d24a2227c4d2b2220e61ebf0f587a121b49523622ef518e720c771115192aef4c9cc22677d36221133be9b1142dce87a462171d445134cc9d5689 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x2450108000000000000000000000000, 0x8229ef4200000000000000000000000) :=
  checkBlock 9 9 17 0x90a5f3b0a35b96711013f4b2da556e5389994f3b24d730708f8b892bbdfe4ee1a2143be729308f9cc750d838869fb3b4b50744458a0e935980ef2f85a2228e0eb38ca345b91951858c1d4e14eb196812a8b83ade2208b3b89942ac51a0ef58c8c28c9f5b91d2150d58c1d070f088b0e362dc9d10f86ac5064650f21e8ca149310d43d113dcdd4e04ca23212c66f0d3fd6612ab9126b112a57c9f51a5e2de4f1910a265191630d9d94b4eca588c3e0e1a42b91949a64a51267fae42771d24e0e2161eb177a5c1f5de41c83a2477a0ea52c443cff7791d8385729e3299090a72ef49cb18584cbbe1f2d3b83bcee59c84a314e418ef4389bc34ef908830d6ef51a741ed121ed1a0eeef27eb343877a2546a514e448a50ab27232217073bca7a5a427327ec3a184e8b730c648920e419477794e7998849d3f0712728bbc4fdde83c3cd69588892acd2713a4a94a398ff07091c351b58bfc48e3a4694a7f8994fca32c60e4ad3f21e16ef49aac25c738890a20e7349847c443da7c23e567787326299cee0e8b9fa9351839c1cff43c8c9120be92cc4f31155842885948164f6852ae330f07b24cab9ca1f0700a794a34b2449ed0a49c342566b518711641474b3595689468519ad3e2047126683a52590731e9212526141d1a42a5a8905f8b85f83a7696843c5d07999331569d9ac9da9e1f193dc454a12b7ec5c1ac8fa4885495df0f07929273498a482c8e647a34b325672938ec1c2766542a4a14a36a4c9726290a15130d5883fcf643458c3e767722e14b3f3fe1a8c89dcc43e96252c343992e52c519633b9cc744ee731983a4d72bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x2002050108000000000000000000000000, 0x8629ef4200000000000000000000000) :=
  checkBlock 9 8 16 0x8f0e6ef5aa4c284e758a8c0ef3707f2c5432d89839d2a44533430b151a85deab04ecdd4e275de2c49d24c23d2f7a926a75a84ea3c5cbbdce1621cc21e6e39bd56a8f0e75c835a1c7d1cd56ef9f9ec498b10a192a9c5cbbe1e0d29527c44cbaa322677a4c44cef4983cbbd46b9738284a6a3b119f8b10a19fa665a73c4c1eb0fa593793a9c4e94d24af54b4a109d4b4a1a6c469628c46a844fe3a1f6429939bbd568914210a8907f8988977c84485de47c250d73827aef5193f2109328d3b195c91906b2c5eaa72265c897a1e4d539de8b13e4ad194794e46484972e777a4d6a0d614288a1b370fe44cb67e7392d0a19ca4e7797c4c4a89cc4d279783b9431987a9c538ee07b1f49a89284a7a589305d8c8a4d353d90b9c2d69b1130848a9c7d14e449ce7b0fa4892d44a8c1dc938c94288a64e6ef55a94125484e693d649092a5884e9be4e9309cc752550925435ea13a9512b44a8c4fe3a93c4e233713988942142528c2146a150d3b3989824d2a4c943394cce719559724e424d7201cccb4323e96939cc74a68b923e729289f91e6b2e4efa0c840d3491219c9e697112969791123a47626939ca43195ac1c24d4a1dc934e84690e21cfe379472946f97ce437c9d42090c1d332730c21ca3ac5139b8b116253a272d4de4e7f02fa6f271848652e1a4de0e12d37d2e273f0875093208d58cb44ebd4ba264a1378509fc465427aa5b1349d4b2f558a5a5e25ef52854a49cec2ae5e25f1914a55cdcff1327e0f5559427f97a1c274a709d5ca4a53a2693379134dcfe444e22349321d1f275a81e5214e962294b14392737cfc2f88cdbd0e0d32b93a3dceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x2050108010000000000000000000000, 0x2008629ef4200000000000000000000000) :=
  checkBlock 10 8 18 0x5fa34b51137390a4e93125e5b0f22e14d73c96269684494a25d3b214c45397f2d87bd49597e17e53cb44bbd491cae2e14f2d131224b95397ef587855917234dc5f93f8793b91c95212765a45fce5433189bf42427eafd265091b050aad7f2311b9797ee729321898a1093d348d90a94897786d17e919128d17f3b046acc8f0d67321d7e93067469faa1044cbf35966509b69a12e4b24c4b9126546b9e4b090ab2f889a7429cbe2fca74ba14ae24ca1146973683ccc43c8e725cbf42c843c839a846505fa59e4da528a125ca31164997e73294c342d651234855a241165597e2647c8c4583fcef218984b53a5c39c9e1cf2f23cff4bacd3239c931ceb32947398443cbf9d923739cc9d9ce1dc9339e420da3a8ca47b9e4a97848a30a73d61e970933c835acd134bb9cbf5cc3412a89296865092d5985597e4e56a9316a92bd5fe564a12e496cac2b2755f8795a94296bd4509239587b1fe5ba5deb1726e5a8b50bea124cbf91923099ac926972fca12d65b137e82cc97294a72596ea10b32866ebf16a46d2712f430cea124e978a55face262871349c12f692d4d71b77b9e1212f2d089a4c89b9d2e7909939889a652ea107b172f55f85992e2ce829927dce11b4b8e699509d42adfa24d32849425c89fa12b30b9389329773a744adce50a5aa586cf47788908ebbca725cc4a57a88ba3692bd5fe11b252741dc52646930f244bd51a2acb54ec860e246939dc07346d557e9317e117274e5dee724a83a4e2fcef247079ca86120f34b17e8526e53a0e9912349943091ea1ec9f294242892947b42a4d7eb986ccc1adce29d2ea186b52927256e759896c761e3bd130a75a85acf4975fbd50f7f891a5c7fa4687afcab1ce2974d5f8b94b84adce55c850f4e94b551254b8e72e53a25c41b9c4f92620cd25cafd0b411613684191253a5c1254a91afd0b2d0918bea32946da58a7294c21c4bf4b8ab4851242a361a254a325c868512752e468890973d8e28d5f9dc0e28d7fa2e44c7f859a350d5fcee4693166778830beb32fe1a16647d6cab12eef46d2527b9e1329 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x2050108000000000000000000000000, 0x2008629ef4210000000000000000000000) :=
  checkBlock 10 9 18 0xe644c957ea311a4643e9a4da1a47344aac5552d4650d22686a7d7e558773bcb323286aa284888bbc899eaff43676bf46a94738977f842b9d1909da8cd252a32bf86ae42356625ca52557e1cf2584890acc9288d9edeabf7f839cbab389ad42e41eb1143d4286aac1fd567f96b2b41849a0c418b97a94249ad44354227c254a38cd3d273fe222233949deaab8383d61eb91ce508e748cff49ad5de126214934b9ea0977ac4c4bd1390a1f0d73ae4223314347a92673cad060e784a1f0d07752a1e73a466725e73a1e48a8e26089469ac1f54384835a1ec3889fe7b035c44e7a5a723ea8ddeab0529f4529ae2609595c44e73d51eb51fe21af504bcfe1ae797891bfd0915652dce1c52f0d90891a328d5182365ee748c5591a499fe3fad51989ace529d029613194b97e55807fa2e57399ed2abf25cab084a1abf3da944b87552966b54984b8bf52c244492e5a8ab59bf5421fb17097cb567130ab4b5125cc35ea1378886b87b0cbf08d4a90f3fd3aab22250488a1a5cafdfe4448e91a790a59e61e2230f3fd569d21e5fae6627b09320c735f888b0c3990a5c91abf3d91621a7a8ee50a74bf21e9555a2443d115a83fc450d3fd0f21a43deb2f558214d68d222779ea8793d11284a35fe1cc8c91285869ec1ece6ab5fa944457e3d511558889266b12652e227a942ab00c28552964f65582fc44931267a8fea53585599c8550afd1a222b528490849cf26b7a942ab4e88311124e96ab28c214d621572232469ed4abf86c1e6611361c3cb31275991187a3487a5a9708d5187a8f4853d842a4d721c48527c1df0f968889fe854687311285869ed4abf084a5c84acd1a2fc59c4d4a1021851b110909ed7e5992aff498b34749692d5992f137aad448911274ff5992f0ee8d528245669d234950772465e1651aa533839a1e2fd0f7fc44f53daae52a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x42410108000000000000000000000000, 0x8269ef0200000000000000000000000) :=
  checkBlock 7 9 13 0x10312a519671122f451114e896c6e8a46e6a24c49a06a74aaac167511532d8b83ad549f90aa92e41e4612a67e9588afc21e4ba3cb35490b051956bf9fc3d3b059c2d1b4855258cb4ee2fc28cb1485525f8795ca345fa552622e85cb44b54f0f2924ad1e2867b87a16bf42c940838da3ca79b89d10f2359865029cf34b32a744fa7e95558a7222a9117589328510b9fa2e47a557f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x142010108000000000000000000000000, 0x8669ef0200000000000000000000000) :=
  checkBlock 8 8 13 0x44c435628515224d624d4b13d5669d10e2cc939a9622e4b142a36928a740d2b231524e489841d2d138893729d238199415289ad935139979e4892a566f54e87aa072f4fc50e232314e10353907674968617cb73ecdd2aab15512d91c354625c9921d724f84f90e7b2255248c0bab992a5a935892f27e4bc5c27e7b25dea8f4aafc0c24aa7c49aa4b18e835a7c952c458a4d7e13a5f24c24cb13da9cbf2124762216e9308dd3d067b81a3e461631b1ec3d5628f156a70f59ca125b89c9728b42c4c2156243887214f649afd2e12e3c81eb2f24ce47a92f819e53a54aac1726f3c842e4e79478b91f47f0a93ca3e7e5fa4d66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x42010108000000000000000000000000, 0x108669ef0200000000000000000000000) :=
  checkBlock 10 10 18 0x1238197e88c342a97e75494929ea26566a10aa7aae444d0955844932551e5095fa54264ea4b4f54b8c3509350f284a545088197cf21745f44bd5569d01648f91cacf53d8a122e88bd4349eb134b87b12f408f2ab2121eb03445728d59ad41454961a8f91a1e4fcff43e2610af922686a5a84a5d4e214932261465f4c823d0aa344a12a12d42541130d9fa5a852d526bf0935f96a2064310647a8ca72fc4797e939192e56092c8c7cad66e8f21a929eabf08687ccb64b3747a26a321ec322617f233e64a05fc8d1a7509692e6e5fa4a858684ee6e43626977aa0e362727ca1453a5c44c934bad4418f525cf9539312ca4264aa124af589c3c10a977a892a1a95c5c7ac6d26bf358a0c3c48d0f928f52161aa7091c251b5096b2b0834b85acfe4624af587c4d1610924c84932a192a3426492c254281a54b509720cf244952f55590304360745286465f9d44e5091565a7f9260aa99424f950c948180f9469de1b45284ea89a740b35f9e6b21565f966571fe49a24b946825b1b43513559e53af5276226994254246d091ea91c4d560ab36a84f55fa5411739508d24ecff22f3942446e47253d4f642441c4cf54bad67ab10a930cb10a927cb13dcddea4947a8a3102889ecc32251b313e54e23c215468904ac89989f28f44e8e4dd26b116210ab144858a26857ca9c9792f9284ea5e46ce4a97a8a32a47f2766eb3508992a4486569d05d28d0249c948992f598892c488aa51a07998a9d13089d665eb327d3af5098cbd3f24c9f8a127cbf378986710f98a5e7b0879ce8613a7b98a254e955584767e24c9d2c66ef509f4767f2b29c1d5421ed622c54e4bca789be43d53a3d48f1eb2f5384fcfe97a848f4388d24e88a755624e44e7e6f033cdc81439fc9090e8f49acd6a0a3c3e62127172d5f2494b92161a22e932ac499edeb63092aaca314e55946f546879222ab28d2a21ea713ea34297c968a927dea4282e67e4c66ea98882a4ba8d13144a55561fc610f54696aa9598951626121526870995094b215122d5f21f2a71129927c4b662215127ca4d4604c66e898892650a54f5558889ea8d142b559c4d7f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x120201010c000000000000000000000000, 0x48269ef0200000000000000000000000) :=
  checkBlock 7 9 12 0xa508d74ad4ef0225dea53a6d27caac948a2a527155c348392b25683aae5e5894525ea32c61a74c8c08d539673dba96729f3d9c824d1a58cdd173fdd319074a5ea7918a3085a22a37794e97aad4a22e93ba44f51a5a9565888d2acb174d3c4e6322356a8f4bd672d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x800100201010c000000000000000000000000, 0x248269ef0200000000000000000000000) :=
  checkBlock 7 8 12 0x9ca229d2328792b5091946c94252859f293558a524af950848a843a67655ace333d0f950a0e5993d559d2126b38c93b2acf92dd11879494ed113a6471d12b5b8935a88891144c4c4e8959ac874492b51bbd5610155c4ce9918a306d43a5e16c938996e1ac88bbc7751aad4a2c49d1194791951a34274e24990eb512b9e893899622956e97aad672d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x100201010c000000000000000000000000, 0x8000248269ef0200000000000000000000000) :=
  checkBlock 10 9 18 0x2c4a508d11ab1929b45f91a911563d85f9561bd1b37598599b49110f3bafc1dd0e0b26d46aad4b2d0b1275661feb341c58a4a89c8d1a4649512a79275560f68d25458a941f5625592a7926e59a457e930b12e846c75d207152afc5291d4aaac748a55fcecee2fc9fa0e47646ab889843be3a89a4a14b1151c88a3aef55877cf52520f1d5a9250779ee7e28d1183c7456e3a0a59ec454713f888a32863aef95cdd7e0ff50a228d27e7ca0f1d8790d1258ec1ce98c8b110f77aac95838a344ae4aa11255097e0e2bf22274c4d568935892a84b50da508f23e8934696aab77cfc448bf06b0b2a35597e50bbcdaa59691311943d6248d0f41d6a8f04de7a86a95265089344556bf11d88a1a17f1d435425510d919f223c8309fafd26b129c1626d5f94ea59593785852a3ca720d16216a129c05f2b9f94abf20d574704452538aae5a8392d24a933fd075f844cbf96a1aa53e507879ac5f81228d3e526bf52893294b7235420958394b2b2225249fc465685cdc476230f0934496a5086d52cb556efb785891b0f1224f962bf10f92a3a918bf9d9dc122a32ac92ac6461b4469dd4b2d08f918ef1dc839f279558ab27e91ac4389f21ed62a51464a8389ed62791461ed4a915fa4c4f65291846afe3a1a4a52c49210f86ca523465354748ea54ba27e2546d52a0f2b0b13ca9c46a464aa1ae9cc4f9465891a9189d1468d5988d2fc712c49d52825f3d529841567d25632b12342957e46a444751a8788d5fcec5186d558a7156bf9183d91e8d5984788f5f9b49152cb4ee091a0e714eaacbf2544f5564f42ae5a9d3897e02f97eab9bcf4c28d03bd57379ea5a9188d59a0eb58893f12a8f052a443daccb146c6414a6d0e243a74de162b32948cc1cfe4b48d2c48ec1cf977aac1c4ab2cd1a26e89cb50108f468ca715281ec7146c944951b2d5881ec968d11aab29cb30f93e90e39ac4f22341ecfa369234651aa32cc42e5a1ec7146a9522bf07b0eab39e82eac422f65258e6790f69146a22b5499072948385d7cad42ea74126a53e66e48c91a6f2b16e919288d24451c8c5fa965a6d0bf4986d3e45f2951624a8ec1c49a1e5f956f9156a533848a4c36aad6e3d13d9b8558b1498b451a365a2351d919374b49bc9445a454a44d0f23aef7c81b6bb2517f1d839cd4339 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x20201010c000000000000000000000000, 0x1048269ef0200000000000000000000000) :=
  checkBlock 9 8 17 0x8ca3aa12242dca34192347ac41434d4ad06050d363687bd51d77aac469560e2ab9181df3126aac8d3da9c5589323d6223d1d13737a5eab0589f6321bd2f23e1a8eb9d3209924ca39b89953c64f50a30fe49cdc34a9e32e946acc48dda3b56e58828c93418285468947ac4234be29e8d3da9e5a850499ae0e528e925487a8d6e21b1b132519d32d03da8e5e7f9d20f29928e328d0f274b9d6691083018e1e7c9acbe8d5194a14f918f952a34f628ce914e8f3fc3fcf68e9f29321a7c9d214e791065391ea30ad9112066e5f96ba6328d01174697e321325f86d3c42d323d84b49a3cf24365e2b71944453cbe24d1e88cb5d2e7598448794ca530d2460ce79234a3535f220e778de790f2a34cc748c9f22664e2327b7f81b4f951932830ef070ff1fe993c911465d2b3258338e20ff59cf532790793d8e29520e1addea314e39d66779eae92f877a8d4b451378c9de7c82fbbcb30a7a8c1e3a2630f7ace497a528c9120deb3092879f44c523538e74dd667797cf226e830a593883224992fbbd4614e879df4f0b34c459c451b43e6e53dde5f74cb5569d093222465269d4783ccdcff2754e464979ff2b09d3d88ccdd1d49a3c4451d4991d40556ef13d4748d274f60798ea552d12a469069d24d56a79181e52623a793a53a8f0f2a77c84995679126539569d0f98ea52f5838f90f626e4b478e279232464f2488e2e90d6475193e4f24b4f574a9c05d9ec65010d2a73c8791229d74a4c3c9d225e6b0f67c8e27925ae94687ccbc2f8f6389e43c8e2e94eaad66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x201010c000000000000000000000000, 0x1248269ef0200000000000000000000000) :=
  checkBlock 10 8 18 0x46c9526b10b32de1a76a3a80a647a8a313e1a4c4b38c9d34b02fbbc5194255afcb3858b32fced26eb180ce42ce0285c9c1f28d3b64a4c43da4d13224ed48e5a11196cc4f910d4465a7c896c4d0d3e546a10ef89b9d6e07d49ac42349f2f88d11a9396a8d7e85089a8d42738349269921a434ff24e328d5980f4e74f87b0713dd2c56d374961680ce526a51379d9ea2960227c2966e9187b2949f24e964f093a6a468596877c2c2165b019ca8c7a8997f90b1ea49d2e5a4051314af59cacd7e910ee3e5268890d3fc42d274be5b194680f24cc64e99b9df2d1d296bd417cf6e71d28c9847a9fe4f83f9274f9b89f4fcff89896c44933d56625a6b20c29f2d35a165f12d809ce899fe7f77d2c80911464f94068a14b0142c7aa031396c9c4ad013e506445660359ee027ca165f7792f3bc25b27a7a7e779ac9f89ce5569d22285a02499115588f10b17cff4fafcf623c2c602ef0b123d26bf9187aac41ecf23d47b58a3ce90932ae02ef07f27c85a033949afc1ea429f53e4693a10a9f4588139cb7558850d242a7ca8bbc58afd27137c8f524c7aa2224e7fbd53a1fd26ab59ad411aa723a23b3949d3246aac9cac446927509b66228ca7226992848ece45594647932e991927015d564391a7351ba5121f27ad7414ee992a345f8b129e461e445a9cb72c60eed16e4c5235894e29c44d6250a246d458bf085a64258de8d5397e16eb12fcdb3117e5894e29cbf74c8c3b562284795ba25472d4285b94f2314a11b07142a553a2c0f576a360e112ef143075b94a48c990f535a7ca55fa8d223e40f26f1ea50be507444d60f52fcc616085469073b4ca8ca5089be4e9469068b23a29cef10d464b693c4c9cba65a27d1d3a4838998ece43bd472d888a520c8ea1af925a89bbdce1d24494a226749e47123b4b7c93c839f25285f3bca5033a048d3c8e2f927ce4899313c912475f3277aaad3a24b1b11d5090a2a24ea376117f397abe43d626779113a64628485444e923af58389d14273c7453bd5f28b08ec46467a87399ce97c8f583aad6b0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x8002410108000000000000000000000000, 0x48269ef4200000000000000000000000) :=
  checkBlock 10 9 19 0xb746e430d08d5596ee909f3a56e10d9d92d1b1ed5202fc6dd2851034c8e24297221dd29d58a5c81a4a046aa616f54367e1172591842e4a4ea1aa95284ea644aa36b109d3d5622c47aaa6167b0975c962c39ba3c2c42c48d2aaa4f612d74bd5560de7b2ac51851ac4d607740d1aa9095215feb13d89d13a48bd5575b4b84bac490aad4a4b42a4f6558912a42a4f68592ba4909d227453e8aa92aca581c3646a7046546991d3112c4f5125539632d3c825cd6b109748d324947aa6e8cc84439235393e4bcb50d58890c64359132d12d19e327aa1aa7529ec24ae94353221a7b52a8d0a1ecab42c234d647a1485a4250d0a089858d67b52cb496c44486469fc342ac2ae5b1192841ced113a84390648d4e7b42ba4146999118595428c874451a10f5b929726b3d829d1aa3075254358e9ada34aa0d68d29c953c9ed2e14790a4a674b54af554afc2fc7aaaca3908f5968a92c40d71d7aa22a32ac2c4bf8ea4b43046c95465fba42ac992c49d90a5a2fd0a11aa32fc4965a24a4aba622ab54a24277215897228c8f11e04a9bdea429ad0b51a341eb5b25a2563b0b43afd5213a495532d24a4ac45567b9f8445eaa92149996255cdc5fa421d29996c645255213b1d5884a667495181f53a7acdd4955d6d250751113dbd5520e955d6e6e0b17aa234b46d3392cfd2e075214f655aa42fc39a9cf6242b14583a4bf8ecb4514958ec455743152888558ab54ba65b259185493a8f1728b08f1ea969ad528ca8c234d65891611154972f51dc853da5c0d68729d0a3d488a1687548969f412c7b549ad46bf096c0d221467740cf54e8891dc7d24a94a062347b889ad52ab52bbc186a728cf24c8bf52822e771958822e76b703a63b397aaad221ea428ef35cec889458188f1470d7aae4a512e869194289728b1d81847c75eab109535832984977494144429e8a4ac7474947298181e446ba6731d7aaad3a13b3c93b4e83a63b3b51d6c2dc85a88ce4e8f540c3985593d2c2b91d588de25c955b94b3b519866b11e3d44f89f53d2e9e1eb5b0ea429033d4f2a73998610d41a8cbf058ba63a52986979ac4bcbf94a227accca28f5216a2444f230d3aa79d9ec1d33f0554a94a9d88852c452947495819251d23a53b1d7aaad5307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x2410108000000000000000000000000, 0x8048269ef4200000000000000000000000) :=
  checkBlock 10 9 18 0x12b114b412688a3e1a24d11778e913a495530d598ff0ef85cb6328d13b3f8b16190d3d45c9531141874946a92c43a501a29ea9d59896adca90a32de5b013fdde9701d30d7a8e925623373fd061eab107ad153ae959852cb4ff4042f937809fef50519ea4acc4a2ba53a54c45deab0a2bbd2b54829646ef091ba5525b967374b83d4aa2354a1d241cdd2aa9166065a2cdd2b749ea9d55896895cb5469927e96a9421546559434a9e413f3dd0ce97787a8b392d2e2e095a4cfc92cb656a95f846c8c970932164abf058a16323d4465325894b3b5fcbc265621d55227688a6442a22a946811e8554a354a2c4a52ce3219491a4a21d4b1112e4fbd5561ec46aac972c48505395676889eaa95fcde1a14ab314e2542465aa577966ab12a13e2354a870ef9da9c2965a930989de7b225321248952a8d0a12d2567f2b10a869668bc9451896a1d3b3dbbd52bf8583d6570d058c354e4d415274d16770d4ad6677c8c48d625b898a1a852ad4e2944e9311f50ab109729526ab778295269d59c643a4773d8ce3d49d9eb0d5494b0a5cc56248d2b495530d092a15624a957193cafdff2109910a8f11f0da2883162935c8830553da9c4dd07254f61d33741d261ed4e8f09d4ad2651a36554e93dbbd521d29d28c21a911078ea1aa94ca36968a3172b14ed14838e288a95660b14192f2d88bcbcf625eb12dc096835894a5b8b161a3c74ace3737046c6d1d7a8809ad4a7484450a992956eef083294b97788314649bbe360a97790a52a4cb61fea741c588164f2485d2752429526649a9552ef3dc8d2e1234b54a9125422286967590ee59ba66e474515d25194a4ac8e0e9d0839b94130c4ac760e4451d0f6255873723a28a9d2949591c1e9e6f098a24a5958089a2c35312cc3b90d44566e94e9944c5062754ef5033a1d6653a966e2c4959299ba4e9d839fc12a3d5672b90846cae1a53c242834984ea354f2b91bfc1ea4ac84f212390a5438a95220fa83bd425cf2535239096e951469094d444992de5aa55490b1d3114a5210f244888a42653d6620fa94a8d4b2d14629532294fa25a7b2c5d3234ebbd5703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x8006010108000000000000000000000000, 0x48669ef4200000000000000000000000) :=
  checkBlock 9 8 16 0x4fad4a330ca911d4450d98959475f2ab0b928c98aae4f070f66185ca1d1651bbc28c9f1079db0ca53589ca143fd1a61aa441cd674ad4a78c3988a3868b574a74f621a9d1074694ab54584aa44839d2b525e4a87c9124f4e49740cff74a7556a7053a152e4b5277c93121a4ea5c21453ad49d96be4d61214ea1a9711a09725cde5af98d84494e4b5f26b096be50625af947c6d864c52d12d44886c4d2f4124aff025cb50a5aa9d161124ba349d2a4b555814a40df33b0e9176b252d6d375397e85097749724c425e372d474ab7c9de83a74258bf435257fa0e10b314952d52aa408d2842e942e97ca9c152a53dafe5a8ea0eb599ac4255523e56a12546a956216a734593913ab16184eaa452ac4529627cad4a3162c39b9254745493b3107b5283dac52f7c814a8558cb49691aa91864a9469d98cdd4e15658cc446c948889ca74a95196a58c744e96a2b28902fcdd569d51cb5de0a543aa423442cb54ab113e3e4a946a9ca327254aad7f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x206010108000000000000000000000000, 0x8048669ef4200000000000000000000000) :=
  checkBlock 8 9 14 0x80c6c80acc28eb1404a79ba3c2942750652ac4a79b9672f08dca48dc0552ef025d63514e83be173111251a73295484351b15258c2d1f370b34e85ba143e53a8f58a0c4bd17434d626e8f85a9c8e824d12a929616ef96a842356224283a548d488f921a257217fa4eb325e80c1d3a0a54990d53a44404b14190b77aa43ea1a4a51b436627c92949d0183a766e2c4a31313e50653cdc7c94e5294359cbc2dd5246851c2d3a0be1524ecdca194c2d4aef96aac588549d28d5395625255a9d664f42cd4f2120e202b9a0c74f23bc85acc52a03378d8529f259c6d172168ba0f292829cc744dd079c8f21270708f3da9494acd7205f94c1c18652b374c853a2023e47b58cdc588b14052e42c9d126b14054a474083a3ac6362029385cddf28f050ca54a29e6b2ad0b7ca9c4e8a952bbc8b88f274a7949174be1680ace5ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x6010108000000000000000000000000, 0x8248669ef4200000000000000000000000) :=
  checkBlock 10 9 17 0x2e4bf12d5fa44ab095558b373aa411a52cf48b8882eaccbf8982ec748d83ad44c497419de12e7924e4b8ee8907724dfee94dca907fa5e4baac8d74972b5838b32941d34b2a61a3fcef89a221ff3922438a5c869d33783aac23b393e91e0bb415988984b9ee0f3712e711fe917486b23c479c4b35cad43bc38c4d2e44d66e794a748994a8b89125aa51224ccf225b3d448711130d25e7face5244cff07f8f6670725dd29d5582162688a344a62688a9452e267facc4688d24dd23a42add3371729ba751d94c1d6a0934b899a360e529ac86856e2e8d435fe11b33839ecab5fa9c5f87faac3888b1ce969ad0a9710a5aa9492ace261728d0ba39e525ca74a9089d1dce3fc99a957e858682750d3cd042a51a4ead44988d434f655afc49c71214a95a8ab5fca60eb10b323e227fa26222b33fd134e837c9c92bbe161166b44c07b2fcf4d689acc899de4bd66ab0f689895c9d1359a4e024049f9ff13242ef5882d5f31709ea94ab2851aff1173f92611e25ea53dacca324e770b0a59c95224d6b011fe8687b2cc2350d3da955208f529fe7b12e53e2e7fa4d6ab15f83e4fe4353e833bc898bf1f225d429d1335faa61ab10296767b3e56a51986146a92d4ab77823d6210d475628f5494d3e52651ced7f0b16a8e91d0a59ea3ab53e852ce4a94741fd06162a54748ebe526b547c066e296bf0ef50967131337c83beb6a125eb389a749991e285662d57e09e7d25c3a4f9a592e52a7414aa1ac8837c97e852a61a4bc4b95393a432989ac42852651986156c359817d3a28d4254aadde2ccab0add2e2e0f27ccde769314b3c87b4284dcf73b54ac57f0b0b77795b25e58be56a3bc4a4a94bd4a2c52f25eef7cad4bf4788f03fa96272f2fd67019685fc445f9df130ef8883a4e297172f989a1a9d17e1874705153af92a68e8308941cacbf86849d125a92f3bd2f3d25a2dd2e2d5f32989ac449d262e4a95185aa2c9328c4ea5a5a952ab7783dcc486a9414a7f3dcec5f5fc2dcf1b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x400002010108040000000000000000000000, 0x4c669ef4200000000000000000000000) :=
  checkBlock 9 8 16 0x95c25034651309708b2ed2682157399b846afe1281c1c8c8425ce8b24d0377903284157072ce06738f9509bc969ce50a041671981a128981f5225cc851983a4e529d1139b893ace123be0617ea69ec77a1e50c8cf999889c3c811663d85d55c0c45a847c88b17f0949d0383a4e52a708b2ad038384cd1647a85037c8464d22125f2fd4333918839a495a0f031337c8690fe779b52ea109734a2d6e12f070951ac7d469374b65225e7b0908ba3e32838a108f9ec8d0777c0d26b10b12fca123c9ca1254a4dde89849c2440e565fb9c909094997f3f3d8293439c97293d2c3bd1a93972a4d040eb49a5c460e0b94e90e27a90a26438ec90ae526539bc90a0e44493899fc4e94e4852643a3c0ea8d54926bf59c2c598b38883ebbd132fcb30a93e6c34924f2d4945cc45262c44b96222e972ce7a0b74ac8c97157072ce4e9317e59b9e122c4a712643acc2c4f649a3cb714e5b89d2c4589aca71627b27a58a4d1e4911e8392d598b112f59cb491c26c25d12a9ec460701 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x2010108040000000000000000000000, 0x40004c669ef4200000000000000000000000) :=
  checkBlock 10 10 17 0x296568f14abf3bc4f612908a18c854c2626b308f81841c443fc0dd22848313e5fc2626052cdcbf2ce7b091f2284a510eb32fe6f192124253f2fd67130a142485444a9528bf7cbbe16930e99b89740dde10f9ba0cb304b9f2839b82f88f489430359ba4599420e2b328623139481038c9e5139bacc9ba1224c2cc97038ca3c40d2655bbe169d0e9398819a5224453e0733c9ecb33e5262847124250a154a1ec47acc74be4599262cd22ab1294293d050c2e7b093e522a52e84d09bc3ea2e908ca12a52ccf926c2c4645992e3dba6060719392f23e06b325e133d038ace261671174ca51a27b09484999e45593e49cf2e902451a6b42d663d893d0cb31372fba557032853aa7042e72a548c4f94e5f93914a732a4fa0da91ce49750c4e1242c4e90a9721e28449a3e0613b499f42d9c4a184a9408347c0cba13e7d28412665a3a168f206a742be63208da0e8e4996e89a5c4fcf651e462269d2ac478e28d4bc240ff0327c1071b2332981a3e6e5397e09d92c7b2ae6e8307b42a9cbf87be5d2b116226e833bd261de5b2c48526e7797e934792f24e54a9493598ef20cbf25e5f89748d628f2265fa5eb30a7458975ba4c0d6a589a4648d1e5f8939ac8b2269d59b9e123e4739deab1f259a1ca18a5478e721d6623ca5141939ceb32f96f3d0b385cbc1fd061ec970ca4e4faf947ac6070127645df24f48985492d2a09788a057e8d8484f622a53e44454ab32840ba73a951e4f8ef23d0745956294a1599fc9b83be7650afd2d7c84651ea541c49ebe11aa54797eb39087793d21d1e5fa94f924eb384a4e160979ea3cbf24e73836a3c42d4ab311e295672f0972a566bf96c26020a994c2488849942a525cb305d4892a4085d50c66133d0154e6793d893599f2284712154a091529673d404bb2d292749721ecb342cab49e121e484ba4a9268a6a0e8b20c99916859070f42907119778f70b2cc8c97274cf44b8ce48cb325d52528f2272673a4b348c25268d5387b284a52467c94a7487ca15432d090c66168386b1424ac9ca98487b11649a967a24c106932a4f23e50a8f0f93c90aa1969741de14b1b5fa4d0f21287b9cd60bf968779ad2749c268612d429ce9711b41a4c116858789384a55d23fc9cbe445c3c22c3f94a93938b73988997e5bba52f09509b4418f909748e1e7fba50a0f61edf28f1f2e912e8394b2110653828d54e91cd2a0ce7f28e3f9cc3f92a5d1e51f094981ad2a47c2423e1e898bf23e12e973a356325 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x2010108000000000000000000000000, 0x4c669ef4240000000000000000000000) :=
  checkBlock 10 9 20 0x1fe848971fe8d25eab8182a65a889dc4c9862a4b928d1a4c523186a755c0e6673a0228447a0eb11d24bc873a65b031ce7f84b952930ff55c0e6624cb329c40cbe43aaca985c8409755ba4a7998a69d297049cce6e80aa5630910339c934ad0612612b9192ee74192d1e4b49daa51b0ff9d9f293256e7047cec970359849a0c96a2221e839d27fa5e8381aac25c9310e4b9267fc0d06b10ff48e5ea799873ac4a703dd34f94194eab80d14ca2845091328e5b2907b113329c52e54c251b9a8e94451b094ace060f2a7051d664b21e06b1a28771fe83081a3d07a2ac449a128da06b34b93550c8c1327b5482a496975894210725c9643ac4b929c2c6525c94e7b1424bb0e070f10f1215151f035c87c92f4711b479172358851646b142c9789738a2674c242d826e8d94a168f4bcb125929216993a4be2c52f61c0d66e73a9191424bc0c1ae530f08d4188383912091a347987a9d0b404f6a91ce4cc85c6447a6e89b9e4212990a3545464e7818a34bc91c0c8c88392e3dc84a946ca61eb912e4b5314187c92f4709192e8e9984b49a0d2ba2a2628e971742ea468f25f1328b0787821ea3419ec087d1e76839ba5c91a8b078189192399891a274741e1e831329488323d521ed728d39c1ec7141825a0c7b3c93228f3750c9344d729790ac50a26e80912216bf1f2b142cb44641473758b9c9747a262ad669d12e59a2644d5609347ac5ce03d9fe6e5cc2c96c057ea90a35c95673813aab99cb54e266a712e73a74969cea958c3c0895994e29d3242cb522264126855ca346522219532468a8a35724ccb18cd1444499112e759cb53a23423e6e5cca4047cdea28d589665ca0345051c2cb12a25bc051e09d4cb9d672d54c0c087ca4b28d12d3dafd4e464224a79684c9fd2646546bf8585f94689235191163891ab9588232ab23566495135fc2c4c8bf8c8ab46a9d2212d44d072e57e44dcf0b0479672344d254b51a4b4855f9ceb154823cb344e46a946424d0a88849a160610b20a163287ae4465722e562971475c9522868f44c81a26b385b9c0ff0b8c846a1673c445994f0344888cdd13549331032fa270b4caad3b2125e9587b2ad7e22c5fa4c4ecf56239c39d5649922bf808ab1f228c3fafd1a9312d55892cb57e48d2573c04284938992310335916e7285661ec2024b3da4d7eb136855a07551039b8ab91a1e8d0735fa0658a860e13a1aca10ee9758c1c24e4212f4558a9c0f6972aca93b8519567320253a5d26bf99c254b0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x604010c000000000000000000000000, 0x8239ef0200000000000000000000000) :=
  checkBlock 9 8 15 0x2265f97d1ab3060afd26a103488d4460e3d982bf5185fc242457ee953869252812130708134b056a9f060bedd20c143a0d425981ddf61831d42542429a422294bbcfb368e93bd09838a5c3d668d51adc20e9316a24cea8908903d99a72c13aa849d8e8e702ec4d169f1372f887d2cd2a308983a74369128497e4351d266879cd27424d2a188816b398e85ace47394a9a891422253949d3b3111349c226b52763a7d9c8499424f97f39224e939c1c29d264f9130ca9f44b050217c226d21465fda4d3111122242e912792f96634ba416652448f2225312cdd217c518ee890bab3348b321eef4393c444b7519d24b48e99e261671b44d075f9130b2448f31d3e84f8fe97a243bd2d4493d0f3925e8989cc4e222ce3a5bc9c21ea3989093a60e17c88a8d127346aac4589f0f284a84ab4188b284234ceab5388ea84ab7788508d33aad7e2d4fb27e5269b1b0d22174d3f4f274c744690e7f9175f9f64fd6b4b10b539f65f8bf3edfe73034a4c106933494e9f5fa14f611ea322c51888a8c8b5597c479111de43926ab3ed464f1265593145c9c175f67394288827df6738ca5d34a144461a4463a26e5ac45fa1ce509565ac451a73448a5a9c2d54e15485235428b1123c90aa30f228d1245a4eab040ba48596a123a63a4c509869a42668d88a624261a1e4893a65a4453111246ba63a738385d08d55a9ca302490d2e9e446d7e96a15262dc5bbed4669073a152651a1d66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x8204010c000000000000000000000000, 0xc239ef0200000000000000000000000) :=
  checkBlock 9 9 16 0x4390a955fac4223075a891cedf621ab513334c445b0b199a157e9f048c874aafd623ecb51fc5fc4417c16d7e7d9a56253a140e6b1879e25a8992b5f653a853e1426d09d94309434853c5f7235ba0c5b8428b78dc3c42bed32b310e475f60bf92c3c19c609ccd63ecff1d1253a63a58c251a538fd49453c7532133369133bc835ad2d270efa3844a674b43cc22ce4e870fd4a93243d134690f94860d050f12a2252546afe6673888832242c51d84a221e48323489a59843ecb13f92a3cc9cf11823be4e78a1c46962163093f4448fb60a471da4889087a0b04304872257f33889cd42ab20e599de2227ecac83bbe4e16683983273e841cacb343888c1ce62c49d27c41cef5ba840ee7793d273c8265df273e9274388ea26ef39aae46156539ccb316677a0f270ef3a64e39c8c889110d2893a47b4184a582839d27353d2d6a1624a9e43b50d368869fab12d4a13cd2c2ae967d21c910e93be3a86883cac4acf6838ab60d2e2211da4a232b48dfa25288c940713dac49faec8e12730735393110d999fa6958a157e234ed14e0749d4d252c339a47d46aae272905594ee92572946c25e293 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x100204010c000000000000000000000000, 0x8c239ef0200000000000000000000000) :=
  checkBlock 8 8 13 0x2b4a10bf839129325e748ef1f5262b542ab24624ca1839664ec3be0e59a4dd2b716a5689528d6e0bf46c8c29e7a4ad3146bc527290734996a538872fd422329513548d7e74a34598b32fe4693146a1559232cd6f1d11a7e92956a165b90f48c9196a4dd2a85bf4ad10b89898cdd0748dd222498cdd075fa35564dcbf42c48d424a931257232cd1ab70739590b4cd312ce6e2fcef2ce1e20c3dafc95ce52791aad0f1123a1d2ab2b6462543da7c5397e779d895a3c1ee4648e0ebf49883c94ad06d2367248dfb6520e91c754242c83aacb52fc9892583c3c2fc8fa382fc4dfa8e88d56c8e2212688cac2acee5b94215a77c2c7ecc4b388cdc3b8b33bd6e509312ce230f04b2dcee50bec518ab43c8f3ec1cd2abf3b8fd2b456a36222dc39a8cad5087ea3cb30e6bf49c8d0eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x204010c000000000000000000000000, 0x108c239ef0200000000000000000000000) :=
  checkBlock 10 9 18 0x1df0f2fc43d620e9889265d28d5621aab14688bbc8f232fb2fcbf2301f4d29f5a84692b2d39c4ec45564c8fb48c3096b11589ec5a91124c3a8f33949c055889db3743d1e419f61270d3f4fb43d7e735880ca4e52946b9d3a3bcf25d096bbc9f85a1a25a91bbcbf889ec419f61067377a8d568907b0e7218e999aac1ac9337cad0614223556735fb0422443cfb96835975ce88a355613d4610f859e420cd2554cacc39d3e21eab182e746855c1cc110a49acd322628126413a4f10649a1532b30a34c926c11232253e5988d24ce755bc6527e85aa7c13c34a8d662d53e1468d0a3378fe17c87bbce6991a5572d13e146459661d583391de7355a4c26485926c14c5562ac9d24d66e78e828526b52b488a4620d6a448e90733c4e935ad41112a9ad6a8310646a8d825fa7cb30be4185b22d5a49c608f287b9c93097c2c879f74717a15669912321e8d8c8f107d91a344be16931e210b78b050246b9e522465f01e672e72e8e651a241ac892eacc48d1a40835ad5261fa752354273b063a4644ae962634b465237ea4e6914b2f96648dde184735fa345167211ac193ca41025f9b89c97e5a2741acd244b053e4b5df0b88aac74a2251c4fa04e9444348f2749b6621faef0fd42afc12683778855f9b421546184e921516272e92b5565f918b528c88931499b455c9c5f8fe73448790692fa1442a8cab1ce9359ac50f1304fa04252ad87a1683a35e21f683a64608b7598b327df7298c860a9c41cb79dab5da15a5982f843cbe8b2468759ab6528d07490a60a3632306529f0539668524e3230487839e1e5f46ace52998990f10b4c80eefb5b932a3132b334cb48c96a5fa4c3d9665bb9c1d29f519664c8b330451adcee183172325bc1d260694f91349ad424d32b373d2c598b35b9844c93e0609a5469f5f8932854e0fb434f683869465829f5a8c110b519d3075b9cc499421073ed3ec15a820c9f3a582fb42c45c1d6e10e748e72aa369959c9e3a91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x10002440108000000000000000000000000, 0x8239ef4200000000000000000000000) :=
  checkBlock 9 8 15 0x5895698a0c0b298bf4b79f91f2b06b4c444a55564c931272a4a632358bbc4a98212eef58afc46885a25624cacc0f6ad2cea64f90724649e0b290a32ce1e2ce0a105a4bbe526921e59a244588b28d5a53887a8d0559c651a232a70b1939274654e5bcac1a64e4c96e4ee33071314eeb20d26b5186b2c4692651649bbd2e10eef059829464a9128d1195691260837c1e172715944932204894a851a251a166870c24ca56331d55841e767f0d227e69226562255620f3b43e868d22e83a564ae664ac29c932ae730743e3a15996a67071663d94f0f9dc643088d3990a4b449c8d0f41cf6049306562251983cb66224349046aad3b44cb496c663aef5fa943f4ab07914b295bc165629ea70b12b4ab3f84c4c137d3d4e25a9715a8cc151f2b9392b0a793c150b24e2ce16ab14a59898a550547853a94974fc666e12eb308f52967198785394b2b1624fd5a6089fa352d5281172946a94b193c150b02aa5f35d65434767e25b4b4fc8b9882267e5d08722d1a53b064e2b49d112a5146a0c7616ab03dc85255895a0f2952255611ea19294648935a344652a53912ab528ab29ca360c3ddec3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x2440108000002000000000000000000, 0x10008239ef4200000000000000000000000) :=
  checkBlock 9 8 15 0x1325f93b190ef2cd570b0fe5bc344c60a41d6e1df0520b07558ab304b3156599830d1824c896a6633078ea44132ef8e835c75e28c88d49c08f3b49e5f1913146421663235f96285bbe0a1234151a78956b323cbf13b829e22357e11abf8ba9e1a254bf03be634991c1478a630d2722728d91860a5c77aac4e51a77afe5b1d2960a75fce63a4149ca663be5abf9da4f1983a943be6224e51c760e8681673b97a742ce5efd49c2752b0725e28e0e938b31669d7ea5e3222f192165ba2e4650b97c343c9192954652cb742d2b07788a51353194b03ea067299cee321239dce51977c1c1467d2763292bf57e16f2b098bf50b95859bf6332f08f95c9c7896e85a32505314664f0727e98a5217f3325d278ca16ef82ae4599278388723ab177852ac490962b3468b1164911de2c60e79067166c1468992c5df2355825d219da46b31492e5624850d53825e1b3f1fa5bc851b59cac4d64693c1c588ab2c52b14b3190bbe0a09ac156653caca49492e66292a2f0778892a76b920e710ba5893e34859b04fa4748ec1c42c354a8d11747452e3b4995bf41495295658c84b9829074ad238ebbd7eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x2440108000000040000000000000000, 0x10008239ef4200002000000000000000000) :=
  checkBlock 9 8 17 0x20a4aadc358fe17f191fcef4b82ca349720a87a1abf5385251982963073ec46a9c2325946bbd1620a86896a5e6b8cc1c588879ad6efb01ee1e839ae32bf51843617050d63f86b1fd0b37bc49c8fb94a1a434fb41d0514682945434b6328d20e1fe1a1212a9fd0507b87a1a839ae32bf5982f8a3146bf77c645f8a316653afe33070f123428d5a14e7b5f967192f88d1375fc64f143844bc4a726e3c65e29d7f199dc34234d29483fa77214f633059882dcb14791977cac1ad1aa793a947789f5f90713182a0e4861afb4587f435075985896616f312cc53932ef04f9a4772fd6252bee430517e59893c85357dc3e921dea50ef528bf58a5c4860a8da1ea7069588952643f8d6975ba0c2467dbbd4a0692ba6435a956e1df334150f20a86bed628b07f090adcd2b14b93a538414de7f2dcbf25286a354a0fb82a1b5b29d32b39dbfc7e912127255f677c86164a4ef1461dea325cf2fb8285992f4bbf43be6252c14529de59bee322627f9cc5d3ecef0b312752bc48d0f1348f22964efb3be4292c2c53966ac8c111aa577885c85353f5f70f16e5691a0d653c3c234d6fb4154b19a485389b9fca759cbc979df0b1315395a14e9d59bf414ab385bc428c2de7f90cdd198684e61b2b10e59c851985bec959f642c7f0ff271f73fac9de293214a49fcc5192b28ca5f0d28891294953ec14528a525c9d13aa75984493729e32b3868529665bca459c642f9669bc85f62dcb114ea577c3e7612e8cbf47e9f6978a577a37050accae0a295e22b33f14b27465f70b11e59835a9632294a3778a3294b31125994ab17dc3e5ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x2440108000000000000000000000000, 0x10008239ef4200002040000000000000000) :=
  checkBlock 10 8 17 0x1073ec2260e0f12fa25f6b907921d06ad0ae43846a5cf17f878a24755cacc51932132832cd2256812f0d7da1e8307da5cf190acdfe043accfa1ad5a970ad41a542560e10635becb387a8d72b70419dead1c409ebed2e59c855a990fb90a627ea55fe25c990869e52e4cab48e8972fe0a955cac409790bed054a84b97c90a6a8cc3d461228728c5192241982fb5683ed82972c566c3146459314751935846a2c3c4be37a8c4861e7fa4e0d70f8ca5df608937a2c9777856a343fcfe45a0a51bc56607f4652e7b08d35a8d7ea5044aad2a26287a16fb5898241c8290f28df60b78ece4a1a2519839ac465277d89523a8cafd05839fc2dc49e7e3faae0e4750f49df70b528b12cc60823a8985a5556ef042d12c151966254975889f2173f43d4afb618b104bbed19599de993044c8832547f5ba444b8b311277a8d8220a43d0542df69558b0c5fa0e828948918ccec878ef82887d24f1465f6c33893212e459ac4b946bf60a94d32d132464ef8793f2ce160d30510f909073ee32235572721677883ce51a4e6331d52897bbc25d1a22c972addf2324615723778adce4608ff277dc745982555652ca446c85f70f0ab166fb8ec1dfe2330542c06191c151d7790f2fd0542e32a521617eef42e3a4c60ab10c120cb387a0a4650b78add722ac7ec64979f7051e209530a9632928ef4fe3a3ee4f0b61822e0e4bab4245671d07f29c78cbd5a434fb51ca759bfc5994653883967194192e41c1f512b378ae4879f65f8779665fa5c29cbf259f641cfb459cc7d97e59a1dfe23b0f131434a3052fd72b10be5990e1f7070fb36ac483a2d2a42c7f3fc2e5de3fb042464e8e8b15c982830755c9fe23562b34c878a0e4a8fab951adc4668e8e828c851949e1610da5a4f0b82882a2ca316e60bec28cdeb37881655a5881cdde6b60a2c588e23c55ab3468979628b116510ef234f6519f52e0a74690e273191feef4b9ec4ea8d7ea509797825e5ea77e9de15a38a961614b0b7883ecbd2711b42e6e9f88ca532f59c342963248616ef8284de4305464147219f9df0b7db0e760ab4abbc43d62fb23a07f8ea656e9109987838afcab14e99252c142c87a4685c15de2347b2c51942c4b8c193c3df63c499c8d0f099a49825888d9cc7451c660ea50fb464b1305fa3ee0a3ec3bd5653a24b31e29ca32a585b0e5a77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x2002040108020000000000000000000000, 0x8639ef4200000000000000000000000) :=
  checkBlock 10 9 18 0x1111e28e84350a7524e0ab92767a92b3ed0593a94234a54164ec30c358858a9430de245cb48515652895bc60a58856aac9c90a56a9626a1b78a530e36078a9626226a52de0a58cdc1632d41450cdcaca42c1959051ea499056095a8b89aac509ea2449d6194758842c14b15b85d25305186b152bec24282962295868b959ea1871d186b141422e4282a95f75f938242ab4894d4d4fb142b14154b2706f5284d493414fa49cf1488672b54a8b55c4e0e7f0774c885264b714a42a1d4210ea1186992942850e9155861becad94ae70eeab4e83d8ee55a343d8b951a1449df655895a84fb2ae724dc52bece70f2ab86a1d62264a52ac1b4854c9860f68552a24a30b94c88d5295661a745292b0a52e697079390e52e26933784dd13468afc9d1350830d3ab10a143986a57d90926e43c9cc30a53054288c4d562b1f661887558a530c7a10583aac4e95650843a452b52bee4e11d9ba8421e3a2b64eab30c25661aac43bee4282843cdc21e421be5afb89a95e24326f1b3fcfc1dd119b9ce4fc9bb9e127a91d3d484b9cbe139738b12269684cdc7d8fb7acfd0e1491feb27abec8c8a72c51d96a23376192b25a415e24696b073d458834a2e56e70fe0714cd24ee4b452a2d0a7a889122a52b49d2c5cefb93a3c4ed4a26aa5898529bc9bc4d0961889cb51b42409ea59bd2c0de935c8a725686ca44365258a354a89a14126992960f278284cc4d093d4308894294e44cad2768990e853fa95421ec939fc12d2744c8e2e51337a4c44cfea1044eb294ce65af55a85052d27bd429dea294f54160f271398c9ea828969ea1fd4b3949d0545c4c2c40c27f45912a5264ee294c17ab0d572f1624c94288a4e9b844ac612253090ee559cf1d48893b9d7223484a3b116184751a912e4176764edce5aa9488b0c12f46a154a61a9e322132727650c74618a52d4a19ec84939326187b244a352a24294c39da742e6424a612294b930e3ab17d9095242e696938559d48da4c74186a72849da59471105d8ea6a84a22a503ca165a05d42d264a21418679428794693b253f6822dca58e92788ac5eb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x2002040109000000000000000000000000, 0x8639ef4220000000000000000000000) :=
  checkBlock 9 8 17 0x28c22230e5a78a1d12ab1164b4969ce7d116414f19fa85567f0ab44a7c4b4f155893aadce28c44a224b4528a550bc4feab24e7e0b69321ca330c234a51fe5a828a578aae5e139789053c64e4711232922524f193d2c44a227a893c4542ab1212872da4850d2c6105f50973398e9294ede225b4914af129278a864ee74f9ac1194696a1854225a86cade27f5296e0899ad427f2253e51850c9c3f8a14fc4c528a12449aa953e6b49841542292a124d227307d2863a8287d2854b2714697bd41ccbe14a88a844693f399acfe4fc4d570707ac3d162855603cbd63a73ae4a14f8878f561a8c509ce7aa26ab1ea28d8639cf55ca7d121393088ed2450c8529939e2a50f55a820cb5861e32d214e70d6a112d2d9ce50a554a9f07aa5586b70fa5082de9321414484fa50a964e565867a8459ce5d284f5204739ea0d68297d42a589aacfefb03f942a54581d642a513288a8c1ce7d90a0a464242a54a4fae74151123239d2d88a0aa13f89aa34991ce96c4512ab8980e67d559132d15a8501b4d2ab4495b1161844a04a68a19c850cde37117abbc2ae222272f49889a0e9316af510a41d2622c4bd074fa4d6aa520a78b0c245ea44cf549aacd622687a2c95156c318689a14979134fa4e8624c2452661a65113d4828935a92f55a961a15675264488754990a0da3990a4163a27c6d3be271945a9542a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x2802040108000000000000000000000000, 0x8639ef5220000000000000000000000) :=
  checkBlock 9 8 17 0x28482a3a935a9469f024c8939a665a4841ce872d52e32040a867337464509321fc50e72ef4989944cb63a4b4a8bc51982aac4c89aa66420935b95a53a660a20ab509925b199a92d4660aab89849d244992a50946b729c06b39bbc77a9c894985f1cd270751fce6b750aae3a912720b150cb62227c52d1aa720ab528cb78c855cbc0a13f9acad2adf60fa2d4aba69acad78c8456a5a2c56a0a737a5557111564852d4cc164e22c4488b1cc45a3cb750ac4a4a5a7da0a2253958ad4414e64e5211f64aa0b273784b4e693c14fe24227e9329c89969cddeab8e83fa2c27227cad96a2d0550ac4538789fc6f27d422850529c9c94e5d49ad40e72d8b851a4c8915478a332f378449aca708b96a0a499f49ca0a4c94e3595aa13f90546414f4b39a332d77aae26a505f4596e162fb3c54652d2149c5396ef13b8869d4b108b2dcde47bec8694a5bbc50a2c40e69dc75139f8a5939bc1f6265391e46423a7da4a330552ad482a1af149ae451889588b700a342d662f2d4cd27a094949e3ab17d8236828986988a7c4b67208935ce427e731d44626a50969ced2444a6cb51da4ac56a44c778a1044a0477c765a9b9f44bcfea589ce44f8b12265a224a352c3bedf139c9cc1124b489359f749227392ec9d56f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x2002840108000400000000000000000000, 0x808639ef5220000000000000000000000) :=
  checkBlock 9 9 15 0x30c519112230f619268d39c3f8594e8914a8910ee9953aacb50a11ac4f6428cbed161173b157116192104b5328b90aac23444b9e42a3142a7899290b12ae37112d5ea0a7619467aa343d546e72d43592d899297aaac9f4b1168e856a2c73a4c7ab0d1a116b12dd4223ae74656a073cd6431321e4fd37739431d12a3e843c75ce5095b095591311655a5473986359562b52215b0946c948a784d35164720a8c8a6a2c9373887c44e724d1a30c44cd28cc7449a224d5cf09559748c956b5ae8469ce509117a9728b44cab1193b919889eac3a598444926889ea08ca125149ae5ce2dd1a5086922423cde19c7f23dce935a8485193bcb444c444465a52496a66431326e39d2b9093729e1e4a449a54771ce892867f1d12996bd4539133e95a15a88cac56882ab6569ec86921eb294f4da444fb2849fa7a9bb9e3b09559cc4a51982890a2dce18656c6469469420449bd872d14222df673c862639dea85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x2002040108000400000000000000000000, 0x808e39ef5220000000000000000000000) :=
  checkBlock 9 8 16 0x2d5ea09384c642e562142b14abd4e6464f5618c32741eca330ca18ec34475622ddce087979ed6a50bd66e24c84a4e7aa3493a1230e5af10348e7370e682a4d625ba84889ea143372e5162e526b526657dea20b3717c9505f3f96e4ad344a9729393b9e568f29a50ca12acfe4cc4289549c9d1e20b3b30e5e23449ad4a110f4aa0b1d055cbd2650c243b88d3c50ac38c89f119469425acbc225569da22c30b558a2f1d868112c349e5e2861eab21e2528f1ae5e4ac3f91e45cdd0f58ad5eaa7043a855622c15aa13d62e73aacd6095ae4de9328c2448e3b92d2844851d78a6e969dcfe0998690d44cb495a5b110734c85b2b4993f912a12faae7e16a931fc5a8a18c85ca4ca38285aa4c8b28de26f1ea8c849985278289315aa178aac1bd0d8288b5089b835b0d228b28c9378828435c365a84a333920b270499b49e11a4c96c8b3fbc5567709e22e6e1ac4350a7ab0cde23213de3630a133a2d56a797850ac4c3022d632d509094fd278292723a935a84b586519a4147575ca4c1256aa17884667321162279e32d14b51c5c78c9dce6b26e22e5ea74fc4c518892849d1214264ee75584aaac9d414a315651cfcde3c51316256b9c0bb095696b270d62548d61adc87073c250e21c39e3a9393439c5ba84d66197e420bf0930c84a3a7325327828892b4a11277a942739ac508ef3f89aacfe4cce716e4a882d7e9b2728c1466f428a37ab0c5b96a0eb49619469125a172b513390c25ce254b97a9ed1e13ac315a2b4a1938892b5ce0d6e71ccf15188922e9fa358639042b0cde5a9429117258843962f50b92e90ee75a9ed3e1eab68e49690a1bca316a9f9d9ea7b1421572d284b5448f54ea461efb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x2002040108000000000000000000000000, 0x808639ef5220400000000000000000000) :=
  checkBlock 10 10 19 0x39dde47adc43ac439d2644d091ceb958a8c828399429cbbe3a24e94bec43a7220b1d39bbe122548d2643b9de9313d829622663aa110e2852658cb443c4626ab0994449d588fb274f1568ad4783fa3cef5b821c857d91ab15185d1bc4c9133ed632d08e97c7f4b6262c49d2b5df1155b0c2d62211eb548856b9c1cd1d4a4ad73beca7073a54875593958bbe121f67511e53ad41cd4e3b8a75a89f1fb177dac5ea1ea73840ad5055389a9d5f69f1de27c42bbdf6b15c8445628f039a1d56ef13b0a394b9df6091738614391139aaddf092562c4e777809f90a52b134cece77dae411e9f5a824c9539ad45265a8b88194bed62f59f9ec5a956788285463c612275eaab30d1a12d89aacb93c5321464e8a2b92d486828d332d3ece7132f13e9224b58627278b9e1225a6b13940a74b57aaae520f27892627c779e247a8dceb9126b509922e39df69b94e9f43cba1ac871ea1fdce9f43d024984c9cc1f65f2866f3977aae3a079869fab90fb90b0c92bd5091ea408e7234ab3bd27290f57d8f55587dcb5094e5024b5271d588930930499d63ae71cefb4fae4a708e93afb5cb0c6191647522474fb212c32453a2567da1c1cdde2528eb9df70916af53d8359f69f1f639d3a0daf52127350bbd46ab1f6898968ab9b9f677c742ad42739f7094380f27f55c9c73a14948b5938e7429a43bc9e87093479cdea1fcef1de478f540bed86126e75cac69a0fd4cbecf113e3bd46e72d41eafb4f88723a102737aa128d094a225d285ea85518b539cef4984386523546fb61ac424ee725a84b0c917d84dcc2508e6870873ee7228ce70911d969094b4a1a6e87c7622c37791116248cb458bec9687723ac3040c75427d9c88d088a865aef39a8cf104b66a5f51877619e29989aae7e89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x10000002040108010000000000000000000000, 0x2008639ef4200000000000000000000000) :=
  checkBlock 10 8 18 0x15b090f57d9ce52c34475fe4ec1fe754b849a0d0af586d0489a3a25cb31135fa961b2d2123fcf57d88925aa586ad416653bfd13868812955b050ee4989339e121fcab09784a045a897559f6ff05fa5e127f9d2737a874c4d0543d0926284c8c558972adeaff439131eb0d1eb0921e19d1784a0419cee1d2ab7abfd863d50d038caeaa98a268695b0911d89a1a7aa254a8d09d7a8ad5c98611e9330c47acdce039e7a6d849cc3693ab909d28a5aa55f839e127a9cc7aa956a277110e77a94b0d024dce6b22ce94f97f131ea8895a86bfc4f4ad1e8b930d3a4dce723c5fbfeaa1cce72956b094b83fe7e2ad113fd1273156c30e61ecfb5fa942d6122ace76183d926bf52ce4215119d8ea3edfe1d436a1a56c243d5f6ff3981c4d27b52889cb4ab3fc89a2e529fefb61a5cfe222499ce9c8bf3ec8f4bc25132929da227a8fb84bfc24c8ba5a7221a712b52e29c932cd122fd233ed3925e12a522639e121ce7f23e223ed4a7fb0d1b43030a369a0ab41cdcb329e122d5fe14d7a8c382a1f371fea7246878c33fc8d82acdd22632f0a545a62598f5559fc25b4d35a629f12d8da1e167052d516166f515ac355a9c4b91a4158625deae989873c2440a1e82cc52328e51d1e878feb328e919eb410818e905618812cd477aba4a507f8e8aaa0b230d2b39d841c5d1d7abfdf727043eb63fcec9893e3fa2c15c339ae7e12ef51cec33f86d0bf230935aa0a977fcad0612386d2c8b12752d173721221493828f524d6a53dcf2b478214da9527c1b5721b45ca15ff2307f9ba4e8790e3d5fe9724e1339dbfc8f918b91729f43c873fd2e172ff52a2c8793e52a8c1ce6d4a946528950b94288e907177a88d435ce8f1070f1217abfd2ec37d87518643d055c9ea8514610613b86c3d468524c8f5c82161a9961b9c3d47aa4b0911192a668a428a53fa3426ec37d882cac7f9f81a50b0d0be8d2b51e4247db0cb93a61e24d0f1265cc145691a42bedfe9759adc9e8e724e1226e225cec33fe2211b44e96bf13ae77a8bf3ed0f0619b69a30cff3d53a246a53fd5b11131559f62757e7383695a528f52f09aa84757e7dc6c919ea739f71315a8ea7673c3c8e93a1b49d499ea095aad35cf092882367524e927ac74ad1726184bae4c39d9cf0fa088917eff1ce25d7f1112e93c2448e26849095b91d425fe0ec4a8fe670f655afe228723a7a95a888a344825cf67724cf584a944c6227a913425f6424b70da4ad131173819e6219cf653c44e787b0d1a1d230c35ae50a3ed4a24eff16ec310f5fa950936cf4254a53b89fa626d17ea549c74528e98ea34369724b8473ed4a294b991ab60aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x200000002040108010000000000000000000000, 0x10002008639ef4200000000000000000000000) :=
  checkBlock 10 8 18 0x739cc39e12b90f6459114269e0f69f1092e91295294e6f512b22cf55a9094457e7dbfc14ae720d1e53b0c4143a5ea5f98652c350a21273c5d25476720a1889f68691139c8ece6124745d0a174c35ea731075587ac75f6ff14e2ad2b73b0e867f088a257e4edf61cf373ed2b0ff5fa6e7393b39df7398489887b07f3d985d25f4243d90651855a0cfb23ce6897a87ac25051cf2b10a7aa9d8627688c34fb0b53d9f64c4e61430d146fb9ca249b9f69589bc3473bee7309528b2aac39c9355c249c8919f74784855bec50afdfe8703fcbee90e6895590af521e47a5620442cc48953b0c41c86ce5121fe12a5a8890d351d21f112228ece4156bf23d0945c8bba60e24cab44bd445874912f555892a4c44aad7eff112225264589322c459cd3984a9414a6b1ed1e458444fe7fa0ca755b0e868d061a2e6e11af573855cde121ea8151df621ea707ac45ce7fcac3d5ce849fe24e0a29e1e8b0ff88a0a4ae12ab21e50e12fb9881460a13e525fe47a2c50aae12fb91845a9c11f37508935a828516a7c45cf2b11d87a0a16a5d284ad84bed4a1eab5294ab17281142529726d1438894247926264ab7f847926737a9092254a8d14a5ca743ecff399723fd11214a114d84a94b9459111214154241622ff55ab60f271ea0a145c8cfb8e827662f50e9aea4f1d87848cbf3fd4a5cc849294127642f58381d2ff2e6923fcb998c8c528a556c845c9d31d8282863a73a1ea541c8e97261ce4739160b552a2df623e624de0f2784bbc1867f3fe56475de2e50a1df054dc4450961b9c96bec254a11fd0f3fd064151d7784e63a84a0c1dd0e42a8ca17d9b66211e2e5de8b0ffac83bd0eff2e51651bee4643c7d96a4152316a50a0ce6ff21a829f649ae60e1f7091730508f0ee77a2e1251a34a12d54ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x4000000002040108090000000000000000000000, 0x210002008639ef4200000000000000000000000) :=
  checkBlock 8 9 16 0x19e0a1430d73a0c73bbc3d4c34292afb039d727fd6c5741c8c4fc7f035a54a124e7e2d4a17fcad0608351a1cc37d85a906951ce41a8c43a4dde6d02e4975b878434f827deb1b3f810b0d3f5ea1059692d867f16a82bfe5603a9fe561cd16f510ab925a45b0d1e16a7f9a4871fe3d4855c90e8b28c46dfe8490e5ca4dde23a84a0c779fe87116096a1a852d6b2691fb093a506f51fe878851a4e74792ac37da5c3f856bbc35a3d2e5a8975187f12d47a5d86a518623d7284a0a141ada148b8789322ca30ff24d0a56a65060697f90f4151d61a6442a8c20a8f3fd72933c8e724c43926993fc50cd20f5ea751ea4ca0a3c94724d055c9fe852b52e083214eaf50c24295a8708543a9542b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x4000000002040108010000000000000000000000, 0x210002008639ef4280000000000000000000000) :=
  checkBlock 10 9 18 0x4952109194173c8572505d29cc345aa5639cfba6c247aa422b29f94d505cf2b1864e54b1786a0a0daa512b9cb9cfb3d4a6a3ab5098c5e1b2d0a5a4c162622ee914aad4944de2e92ad436893295ce7d88997ee73ed6b4d4741b6270584889a424ae3a4853f8bbec26627057f93b44c43509475f6ff21a8983d67ebf39e1213986a128ebedfe7310d9687ac5cff1fe977d83b91e9773b0c8b91d89939868fb186e784a96867f0ad84a42829094166223a82bee462655612e8f3fc4ba958647456c2484a260d6e72aca187d0d051d28294b2d598e93d473a6f0941424d3e8787a9428b53c4c295178ea5a8288791f4720523294d2fb319250957da265061f2116a598fba6c243a52705389492423d5212962efb166475f6ff142558a12cca6d0df64dd13159a6a7e52bedcf0911349c14ff270429664ad665a48d425a8992466953642828a121f2d4166241436a845666e87a0a49cecac8815083696b0549a1e122fc4252e21e82cc6262630f2d54e59cec9d9058997e0a745cad0d16b3b398bf414ab2d50e930694c848e4287c4d0d426ca82a85fe10f9dbecab4144c5f6131acc3c42a5cf2053a16b2b30aca1496974ca0b2d61890cec89c3c049429e526bf0978989384c15720bf8dcc413f2d2830d42a5cb512e5983fe1e97a0a9a9889d43425a8387acc10aa713a838dcc6b27926e7d91baca9a892e422497a392655425c8f2ce1e7d93a7908f4bad6b223693bec50a544dd2e3ee4eb5a6c25eafd2622fd722625cbf5253d429323499eb1d7f8a5126fd3d44c6467389dbf4ff2771d7d9e47aa4673921475f6b5898a0c851d10a50642528b930ca58ecece71210f331214f6475122052e276972d54af5878970979d9ea49d3112725e9b1b73d5424cf59f9392b52e24e4b9dc933d4989124bb9e9a1dc938e9e449d12528f539cab24d2eb5848772468539ca510a5a9ce5299c2950e48d2e25d0655afc4a96a368851235f96a97439722e425ce30952a4e0aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x204010a010000000000000000000000, 0x4210002008639ef4200000000000000000000000) :=
  checkBlock 8 8 13 0x11f1107f5392f1fd66236852dca52651f0d12177851bf439ab49d989113d4b75983ca144491b4796653bd51a23ca7096b34bc3c10b139890f46e5a14993a36778480d2b73f6b244a732d868234b78bcc51b10f4a82f96f1746d0f4bcb5eafb1fa4850921b2d3b87f43c11ab392a272725689bf45067e98bbe220f24ed2c255fa3ed1a730773da5deaab0ef908929de9d4b45b9de46bd61e7d89723c7da2623e867f2724ca343ee7225c45acd3210a975cade1a485270a5868b34e8a556d6497897226fb3f88da34ad479134852777d361225689c9c4ad0f46d1e22d66b708f959162253155bbe22e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x2040108010000000000000000000000, 0x4210002008639ef6200000000000000000000000) :=
  checkBlock 10 10 19 0x495211565f87f42874aac892cd428d21e3a60a7dc9c9094d828b50db0512b498a11e4b54ad1628cad55c8e22ef13b3b9265083be46999084acf246ceca1416621565f04695731126a191bbc55afe22fd0d60ad46aad3b3b89fc8c9713b95a2611b518bafd261fb2b256a73a42b64e4989346d24b716f3b5090f2dd2728693ba44152355c4c4fe469b84fe42fd5fcae22051a347f55a771324693bedce2d4598d67da5cbf1f63bd561fa952757e7708f9184c4da5abf60a9311249cad598b32fd2e0e946a0b1349456c9c43e267d97efd3bcae12eada4a8449a468792b5b97e13790afc50a625fc4dfa4153743ddf1143c241274c92e50aacb356895a12909fe1a21f131565abbc3d8a149afdfa0e2ad434142ab53a267d9fc2430f41626415f64c498aac254f6975fa344150f8982ae233112b8892650a5d4e4ac55c457efd39886bec4bd0a558b3225428d1f72710543e26038a4e5689a5c898ab88927315fbf4112935f89328456c4556ef43bfc8693a46817e8d3999d562fd0f2aca19fab504abf4d229dd34b0a7878955fa143a52a212950578ba4d7e3f54e733d82d4e64291aa7262214b5538b550a2c1cd1e77a4c4589697e4e1ece6ab4487fa2c1567f2de1a2848510a891f6b57e9a4558ff7d8fd21a7b5f96e8707f86884a3c84912950f647ad5fa22c3ee12749ec8f4696e734b92d1d29d0ba50444cd274a161a2fd3a7f10d4b942b7049e925d3ca12869114252d435d22145b97e972ad0e8d59bd415b0d2bf210ad47a265f8ef2b4b750895a856b1125a142ad4b6423be0a1428292e5ad34ad88d24d224f1116a093369fd4212fa6a34b72cc367225af503da69425a8399ea77d7c49e429cd251b1103dafcfe2233946c35123d4fb1f68d1f6ad095c44f55393716a23542a74594612a38afc8f29c95bbd275f17e7d96a0e29cd94285f6779eb4d073308e23f913114683dd0ca1a34a156d2424e2fdf677d242fdf677cc69a0e3554e84c516a156839c973895b4505bc6d2f73ce61a6d84a94429ea21b3b3d42cd0a10a8b28d5b0502bbf50d429eafb3c87da3c435054792b77a4c5992177a8dce29b211f67fa1f0909d5990f415172710d5991eb71233b9f62868b2435510f2b9e50a7a92626290cec9382bf52e5350d10afd09d77a1a0d63d9ea57545257ea4d7eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x10000002040108000800000000000000000000, 0x2008639ef4210000000000000000000000) :=
  checkBlock 9 8 16 0x2356660a44418ad43c6d3bd2eb90997faac608594688989d244e286a35665f88d1059785d4361f1910fa590f4bbbcf61331d1ec44932ef2348790f89cb50d55a9414b2d97853d0d52cbe0a8482965e4ee4f057788dc142ae26f17fb0c0955aa7dfe3b93217e2fe6a12e9512abf8c8ab2fc8292a7f97e97779ec465135a97e9f0b52fcc22122cafd2e13330ab5160e247d3cff43d661843b95b09082a2e66369643d8fe8955a354a0da9513a8303fa94b349e0a0c33149c4ea96328d10f8d90f3da5c135024c91922635a0a7f43c4e932ef52913414953bd0915b310f64495aa546aad8711017d2e41acd2202eacd07193bc2750d8c9de975c8ff4f9051de82a5c2ca343990f10d2ca3439a0aef9d882bbd0d7fafc3d8d60d65946a2c4c9e241513082d56325946acd4a49c60ba43aae48ca0af110d274ea2cd328302ca94812691286883388979ff1b09bc14ff274827b3fa5c4450d8c90d3a55a265221ad050d69090d829654a8d61a14254c12d5fe2cc9720ac118209e972ad6699488bf20c852d572105979fe1746b5a91c214c12ce0a7883598c464b244a356a6f0ff20aef234d6970415331d778771ad1aab12b389090593d94b1b4d6ff415134351a2670d446320f6899cc469053da143da369777afd4a9301c4894691322cb393a956a12d46dde235353bcf6a55f89ace497226226720917fd2e6a4ba341ad4a245672702fdfe849ed0248bbd56f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x2040108000800000000000000000000, 0x10002008639ef4210000000000000000000000) :=
  checkBlock 10 8 16 0x182f13d4b5126a107f509261fcef7aaac0f2ab7a9e2c3142274a17a817d3af55587892e8510f989825cbd58611984a4ca113187bd63a810f624c49ceab9608a14b449d42915584a9727517227c912e47960847ae4ea4ba15870502ca5cc1418b330486966b90ad4192e7fb0e3612ec33d83fa3ac35589116610f3fceab32250646c7b20a7f3fd2ec3119415064bae50a182779fe0ea9720cab59a44107053aae52650a64435222650a46c779ec9f498a1cec5cbd486cb48791d8686b44d0a43527190c34b50a1ed27054b8b3167193bc82cb477a4c869de96bd55621a972048924221e82cee3285172f5048c25eaab08dc166a20a71227178c83dc250520b1d77a4d7e44c398f71923aef1093f8e2425def55a844cc72716a415665f89c99c99559fc305354165e10a82a2d3e2128799c9924e87b063b1950a9408383c9c713c90724ca184887a2cbf24e2d61273235ea304bf0a15aa2d222d440bd57220ac12442328524d06b94c833a849307f8887f50926ff18223a3da74509ccfe13a891428399c7b46bd4468839fc83a354220433a35ea9155884ab4b93bcf1030c44f546aac42886bd4993fd1155a1e89102464ab888ff24f118282061f414148290f7abfc3d842c655a9391228d3b1146cc47a8912660a0ef7ac3c4c9230541882a1a857884cc44f555b0586214415118c882c46128b2128886b788958784886742a9288c650982b0c20a255058e93f1945a8490a3225e90d45ea414890d6f50911b60aa14581d4ba3591d26b522250835a048b1dc50a5a619272f0953b89550c3e321dc6b1118c886cbd052561267111879113d5fe7b116ad46819d427acbc8882ecddea50c84508a1848a144533053faac8d8711fe854749f084a3261388889650a8d358b511a449fc23489989728510735907869073bcda3d4fe233073bd0b3b12ba1a1a255ea1313fa250a499cc389ea0da44a4d11214f5469094151d77bfcf61dc7b1178e8f614291399fc164ee0b25f3fcce17cf68d55afd4b33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x2040108000040000000000000000000, 0x2008639ef4210800000000000000000000) :=
  checkBlock 10 9 16 0x9f2acc39c90793c244e4fe939de0225f6f5559fcef30d031d17e558bf1fcab43841a128cab5871114624c1127b43922e75a8e911d44a224d60f3949c444184d72b4183a5ff3949ce77d9090c2673d57e87146495093a506424e95fa455661a3439e4e61877186e7559460ee49a0ce75ca643ed0951849e12ef6183d61e4443dc25ce8f4683ecbe891dc224813ba35564dc43939224b945956f50f53ed1e212ef45956e717277a4d6a0e25c9de7fc6c8c8e25c9073fdde6b084944e20ee49a22718c90f425de0cefb0e744a1220431926718c909779ad1aa30899c877212164ee670d6a346aad7ea517e264873d4b913ea52889f3ece75a87fbece90e94c8fb5c95b4105cbd51352ad64e186810fb5c9861870f59a641f6859d92688a963206b41ae49105f96a813e92239cf55ca7c21ae7599ea40b0c4f92e1ce7d2456624cfb1f64e49724e1a8cb9d7299061c4c6b4b849a7d7e1ea7b5aa94e2264b32fcb51ce504b50b361d0c1edce7acd67222448acc44d02ad2664e2b52eab0f5899665a90d8c8485139c92e93a6af57d82165eb324c8cc757ea53f8e70897fa72262899a92e93aac39d6a059889ce831dc1ae6a1259ac25ce4cc9ace52725dea8955a1c39d5639c52d566d5f8ee0ba4caaca19260e3095fb9d66911ea0892ec4cee0933da3d6a214f50ba8890a38c847a90aa311143449df6f52e8f55191942c4d6609dcce32853d4164ee5191e388359650ab30ba88aac464e24ee26935fa9428df64dcf547839cf64cbec3d49a1acf64ca0d560dee72328506b41a6f2106b73919294f54288ea5c834cc4d66c34688d04ce768d47488a26a33ed4abf0e71f49130d32ad049a5c5198649b9d320f649a46972fd4ab91235fa321125fa351917ea50834695a4c94ac38885146489888a3612872444450f3d8889ec9944b0dce2348da953149c977aaaddf29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x2040108000000000000000000000000, 0x2008639ef4210840000000000000000000) :=
  checkBlock 9 8 16 0x16a9f2942d61ab909712eff5b884a0b4f112ff21d5616aa528d1f2b0434ff3ba5c25f194a92e4bc919e2ff3ba354a23293a9424f054654a9720c4fa32e75c82350d97a94232b92354a60a7c60a0d6a4143e8ee4189194a6708b3bb05fe8d078bfd820f13acbcff5283eb05067f55c4c4bd1d07d4760a8ca5d4a739231ce991057f882a127d5ca5d6e3fc3a5057f9f449c3b9cc7d16e873d4da1ccff21d12951493483ba2d1a415198e84b6267325d4620a6907d82c7532a555bbc3bd2a489255c8c10c125d1ab5232b94f8424f551bbc2a2ff1d51ac1559094150d12108f38c26568690d89a34849117a897899133fa1a4749dc45094351346d0c0f17f9ece2222ff46846a5b337a882a92ff89cd40859992f0544e5e88c641ee7a4691d0e251a34225fe7b398234e29128c08e713da1209138c15094451a4152d8e9ceba2563b11995a36415fe6b111415fe989ea7b4283bc6c519ac889fe7b4bbbd4abf0c19793f20a78bfd6e04149a899a5fe8d20a8d8977fa4e1063ea36269105d1d4349827d3f822cfe7d0fa3fd22c146ad556041a147d82c648983e90b055c9bc8f2821a55612b8eadd27829e2ff4c88ca4f2f24f1d2563fe26f105d3faac1198e9748f318feb50e220b2f50d353fa32bf0ba12b2ebfd1911711a492123286c141b656bf389273c482bfc489c42797e379e28589a354ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x208010c000000000000000000000000, 0x8279ef0200000000000000000000000) :=
  checkBlock 10 9 19 0x7ca2d5a54844ba45abe556ef1115593254a16b30fb748559272f26b47049d3e5fd756a60855a34b59cca5f225a54acc304a98ea0ae91322753e2d441b0556f98785696611ab31b48921ec155860a065b2913e24cc155be410f3397d56568ad7c88d24d6705788b3142274b1304ae16af913e27ce95ab04d659a2c174f92b830b04d6ab0559273d02b5828b4f84fb055659a048d948672b44590224e97a525d2055646926c111a49ace0a126a10409ad169f09f1fd024bd26ab7cbc50f13056a048d78894c0d0f748569b4b510615a96a2df677b0485a1eb3828234994589959c3c4ec5996f2587ba422d3e5f849d16c106b56952b387c150112d948932dc9f096a355ab382bc62616a89ce4a90935fa275142c4a583051264fba42dd233bd1622c569ad0b59c3d011394bcf224d7e216992de021267b17ec125a4c95249ace0b038ea448995142c935f88991355afd194e81fd0b47afc9344c89926ab5489383f93d4fc9e32c127624e8f4992744c9355aa60a44c44d56bf1057d9de119a8a2c5fa4e26c17c81278c8faf96093a6b09aa0ac17cbbca3882a1cd610ea912760be5deab20a8c93921a89be5114e952b38784a898c34ef2772d82aa49d058a0a4aa028f20aef549822448c839c15018eb057e932dc1264a98305778c13e492a027c8775490160c757eab0658286b21a80c2c8f0d6935f823c935890b5fc344365b05548f921a80cbc494f94063abf4eace0612f8c887255055492d4150d4988292b3745a3c7ca1e21ea9466162772b4944ae172782acc4b6164961a42d6645c17d032565b1926e92c3662bf127858fe5587ca028594d5b882a5f2d60a2c434ce1cd2f96982ab3592d30486a0a6095396aad7e0d66f20b0f24c2330b4392d49afd671378a940868e24b5faa54a06b7d899ad57e5f4f854a7cb11056093e48add061277d929306269f12735a16b704fbe56ab103e60afb3bd2f1de4fc4d8258a951626e7716c9587114b3747a5e7782d61686d2d395f92c1f351828f92951e4465677c9c2a5060c134cdd3e2d4b12a4a577824542c113a183393fa957f134989d0116c12f96b0b77886a757e252889fc304febf89d2c26f0b44dde08160a757e51d3716a4e89360c4cfa4bd131135f916c152ce47d889a0ac14f894c4ddf271263e8932254aa9558f913e04f9ad6a58be44f83ebe54ac1458a90d6a52723896a7496ef90a12a4aea392735b05571316e5889d12d60a94b14584ea953113af907ca1d4a509114b53ac155bbc22ef93a4be5890e5b88d41447a74a952821d6a8d1063b883204ce445829d13aa955ace1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x6080108010000000000000000000000, 0x8279ef4200000000000000000000000) :=
  checkBlock 10 10 18 0xa49f28d014b51869f669ac8fb42d12948974c5d20be61d44b749c8308fa8a4efb7ca1409f89ca5114b9454b5252a30d7ca7421a833ed8616ec34451209f96a1a88a3cef28cc352aa44f89f7d92b4789ec44f9778891f44797e549dea5498fb3bd56b504eb0cd685841a14a90712dcb5a088374a5ca53e626156b524a9d7788d2764586b42d46852941731125af946a169d21674aa5670f050d1cf25b80c3889730d2350195a0c12a49cf62280bbc88bec2dd0b31448564ff0d2a50121f133ecef1063b8892d5de930b54e81c5072b27aef9fc441f68942846e7e858688f46add2e56446ae446a5e9d0d2448779a442a2526b511a4ea1a77a02898ee1f677ccd4628c9761aa54a1f42ea740ef0f55893479462e48f28d3a42a343490d2357244adc25683869562348344e5280aa5672109392f251f3112a8975352a1567d9672725d3a25c44aad6a4bd212cc5ba175d2265f9cc25b4d27af989a62262ab46dde14d459567f079a6a7df659c9c5baa42256a4a84ea34951f27dad64e54db47214a4d43428d0d1665faa4b55287d23477aa4b55bd34242610c34d5293d4b5290833fc9df25d05bbee4e5489f2ac4693b277c8b74b94a7126694917939050fea51d4b59e8899f67f12e54bbcb3152bf468a53e4b34ec46ae27c951f6046aad6a51d364e1f5528916f7d851a349d77a5c0e3055187da8c5192e61156794696a24e4b9c435c9492c453af91379990b28cc37788f42d7ea51f65b8ab938bf85acc9e23cb31cc9712e23e766b08f54893898935fc6c9688393bec2a69a4b89359a62ab017676ef2fcd63bcbf8d956485117dccc5594b010a6c9ca9448a6ad49d2a4a35289d28d670b3289527c1f733399275a8559f73354a244bd278991329b277da5c25c9d2a4a346acdd309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x2080108010000000000000000000000, 0xc279ef4200000000000000000000000) :=
  checkBlock 10 9 20 0x4eb0cb910361be488902919721f259c9c77c0d862ad0b2cc3bc8f51a941ad06b907c975332ce4e81a02c332c2444e02749012fc294973597e74c4c14a9f23cf9939d21fd3f27cf955bee120be49d3e8788b4797e071369ac50bbcbf23c2fe66e943c2495846df32724f0949a964ab50a98794342cfa8d848e33471d459aa4710fe4695287848a943c12b3ee8e88c6d0f425064451e970969fe12f910a81892d1e1e0e28322c8f84acd8623c8da4281890d1e568d42c27d0b3888302f93d1e4cacd1a754644b9664993b46d0312e59926718ca1625cc304993c962f82da3e0687acd1a855c8879193e481acca361a143e58625c46cc71942d729d06140cc325e8e3aa4b0956822c933e9b41567f234a92dc933691e246712ddf65fc256a44cfb2fd0b0852a56645c3c2756642d7f0312b81a1e0fe7dc64972fc0d70343e327c8935ca353a5aa121444285192c47b0d3a8d2d443d0ab70c225640cd645a3cfb618e67f2068da4e8e30d0980847acc59c851b11b47966959533185d7c0fec37da265fa161f28d2dca90a94690e45ace1e08d21e1eb308d24d66bf8181961e3fd44b707722d1a49accbf0fe5fbec4596a4983ecee712fcb94686b3ec2faccbfab8b327cf41ae8701849b54b0d04cadd864387d0995bb0d5a16f0f087acc9ea50569e459a64f95b94ac342825d262cd0a8d1de12e59a356ec303bc3572a5908a3c3c4ba025988d9b446d065992e8d5bb0c2350d47a263b8779f6771f686a0277a3d4611e4b3ec86c2d0159986a554816f293ebe42671b7c88f44d26a55a84796f270a949dde445f616f337486711361926b71ce626d1d223c9f7d9de970aba79133ecbf146570da4baace65c8b93a425c7c9c69a44cbf928a32add273258e906d28e4a749cd0223c1e5f27d2e526094b0dde8d9f610e50a8e626d25c61ace222768344c1c5f259952749f424cf2b9131369134b966c35ba34254e249dde5f8b73a42ad2afb3bc8f4b94d495f2b50b922261cb42348f22e9e1466d408f95b9f64e3e4b33be064bab422659a2c3ba4ca304a8fa8b2cca2b7a68611ccb5388a325d5a0ad4793b42d671927628e16ef2784650b25e3fa166d3597f131862b516ef0952b51625d465fbeeae0a93b946359274f08f3ed467317e778972a5f733067468da548fb44c4dc8eef5186d2a5670b32a961305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x103080108000000000000000000000000, 0x8279ef4210000000000000000000000) :=
  checkBlock 8 8 17 0x2fc9710b5cb04968599f52d908b38982a4fa2e4b7304d71301aeb72f6196e4983f9527b22c82c2e6e0fec349c33ae6568f0f642d123f9262b695c648928cb910f0b3589bc2ca92967f20a93216a347afc21d7e1526f1868f2fd121ad26b38e8112849ec935496e1132b1ac8b92f959fcb761a3c2e4b7358a92dd0b1fcef13043a126f9f8c347acc22499a8a12132449731d4b616156772268e972891567f54afe1aa516623a89c2cb72e60a11e4b62659c7423caba1967090f65196eb9529130ab899869920417c84b0c8b4791d43626a53f82e4c395a0c5c94a0fea561a3c5c9528290986c4ceaad0b912e8f2fe3a253090b39488f2ccab84c75020b38596e2cd531d0609ac7d9495259c4c4fcc149ae60a044cb338d64bf84a0a5cc3425e8f216bf8495260824cc123cd70b5cc754ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x102080108000000000000000000000000, 0x9279ef4210000000000000000000000) :=
  checkBlock 10 9 17 0x59aad2b4ebd4b5129aa84eacc1e4513ab05ea2cc12e8994972c15ac748e9869908e9eb3f11e0d6ab778b930df6970b93bcd69b97e0758eae49bb0df6c14a93f0ab599831d12e6096654bd41d50d49526b95ac140892e53b27928899875986877a744ea5b357a933093aa67e6196a10ab9a69f4549ea4ccb42e45caa68b0d828194b544d24b91225c9054b5534d0ab2ccd21de65275125a877ad4b75c8c31de6511e3e966b5105a896e69549742fcca2fc93ace0a30cef4e92713a652a24996f2d30c7d97e598fe49c15529922604ac14b59392e549fc9f7d94b2a57ec18ea9430a4e274ad127978b389cb56a1665fa74b97a855d544a8b34e952f52b49784bd56b323c90a26fb86ad40ab9c9232ce4e226fb23cb34bcb56a0ef5593959a74b92265f92759ad5ea819487f2a42444b9827f9a8974a93f48d0210e619e4eaad09295b3f25dde30460c85f624d663bc59c9c972fd02b58e89392e8f2cc3d885ce5270ef2fe67354e87109199627393065ab512f5f9f60d6498ff432a4db0d09cc2d6a8ba2648485967254e8c11272fc8f99a7489a432d9a83bcda7325c91045cd4b742ca996c4c12e3d9a95317a6bd424a6125ca93d9262a445e6693c2e6e1ac8726f272a5661ecab22c28c7d1ad432b557271564b53329b3701b5565cd569b3f398a3146438b590975530b778ab0aa77aa57e12a1fd0b398c154cdc28c872315642c7f3bce64b84bb05533327a48cba5681f56b2160c9df71d52c2408cd34fec3256a92dd1e126206168f4bd6623c55c6495a2f0b146a95f8146c3051b0c87329ecbf99d6c90952968931acc32fd3b2b0bf4cd2651c2c4ad274852da192d2aa96cbc5bcae9aab7784eae43e51e59b0c0c28f2cd4b090873d92f12e4b54a91a3cc1959091fc91a75de13a8f4bd671d5685fc24a53e4038acd3aa53e64e10b3d8bf2cd3aa584c942952611ea52adde29452bbcc15f85f91f0b15aa959c756a30c2ae3a5c98675246599865ca644189930d1e30d66ad0ab848b78ead40d70925e24e571d30d1e1868f11d54cbd6606b559fd0b5fa961b03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x2006080108000000000000000000000000, 0x108279ef4210000000000000000000000) :=
  checkBlock 9 9 17 0x13120aa5126558304be54aac8f24cf2153112ad294a86b51bbc13e7528c488913f8a54e952ab262525395298293b1826ea53fa3ca39dafc528476973941455b044f5438e8469844e63a96aa50e93a245c95b24eab3c8ada95469d598ab11d55aa4c1116518c14e44e6627325aa955a2427a8d8e92588a75df0f096b04a13e8c12cd3a1527b1f689a245f91e51acd1a4f51309d2e4b53ee7e9892759a041fe7e439379389f2aca94a86b23ca92cd461de4fa26264e41ee6aa95fa365229a5d16e3bd566d152284ba4e67ab51460ff133ec9e94689a4aef448bf46d279f89512a5faa6622a51349d668d1de5f96649d829d8887b2624c5de60aac46956b31521ed3e5b931305567f092bbd133997e5a8733d98259a4e0a53477c4c2ce4a26b2716e559672546e9b0507a2ba67829433d12a1378da673b45c8ba1d7e4f84164efb3bc0fb276096e50c4d163ec7722643bbc2467254afd567f1de1464884aa35522356b4d1275acf41566b89889d356a2dd0f54cb69213d93bec51bbe66890fe4486d1845aa264a0db4d414ea2726d4b42e527a6ad4518eaa932877966272494957e4b1ccf63bc772cc234c253672bf48a4c9c9132ccc196835afcb52ce4a3be6a143aec952788a754b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x2402080108000000000000000000000000, 0x10c279ef4210000000000000000000000) :=
  checkBlock 9 8 16 0x3c55a8f0959d8fb84a7c84884972b5479de10d9da3b2124227f2b8ebc57ea513e13e875686095a9922623cc127df62dcc11827377c254a8b0914ca124a95a1f62b5df093684f9df093d877ab4bf6087dcfc0619fc76420fb210871ce6f1d84bbc4c83da6443aa63a89afd4aab14b8e8c18188d244244a91e51ab9054cacfb2e895aa4b95a842953314ee1aa59092724e54bed1384acc4f8a927e120f1968fb5a8ef27639985528f2c678a361f7634cc9bc6e764250ebf528a107dc9e124ad1321de2ad0c213f1311d6096efb3be128d9211221b6264fd1315a4f58248a55f7099392b13f1378a9516109368f616ea160a343be3a84a26ad11d27f092a5f695839c748740d130e64c626293219f8739bc25de262f140d090715485d84a1c9bc4d7ea5559fc1edde8998224aa117ec12cd223e8899ac59982a95c82ddde898875fc24549ecb91725fb052a4242e51e7b44c3c4bf89b042fe3a93a26b35a8ef4b45f9662a5df21304f127e4fdde4ac9993f95a06ef3993f3bd314350326e2fd3f95bc50f1d0438f68f9b947122875f93f4cc096c869363a3892ad43aaa6669f9cc8e92d27b1d2a67e055984a98e974b59ba1ddf0908f84a572724a9885fdbe6e939370a6d466f2d4ad2778c4d4a93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x2002080108000000000000000000000000, 0x50c279ef4210000000000000000000000) :=
  checkBlock 9 10 18 0x3d946b921e93acc56e76a1a6ebf1524989d4f66e5190f599392a49baac931252e5372784d48a757f19024f494dd828b24243aacfe2a499cdc48c9d1e0d6b91193d946c14f8a95fbec3b855a74935f96e13743aacc25bc4b6ae7b43cabcdca305d43a429e9473f2e404fa1aac9190946b73992d4cd1b4ee0623c558ab3da1cbf28c9092a5f92123d264b53755889519749688912a519ce6f1154bbc2068f3d9664f5130ca755292511651a9449e4ab312a93952fb1032a4f611655a554a51bbe3aad03053f2745cd65f88b2227b3045f952a51562fd4a8911e5fa75f6156c1036aac2355687448a1a1d8311112818ab54a95de49d37254484f6529668f09524275274f6255829f2fc2ace65497e1529313f39aad1212655824ce7434fe222869340ca92ec84267032a52655a1c99afd4aef8e88f081479de5f81cddeab2e51a8907321c81cdd1e0ba47a4cab08f49c0dde4d43bd0e3da26935fa9440d0e90a1e244a55face4ab50752cc12a934787b1dca1a6e935f9212e449acc81972bf958a1aac276a33051735a7c8bafe26a508f43a424a825972932cd7e060d5d3e6b126bf89ad63af102fc8f5acdde28184960690a74f111249566b548855acc59ad45fbc6260935f859a3e06232b31ed0390a74f103aa3c1d53ebf3d9033c49359ad572131b184dcfe8ca3ca39dafc27f5f4647fac84cd6459a14a6a3725232b998a221264ed64a91115fa66262453908b27cff1306b5aae63b2104ec65215353113b3596651c751e1731d11946caccb663375fc0c14d034848b28d1e21c8e8b990a25661594652d98a3b37087154ea49946b95f84b4d69f036cc51da8a5abf89bc54b0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x2080108000000000000000000000000, 0x2108279ef4210000000000000000000000) :=
  checkBlock 10 10 16 0x7cc4d56738484de4b090bf8496ef92cca91274191d5f966284a389b05224fd0908360a7c304ea478ef23d6ea95c884cc42a5727b0a9438469d4b75cb052b0503052e8d978b7236f91e2c14f82a4f6449f2b94792f089cbd2e8d23c21b2142572a95987c9827f2e43e4c14fa357eb510d4165644cef4b94b27f2b44d6608f3bcb52fc97114152724e56dde4f8a927cb54b850a44b57cc4e362cc5f966778f75b1132ce5e4e57e142a1a4f1377aac12ca977856ddf2f27c51e4ef925e9789c6e12f5137ad97254811b19519ac92a6eab5f8a32ac46e43372e5f61ec4b86b1ed2640d46b91121eca322d1ec3146bf77884bec4b92651986ef7c81ed1f111034251e77be443d257ca063ed191f6ab3bc479dec384c755a00873dd0e07253ed1e77be450c8da4c8b2fe4a090c9c972f8951726b4f91e5fc75f611ea515b35a369377c256a2567d8fb9f97e0b5449525f9fc2a57eab5281fca995a0cfb1f6bf6095f060ae5072b26a54becc32fe37110f9294f64741827b28d4a61be5df0f17e2fd8222447a5cbf46937152bf25a90a4aef1392a57e1828b1ed1b77cd54a050b050737236bf13d90bee224dc9ebec22e4e8dbbdf3097a8489870905d27d0223277c3dd2205f31d08781a267d843e4b1374a221433dae48708d5cacc49afc21e4b1312e1033d938f98ebee12b52269d986152c327689ae50a23a5ca356a11a61ae51d0ab9a953138781674311e87a34bf9dae4a3a22c3818932acb530c559267f22643cd47d942a90a1496865a90f44c839abe448487aa9134bc55afe4a226ab2fc912e4123139c9525fa0e6a2fc8f0f67dae56a8d84c341ed1a4acfb8692b26afb888832ac1de71558fb5ca352e15261956752224be1a89a356613e974fc9fc444e4a95593e0ab2e5de4f9f6749c52f130b930c9cafcb589be6362ac0beab21e7221d5251a341f68dafe725a89f24ca3938234f6872fd533f16a5583eaacb97784f7d843bbcf630d1e971521527b2fca32ad1ab317259935226b31422db4546afc44d1ab59c897ae4a32cc3588d51aae4e3bcb33ec499871321d2ef984bd6529d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x100210010c000000000000000000000000, 0x82f9ef0200000000000000000000000) :=
  checkBlock 9 8 17 0xf505f349272323224d4e568935ac1c89146144e61065fcecd21cc38a4526c11821f6612fc2b51a44922c118256cb4d229c28d1abf2a5271d15a539fe1a454a4d51918f12472d24cf53d91d1224a91b2d3fcf51460e73b46a4c1d52246cf5830513139c4407241cee3c4d29197c8b9684957e779cc7d0ceb5116c1499ea07334cb4469126093a54a4e3a077a266e91a1d07034a263a2e8695688ea549f038a549f9fa0eb5469cc4c50739c0ca98892d2b426f032b4c23c4f28d2227885fcde072315a468692a65a061469cca98888d819ea7b0349e43fe06b546952b307325a7fa0669469eac182aac2b4ab1239ca4e39a4cf5b88a34cca227cb32ac4f96651a5b273490728cb31668b246fb1175989383aade211a49cd249acc4886b24d1ac10ef348935595b338e86d254ad13e56ad427a8ececb387a567d8871cd5612d93a06a3368ab5aa3622244ad27a9f0792444a9b66222cab3ee4640c932ac9f6088725a9124d668d82adc4992a2766940c93089474ee112b79688b28c2d51e12b2b7d9ec2365a9e92da3a26233f11a20c96aacbf888ad05f888bf36a360b311110b63696a56c151a27e0ef3fac92b40e23472b42a67e93c165a0a99dd55492b63b232b25b8ad91836a34ad888ad8ec1ce6464b51565f9035a8919ed521232faacbf1f65f9b45faa49f92691ad6b32d1120aaad91a0e49c7427dfe5b92740ca99884dcbfb6cc51d2932d91c14fa49c39aacbf12a414773e91a61099a0d6e1de832354624705272bf499b4498468da739f84fce693cb646b50fa2cc43d065f9b42d9f65a12d82c8c892ce3aa94381c5532d131328559693d5a931829f451849a25075aa35eab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x210010c000000000000000000000000, 0x10082f9ef0200000000000000000000000) :=
  checkBlock 9 9 15 0x11aab2dcb31321132d5597e9d25a02c4aaed88d14888fb76cb51259aa42acb32fe5ac125a034ad53f352adf2126f9828b50a95596249cd32d2161e1234a49355a349192620e5b55c15e22d48520a5896e0d7250f2609531d15305ad8c148e532d129968b51565bcb49382bc50f130a711ab510220e8b3ed1ab79482ccfb96ca5321f71b07d9172d83851add830f7682d4a746a7c4c9dc46cb34c88da9c538fb51a7cb334cb44be364fa4c54898a572d4c92b5bc0e0a0814fc148785aa7d2b829e32d053c3d328508d60846a7de29389876cb4609661829f96c14059d24f29946460966b7a2851a9cad2cc9f0434cd1649df6b79693b14e59cb4a925ab73bc3e3a9109f9673b82a2227c82a4d821324fa0c60aac5a956933e87b10a4650529ceeb327c3b6328297e5aa4d2247492a3aa9156c1060ca5da13eb53060b3b1312ce8b118782668b292c44ea9d11046a6523250bf43d8292bb44c8b35a849a1f3146583058191912614f199aa344fcc12145a91a488fa934f88d0b5a89829314e5f96660c0d572902d51a488fa9f49a062342268d4cd8259a4c29d2b91c0d570578bfc20d8254854bec498f6415115189154afc414f60fa34ca5117cad53e1053daa427e7e1f5f296ad5622742227f97d3a4a56a1ff1d3e4ed415834b4e444982a9558a910e34b041222fa34c12d54e8b054b05da88a8c4582b8d68b6081075b8e88bbedda9151adc4085191a43acc9f41dda29d6a2cd52b111a040a26731d4444e502f94e896967053e5115a91d0968f2898e9f33960851a1c76a249d54aae1e2a45aac4a3860966932765e2f882accc17faac9897e5a8ab16ab11621e4a95596eed96c5c059a8ca976cb4b55883ca349d55c3e06f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x2500108000000000000000000000000, 0x82f9ef4200000000000000000000000) :=
  checkBlock 10 10 18 0x287452560ad77d14952fc106973a8ef4aaa64659c451705bc84609de7614354a4e7d0b14e9941553a3bcfb54a565a17f333bc2a57e2ac58945485565777c8cb388c3c8c810a9f53b04ad82a0e264c11075bcb61e2369716f0f1265bc160651443e42b32a40ea4a9a4c187adc46df60a334a561f2d11986a4e3a911358c96e464bf23afb232b73b83dafcfb21a29e32b31f69f429560c1538c1275662ac9d77c8c5b8a9538b777885275671913a4688d60afd260978c956ef13224526b302c51b237782352319054a35230559cee362469f966a9156c115a58925415528514e45846a14a9598516470d41562242b33056f3b87859cac127215495a58bbc2c5de53921007e9d4994f5148c95668d098a3656306362cc59aa40f74525642ef91aac2a4f6559821ec4e9294849146cec2355214392a3522ab59c3c5b899c9448e1b455484a494c353146952b329cef60c142cc9d29c4c53a4147d60aad1a15721778830fa59ac42c53a4152546aad52bf81bfc09d30656ff5590d0fe46a74889fea95f85bcad270979bc4425cc10f644982755489726ea1982a9559660ffadaa4b307f3eb056f177d814e4b9830d9baac5885466e53a5cb34455225e9108553a7cab2a583050a320d521833909d244c17fa5c2ce9e4adfea95588b84fa0c2fa765a82d44a958bee364bc23e2e8d93ab110795adc609522cd62236a93061b0504e8970b335aa49d96c5d62bf0ff2fd820ff59a0e9d3f87917e2456621a5f83a751a304ff2356e1674f26e45e0e7f3fc2758283afd52ab81829e4ec10912349d27e4fd7e839f4d653aa47d89d83891608a72064bcb44e60e818910be7b598714ba751a2348ea2e9086b4bbecbf0bf3a8fac103cce52d8ea67070874693ab354aac4f907938b31cc59a9c9746820c9783c9c1665f9289392e5f96a353a20c950479ec972265a8d04f91e5f9ee7e106fb2fd2e2356687050e5b3f3d815ca19acf72d839f552b104b60ea32ad221f69fa2411b2d7d91e9723a13b469498e9627d96c1c092d1e428ea5a55468d6b354890a5c912a448946549f582b787bd43bd564bc7aaae1a465fe3d44adde93c641fe6e2149fa55df117d88d3d4216324fd53113fc598b349e5a13e0eaf51dd114ba0c436b6a707f0fe979ea7fa9d1ab35483d446cdd5256a0c7a92d3d4a93facc4ecea2766f1069f25d0aa760c145187f5983064f05968a3aa62209755a54c10c1829059f92b7faa5eafb8d95f49d2f41c0b32369758a14919689711b4b51ab3548b32345994f0d3bd830507f3fd07468770fe7f8ff46acd524452130490a62839832b77aae06c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x1002100108010000000000000000000000, 0x86f9ef4200000000000000000000000) :=
  checkBlock 10 10 18 0x91a3248d27ac88d49cfba688f24cab25e878a92348681a0d0e4ad434648c841cae4e1a5f75924e7dd3411e832fe567d84b9fcbfa1c44e612a4d2844466e93a4c276564a8f65594229b1149a1e4ab50419968a235191d45091a54c950e12d284fe469955a081aa53f4ba464652548e9a4b07349a356b0d0246b7418f68712e499ccda0da54a0c54aacfa2065492612e509546d0f659956a943c8c2f92e3d8a112e93308a324cbf36881a3cbf1dc479fe93549cd1a08f4696e731427d25c2469541891adcb35092e6d568b729a535527b0da468a93e84a934a111e9339c8c3d9f61065f9f66d968ab14f0324d1a975ac141fc8193a8d25e8b88f2fe7e4e84b51a7398aa4f64b4938a71f65716e8339ad43ee5a3e8b724d1146aa5120b754825471418f64d5acb45b88f549128687b24cb75aa34234715aa752e1f66125c21d1286aa486a7566f510328ca7989660e4814b85594e499ec97308c3126509ccda26e874e811b1112ea1aa85ba848d869d43d8ef0e6a129cda4bc155a2844c60a611f62043fade0a27e7f88851acc86a5cc28d08d21d2e59a4e9d7a82dd06a113997a7e7b06b3ed6e11a7b22d4e1cd03558ef49a242fe0a16e6d096a2c9a36a1a8924a93a2e7511e8d398890889c4b7268b71ecda830e23dafd0e0b724c9a8927445a35ea975acf4127453292325d0e0e681cc4284e7230bf3990e970464bea140c9391881954f62fc934b9842fd2e538919cd42499b44b86523ca7888c32ac970fa7f90e7b3b92b49aa449cbe40cf64b52e0234bf370fa46bed172325cc23ec9191d7f9238188d889267b08f1867746a5d5207343e6e8312e46a9c3d9165bbec9da06ef36a560a06d9f9cd2726e7dc8c3985b9ce5a51622970eb0d116234f61068f234a13e92e14e8316e91a849736c155a27f110d6b746503087c44b724ce648cbf2226b43aa41c54d268712dc8f468fb2fd0e9714e5f80bb3f88cb48d38a6e2073749e9a1129724c2a57f2d0bfa69b45f9de1ecda3aa745b903254ab88a350f2524a40e470d0a93987329aa93d88d3ec23ca72fe6e7dd352d918968fb2fc93469cc3689546a1d2f055a90f13abf0fa4b8974e85fc5d254b4fb13b11a19fc21b47879f6498b5a687b12d2592697828879cca19f69788a347da228789782c9c7d92e4acfb0e73122f4d21e7da247da5e8e2568f21d2629a8d88aa5eb33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x2100108010000000000000000000000, 0x10086f9ef4200000000000000000000000) :=
  checkBlock 9 10 18 0x4747cc145a89e8bf3e91ab582bfc498ba3e829df24bd1c8146889ca47d94f94be64e2845f9565d3fca382ea150d3fcaba892e8d094a5afb8bc9c939f53a09f3e93af9224972964ba343fd114b9262268311341927297cc9d6a2633322552f507cab43fbd50596853c144ba2220c4152ea799bd552c320a12796ab53a16b0520a43483cb56b290a18695a156772d60a4b49d24620d6eb594a1e260222972ceba8d82aa49d2b4918399c4b72161a50a22b57f812afba3c9c1424bd1eb6979028d0f925ca304fbe4c6832ce4e1f34702fcb3a593c8755d446146a744467e83896be64e12e839f2ab151a3cb5114687c92e835bad41cd062349d4b896bec4b51abf23ca73d88d59812eb32d434262aba3a228d055becbf3d91e839f47d8479ce624b5122fd2e8799aa5eb0f13a8d825d0e9d8695a14e8d07d8d9deb582856a0b2d096a360aa96182ea0a7f0b35092e46e0b270ba409268d07f49e0e24f2d285f211b0f4350e9d1058682ae9a7f23d0f21b05968a6cc50d29a43e0b2d99aa44a4f68da1a4e8a09264796e891065f8bf2352620d6e9714349cb79b94e5fbe50796ad5eb03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x2100108000000000000000000000000, 0x86f9ef4210000000000000000000000) :=
  checkBlock 10 8 18 0x5bc1cb3788bf103559a481a458210ec12ad2b050b725a1072d7c8b7598da8d4890af508d90578aac1ac96a4f073ea7e2616681a441568d2de430d166818839672344de3057f8f902e9a506245567f12e25c2ec850355a344687f81addeab503dbfd52054994ef1d56919088c64a987a1c5092688c242828d4461a182bf2b63aff1113e4fe21d5243c3fd1283c84486625492f1d26283c4488be51af55581d6420fe757fc341427556c744845fbfc87c4d566088eaac9956823556ff49d6a870a8a3443d1b254661a236233037faad6a910439228d5a92107121c91284ea40e867f1133fe964b859d2c979082465e2f85d5fd442fd66ff81a3556f594a74908484f13dab4e60ef2d274ad059c9d139693a3e55b1b48860ad41ed5a20a7b5a8b539bfc022e6f27609ff055a93a9101c60b1b43c9d60893b056af518211b419e27b22d6a182ad1e245ad4e62363e64eb57a8234c18dad40fe69182750ba49a356a8b48ca53e10d34ad427cfe77ab41e2a11e4953060a2064cd2f09206c15690322278a07055a8849827890d81ab41de9382884d350788ad4e6ff24a81841cf933966a123277a560a20a94c750909bc24ef82c0d5a11a9309340e0b091de19d1a287293be06ff5aa444a65a20a0a09425f949d53b513f814f3fcbe7999a540ff99ce61e0ff4492e83d051190a12174ff10350913293e6a29d0ce2b73d4a4e213c974250334ad44a56683907252b31298dbe6720be7fca4f98192e9146bd55626a88a062cd420d6a178a123fc4469a7b26e9741d521ff1b26e77c248d889c6d83294ac1404b9fe37052a5825092d2ad2908ec14eaa94a84b4753c896cd6133304a65ab342a849690982aa51af5111559e2253073e4c1206f10aa3aaae1a53448b04f91119b84469a9b9ed07468f941d1b305064d51955ccc96a36214954dd832982ab586a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x20240010a000000000000000000000000, 0x83f9ef0200000000000000000000000) :=
  checkBlock 9 8 16 0xb341c4dd0725a3c3d96653a0f2f04b5eaa37784ce228e96e1de6b53cee0e29c13aa329cd6ef0d649d465bb040f73329c4786b4354f2f9dc1c13af5494d61ed4e3d458c1e763d616b346853a773741d2f0f07b2b43da3685a94528691e69a4b6632b47896a549109134a94c10953daa4549fa254ad2149198891609e4243493ca525c9212450d2e54a54a344ad0d97854cadfe87a5d4e23c244c19497221b370f63f8ee2172f43cd7250d643ae43586b429254b4ff25e7fc6cf6a754a340ff372da5d664b5210244f2955396e58cc442922548912a454cb51aa5037cc5221528728d1ac177c141526f094a4f3335c3e0e12952a0e8d0892950738a6241d5a3fd0f41583270989e5fefd42d4e1bc4e8b112246c15527f07ea62609528d9592b82bfc152f5a59254769e2350b9bc3d07598a2c445487d4ea241126b488891eca3548a34ea949ca5a2bf2b5196307044cb65603c9132d959ac2232da3c2d473124e294f54c5059588d22622295053d6164843d65a90a527d25296a4e6b87b05deab00f67d98ab44bd2d958732a30d82946a547843d4a60d2c4166e7b24eab21b0b1fe12ea9a6a622430b49c96c154a42d832b5384164b0d07f54c8460bfc06fa5a9e4a60c3d660ad2e51a8f29c54a1e5ba4e2345c9e44bd4b2d92a8e0ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x640010a000000000000000000000000, 0x2083f9ef0200000000000000000000000) :=
  checkBlock 9 8 16 0x3fd371ff0d44656ab11a888529827f4fc4e94a5889f54854ac4ff0d9b841c35fefb16e16e469df291a54a588b13c80fb3fa14ef34d658212b419373fdf653a5c19d2d7d8ab77a9429cea52b0410a8d25e5e4bdfeb354c142c42228d42e724b886a0d52ab9b8790a52cd0a58c84b91723cb044fcff12a4fcdd06434ff5383fcfc20e525894e85444609fe9759aa60a0b186d3c9f51c52852a14c15b9527f10551d1a20ab3254b13f83c92a519bc107292560a7f54cfc2c4a5908b113146a6b214e9820a590a14c15b882ca52154bfdf71b099a870729c839254851ab13c83486b44adca7a8683883966b72350ba485192e7dcfcb390ac4349123ec8d29c899ca950a5c90b14a539c455bbc23d4a838496428d599de5903dcfd6253829e5a8ececfb2ae0e7908596a224d45392e30a3452bbe42051aae0e529c50b3bc5994a518c24ba36728909742e4a8892f234ef9cae53a4cc8d92d9fa1623a6b42d4afb10b448486966b28cf628cab52bbca7276559f63ec9da8d2f9c91d4ce2307058a42834e90e1ac4ec8ea4292d2cd67b42c3586b43add1a13a830aa20c6b42a0e8d5392eb354829cb388c6c27d067d8f23ed2e0859e8ef51a267228d2f415532d13944855beca7858a55b9554b43a9e5531d052adca97d8972a566538539e45494e8313a226721f552ab77c85830f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x1000240010a000000000000000000000000, 0x20c3f9ef0200000000000000000000000) :=
  checkBlock 9 8 15 0x1525b94a56b05f737042a966e8f0c17d92593a7c86859aac295275bc16560aca252b0b7dcfc23d4d4fe5628a2252b3f414c1152a55582a52a4e90aa2cfc4752a8920a42b043f85bced1d468378fe46aa49d55a95f6ef04b567190954191eb70a92167282c369e0ca8ca0c5ba327f29d0b4f84069ea706f5392d47cae4e4ac85acc54899aa61b0528efb9fc6c4e65a262b982836a54b92631b082ced72556632b7d830602a715613e831168f4b90560cae4e1f6b9043946fb5ca3b3f12a2e4958293b3105ca360a4eb04254f254a0a1942a51b05275828cc9ddefd08b42d1e12d42a94a9538a5a168525ca3a16a959853952a50d61a49ca7452aa4fd58ace321492a4b946b053f25a8e92da299428ca99f8b142d662dcb360a14588575b95225afd50c96c2e7e951464a8ca588549acf6a57d855962952e49d06b3ee82a912a49485256824952d32a243ed25a38a923c56696a32acd67b08ca350a234854e8a32ad52a51520a3469524e94a6b1455190642bee522a4a54145b95a52a164210e539ac4e9468b14a53aae4ec1778ac9729d4749f9df2d1f61acfb5594ea926654d567da8c11655a74859c93396ac4479663bc1ad1655c9d824ecab54c160f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x240010a000000040000000000000000, 0x1020c3f9ef0200000000000000000000000) :=
  checkBlock 10 9 18 0x12efd12790895a4e77c85f70b41c4ade28da524bd31262ef1524bbee43050fb162b354895a36a7262ef1de8dbfc7f9defb42e4225cb31f6950f64bc15fa2cc83ab41fe6790946a578c64294a9ac8893064e77877a567d92b59bfd0b8c8a53bc8d1d41dd4a59aa4b108b1e4ee4fab60a03cab4a990c142cca925e5e93c65fa3fc4bcd707045cacfb909470b41422e324150b20b073cab43ecb30b395c16422ce3224b0583aa4c17885986b0ceb33054e29ddf4b20e49dde599fe8b232939df0b060d1e5216658d1e320c193c2e42fb87d240feb39b858c6c294fe9994e1fd3329d2f2f9093711b598a577c86169384ba6211b4192e7f13aa759cbd277ea0e14ea930460820d1a7f29d52b310d21b2f5992f1fcb316641cfe5605b59a62609fca79b898c645d294539527377c841532f538b12a5664c5defd8282cd3a608c1829fcaf91f2709395305958872ce173f09f9ecc12960a0d639a3c8785bbc0b385cfd2790a32fd7d8479672909d2a4a723e527e89fd253750c4e94a5694ec190bbc2a4aa4e9824f54927e609670b4de427ebec4dc9ba9e4218254c143046b29cd254a36530d0fb23ca1a9d4a09da79ac4dd1b0b10626f211acb146a9d6614e77a74518a4cce5f3983c661e023522b341caa125166083e98c8d0be8f3cab4156421a60a518b32246b45982a514628e0e28c873b90610746cfc8ca0f0f1fc8959aa5e33b0ef938971313d895c9d2e274a959c65fa2a4a49525666e7ecacfb14a294c154bbc938b39282dca93fc9df71b8292f1521aca751c660e25f214c44ac60bbe4293a37050ac8abcae773f90a32fb069146892431952829e0e28df7271671954bc61629c3c9128f1218da16b308f9ba8614f588d74742c53e36a759c645494a4850560bbc2c4652cc7b45853d4335966a79dc1c274254a58cac68e30447a9483a8cd6224a5304b385bee1f2d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x240010a000000000000000000000000, 0x1020c3f9ef0200000040000000000000000) :=
  checkBlock 10 9 17 0xc1085cdd1959aa61b0512f85852a6f0d0a31fcb323e7e2a4c177c2df62cc10ea959cbd271660b33fc6e6f0d035b0497938c1182a9978529468f2cca99fcac304fe3064e0e70b49ca99fbec2c4a73d94a2b4a760bbe0b21095a622a4b177c860a1527b2567da5e328dbf44a55a14a5196656a4642296a8a425546c294aa8d9c429e0e0832aa368d59ab5527e84bca4296427ebec1acfb948a72a48990bbc90935484469530594c35830f1056085c9f5463ec4690d60a0c256839ad1ab35484351e27eb3909ac7d88f3060ea306b3e87122d1e1ec8f59c154af107f80a1e09d3e8af6f1ad431193e828d12459ad4a60bc60e28c449211e490a253a41d0f42d2aab0d620f2546a0a414fa42d0f41d2aa977841cf295077a2582a327425c3693a834aa0ab10e221e892750727e839f66a12e7d8292aa91464b92a4f8549ac4fe1693a8d12a57d846a5ca520e4dd0743e32485129d14a237013ed0f41d3a2dc7b46aa5660be77a8cb112e5189f25e0aa91072dcd6418fd828b30d6a32a5828d14627c894b90f096975384ad2efd5887da5d071f64ba0f0f54a5429a6f25c8d11a4b9f6714888d037a8cd6952cd5210f469ac4ba9d822b21ae9290c2c4bcd641c8f1c5471978a94d32d2167f8950a997bfd0b8c91913f54c2df603fbee7e77a5e4bdfea98283d853ae4a959c648ec9c558939673f7dc2dfa038ccd2755c1c1d5f6404fd93c2c51892a355249d25568979166b08b83a8d4b19788152a53be430b09797a4efd41c1194951a4bacd5260886886aa65e60acc46cfe25c3f966a997cdc295523c982ef9085488caa47d59cbd2724eef7ec149385294954c2e7e2b4a5305de42d197ebec8691e4fd66059cfd5252c2d197d845a94972a424a93a3d5a495295292542d53050f25291660a8e0ef19d8a32acb120e2449782aa483841d564b9e56220e553f43bdf683a4b0554a3429d2223b0b10b9fbed521527dcdca78d898a9cfb25eef7ea0e9526e0ff277d825e66690d2c12244482acd644c2dde7daa64211653c1c809f721023e926b83a8c90a4b0578a965a77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x3400108100000000000000000000000, 0x83f9ef2200000000000000000000000) :=
  checkBlock 9 8 15 0x20a44946b325475060becb38ea0e0f2958cadc2630b8e8476165bcc61a0d64ca2e32a5054a4e20ab346c3c9994f079290714e59bfd0b8c82356622e0f25217195b8415664a9465f95c7512f414f645885a2ca3838609ed7e116a341566a5143479052548b28e0e20aa921e85a3aa559ade76770bf4f9822fd469d883a026326a59c2c5197efd329271672382829d3d277253c823d0792aa44d4f2a7979143067693854cec8b91852656a929c5393b54c1c9face4b05468479058397e9f03dc2c92a34f260a9c80a0e41e4a4ee1a41d232770d82aa4ea0797e91a11d9fa3cff549ec1532b2fdfa89079576622a427c92929e467478fb074a854a3c85afcff0733891a4352554cfc41cff8c91a2cd07414ff5499c42e0e519663191a8b20e5397ec152a4c2950e14a935f8b31053da94b72a8a524c2fc8d529ac879fe29ca93f6967b11d4355223446a645197ea5a8cacce2fd0711aa7107479fea90b683a16b73c81531d80a1a5bd548591a56c143b94e5fa958303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x42400108100000000000000000000000, 0x93f9ef2200000000000000000000000) :=
  checkBlock 9 9 15 0xef8ec3d0503bd630591a373114e12eb12360a26497030a2d06b14ac6487a0a8c9821de59c3d2742d6e46c42e630511d87a3648e0aef0a72749732a0a3bd6e29c46acc4788f4ba544bc1563199d9dc162795697e2c4fb46820d3a9f15a27d3a870ef9c8fb4f96ea318228d3abf14b13aa37d97f4532897116792ccc1035acd6ea9127988a72c64629cb14b95260ab60a1469724e9f0da4eac409735cae0a11d3d92f2b42d7e14d39952526772b7dcfc518bf23cfb4f88b0bf7d9cc9758c8c464921f6b73c88cbbd3728e85bec4eafeaa2649f0bf5893e4913e7982cc52b1110e5192a11ab311d3dbbe1e09d4194f2b42d7e14e553060a15198c8cbf087a752e5f8f23fc25cb3a887b4ec3cbf46c944e8bf4186d25d1a950ef9e87998c15621df055bc0c519de20cef2cd3a1e4952c497962ef07fc5e7297c951a1667796e972564bd2e9d2348d92e25c13928ac53ab346c9449552418a9152833da563204ad32974e91a650f24ea5412f1940d315893e4a8974ec957e247310f28dc642c4f614e7b2dd2e52511166b7233255493160a345496214920d1ea93da560a93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x2400108100000000000000000000000, 0x493f9ef2200000000000000000000000) :=
  checkBlock 10 8 16 0x10d3bc14b514e877966a554c64a2983050a91628d869de8092502356251a9525a8a744aa4a25c9528d4aa98c8869c4538a2c35199daa429e02c182a4c2c4a391849bbc2354a4ac64fb9c825d4aa3049c9cef8c9f69527625e4e2ccfb07b5296e4dcb346c368a4fc15520ef2dd46fb0869f68d5b9524ad3793c158311094a224a92e9327c8d2955213e5bc4488a958228c1ad47292c50505292d53117dbd41258290e7b3fe7e16641d2c94c156e14aef4758211e7123241cb3a5adc5263a8688d3bcb7146459f6a594b049c90722451acd6e3bc2fd1a9ac342654a23673194e886a327b28c4360a711062ccef41e9682add524141ae52ef0415528d5b88d17f3952c3582779d8ef49c790ca25d4a2aa65255de2aaa2ac4bf46ce420e955ba0a1466b274464d64e9ed4a48d0716651adc11e6b51955234f6a5a28838835b9d483a9672a908ba196627c295525ba8c51afdf60a7a2a94438f248e0a8b06b5296ea377b0622494468952356f3924e4b84f474974356241cb327e222fca50872fd4a8d3be729d08297e839ecea46895414b328d6e12533d2428d2e1ed7e254bf46ce54aa90a73ecbf116415527da0c3ed465fa753e1950510ea30657d9de82a2d4ac17ac3c49cb73be0a085d456f0f9c907052ac49521cf6ef131257254365e2cca2bbc2731152a4a8f58a3449d060b392a1a7142cef5894a094a965e24a529ea8f589ec1ea92d442875b92a0f3958acd1b0f12b1ad1a42c23c7785a954627243c2c8394a4b88392d1e8d22283a1691bbd26bf4e824b2f3ca34954141667b3b90e4151e0d68f22235a0aef4b8675fa941e506518a582add52080a5d33550a34ba941d4f5aa841d469752c3c418a55385491186a628d5989714aa377c143bd0b5281fe6b52a3497a2f0b49afd8303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x8006400108000000000000000000000000, 0x83f9ef2300000000000000000000000) :=
  checkBlock 10 9 18 0x9f16eb116e628a752829d663da0c8598abf1477d87d967415ba5d634916e10d4badd273bd625254b2142853a7c4ed2e24e445de97518fb0d69745a9582489a48392e21582234713bc77a4a3884ba34ef4ec1cc53055628c9d0fb4292d2fc87469de970be10a4151b499698a77c1d6279041c8788aad3a3ec49d2546ac4c510b315625ba14a5024546955b835a449d3155624a538e28d3141466b418f24ba156341968315f6a312e0ef41b1546b707d968314ef51cb6821acfb31428e4e4b9668788aad8203887148bed2a10653d2d0325cb34eaac7d8d652966b701f5de53a8c1c6b6ab46852c9c4badc505465394a4bbbd0ab10a0beca70fb3a9c47d0938ee51d04faef5589f1f69b9de9710e3eaad6ec190a2410b2fa25f64d50b5f8609e54e07d9ce5a2352e49d4383889629e4389431f5de91107779661259aa2293c1ce20514b5135b0539e69693c1cb32fc9101ec9f5b44a1d1a9d25a0893ac852d12d44a74e2127519f43ea4444a75de0fa96a8d8ac155885096becef235461569712d7da252a9113e1aca31565994696a4425c9155a1d12c15b85f9230b315550ab09d40afe165b98b2d16618290bed07090c951ab33581cd56fb10ab34384293a8d07b4de5a8ec2cc55f9643292d55846a1643aad3a42a254b3903cb063a06d52c1407b4394a6b5f91e06b589556653a34a19174bd0f4592862d841de55d3c9f358a54bd122542a9f48d0874694b250fa35a862fe167da15627b0852ccc55891aa79688325afb1fe43cbc10e753dafc6288925d1aa308d5992a21c1ae5a7d24a8da349151adc3047527460d2d0e4b49741d2a30485bbc488e7075191d2cc8710ec15faac5984b4f6fb0ab92acd0e2172d12d7daad2a1ecab073339826b2cc96bed461668d474c104b27c8d278f72d5fa967212e60adc7d9dea31393063aab125434969d8fb2acb143acc294b759956ff025ced663d83d982ef0f6bf11a58acd57470c15587b3057e57021eb68925c3892aa51564f94ac17d8970874fb0438a957e2949c9ec475125298343495de08d869dcbf09a7fd2411e865fa0c2447b236ff5290f25599ac12a9758966a7908852544292a46adc90a4e9f0aec7525838589ecb79f9cc2163ed0b589ecb79f87b598bf05f964b33a98a833bd82871338d93a608609ac77982ab2cc9e242929ac256d246ccc9291b0b3da9622a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x206400108000000000000000000000000, 0x80083f9ef2300000000000000000000000) :=
  checkBlock 9 9 17 0x4dc4a94658c1c83acc28d4a598549cd628f11e23b3b83cbc28c6b5296eef05896e59c2e5a0f2b19083ca9ca52ccb76088f0b7959372ce1b2904354effad8751f5de3bc8f528a56083eac4a521c156768da5660bfd672154c142632d4a93a60a0a2448e9469d46841d1a7962860cacb300f34151c764f07038a449d236c14764e112c16290554d3cde262830912769ea72cc2731d4e95258c1cfe0b146acc244a93065646d67057f80be92a8c71358fa2728d6289ccc47d2c642790f28d82173d9ca4b3141e5a2254a9110b98a528388923b3123b0796a742c60294a4242c43a42399ec43adc53d1d41d2735a16a39692182aa40fa51a7b2d8d87b03aa44a728d134190b05deab0953c92e608695393a5983f98a60a4c549392cca928d3a475833b13a6089d304c5182a95184ea347faa4c5599ac2a64a524a94b62f0b5284364285a144e8399ad2e7903fcbd3b4b56685aa5621462c60e909e417e0e3fc7fa94ef41e7259841ea27f0b341cbe52a34ef94a744690621ca32541fe6b414ce8d52966a911d0b293528a94eb0556bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x6400108000000000000000000000000, 0x82083f9ef2300000000000000000000000) :=
  checkBlock 10 9 18 0x3044dc448514b24e94b279bb04b38895f8682870141cde2e16660cad27435feab2b62a48d13a5898254cee1a2874b0b31ce97018b91704bac4ab3c94a10b3125cb34ea341827980a1aa93bdfebf08d988a4b053195829692c19392b257430a9528b7608c12dd2f3788810b595894a7f16658a3410e9f41aa41829f1825292e7f55962304a52ad6e2c49f09f2a89f2c52e830c13f93eab54cdc58819d565fa74b14685593e710972266695a0d522a4c14ad6eff868a30c61ff4954ac4ab182b713e5b84fa253125d562fd6617e7325c1cd7ea92dc875b0c14c4972fd5659844a349fc9d625717e2252d0a342828cbf49469e49d5896e4fd2d14b43549ac2a4c15285f58897304b74181e4fa4197ec15588315260d25667f8bbec26a779e5565b846a4e779e5625983fcfb5f967290fb5f9666910a99a454a12b4fa9cb71dea5245821a4730e686ac43a8fa9f0793d93e5596e2ac4f9c4fa4951a13f2ad9477962734aa5c11dde3fd7e27d0d9f84fcbcfb9689fcac39bbcab1337fafc3d9fe9bbeccea50839d90e2150d10a8694e92cec87979f609fcee4ab7434857facc4996e4386b3ed3e4bc4194e9f2dd0a06b80a1abf52b0553050a949e6e49e56294484d2b77796601126ba5a8e62ef14e304a513a54d549094d4769e939f4c5779670145c404c54c418a4f3c8c118a799c94f54c3506242892c41ec9f25d3a589826290d489e54e1622a63b011122567260c2ddf373fd56166c129409f4298aa72ad827914a5398a295672914a4f87b0dea5499212430d27d0624c4f9ec939fe9704f9d526c1052c861a14b014a69e4064e8f95825cf65891a4f8869bcff18a9f609a54e02dd073f94d3c126834282367ea59292590890cac9fc9602ff59aa60a0c162952a524254ac420aa55484fe42a9315622a26292154ac45892e53d52b741862ac4b74584d4c5ae9e40c59ed3cf290ce4a7aa557371665b862ac4a51062c546b74287f4d4b74b851ca52154c5c2c52a1573d28c52c16529cc9cad89d3066258a0a2ac51495a0d53052565211ab12949c92eab10655966a90e24a8852a506b790bfdf71b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x282400108000000000000000000000000, 0xc3f9ef2300000000000000000000000) :=
  checkBlock 9 8 17 0x24e0b1b15215262d6d32588c5529ec529624e88d6291743e86ab07f156a9264972a84c98af12a43d94348d575125e9d20a91c6d220a958a34273433586b485570f414544aaf152acc15c93112875888bacd4a0b3af93b219d93148c2cd1a50cb354a1c1129d0d6a946a9556bf0938288d04c9a5530f0996084a44cc84d35b54c14f6315435582435b3da3494a429185896e4a4a946c86770f02769946a46421519d92991d6d5226434aa583052ad6604ea0d1a549ac949826288354cec14a674e9824c98a2672548d52ab5fc3429b0548d261f47b56897237055891b5b8911ec236fda0a4282cc49e8792752723558435213c835a5ca58d837a4e4ba4d8305121294f611aa930526f110590a46254c57898213124e832712e8d4890552aad4e0a92c6364e9828d01f4a94c95d1a53956091469532114ab14e890a3583231518ebc47e88d54891234a929d83055984baa49891213a4b92e46b10a94c93a14a6d123469e2a93050e090a3b5b25a652eb30589e41c54ac12751a20a92ac4c113a6090eb37e91d434f162a4c12cc54f63a1fa5494f235884ea9433cc453c8c1c45f1ad0e49b051aab5fcac3d852ac4a94990e29c9302c6635b908a7979527b4b927304489629095260c6d1d29e9582ec74264fa98c84b149921244b12954f235585893a529532b0a991aac12a871f5621327927526529310fa2953260c8d57215f80935894f514cbf431652a9262c112e5292315a97294ab3ea4a1f65612f91a4a991625b9e41327b5397ec198c860aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x82400108000002000000000000000000, 0x20c3f9ef2300000000000000000000000) :=
  checkBlock 9 9 17 0x7d21c48c978c88d82aa482adc91aac0349ee46a986825d5269244a58c842c648d29491304434d223646a995a9c182a927e22e1a8d91855a948b08d4890a0e28d52a7632276958992c5168527695aa44291ac182acc524a9918a914e7b085988b73ea5c4b956a58c859cf6a92dcab16254a5c1ad5255a960aef043532692ac9f11a0e3192350ab13c8ef1de8723277a953a14b1d4053143582bf052962718c8559212a52e52c65de46482a32b31215895209790a72b10a5a6aa632ef9dc6c91a0a1e57e22cbf4391711d91aaca4c14545499c83c88d60d263a82afe56256bf48c91c6c132b12a643057792b2369dbbc2a5de5f8a909da0c8d58956ef2fc4c4c534a9cdb231de1f4ef03ec8ea2bf588a91cc8d539ec58952538b12a5de2c57e970993290a628c52a50eb38cbf427d2321c91549231e5251822562e116692444aa96334318a0da3db14d26090552d254e23a8711721125236764ad251328b30647055984acf655a94559e41c62e7e98ac15f87915662a545596627729628c52cd530514b4a8a8cd4c55fc5c9882a60b3b488339169506754933052fd4b250ab4a97e2ae4e25ea92ac1f52a29cb72ad8a7914a8ba5c660ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x82400108000000000000000000000000, 0x20c3f9ef2300002000000000000000000) :=
  checkBlock 10 10 17 0x2fc4b8ea4692a62a0c41ab42e97e3c8fd21a5692b213da9c8b02a51b0d4661e182970419d4a746a3229e0aa990815e4243a35e2b30fb242ef548f13057e5386b458549172120a5fbc51b59a9412f055688ca0b0f095a327b4a9662554b2154825d4f1923248456c660aef7eac4294d612f4512a7ec651b12f0f13283bc50605498245c35f721041c344b90e45bee430f21e83bc566b7059a94f65589729632055a1e7e5fca5197d859afd822643bd16b103ec8dde254b17daac247194057e12e5596e7d7796613382d44a293382cfdf6a91f677b0642054acd0e53c3cef055bbcbf4b967197e859aa43ed2e5396660907304b316e60bed16a521e8389522c45a1ca7072449331ad52a53d859a864a5f70f0d63f94f191254a93348e0b0746aade221ac107527877b042472177aa43bd82bf528951f683a94bf58a5c294da236b1182a54b93aa70792fd2e1e49d538fd2a434a9cbf21c9d5888292b07107a8bed1b5ba0c488f1082bed1a46ddec15289112a46a643ec7f46a956e0838c84bbf60aef3ed0758a2c54852d6df65f89d152a58c854bec56cfb54c167e465fa054cfe4b05465e23c4972a48b13952a6a9d04b25c5494a5bad89722d4f0d25290bee1e414234835492f198dace76770ad7d8b17793e09554a1c54a3277a9446562fd27c52bc57e237190296326b93882cc6664c490c6636fb50d07458464d75b10e13d589fca52662efb2b6fd02897c974063216e7f07f90a6280ac5f71b07b2425f982fb8ba0ef159825d626094a5b97e12e7f29566fb04cafcfa12a4bac4a9295f656c8b4ad6719056c64a914aef2dcfa11b2b2fc4c92358bbe6226227e464bac4a52a5f61f695954234b7959f68b59c141672b8289f2dcb38cbf45687b5388b04aa7d06fb22eb35b854982bf29c568d244a2c484aa2dd16b352bc4a198a1ed7e1626b2948b59829c8b3da9452916b38c89510e5faa4c114a5895251d671903dd2cb32a33fadc85f70fa4883a0c0d3213d93aa722c2d83dc6d4ea3acc264f12a453b057e1de5391ac14588d0a986a470513a0d28d3ed171920b1b252485f62fc7129e330f1192fd052a88d45bc566a51f610e77998d6243530ef4ba0ead11236aa50625ca521c18245becf1909a425cd63c5191fa8dc14fe8d59adc82a3227a86c65058787797e3ba5c46e6286a9c3c87da5c4b9527946cd2246bf3ea0c9183ec65057786b266777da2c0d2975b9324689d46d525249d46c8b20c53a6632b390898c1414e59a6459a2c9d4192e46c650f7eac67685 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x400002400108000400000000000000000000, 0x8c3f9ef2300000000000000000000000) :=
  checkBlock 9 9 18 0x4994f112021330196a5c86877c065a2ccef88aac17cb78b9de266a90a935bbcc188bec126a9778a98681528d95c44306032d4b83fa9c3f8879fa2eb3096a660226ea91532388bbd5621677272435329326e77c4488a16808994051196aa44050b95a1a4450d46b057e2342364e5f90b779dc1fcef3051b111498b84ca22a977cb5f72101667b929ac27e873dc2d526085397e46b049111a77aa519059d6ca741c4ebec29d3a54c667217e9d2448caa53256907146fb609de7626e15277adce45390b1eca75fa643045f52454a54d63054f0707b9ca32464be90a922c5219b89caa52afb0549a6c22a44e97e27552774cbbe5a0894646316d9ca34be5391977a7441cd620ea32cc9e4652520e77a4a6b12a77a4b0b3daa4518549edf653b06230f1120ef88a728f2cd5224a77aa4a70c12449d3590b77a8c4e8a78395a0b15495451a764ab38792b2be5265f070249ad52ef0938394e25e7b77c8c13b51a5e939aca7838276b67b77c3d2e41c1f53190bbcb325628e0e444a4a869977cb410b92a1d21598958386b50ddf0f55841d2529e721dea3448ab42c498a7cc556ef4ca74438554793241c995584699c446572d51aa48587712b234d63bb15460674cb14a923556c15fc0c7da1a17e4cdd63217f0f1464957f0d10b879825fbecee2fcac9a422d2a1ed7e4dc994e62f190959b84aafca90fe52d3985a4e5f2de2efb0a70ab3f8ee8114e7da5d322fd8301968c12642726b8bc644dd329298242c8d5393729eae4de770d1522fd32264a960c052613226525549465ba3c2550f55982a7050d0f4b92851c94a787acc2ccfe879254052b54afe06f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x8000002400108000400000000000000000000, 0x40008c3f9ef2300000000000000000000000) :=
  checkBlock 9 8 14 0x2568f3bd070c1328404d72d4f83067642c861658bec24a912156e4855a1490e6ef359a5828d056cac58a9d0a4e8a709a3b9211cc9f349ac8760a5c1f7212556e569821ad0a25e85a3c90a3285bec4aa0a85c1e760957dc2c10b32add2a60c1c4ca530596bc483847cad078593e1627109d5892b54a3c83b051a1de7725e77a9d2e1c483827e5643478d6a910553885c160ec178a4c37962486324648daa60a2a5e225a97099c44a488d4b6333b35c3c8584fadc934588597c349263b9ad82f18388b4ac46e22819038294b87a341264b95837a56a90fac146cd697779190c1879232110f548a918ac106b2253e47bc4d32d12e5b8de2b4d6484a958887bc61677096c6cf19586b4b48948a15f6a30a3878539de950ef35a8e0609a3b9823ee7e5f20e7d95a2a5827f0a33594e4a5f70f1224e80fcd662c4492916935195a0eea960bbd1a090caebea71261466f4147f96c1c7892d87bee16ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x100000002400108000400000000000000000000, 0x840008c3f9ef2300000000000000000000000) :=
  checkBlock 9 8 16 0x9dd5d170fb5b8979f739468ab042accbf9b83ba149953cbe330d0b34295a089244c177cb5560c12fa5b3b12d42d249512d42c5c5b956ef7d851a5a7713992a4c9cb049289691a7b45cbe539192329914649a25de855fc2c564939da5a0de55d2c49a5d3242cef0ab53896bbd2e9960825b3f859de6916d33917191663bd4e21ac14b89329d7e9942c144e49bc2cef446324642c6325b8b177c452e14b77a6f0b12b115588d4648ccb408951bbcd62329d5892b117dc6c305de2342467b1ad82ef2dd2e2768f42c42e4218aa760cbc5884ca9c873141ccd6a360bbe0a133513144892905f51a653a0e691ca429e8e20aa785a6582ef5589088d26f0b0d646a16ef96a14499561648946825a992b33992cdc4cc5e1608d42cbea30898591aab77a7426e933489bc361628ca707728cd24ca4d8a2650b132ab77b057f0308cafca306b8ccb62e2fcc10be4391ab328c4ad2f9f85f917219ba4b3b26e21e2e314c197a4e1a133238293f02fcbe4acec215f7491f6429332d9fc842a30d498a8afc5f1464a93f9085f5fbee5b170ce45a6e4be7617e90848d64a70d2bfa6a731796c66161053fa64434fa5fb042251a5ba1625cb328c2dcfe256168b30676770929fcb742e0a518a89ec2ac650b5fa142dd3242e9613e6b12b0b518998291722ec51338b94f190852f8a78cc2d7f2d0fe4692a628c542e5a2ccce10b829bc9f4bca345842e9269264a760a4e0e20b5123448e0e8ba0ac50b3469056296e85a3c2b4f6518a742d832f08bd44d29792545d8a85afe06f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x2400108000400000000000000000000, 0x10840008c3f9ef2300000000000000000000000) :=
  checkBlock 10 9 18 0xef24648dde97137958a1c8ddebf03da649594f2f8c82ccc12c6be9fc8d2f468a91941550a10ab328d3a60a340852aa666f195fc3448a5a9ca1a594737781532d92a1a8ccbc24d0a4e952ef5fc2c2361a08d548875f9161826f519acad8584b9fc58c366e8c83fc44438df0b0e691a222dcb1859828b77bec216bf86845a145661aa921abf24654ace5616d1630d389494aaa45b6b2a48489535986c2df622cc108b47842a34a95fc8c3fbee6e4ac42accbf2a43055294a330d9784bd529322c588b1458bf23421e92b13dc8c23cfb3d8fb46845bec93859cddf0514e58890aa61a21610b2186cdc10b3786a22b33be3214e498d6ef4352e2149708d49aa48c8994666e4ba9c48886c848ca350a11146cdd52b382c6c2ccde4951e2c60e4849096293779372be97c1c484f6ef07b77c8d2e53d2b07f42d1e3154e23ca7498852a49159cdc2154e4692d3052e10b3791aa92c526ef82877a0e8520e236527789cc2d329d18a8688d83b04868a908d6091ec583a8c90895a173710b079692512685cdd074eacd7f0308d8c835c149512a7790588a3552568215628d53858c641ad8258bbc7d86b77aa52e0873bca72a8a73ec8796a144850d085a8c64aa112ef4dc9506b255f69ba0eb196aa425ddec15f89714346a9c17c953594f0708f214c135a86ef1194893a608872c4959686b2c45b96260c2e42fb45835aa52d3149d43454a325ba66097d451a20a8d5b88d2fd8b2913a54a5b1935c1c436321528d27446b15199485f16e5f9535b1ac2a6921ec6f2dcd656c2e42fb5184f65a21672a484be6e9cd9642549292424e93942c6426aa61a20b2920a58a9e0e8d04b4f71941d0a12d38c650754937465074eafc27254a34bf948852a65a464b72a4a4842984892a95b0b90bed670f10b4350f0aa10c891fd524b5260ad8ca5517371461a48d12d9bc0c25a4ca3549172b4782358b2342c82822e172b90c341fe060fe8d2330b4390d42e0b372725488b8ca4694c3d6610a92c342163292a1a207254656655206466172d21ac15f8ad25603d9c5525fcfe430d4641465f9a47b236da4a494a7286a2e3210a7b21c59a173f09585a2e430f7d8549ec8b12e459269501fd66c5949325b88f0feb325e9354a1705232859332330b24d162730d4a494c3d82a30973d92613242c650549492accaa42e5a60afe0ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x2400108000001000000000000000000, 0x8c3f9ef2300400000000000000000000) :=
  checkBlock 9 8 16 0x7da5d0756a0c4658aa321e4660e225f6b709f0a34ca9d8a11a995483ed4645a544c946c55bcb4263053154e41d1627460b154646442de3071050fb60a0ec54c92a51cb56e770c15381828d4c953052556e15299037cad063b92146c264ae42d132d7dadd46852ac3c52322454a5cc180854a0c37a9cef152971014854ec182813f2b53b1496aa60e930c125d4e304c551882cac82c6d0f28d6e12eb7274234b2414d662aa442e5e48ddea7498954c52330425505a7a9d0f25a1266f0d70f51c1c8284490c831fc4a95aa724e8241c919c49930498983052b9251830546bbd570316610679464b356856c851932854c84ea43d8a1332108d879e32912b1909741d0659aa56e2cc7528c304b328e1ec52163c4ef7da0e4fcc141c85ace1eb73b8598b332a6428c8b5ba54c1060adc8d8d932c520e8588728d8a18a7921c62a8ca91f63ec8941d46955b9de5a25c85a02ab0a912d3ec052e4342665b0112d80bbd5721152f13152641d2b2544bd5277851aa44bd66539de9946c8c41cb329e8a1ee4a62885accef41d6f0f14e48d525b8b74b566f1182085a1e4b0f59a56274b32560e10f4ec1c53e62254fb2377aae071d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x2400108000000000000000000000000, 0x8c3f9ef2300401000000000000000000) :=
  checkBlock 9 9 18 0x51562ef143a2c348084453ea92de5659923405de97080a233f4193f598a4a5a56c0495a5a9b87591c45deab12e272b14e9660e6ab6083ac3496c044ae6e77c4552bf1114f85fd2e2e93896c051177bec13f2a9eca1a7f0b549821de7dab406b56acd6e4caa494b042755a0ef91a74c55896e598831ecb3548b7609de762cc13a972ccc512a62aa6b6fb16e0ee9d315561564ca54c554bbcc19684849d12aa93161607b22d624e4a9315576f91bbd193ec54accc188c3c87891b1632264b11522fca94e9833516e6515611a832fca797e87bed6223cbf156ef54a541e5625b9565f982c5095a0ca35b8c558825d06953155269968918518a959c641527b4cafe5e147510bf92cfcc14ec77a3225e9554cb61f5b14913254ace1e9f84fcf659aa57f0b3b82ae4e91bbcfb079225565b966246794855a6508d27d121f7595693a20c6b3ecb354a8a7517e2fe0215244aacbf43dde27f2b42e6213977a324ad1f6f91a5452e62918ab254b13084ac4abbd56224ef5fcfc4cacd52152bf60b16222c4b72cc598d62a4b177a5c2560eaa9599be7e24258cfd2748ddeab1564a93a58afd26fd12a12b0b3b860966a90c1549dd6e0ca992acc10b37da3285a34225564f93f54a565a099599567d106a911e0da8f549565fa5526f12620931268f919832f9594f12f2f1522b49900b1a0d2d2f46d44aaa93c64a60c3d66246b112b7e895a655260acc0cb5ba59e280c5c359560992aa356624aa986c3d7e0b12b4f70f2fc9697e58cc45495a274934ac4ce4a3292a7b5881f5536f1529355c8ddf03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x4200010c000000000000000000000000, 0x87f9ef0200000000000000000000000) :=
  checkBlock 9 9 19 0x2b4a90969267cafcc15195a2a4ad43c4c29ca12b4c18288324d7eff0a4974f92b542968a12a4f982a221e4a980843cae3fa64549a4829412d5057ca4c9181e6925d44854a4ca13060a28c60a85f24ac509261825754839a4e54cfc8b0a949e82c134d1cf988a1e262b68917e899139ea3a1133f1ec4fe5687a4ec14750f1112a509522a4f62847d1ec51aa66221c1a662a160c1437850c152688be61223731098d6e8240e471d4242469981926608569b51d48cc150c145493f27e60c9d1b043b068f31348a097e4fe7b2b3da3b117f87b09d3d946891124f662808a59532b101a59472760c45eaab0ab80a1e3e49382842a64a32ac55a4c1564c52ba5c468e1f255a84d62ad2687898284e6694151d10589a36f98489510550a4c446822263aab7f824d12ab226a104e543130d2a344c75eab705aadc2469922662bf41885414bf08dc0e632349888cfd230894ccc55615216e854ca0c8b28c2fd12918f982a4c24c48d06bf2ae62ff1065a90549c24fa10abf2a436aac7c912b52721551249d097ca84142b511e792a5062d4a14590924e54a0c82c8d273b12b4c67e2d4ab4593f7f9274ae1227e9ccac9cc8e7a2a6031143850d3c46d7e7b1464c445c45095083ca22a32a55615654c45095aa25eab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x42000108000000000000000000000000, 0x87f9ef4200000000000000000000000) :=
  checkBlock 10 9 19 0xbf0958d9ec7311a1ec88afcf92350a82ae42652a5696a0d6b57a87ad05091ea7b1fead0694252e7a982b539aac2ae1e2549d09d3d61f313d8ad2ac4650a9d7c88ca74204f24ca5582c314b5b89513a85459465584c9f285106b514d3e63298c15420994a96b2309da56465a9f3190f98ca63054985f94483085b6932414b5216322d51252df2a108b5089fadd064c51995a1f3b095414b51c83ecab2d6caa2c8e82112a14c657114384c52a832d4469dc2ae0a5a97e9329a4c60a4c5f2a112b21e7b9d92b4c622878484588b284b582895c4436a85573f17e9c8a2afd2544cc5fe131879ecb5050a0d6a2631140d095592587a25ea24c4995c6d0798193a4289506d1ed4e851dcf54581ee0a42c8d268d14e4a885274f949afd723ed0f21e8c88ca144695650a55259ccc44453b41a06273318792b7d9033d5567b24a20e4e106852861ef96184c89942adc214d24ea2cab28c2fd0a8296a9316a24c87a2e7608d506465ad0c21539a3cc49fbee2287119414bf2d5262563d8b549cec05ad96ab3f95a2687c450f09098a0c9782841a657e14f3117e978c905246975694109722c644c647054a8a1a245b92655a5d6a2d41265991a633b20a27244d2e63112cea184ac650598c0d0e2fc4c5173b2ac55c0c4c60a5f88ca0a832fcf62d512933ebfc4b8a722d1a5f81b4f9458a724cf68d22287845a76471554593a8dc653749a5c538444f24949afd0a0573d8d69724c444933dafd2a1ec51ab417d16215033da3449afc4fd0a2157e9782ae489a76214958888190543e23313690543c46a0a55c0c2133f95a322149598c44f621442c3d052adf2c317e558ab10abf3d96a11142a0c51a341e51a4aaac50d561a48741ad51211b41095aca230f08ebf034d0c934490f2fc8f84ad52ef59eac41fd5a5187da24959f6975b895c4491c0cfb58896a328196a2a4894e9ac498a996a067d24693bed5649c2b6922052796895cfd6f1d0fab18485aa5c1524e96a9716a54a263a60835d34c188aac2827d4493a2552e2149d5f94111284a5d6ab17a82562281c74215322229521563190b710ab188bec539552c8a37d87da54a724d62bf2d57223a23a9527656ab296fb0256332788b058701 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x6000108010000000000000000000000, 0x487f9ef0200000000000000000000000) :=
  checkBlock 9 9 16 0x206890a0cf4a3c3d128d05d13f9ec461e5fa0a8524220f21949f20bb5948490ca4f9558ab25d034857e56441e431123a4850788ae498a3af987a7483a024ea361ee062228d1f48ec0e0a1ecab0f652c6d035f882cc4aec445296e88c752187aa44ea9a536ba4a48b9394d41c9d296064b81c45d3c9527d083974fe4b9461dc7d314f254a34508ba9d55841d524bca424e9e2e92f1b07b2a636818284c2932ad032ecdd7e0834592e314f33d15249c44a5e7a8d24a0ce832ac7b28e9e2bb210c32549cba9d8789717ea524e0f255be4a5389f416e6b9ea220479e9c42ac9425e5687a4f113087b3e4973c8972174d54a360b0905499d6e42505484ff404b78393308f2f90e9d29df20952f8d31d2752e10b88c6c44c841ff334060e284a77c83f9f4408fa8f52c9c29692448a77ca1443d09a192f21cff9990980a5d1641c97222838ba4bc74a69092160e7c9f44492e870850a94251e509fca49127c94d849f66e23a3ec8447c260aa5498468409ff3d4b9c493a06274e3073e556b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x600010a000000000000000000000000, 0x487f9ef0210000000000000000000000) :=
  checkBlock 8 9 13 0x12b94aa4226128e8819ae52a71124e8892765a0a59bca51d81c2c52a0e4b529538a580836a9444c2c889529d12926a9d4089c95329468369cc9d2524eaa54b2d848359eca32564b652a706b4a93a2754a60c0454a62234a91469d529830b81aac5287329552608ab11647a945095223d4a7584860a54a5808a52a51d0a999a3442d529092152983030da444a125e95a066f2ad2a4182ec0ca946c254f0514a3e63a262671313e4c135cec52e62ab09ea0a838f98ececd611a419058ececf73353828e6b55cf49ca8c3e5025291a1833d9d93da3a9c5193d28df29aa749691a4e9092a54b250a35489ca7451a0aa998c76170f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x6000108080000000000000000000000, 0x487f9ef2210000000000000000000000) :=
  checkBlock 8 9 15 0x11a6d25d53052420fb2b84a3620684ced1b96a842352a40c734884151384a351b54aac6088daa4c110e87a26294c182c255610342435c3d42a308712939a260faa4a95532d84929474a3256061cc1533740d43969828787aad1220616c8292b3784a844791246d42b510510f3744e128daad270b14a1531d82852a24930ea96a0a10b94a3b2d4154aa904b9ad4ac15590909baad4a7ca248ea0a7ca4d6b011098288d8c13e61f131f30506984a06935082fc2d0940c2149146cb4216c140e130508dc2444b04d60fb1b11a52cb6170f5184ad423e91a0fa469cd03529b420c87509024590922cf952b048da0607396a2509236f946ad556c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x6000108002000000000000000000000, 0x487f9ef2290000000000000000000000) :=
  checkBlock 10 9 17 0x7ca948d0714b9f2071a4ad4f92741b6aa48c254a10952a44529f288a75826b1214a93a212a560cc413d2ccc54a2852a25a45a130728c8285091238a064925e5aa54892d12d5291aa3548818a14152a12f054b54b0902ea94d62948d1b48950a454e12783c843d92a98943091fe898529f34b2a6364e61223a98a950781afc235121128d84a0611a36a3b1328703529f249d2144e0f2d4eca425f2d9c89d2d696091448894e8f9445834b0817ca229bce4be5486093c3e6726087c93d394e97ca916a6084e9dca184ece66289278a54143dc7552870b58e851a265a738784888724cdaa50ba9d045a062644d224dd0f2fd132f93755426ef996c3d0f3910e24a894a65a11352a6260d1d2925337829310f94d5132d879cc4687b8298253451a349d3062220a732fc82c4c368b28752aa61222494c24a92d4254be4389351cc40e621d132d548224e32d5a896ca4a94e8285319ba0b2509ba1cda39ca612a514ac181c2c25c935283695293224b510b88a3a439227c84990e54afd4a9d2c84b4bb1d12d52c2441e3a16a4ea1c1b65a4e9dc955298303a1882cb42132f1231b5f9292443690992912a91227cb065aa51f2828a54165a8ead47c84a51d81a432f0f9a5c6d7e20e7ca0484912549f2a596a74d60a6cbe5b1d30483852cb653090718294a0e2a51225a9530583834cd58321096d363a6088ecdc2fcb54a4b47904e6c72f49e5aa37cc6cfb01085cd51a4082228d9897c518a39bbe43292996a953a2242757f1109a902bf4ebe425a693e516a560889c451d5a8305426907f9692d4497ea5549072947c911939072965a7108890e8d29446be53a54a8c3e5112a6361f33d9389ccd50596b061e1520fea952c6cc141d0f4142953a41452a8d395496b1d8184a69f1b085c6d4a1264e6b685c6df213d51c9e522175911aa32fe233720e10e9d948224e29d2a444e6ac152cb48394a888446731b27b277cc3c24cf27c9425a9521244391a7144496aa54a0da14f3d4b516a525aa160c1612c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x6000108000000000000000000000000, 0x487f9ef2292000000000000000000000) :=
  checkBlock 9 9 15 0xda4a90aa705cc154e8d0878783f93b2d304b980860c14988d72d53a5c8494b4251b8098a25a46a14468734bc2421f2d4bb054ebf0a12460a8790b213055c90b12d4f54e0a797cb602972120db054b54e25b093e58aa1608f914b2392e8789743e66a725e1ac8787a130b12d9791d90a13015aa2c25e5a23b0144d0b20221d3d44e166f1f2970f940636849019090942d0f375a88b11a8eaa4b51515496a2d4314e65aaa65b03071489724b86f2528d5490b5ac260a25a39a449d2d4274d625a4e976170310325c94a165a908855ac6c4e8fe4895d30889cece611a2854385c951b818c514e489ac8192f1b1222e93b21e070b38811b2ecee163998b5d09639a5cf7095fa4c25285aa5266086b1ed1d42c48b058a21f0b468a909791cd61ce0b014b81293497ca94965a82a143e65a82a4444e3646e421ed1b2363dc0481c2e129314b43cba24c234ba6b8d96344e169d0e64e881c251a14b8da072d23a4765aa9304414da4e91b0948b157ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x140200010c000000000000000000000000, 0x4c7f9ef0200000000000000000000000) :=
  checkBlock 9 9 16 0x46975fe5195a871f4495262cb295088d2b65a4f41c4ff9ea34ad889cc46895c44e6549ec4a95217e499cd1a3e8889a430a34a93dcc4568569cd2750be44387321d4249c349433503ba2cd3112fc349422e84b4e72b43d2788a1c9597eff46b043fcee509264f6223fc8724cf61f6620ad50a1c937cac48885687128f114a51aab398858369cc85a8cab46c0cb198846962932b439a85f210b3995648a349506125298a5a7346a8582b70fb25ac193885afd261bcfb2fd4612d9ec9c3f9270323aa95587724c2847745911216a155984609428891151845cb456a855649c9c4a91e49a3aa9238257031ace2548bf3da4c0e25ba348795849a232b40cf649ca97da8c8888e99cad5085890ead25e7cb064e8b12f43cee1dca1309260b222cd32d28493938a306da3a347f24e0624d1d54aae9e52413d92a36228e9420bf929dca1ae98426e6914ea144516498a1445572704aafd266088d24c7f3055624c7d23c4a5828d51c0c494ee4989540e3aa92e8870933d82b4d3378e90e1a5f223ca314647c0c8b09153a4e166f111308d240d6e25a8b0ce40c6996a8d8249a3410f34c2d4e234ad0d32d60926a108ea44f91ec88a068d518fe538469f3250f69149afc1832d10ea93b84a90e7b0c243cd28d8885bcad0b0d61d656958188742cb725a46b04968fe43ab5423e4a949aace6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x1402000108000000000000000000000000, 0x4c7f9ef4200000000000000000000000) :=
  checkBlock 9 10 17 0x2ac1ce4a988f64baa4b90ab36a549991a11f3725c46a6250aac92afcda172610a35f9244dd524ad7e0ffadd5d0355975258ea945285ba8439a0654ab40959cc77819bc4ac9139a851ea56188b14a3daa4ad0b7988954c491529830306d122a55b98221d5aa15580daa160a2c872fc40ca956847a346f52b0c1525d468a511a489cc92aa65a29531246060daad50aacfe4fc21e7f373e4398754a96a1428d7caac0ba610ba5192287091519cd5624428c8e1ec21d13a484b246775d2e98421c911fcba51c0d7e1292ecec1b48d9283da3c6b2e9bc898e64aaad5209eafe065c952509744ace654a3d6aa549c2c9892e60896a5d312d4c122281ab4a139922133549ec3da52858286166f60a5497a6623df225582ad6182e95b1d2ae9785fcee0625cab93d34618c3358bf2350325681a1e97a5cf62566d559c4256a139a1e0e2399ac1cd26469ed7e24c458ff3d9cc45ad52f3315a6085f87b24c95aaeaa479b4e21579dc753390ca4245265087b2ac8b30cba23c952acb51dc5a9569309123d86558ae9b52d60a84e6256ab0293212e9be5e99b0d3b2fe070b52a9c3c9522a4a1439722e5022856e12eb94987d0b93c8da6191ce22848f30e4a103a69ed3105592f2b9fa633d09e9b454cc5865c8b94bca6220c35ba4e24d52152b7989b40c3469566d81881bfc438349b6531124d527b087b29115ca5d2a284fb05ba348b25c4b89745cecee06738894c95528d2fd260614692f3d8883e986672dd424703ba2d0328c3d946388da9346822cc2675080f64b30a4d032a57f4f528a12227b11a0fe8b50a942854a7c84752936a84fb2707b3e9430325d5a126a924af940c2dcfb2850e9712e49a956ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x402000108000000000000000000000000, 0x104c7f9ef0200000000000000000000000) :=
  checkBlock 10 10 17 0x7b0a97fc1c2ac33aa5fe5ca3422c9d9168d5ca5a142bf4881326f2ec742768f1aece8d54a944688d2b5fe5c8692348c9721851a8ea2c4b91a609ed4a2b4529fe98a0e8d18210a5d25a7352a843d982836189d848d168d7f986284ad48a9410a8b5292e60cac4288d294d649d1e4747fa35430794a9c2acf61327b292156379ce7f074889330424e0e60add722fc468a71d56a29d427da2c5a8a906942ad4de2d57e9306146860934a996cc42e8ab2b4c227eab398b95a893126732d5531d5285ba14185425490a4cd4f0725a3a8989d51a2567529d5ac10ee0fe7342834a2ca5a9d1a0d32d5582e92d4291a60a9d42a561c2c1fe7d1331d5488f5683e8609a55aa52650a48cb707f5494e5aa94a287f56854922ab52b0e5a132b92d40faff49d2d97a161749912d2eaa63aa549c045c84c926b94695a1f41fec321cf68d5484aaa4ad0a93e899215294683c917334055aff14756a020be29cf64992e8d14611e539e49745a02ad42ae45f94246827e77a69ed112149354a964615323083c64fa8ebfc29a7d8c87d47526a55aac4528a98e986116a5152c39d91d0a590982c35090b2e450aac4ed82428c14b5564580e72d3dcee16a51312965a608a12aca893b968ad609be520d73b26a52a1435a86664c49692d305433314a7c9833b85b0d4e0a4ca50b2320e2471d4391161846a8c8e9ed4aa910e23b4945956b5588b52a46093b1325a95211a79304a943aacb7968b524ec12a5431308b42e5a28d822856e910d61a50b4592d44496a22ab5492d2527ca2c54aad82a562c3c3d87faa4b93391d9683a8f6968499e461cb52b31050956872b586c123a2145095673908ab608c323aab3f96a06737956a92d49497e5aa3a98cb526a58581527b90982ff42cb9246988ad609feab12a4cc4b52a90cc4f607b12b50a630b37a5582c3067246425a8286926924230e16991869eca65a26496a5c48932ab0ab4892a21542c360a954e0ce8d2b41ee6679123262ff13348662c31f51a1b4514ce8d2fd4aa90559e64652ad5621ecb723a11aab6096aff0e243e1697898a664a08f3ea3a6f2ac1ad2624c6b5190b5f83ba547f0ee3fa65572d548990912fc8d98a8c42cf60d3313fd1aab60a958b03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x200010c000000000000000000000000, 0x44c7f9ef0200000000000000000000000) :=
  checkBlock 10 12 23 0x4b49391c7451860c9c4b63aa95587b0feab5fa9407b54d24b54463aff12d13254a74c113a1fd52bf52c0c3ee6a17e9344489b054a222ab2fc28562b5016e7d4ccd50a475431301867a8d8889dca421d134591151cd582a587be43d8969428707724cf25a9cc6944a0e02fc4ce63e92734cb4349fea16089ecdcfb13a26f031132fe6a3ecb4ff60a36521bd2d3fc3995223672293374b67e890569a66e9785d0f28d5fc1e3a23a838969b45d2b49fc74d227a9544cea10f4ad2a711747b28cff06d96c4cbf4c50705f9682fcb5464b6265fb051a732565195a1cd2711d859940ea8d9ea4a2365b2b4489ecac4e9530b3d9fe2fc46a8e622268d2b427f2b9ba1f3d022ca195a167349d1a54cb4ff60a1e222b493a349ca4a60851a267356a844684ea8e6e9311a858fb24b0b49d0f117c89141c6092a8e9f20d6878989540d26a125a7c9824a836a5489304f90959ccff8883590e734492d98888c3df2216732228760a367a3ec13c88a527346cb626ab081cb51d3ecd21338ea847d7c8a124c2850e48ce425ac15086b42d5673129928ab96c0d1aa35b85fa548924c3b8bf2d526234930eead8ea067d4944e4ee4dd2606d2d6728d8895a0892d6233743e4a054c4454c3e7e891269295a88be63a875890b444538ee88a2c96895c9458c744aa270f12a89a4f2d45a845493d818a124c4ae233d4bd0e49449a233d10b889531d4a84ae171112585c0c3693a46a4d460e70b49c85c0c60cbc24c8d3995245c4c17ca12264e0d66d44cc1398608f67724d528703d3984b369529511a4992b0873b9270b44ce622d4793842e4a6d1f55249c496566b2570b12b92a4e06a3968969dc9687c912469cca788cf4a144e1eab088cad2747493cb41dd5a650913b9621ce228d25a58a6aa14583987754cb48d256548cb115188d22c9527a8e8a915245a8c95969dc12b46cf43da16469832d474e654c44474aa4aa26a155bec0fe732a6222354e28e89a56398954948954cb4475524493a46c4424a8ea5a8d3585f85c0d461cca90c14690f1f65a77096cf51d3989d475531108d60a844a93d1472d47512474274ee399c47f0d6a3222c146c0d5624a5d27492a443e47b9292d489cc284b19286b25a7148846bfd3b0349afd4b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x2000108040000000000000000000000, 0x44c7f9ef4200000000000000000000000) :=
  checkBlock 8 10 16 0x1ad7e4ba4c4ba2260825e5b212fc2e8738886940d560b28d08d35c7488cb4bf49cf54aa7137225261531d03688d438d3119692d21e7dc756e8904f4d289274a788b05561126928433a6e4dc6f47a4c23cb949aa41cc5091e879692f9b84b142875f8359cc3e8d68755c0d4b0b17e12f5543cd64794208e4b97e935284394b1140c8c92725d4a9314281889232a549cccab054a24a5499570b8eac44bd4a4241f70950c7562162215271b2229797e26e732c4bf92c24b944e16f91099e827b0b84a9606888f9049be636a5093cbd0309968ab4448d92325cad13a103095696f0755c0c0ab3ec24912e60e7c845c243aa9cb92a484a5b03528a9152a5338449f28701d657374b46b48e4e1b55281a951e425212c490a444b9f2875ba4e3b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x2000108000000000000000000000000, 0x44c7f9ef4240000000000000000000000) :=
  checkBlock 10 10 17 0x21ea7053c461e9d1114e94944552156a925c4c8a8aa5572f0aad45522f9f2bf968545524ec644bcb754cb4274ca27a9d8c8a886b549232f17cb796aac17cab24d3a5489d9689d2a42a69a88cb4d6bf8182e8caa908daa49d0a9a4c8d565fa4c4f55613b555fc0c25c5db087f29d3240d3a2644cd445592eb754cb643011264e84ba361e157270819757f3b8c9110879f65d3bc9d030d23b88cd94f651926970f6bf58887a5d193ec29a6b8192ebf2322561e121399ed7ea70a6bed0f2fcee2fd2612647c9c9750a06b199853849175266d206175269d0e65547d28d564acab508489ec125aecad62a19dcdc29eaa50c3c3b942fb1f25087b9d8a3559522aca924c819174d4e840e5eab2fc4bd215597f0753cb65256c23e769bc9428e6e9ed343ba4a4ed374fe230f27619434a3622146c33991128cc354bec4b4fb40c1cd1e4596e956184466e87a4a6158a843b86150a060653a912773d8775b9112dc308693992224d52819752a1ce7a222489524ed0c235132b12d446870f0892765a1cd422865688bee4225a7740c9d07d39a4d46ab15651812ebe37975261225597495a8e0607740cbaab28d52bf8588cd35251529384b9532196beca694d13a5496e779694925aa90939dc7d8ca5aa34994d4652581aac554fb3b897499550932e95546525519ae06bf80c2423e02156750c381a9c88ac44452d559622c50b87d0c2ae9a7c8ab4e9113e44ba954e5914a2c6322c4a742e1e8f10e7c87c9753a13736a94ff20687b0d62a18487b103558ca50a941ed5621d03529fc81a5a859869d12e50e0e618ab0ab41e1f210154f6734b8a1cb50355a554aa71863e852984975088106150a06a525d078c85292f3b2849fa0f118789506146942a525df6b110f4b53a588c3156a7092cdd0f938a54bac612f91239591b15223e43034444ae071906d244a35296f2d4b896c2496c0c8489d2965a29523819f55614d3fc85117dc063aad (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x2000108000000000000000000000000, 0x8228240200000000000000000000000) :=
  (branch 103 (branch 106 (branch 97 (branch 89 block0 block1) (branch 89 (branch 82 block2 block3) (branch 81 block4 (branch 73 block5 block6)))) (branch 108 (branch 114 block7 (branch 118 block8 (branch 122 block9 (branch 126 block10 (branch 130 block11 block12))))) (branch 114 (branch 97 block13 (branch 89 (branch 82 block14 block15) (branch 81 block16 (branch 73 block17 (branch 69 block18 block19))))) (branch 115 (branch 98 block20 (branch 122 block21 (branch 130 block22 (branch 134 block23 block24)))) (branch 116 (branch 132 block25 block26) (branch 118 (branch 97 block27 (branch 92 block28 block29)) (branch 126 block30 (branch 132 (branch 98 block31 block32) block33)))))))) (branch 101 (branch 106 (branch 118 block34 (branch 128 block35 (branch 133 block36 (branch 88 block37 block38)))) (branch 108 (branch 118 block39 (branch 114 block40 (branch 122 block41 (branch 126 block42 (branch 130 block43 block44))))) (branch 118 (branch 114 block45 (branch 120 block46 (branch 126 block47 (branch 129 block48 block49)))) (branch 128 block50 (branch 133 (branch 114 block51 (branch 112 block52 block53)) (branch 88 (branch 112 block54 block55) (branch 83 block56 (branch 78 block57 block58)))))))) (branch 106 (branch 100 (branch 118 block59 (branch 128 block60 (branch 133 (branch 97 block61 block62) (branch 88 block63 block64)))) (branch 107 (branch 120 block65 (branch 126 block66 (branch 129 block67 (branch 132 block68 (branch 141 block69 block70))))) (branch 98 (branch 120 block71 (branch 126 block72 (branch 132 (branch 129 block73 (branch 122 block74 block75)) (branch 129 block76 (branch 135 block77 block78))))) (branch 118 (branch 122 block79 (branch 97 block80 (branch 127 block81 block82))) (branch 128 (branch 129 block83 (branch 115 block84 (branch 122 block85 block86))) (branch 133 (branch 97 block87 (branch 112 block88 (branch 122 block89 (branch 82 (branch 132 block90 block91) (branch 132 block92 block93))))) (branch 88 (branch 148 block94 (branch 153 block95 (branch 158 block96 (branch 112 block97 block98)))) (branch 83 (branch 148 block99 (branch 153 block100 block101)) (branch 78 block102 block103))))))))) (branch 100 (branch 118 (branch 122 block104 (branch 129 block105 (branch 73 block106 (branch 66 block107 block108)))) (branch 128 block109 (branch 133 (branch 114 (branch 89 block110 block111) (branch 107 block112 block113)) (branch 88 (branch 114 (branch 148 block114 (branch 153 block115 block116)) block117) (branch 83 (branch 148 block118 (branch 153 block119 block120)) block121))))) (branch 107 (branch 108 (branch 98 block122 (branch 118 (branch 85 block123 block124) (branch 122 block125 (branch 126 block126 (branch 130 block127 block128))))) (branch 120 (branch 98 block129 block130) (branch 126 (branch 118 block131 (branch 98 block132 block133)) (branch 129 (branch 97 block134 (branch 88 block135 block136)) (branch 132 (branch 122 block137 (branch 98 block138 block139)) (branch 141 (branch 122 block140 (branch 136 block141 (branch 80 block142 (branch 150 block143 block144)))) (branch 118 block145 block146))))))) (branch 108 (branch 98 (branch 82 (branch 85 block147 block148) (branch 91 block149 (branch 85 block150 block151))) (branch 114 (branch 97 block152 (branch 89 block153 (branch 85 (branch 82 block154 block155) (branch 91 block156 (branch 88 block157 block158))))) (branch 118 (branch 97 block159 (branch 92 block160 (branch 122 block161 (branch 127 block162 block163)))) (branch 122 (branch 85 block164 (branch 125 block165 (branch 130 block166 (branch 135 block167 block168)))) (branch 126 (branch 97 block169 (branch 92 block170 (branch 127 block171 block172))) (branch 130 (branch 82 (branch 89 block173 (branch 125 block174 (branch 131 block175 block176))) (branch 74 block177 block178)) (branch 86 (branch 142 (branch 82 block179 block180) block181) (branch 120 block182 (branch 124 block183 block184))))))))) (branch 112 (branch 114 (branch 98 (branch 89 block185 (branch 131 block186 block187)) (branch 118 block188 (branch 133 block189 (branch 88 block190 block191)))) (branch 126 (branch 118 block192 (branch 128 block193 block194)) (branch 98 (branch 132 (branch 129 block195 (branch 147 block196 block197)) (branch 129 block198 block199)) (branch 118 (branch 135 block200 block201) (branch 122 (branch 135 block202 (branch 129 block203 block204)) (branch 90 (branch 142 block205 block206) block207)))))) (branch 114 (branch 98 (branch 122 block208 (branch 127 block209 (branch 132 block210 block211))) (branch 118 (branch 136 block212 (branch 73 block213 (branch 66 block214 block215))) (branch 133 (branch 89 block216 (branch 96 block217 (branch 131 block218 (branch 82 (branch 119 block219 block220) block221)))) (branch 88 (branch 148 block222 (branch 153 block223 (branch 158 (branch 91 block224 block225) (branch 97 block226 block227)))) (branch 83 (branch 148 block228 block229) (branch 78 block230 block231)))))) (branch 115 (branch 98 block232 (branch 88 (branch 122 block233 block234) (branch 128 (branch 120 block235 block236) (branch 133 (branch 122 block237 (branch 130 block238 block239)) block240)))) (branch 116 (branch 98 (branch 132 block241 block242) (branch 118 block243 (branch 88 (branch 132 block244 block245) block246))) (branch 118 (branch 97 (branch 129 block247 (branch 122 block248 (branch 136 block249 (branch 66 block250 block251)))) (branch 92 (branch 120 block252 (branch 126 block253 block254)) (branch 122 (branch 135 block255 (branch 129 block256 block257)) (branch 127 (branch 129 block258 (branch 73 block259 block260)) (branch 82 (branch 142 block261 (branch 147 block262 (branch 152 block263 block264))) (branch 72 block265 block266)))))) (branch 126 (branch 98 block267 block268) (branch 122 (branch 88 block269 (branch 97 block270 (branch 91 block271 (branch 85 block272 block273)))) (branch 130 (branch 132 (branch 98 block274 block275) block276) (branch 98 block277 (branch 90 block278 block279))))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = false) (h99 : c 99 = true)
    (h121 : c 121 = true) : Goal 208 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 208, (0x2000108000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 99 ∨ i.val = 104 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h99
    · exact h104
    · exact h121
  · intro x hx h
    have bits : ∀ i : Fin 208, (0x8228240200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117
    · exact h123

end OMA.APcase121

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcase121

def c (i : ℕ) : Bool := (0x801a080188064001402000908810006400340082010600800 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = false ∧
    c 99 = true ∧ c 121 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 207 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 207 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 207) (d : Fin 104),
      0 < d.val → a.val + 2*d.val < 207 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 207) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 207 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightcase121

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcase121.forced c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
