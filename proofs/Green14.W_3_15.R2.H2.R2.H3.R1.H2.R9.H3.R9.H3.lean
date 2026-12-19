import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9
import Mathlib

/-! # A sharp bound with red positions 96, 107, 116

We need only positions 0 through 201. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 202-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APred116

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 202 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 202 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 202 c → Valid 202 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 202)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 202 ≤ 218 := by decide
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
    have hvm : ValidM 202 c g j
        (Nat.land (unpack height code s).red (tiles g (low 202)),
         Nat.land (unpack height code s).blue (tiles g (low 202))) :=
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
private theorem block0 : Impossible (0x300831400000000000000000000000, 0x55069140000000000000000000000000) :=
  checkBlock 7 8 13 0x2959e4761e47566f7021d3626e2f254ec0c1fe4640d0e22d3e4d50f22687a2d260fea1032ca4fe4bd0f49d168b89d0779493a42a2c6f52a6c46d424e841a762e2751b45a7d9f05044acd420cf9289339a8491ad536127448ca52a2681a2d3e4149184163a8b10542a959e9b23a18e0a4750548e4a9f8d887061206879187749882bbd3f25042a349b8ea0a8b11248d0e79ad53b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x8100831400000000000000000000000, 0x55269140000000000000000000000000) :=
  checkBlock 7 7 13 0x39ccc1f4619491d0fe7d1bce6930d2378499f4859d4953991e972663bd2e4648525d2610142b3c33dde9710b3c90a4ba4cfaa527408549a5e3ab308f11e9785885a743facc8187d2349d79a5e1ab511f8193329e97c66168084a63221735509543fe0275255ba13b0b079ad6173d1294096a4ec661a101368ff35080a24e243e332f3fc10f4993b452a8934a819d1e6311e9352c2e3aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x200100831400000000000000000000000, 0x5d269140000000000000000000000000) :=
  checkBlock 8 7 13 0x1299a836e1f295aa6c4588b8284a66ae190a7c2842d5b6972964a09f94c5c4f937052d5130b0fa329360faa112eb527d1236e5a9282d5de4fc8c92c5d0b8d846a5ca586c040532ca154a468f62466716c1a4b6610b68b0db3d8d21a4b645ad50e099a1c52c2ca725026e530f6da2c7791a4d8953d88385846cb5053bde60f70f6dad52e20c368829b507171128b4fa748588bc050b8d88b7f90b3853a246710ce1ed2e5093f0b0a590b84a6075509cc6d11f368e28b25c274da99a043d836a7c8fbcd164bc9e321219bc7c9f27e73242810ff948f31e6733fce21d5c32d070c64ea4ab745aa1e43cb50ce45c7ce20673d95c9d1ce17054484fc04808734489f252ff528871ed3a4107d85837c7c9f0fa42e4a86bfe420df1f0b6ff5a80fa6792c2d178795c918409bde685ccd36a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x100831400000000000000000000000, 0x25d269140000000000000000000000000) :=
  checkBlock 9 11 16 0x7504ead51e142b32742146930a7c27e529b3f81f54b3d46415735a967ae70834ea7c4cc86294a639b3d2f2512e4d93e246b527d174e81f5373322e9f67c340cf8cc96260c29704d9852ecf0d24753e4e9667f11f17092b3c8f3991d3fa9c14e4d9fc973494ab585c142d51e5999e16b4346450d3610536d4e328eb3c16dba4752573c2d4e0e69b077c2e469f2cc1cd3a4dad4224961124b3989fa6c9f224c2a73f87344c9b03e986a28ca9cb30a789c7c11d529bcc639b3d16ff11a20a891de8f5083fd6a6f33d3609b42d6a7d2742d4752d8de8921d4e09f42c8c29d12b313e2254e5996b431b626cb327dfe1428d27e46ef14e5aa4a142db82c2cfe2342349b96a0a9287305a9cd365994a6fa1bfd2736d162d44b65e9296a21b3311b2507d2493ab527e46ef13310a14a859e9372529cb59181b7513488552c94b582c2d2f0108d0f65ac8db613a85085338b53fa6c3facc509665a8b53f8b514d3a9785852b6c598a54352949894c8c48ddf0b14a4b8a549a26db4e84e9a49493aa50ee13a97508934db6d0d67c944dd2648c97a4d9e59c5c1fc77a3cb3858254f612e7b1fd3647c8d134ead485a4e9e93626e1aa7828236468f08970a324da9c508b54781fe4a5ac8d3653c2c1fe4622c15d169b42d4ecf7f8216b54dccd1312550acc0f6a723c933f892a851a0f68f778295b7331de3f87f6d9fe67c8c94a4d374b20a4b50594a4a2741f4f6b525ea586c9c3fd1223c2869b92bfd4a598136532cc953a85034a864a5a85aa34a58686f07b5a87f53c8d134785396a29cb586c8d131429312392b9c9294adb4ea5e030f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x104831020000000000000000000000, 0x55069140400000000000000000000000) :=
  checkBlock 8 7 14 0x618c386bcc28506489250926f26648b0d2e10aa11430f12a25636c3092a8636ff3ccff0b04ba061e758eb79a4c9a885987033fcea40c39c14ff085c0ce642dfe755092aa70a7519261fc85c6c53c3ceb4a84ac55e61fc46522a71b643a8c256730f7f8ff0269d54e912348d91a1960a7fa1a950654891738a169f81ac41cd0a4a5354351a538759cc1166d5090a22e6d46c6e7a05266b15869fe8d214ef0111d43526058cd522509541227320616465fe752554ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x104831000000000000000000000000, 0x55069140420000000000000000000000) :=
  checkBlock 9 8 17 0x21edb08d8ac0c498ff046c6dfedb27c13f4db6c9f466467fc0d3b2510e44d3e26db611f82b6e0673843cfe70b6c9f43420a896d84fa26071f7f8328ea890ea9d08ab9cff20a3a8d80a2c044cd52b1511586a430189811b011fe9673b6dfe4b505082c7e364fc553321b0181b0cf701871742ce6892450d9a88f837c2e329ca260a3fc85c3c20b190733ea6d3b0d10b3a82a9d442cdb054851211785a672511936947054ec0d0222b0110f7f9ce79c5c23ef33fd3b0d1014567e8fa1e1c31f79882b85ff034587f1fe40882c2ce14553b034f84562f05216f73fc27d3a7fc0c81885c0cf73ce4e1870351cdc415158b91581870c0c1ce16f790843e2f1d40c81c543190f7b9e7219b87b0f390a3b0b0f3909fc40d02e18f96422b17829fe43c9f3fe0621f053fc21e364e9030398885c0d0f20b291e71586a6d2aa71ee10f0e64063703449be2e10594a2c116913f94f0d79822d22f303ccde8b828a320b1b20a8b8a38dc560689094a6d122367f5083fa2cf611744c6d0d46c05b60a3117034a50132a247f4fabc7f8859270587849937057582455ef31158091782c3c3ccca8abdc45c4dc3c9d829e6195ee818687d0ff37a6c4388dc14ff3fb0c43dfe43d153ae0b171223dcff3b843cfa7749885c6d8653887c14ff4dc352a272eb22f014350b3fd3e20a6d24445e1e37885c9505409fe1bd0f3fc87c352a9b11f43821a718fc8c3bbfd86a30ea1cc92a32814891b0e7053fc15632814493610f86a6d154aa9c46d224d90579abc0ee912169d9290545426d23258b84aa0a6d53a7e061471b26a4351a3a93b15092a74e6464224fe4651ec3518a387bfc1370d99bcc43e1a4e9fe11f41903250ff33b0d461453e091319bc489f44dc5cf357c0db6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x400100831040000000000000000000000, 0x5506d140400000000000000000000000) :=
  checkBlock 8 7 16 0x2242967a4552a5d040d4e8923cde58834d628acc52a262791b640d4e952ecb4225660db8f86d91981c7dfe39a242250eb15191e57887bbc3fd0eb142d4a22c45c3cd321607344c2e36879feb30ff3a92a232ff8fa1703539b442d361173d26d4e07153ca4938dab14a90f06d45a9c09a773889cc0cdab152c341b50e1b4f643c699d68742e2e21c518953dc3c878939b51621d2ad386896c7d0b09b8784dca5fe771fe21d3623ef369a2c1124dcc4f658a560623c25e06f33fc47e061b5d64aa1dde1130b077348f67f10f3fa8cef04aa24f63487b52a6db69d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x4000100831040000000000000000000000, 0x45506d140400000000000000000000000) :=
  checkBlock 9 8 15 0xb391a350b22a818712352ea52bca315e4d92e08b4d91a4b88d4ac55e67f84dc2cc30823ea36027f1fe8192e18481a46520914aa6de61a640cff13d799fe8b4d9a50e1293b8da5503bcfd3669077b6cee91468244ee7b1fe77b6c1f5b648ca46d9ff1707d819de48a1c2351609b3ea5e0669bcd4a9d0f3458b307d69a16f39e822d4a6d1c459a463210ef33fc0f723252ff8189d05537b4d1579a5536a71a61471726e1e0fb297f92a09b57b6c21c3f23536d379848d0b4d82330b4198cdb57c6c9180c6676dc8cd34d95f0f7789108fc96161b7297fa1e2464a9feef438404faef43c87b6c0ca910c2289f65243bfcee9b11f09d4d91aff43a8c059929f52aa7049506ef318879841f68e26e168d0a398cee43d36916d8831069129c41a6de6af81ac49094108d59cf4c695a321941ed22b39484892177a3caf9d8b316653c2c28cb395851a348781c65fe12aa72bc9707f29d2242d2a2549746acde6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x100831040000000000000000000000, 0x445506d140400000000000000000000000) :=
  checkBlock 9 8 17 0x1e608b94a6c94b4d4e21e9b3bd3a4d4588a724652234b14ec5c12329539621b48b2453af38cc0c779b614e6d0a74896329036a1d4610e459b54e4dc7e0687845a6c8184dc0d0e9d08fa6e06a790bfc8d85194ed3739e613a77025e3f293ebce0639cf31e6618f32368730c87a35129b2bc799ce9d778731fe43dce1ff3146a8caf11b3fcdaa759c0452858a6ca5254fa4b8a525c9b2551a1ce8f25d3a047936639e9f425d2a8d08f3aa761e22c9088ba6d2a29d660eb0b7795c5893adb13a46891a54b385c3dfe2348d9298b84a4fa9b7fa16a71224a8af29c8584e4ae5119461948a54a5fe9b3e839c2c246527707307324a6caa9546ac434d2a23e95438a70954dc7e2e1dc951371f7f88d1fe184b194a6db609b6da5e169d81826e53170698a77f9f49d9088da9c3aa748d8ba2c14a4d9e890cf41d61673a5c43893a065958a6cfa46820cb2a5234754ebbc28ceeb380c940a579a7421ce74ec5e0225c9592b79bdd2a237012362331b468244ca5d79bdd666d846846cd4d38b85992a6f859cc16277529220ee91968a313652abc95059a255e7346ca46da2e5888726a89057c2d2e51acc8b0589126f98a551b1b087a6cee47d0e26c45b4c958b87b8588d23e957990b12987a3e9b6da760715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x4000100831000400000000000000000000, 0x5506d140440000000000000000000000) :=
  checkBlock 9 9 19 0x44c2bd1e4ac2c4bd4e4ebccff0d38b84da8dff0f0af46858a3d2a11a773e94e61bdc116a779889822eb141a7c951e61680c1422d3a11eaf5899eef8d84783ec8d3677a7451ac4a723245da73987808358a3cfa53d04c37b93c30d4653841a751622c4f616a769845b3d1f4a4b1878459469f117a49339ea8b0f486021ec45d068b0fa8bb4c22f1b5788ba7da661ac4cf7783ba4caf126c329def2708d4784ac2cf37b8979dd0f36c9f4984cd2577a0245c6c24e661de77254faf767887c14f31e69553833cee19e774594e691e625eef45879a6cef42cb21decf08b69bccd27d4ea5c0779ec5e1e0afa5c5c9988b87a6db630dee25caf45c29d2e45ca769a54db095498690cae134c20cbe8d4e94e08346c659e8b79c5425e167f88d61845cd4ef42e02146770db418f69b27c384ee4847f9e67707fa1f213292edb4d9f40a0b861e4fb6e521dc7d7f93f09146c7d151df333fde68b4e87791a770ef339469b099a6e16137257f9bc07fd764a5b43d367d01251a674d922c358836a1c8b097038ca4ce7d21c3cc6f42c9f948fa794a83ca7cff45a6d4f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x100831000400000000000000000000, 0x405506d140440000000000000000000000) :=
  checkBlock 9 9 17 0x44d0b13eeb025cfa8f95bdc0decf404a74590b2531712951b6e1e42deeff04f5b71b079a6d161a422e1e8ba6db69d808c37b812ab13bca48085786f30e526546c87a55628d0ee6d8709dc47d0f6da6e2e09f6dca421e9b6d90e4fc5d1653a76071510a085384ef67cf443dfe5922a952e81c44f6368358a7ca324c4988f7595e698195069f8d8b1819bc42a4e0939278b98d1eeb3fc093c5d1e639ec6d9e49a2c22cea2c606c311622c45c3cd38b88cbfe06a73684a516cf24cc308aa2d9e61962950855884551669214b20a9b3d1f3d1d623c85b3c43906b18da7cda46c36ac4ff4ac5c23d262148dc5c87a368b67b6e3a1dc42e0643ceb778932170346db6590754990a21d36194519d63bc9f3296409ec2e4ed346d3e679266d41c5c1d6ef348cf40cda464d323675a0640c69c5cdb8a99436c874d8439b69b808348ee9b67c94b28b10f1b51643c6d81a9d3b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x100831000040000000000000000000, 0x5506d140440400000000000000000000) :=
  checkBlock 9 8 17 0x44c34dcf1711773a7c39cfe46b6c27db60db4da3325918e11b68d1063ba7e2f033dc7b88f439c2137036d99e087206470308d20536ff9284f88e9dda7012562e11569c5d1d0816dc0c13e6b2065280bfccf45c3426d02136ff818834f84dc0d0f6d8699371d23f0310d69a7c4da1edb3081fe759a5129f21e7fc3421dfe70c0c23e1e43dc243a06206814db6d1646c26e071f1024649b75b3c19f5523d3610f44b3dc221da6691d66990f116a123d264a9031d2060ef157088fc4da69f8bc14137036d82529b4649f34e4627e17039286dc045186d90f3f4dc0e2e20c871033bc5443e8224c3cda681a6d0f4a9f43be3607d77b4d2a879278ac5c40dde1df1769842d3f0395887b6c51bfc40805b229f503297fa166dc0c919238790645da61ec8781bbd372586834cd30d3bc41937030879dc819c90d8e9843ad1e21ecf4d84364f0f13eeb49820681a39dc8f5186d10e69a8c9309f85885a7da677a0c40a6ca620410e49b4cef3b9366921e10f3ba4c9b408eb4fc74c31782ac421c758088fbce0640c40c93a24cf909ec754a87f117709a70342d3e42c1b53e43946d34545184d40c3c5352d0892049b0b3684d89b1ee168b9fe5787826e3e20440a6dfe7095d470382813ed342e270513e23a70a060b3d043954b246c70c0e0b192543cd033d8d2246ff40d0508bc94e6950e606194c0e4a2452a7d40a6e1aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x100831000000000000000000000000, 0x5506d140440440000000000000000000) :=
  checkBlock 8 8 16 0x26a777ba0618630e2a7b9fc935983de3a489bc8da06c31ee0c393bbcf7489941266d37831a1ef73bc39a4c873e848c0c0e71d43bdd86775894e33c51870ccd0b12299a1e15d462d891494a361ca6068a91722c22e3f0323e2432f1fc9194a2ad379a9c19dde23ed3799410e30f34c40cb67310f779fe7f3ea3a09cc2cff92c0c819e6d30c35393e1f5de32c9c0c6431fc8a7748ac53620627e2a09f44c750d67917170057819c53e49a263e4c46dc762ac30eb448a310e8b11da2b0e2a0898da06879bc3f8971fe3681b0e16b30ee4761e09b34e5b310699b6367589b87c762e47423e1621b0b3fc6c0db31439370361ac425b1b49cda26f1b45442e3628dff0f8b87fa8d0f0e67f9b6064542067322ca32bcb422e1e51c749688795c87c76520c6591c487c75630d4da9e0a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x100819400000000000000000000000, 0x55069160000000000000000000000000) :=
  checkBlock 9 8 16 0x4692587a0a8f83db851723244c7c384b68cc3d4e0f6a711942b851757846a33252541ee3e8c89553c14085809c48d2dc5c45d0a53b853e16aff02256a637f870abd26a70d229cf61067b778a72d53e04ac94851254292b354fd562f0147c25480ad5120c29f43c92a0aaf498ef0893dad53a21eff21e2255e930555784b52520bbe467b09539a7d4f294dc0c40d2645846a2e1a232778972740c68357a2e0b1b05ac66060899dad44aa4c2be3670a2e1b335385aa5ca725e930af909ec8b2460f73d82814e7b9ec164e01fcf6755395e5acb5df1b80821a8ca03354493aa7101464b64bd4e232899f4a75788d2549d86a4deef320621426b178fc7448c9b92857cd48bc9653033cc26d5e26d2750c152612b1d0509368d92c0cef3cc4d8fe77c153a0c31d1358ec1dee10e1127b91a6c07f82bcd169184964e82cbc1f64a4ac7526a104be3a79a1526af0655090a4a91d126854d88549424c9d93a27054584ea0c9b5aa7e02eb14243440d6a833fc954d92744c4d4953ea2f0710787c0c24e7d3f88b8290581c7c2153620a8126a45e4a21512829371f819e6af4990523a20ceb829e67f9fc40e4a8d0ca1d70541cee34a6c0f7279491a0d27f459c24842364aff3ac47e1f050449ee53034dad53a0754ba0721135499c43992e25a829a6367588bc84953ae3a7f03483f994fa45c866a0fe930fa65929231170f45e0a9b01fc713e9125342843cd265049c7c8e24e1e854dabe02db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x104819000000000000000000000000, 0x55069160400000000000000000000000) :=
  checkBlock 9 9 18 0x22e87819fec31ec8b1178180858e98cde8f06743c0d8645c551222c3fe069b0ff415034db6d3a7bab445c2333b1159d9bdc213e08383a6d1b154062e93818829ec20717449ee9f11a2771783a0281a0a1197ba031d4150a9375822f1542a4c8b91726e2a49446c5d0510545cc245c9aa6cbf46c5527030934d93e063a1a4c4161e8ba6d0a11b8b93e7f50c05b6af08ecee269188d1d5fe0eaff02355f352a857c55c3036d80bf91c7ceb031361b70f40e0a4f8c2103408f69b235fe9d9281c29d6dc3c6dc0446894b84a1235b636e0211b1f11aa18dbfd162361b65b05b9d93b6d9dca18ac1c3fd2a9a9b627c21e3f230954fb862b0312a13e950954f91f15838384e69506da35139aa320ea9582c7e069320640cca9386dc7c8f3fcea082a6b1f3fcaa75509362063a9c49b4ac0586a302be1e21495246137438ba347b09570b0e07153ad2612e8eccc8b1058b9169b0937588b116c33b936a110361916958088d0eb5090a932b4a37bacc082c7cf7197f87fc6c25c833a926a1255661c23dcf63abfc254de3dacc9f04fa267622a898c8890a3449d41ecaa9570a4c3bcf60794ac3d260e63ca553e7fa6e0612a8908994892a0a8c9fe3e50bfc26d3e12b1f7788c96c9b8b847cea91254ad8284dc9505465fe1d447e6a8aa244cd128a9469570c0d86a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x400100819040000000000000000000000, 0x5506d160400000000000000000000000) :=
  checkBlock 8 7 17 0x4b5e69727c13f072c89f48a540b2f34b936115221b6f341d2a5d0b34b834c1d0a13f074aab40f6854d93e11b86c7c46ceb4d869b0e632d4a84abcc214da12af393c6c1ed364fb4cfe3ac0426e1e21da62267726c958a822a9f2cb4cef26ce113675887699c277244569a65a04fa0cfe255c222b234db6c20d3ed38f8385b67b09570845e32832b5a69f048a54f69b81a740838a9fcef9e82ea455e46c9ea4497255664d82448b3ac5c8c95a9f3cda60d69120c7f857ca5e66f0798d87920d369f10d465e615c832bd367b81a9c4a82ca1a4d1b495275060952753e8312d2bc9a4ea3dd64b50d1033683bd0f033b87183a5586214369dc298989b53a12f989b52a9f04b4ea41c6d224aa9da6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x4000100819040000000000000000000000, 0x45506d160400000000000000000000000) :=
  checkBlock 8 8 15 0x22477a6c3d8d356936a70d35393ab104db0db627434d12a779c54112a779bdc34d6212ef34d60294a2a09799a9c939a6b11174d6720894ba35e71534cb4162c377a268389b2ccf77f8b113b61c5426d3aff6d9dc22e9f6989f09b44c1cef07b44bfcf761858b0d23136ff6dc7c167018b89ea248d0fef70f611b1b41ac44188dcd4f62c52245a9de6af0504af0f23e9d4d9665388f87d4ea6cb3404b1438ef077a1d2ab1618ad039a4536a72c5014f87b0f6a7046a5d1223562c304aca53a53a6dfe26c4d9f446830ca5369d09498d5e4a9062553eb16d84a92e539bc48abc3e87d4b8a74e9231914ed30c39984ce771946d62ef04a566957b92e106af25d624ea35e703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x100819040000000000000000000000, 0x445506d160400000000000000000000000) :=
  checkBlock 9 9 15 0x1dec334c9b04dc1db6699e61fedb077a2dfef34b894a7cef05d94a6e069d04bacc9b7f879bbce109194b4c9b1ee06a720609b3db0dfe3fc4bbcc0f69b709fe79c0d3a23eff00f729799bea62453f035389f13edb34cc304fa0db70306d81bcc29de661bfd631909798847b4c4dbac8192e87135388874d92a58b0cfa07f4a92e77936b303ea6cef90b0dfe09d4b92a25d0a57d140fec31ed2e5395e4a9f5e70113627c9b8f843cfa184f646a6c9f9484da7c8c937175387d2529f077a2e874ab0c4a52e8f95edb5884d9f42352e40d86b10956d825653034da75fe1ff2d11607f7fb0d2e1fe514a830d0f2345d367d1176984fb4c9b81a760325034d370f9181fd671704d91e892c62ec304695b353a9c24b6521ccc309d70a6a94a0cad4f84fd0d36db8388d0ad42c8c3da5611e9f29e768f84ecfe12cf69f2cd5a10a9f29c2633b4fc7dc2d3015a7791a1d2a23483a540952dd0cfead4fb0dee07b4bb0c9b0275229b34cf70f0851cc871eda64da7c2d89f618a1cec598ad29c834fc6da643c41a9cc3275371710f4b95e25d5a41c46c3c4aa7caf58821e529b27d3adb04aa7caf29dee9681853e8329c256529b4eb86064044d52e09d4495a69a9dee690910c33fab4b14a81fcd258987074ba1412ba3a5c831660f73b53d3cdf03023566f73f92d4492d0de912b48b53abde715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x100819004000000000000000000000, 0x5506d160440000000000000000000000) :=
  checkBlock 9 9 17 0xa306f4aa74c308bb6cd32cd1f30d0a11ec34aac444d3a53a3e26c23636b147d0a10a9b2351f4abfc29d465983fd0a28c272a39d90b139aa3489c65861ec9f04aa8c9f89b0da6f712f15ea325428db6798d31a6b1234699367fa484aaccd337c5c0d65f379a616d3e5982f93e470752f8634f96c1ade6d3518214be6f0ee47a8c952cd624db0e0e17ef304aa35122be5fa5d62db0895182556651a251a0d289275a64dc5c33822e9546c7d4659816cd31736d3e08d51c7d62c3073698734d8c3798f31368108bb0e6a16da68930843d126311f44b0c919ed46a781840c3fabc81a74953dbcc0fe5b4f90379b4c10ea19787b0779da8ca78f816d12a7234fe1cc29c952da367f4f93b1420d69f25450a8e76142a30a12aa1e6a8d04fd2cbe0fe9f0eea39d942d38e8254e68d11ab329c69a8c7f79b0def150874e8c318669bbe3e0d351a2428cee9d7b8186b1479367d051c1e3e7b9033de2677840cb72d05b619a679a267d53a2440d4613729057c0cf6895381e6a73d90e892068d7b9566a06146a8c8f0879989f21e3e81a74618db28cd34ea0646ac4ca22e5502acd4d361c4c15469799eea70aa0d25f449627ba34a28db3ccee818db45cf334a762a093a9cf64391b031dc252f70f689818eec3061bbe3e1169d454f72c458912c33bd14162c33b869a9c9a81eca31f69b0dee7fc752b0d0ee12af326cef0ef7993ed34e8d30fe4d84dc0c45b4e3e9d1034f84098d4624e95598398730e695428fe9f28da6b18b84b64f310214d7071fcef4783ce5a7f34d2ab16181fea31b34c40881699363fc543bd864d86193e951d5a61a69d0795193669a5c5198677a3cd32d22669834e361ee4e8aa55871f040bcd164dabc26cf60d29d26d024ac0d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x100819000040000000000000000000, 0x5506d160444000000000000000000000) :=
  checkBlock 9 8 18 0x22e11b1779a4c9b026e4626db70f2fe068391979a3a07b27c8d91c0e4a028536873493f01102418937093624da7070269a5c21144da048346c0e2e0f369c0516a30db81a0e08d34e4703929e6206f3106a3046a3d261227f41b6c27e3649d2ad38bac40694fb4dee8980d25b4fb4ca381828dc269cec1fd0645a843dc0de6a707722a931a41b643c0cf38aa34469fe43c94c21a71f0ca6924e2e12717136ff3841ec8d2fbcd1606b79b4c12aef0954dbfc28d2ae18184ac0de67b041c0cf769a7d4e1b67f036cdebf48a3a8d3bc8b9178aa4a40cfa0938e9bc839f52ad358c3436d03499362069309181c6447dfe43d03438f69b09f89b4c23c9b098b85b669c7469a7e2a13ed340d198fc5c4f834a1c2028787b6d3627c8fc5c933cda670a2d4628c20607191fcef11d2ca1a3bd034ab4c0933fa0c8f7588f5184fc6c46d3eeb06f498b643a55a7175882331b7fa8c1ecfe0df1b509def313627c27cf380936699688b8fb4c8c8816981bc9f8c95d063bc3bd061550319384f612a7b4dc0d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x100819000000000000000000000000, 0x5506d160444040000000000000000000) :=
  checkBlock 9 10 16 0x4d9a67b3848d6191f0be1172fc7d2d468384b66b4fb0c8b44841e3a70c5c1b64e469a607370c1d1e11570c1c15cda894fb0d263cc44840491799c26b61c0c4061e1168911a718a9ee041e533b709be06935980bec33dc7c252e13788795cf7031a6709273d8e645a4c1c2ff3bc70a7e0607b19e470349a6d4e1039a839a4e0e7d2360eec37b8db939fc5989d926f7618733ea3429de6079ce5230361bbc8f83bb0de61dc3ba4ca741cfa45cf312e774880f6c33bbdc9ca528bc1e3ad35891f096b4d867527c0d38ec548b8b81c606770738aa3c384d683a7d869311661861bcc13698964818ea4e2a30c126c396a6e02b31a677a063ac25a8e9bd0a22b2b49a06b308540cde0e637cad26d38b898c0c4b8949b52603da4e3f0338c9c799fc48bbc2066b3b91d8aa021e72b08537c1d034b81b6066f47c7f49b4d86b10519ec818181e5a70f49a9e0a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x4000100a11040000000000000000000000, 0x55069168000000000000000000000000) :=
  checkBlock 9 8 16 0x27443843a6c895396661c5c22c2764230a9cc377853cbe2af34144e8895391b2753e59c2c11aad20d3ef72522661841b67b2f438914fbbd4e252f35892344e028a81124ea1ddea708983c54b134cb42de524384f936b17783dc3c11a43b0d364fbbe028a895a663fcb42669b58bbc4d90f3e87d9dc062e24eef096a752329087d165a93c060a7b9dc1ade607b3eac47f1072251aa329d2a08cc151752a0c954f813a9b799864fc84f708d3e984146890fa9d79885c1c4d89d3d96e46962f34a93f3922e18745106a51469579c54b60d6f313a93a6c6183da760a8585065a236729d14626d1a96c55e68b13a08b29936a7106b177a167ba7cd24a5150b726e0e77c5cf704ab0d1709d349865a3bc24562b709b58b0e4f053bc7c52829ca2872de1e2953e0c358a6c58a7ca78f8969a4a58a81ed3ab72cc2529d3d84b51b0f3bd0e9b0b143a9c9f8081dd6e5529426d4ab110f9193e5ba9c4e91b24ab109196a753e13a9f122b15b81dd36b161c7e0a0a741916b709d4156e598890db1f2454e6f012273a7a9ca2254835893a80a7e162541ad2aef202089276a646c7d169d9bc3bd0e52822cde892c536c310e0de8fa2d3ab708d98e760b7419b45ba2e3e22c9a9630177a9de703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x400100a11040000000000000000000000, 0x4055069168000000000000000000000000) :=
  checkBlock 8 7 13 0x20eb30a58c8a1a465a4dc0c1629f368255632322641d1359ca65a4b4ad0919695a9f819cc0de8fa254e29c1fd365194f2d20ead4a8254db3514a294da2152a4dac5010e64a42527348cb4ad81a9d3e04fc4e2a94a032d1124550b53c0d671b13e027e632d91c05de8f043ac4439dd3621c459471f10e775b92d1d689ab43687775a168fa553e15a9f1154f8fe77048a55621629527e2b2d045c4e5b1f8b823f2f24ef32c8774a9bc8701b65e871a65a04d96bce3ea71161019d96c34a2e5a11f0175a7dde1641232e9dcf616562952947984c55a893690e10b9295d164aa9c4588b538ee1626d05f10f438da77af9ed2ab7047e9a6d8ca4a24a8306993a2c875382ccc55a0f66d164914aa7e069d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x100a11040000000000000000000000, 0x4455069168000000000000000000000000) :=
  checkBlock 9 10 16 0x4396e9d4ac1c26e2e106f308b5b85bc65e691a763e2244484d975275382ec653a91119488418185069f36923194eb86530313e77859c1e364ea5248c0a389d2e4277a3c1de0690a744e92b2973839a5412b1b2429d3ec0c4ea3613b0353986ef79c0413622c9b8ba751b0e21c438a54614d96e0ca9b29c32a7c2c4ee45c48adc9f32a553b2916e4654e5993e25447d16a708b538f641a7d3b0b81891cb40e747bbc955384ac6c81c5d367d11e3e839ac48f1fd2a8d09b0e777a067527cb20779173b73a16759092a9d80c94948e74e84eb9c39d3b178088dc047b851bdd014e83d986f756d150708da362e0b173ca41cf1b4496221d3b17839ef311365393ae14a814e8b9b9174eb9c0ba833288547a3e15a10f233b9073b12170c7d3af74f885b9ce10254fe8d8bc6c8d91b8b94573c04f75986103da567e116a74f9cc2350e0e6895996e23531385365394a26252974ad2353f290399bd3653844a54a759856a9d3f1b22e405e60ca874a883c5d233b89553845cee89116438893da556e15a8b0653d8ee9513b3081fa36658b91985a0c8d4fa760715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x400100a11004000000000000000000000, 0x55069168040000000000000000000000) :=
  checkBlock 8 7 14 0x87a4c26e3e8abcd1d20640d66529270b0feef14642c2972d8fa1675a753e03ba6d3b3129421e6f4ec5413e6d24e770b1362760651a2b1f4a8a5045a753f1f77c5c23e168a889a1b0b4f9de23a58c5c226611cdde9f1de699689f2168b45c8b89b7791608b3096d3e9d0d28ba063e0514da39c9d3f3543c1021031d294db614e64e11626d033b87c3526089399044ec3c81058a528108b4f8de9d9893113a39a2440a4cd2529b606a70859fc892c494839c9e169325b174a822d1b2ba2424d2a23ea7256368a81275747c9c7f95c2d174f88b13e06951c7c8f899261fd4e89049c7e4e96a561a29c5894f1f1161125b538d32d7781133520ca50d14e42e1a1128b29c93949b606c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x100a11004000000000000000000000, 0x455069168040000000000000000000000) :=
  checkBlock 9 8 17 0x2144852e13aa38b858839c852794a4d869514245d62b30c312985a1e4ea4e422430b12185b0d3e59bdc498285865f1cea745873a5c9330d2a13a970509fe16b306f4d8509367f5984b6529b4ac5c2f849c8423d26a31471b4ab0e0e24c8f9269f14649828c51ca5033b1299ac2d3ec32cdee27c27d4b29216252938b834a04e753c3d1b81c545892a8a826cfaf345c969840c34fbde3a859df3908b0a545845a958695799ef158f8b326a5262af30a54f8a71869f8588aa9de6f70449024792ea79a94a0b152bcd178f9eeef3482553651c5c28d62c316211f96d14e14abcd1304aa7d8612aa379bdc7991726696bcc9f4ea5207f8b9e69b25d627bbbcee0bf2722f15294164de22aa30e1909cd86950959984aa049da7d4e07735d2c4f8c33b61823d4e0e6a74a8ed2b0e625f294ed869f85bdc29dee11722e5ea73988b4b84091652d2445a5428d0245a9e2af349887c7d151159da1e14b2936a9c187270294da4aa9cb39d9174f378c309352ca63e22a9314e49a953f0b0954e96214a8b4b89b6188fc8406937a25299a8b1529b54ef328230c30d2a9f43d2648449c3d4e27c4aa4ca512aa72763e29c47e53211b448526a585b86070d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x100a11000400000000000000000000, 0x55069168044000000000000000000000) :=
  checkBlock 9 10 16 0xc385a3c41d2624295c2cc34fbdc45d3a14f0f818c3047b0e0f1d23607f8dc5c58b0e0e7ba068d4a84e86561bdd3f1513653a3e2361b5272b4a84ecad1725223ea78d824a6910a9393a3e560839793d8d92b3b8bc2c8589ec6e2e11f0b45bad3e214045a0d3e9d30e4f1f77846562196526d08b9b53e22d360878796445845c9e326d53a76070509d2c5de048a7e730585895a7dee10653bce2a14ec3079539169f0955181bd169d255360c38dc2c58a5461bdc9b4f8f311941a7c34a2c95061bbcf334a6d4e4f186117519fca7136194d220d3a53a2de67b93f1507d27dde20e494a804b3ebcd3a8b27cd2978f845bcd073dc7ba7c53848a7d2b8590b8392b7bc9c30d3e06f46a6c8b987073dd2b15053bcd16974988b079a2d3a7d16295045c65069f07d4a83bde68b4e83ea549f58a6c42c83a549f26d2624562c31153c90e10e6d0fa8322c45c9e322752330cb10e24aca5154da9e070d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x100a11000040000000000000000000, 0x55069168044400000000000000000000) :=
  checkBlock 9 9 16 0x5b5bc1cf737a54075739e70145822dce919e70141d6e39c47d3ef70f78e87522495739e70153c847383cd46830fe0859fe565b5b83fb9d469583a1e16e8d032a848322546e70a77396e1bd629507e9f80c5c1174fca56e45c4a8b18badc918b7859cea787c0c4964622b0f8b84550f178382565b1723e45c9da2f1f8a92a49a2de67b85162a27cca8311792877c8c495de51a0f171018abccee40a6c22e9122e25c9f3b839965271d37845cde59244fa95588550e196845a2e7727e0281c5421e7722e028f2164b5e640d0b929f4a28fa8e88125a8f9bc9312345e66859f60e4cc1f4913b87d58cb51f24c58c55e61c3410f38fa167d08f9f5e670a2e06955b88bbbc1de9b8088122c9b1024fa262a692168b917779ee70811726cbd0315255e71f09f9185bc3e2a7984dbcc872dd0b27d2b0353c3411f899de1a4a8879134f90f3b3cc3488787a4e89c3516045c04d33b22a9347c2971f89a7e2e1230343448e0621f0177a6c40e628789b48a540df0b204eb1d71d085378ee954f83fa1c4acb51f40c21b25404ee49c774aa4d37175882461a7724c8ea5503087a3a85a54b63b90f13b87a267724e1a03ba44f69581a2c818ee21a7f04f96e3e4985b589dc40c963b9bc8e91d8fa02476168b4ac5d6e22a871152da7c4e6170d24eef22a09f34c05298682465e87036986769f21e919a5df2d14b96826cde951e634a2e8106944880c6e169f8694b13e8b26c4fc9d0f77c7c9d81bea71f13b2d91f45a7c94a630b3688706f8594c85ade1e13e890de1ce164f885c7cf3459372748c0d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x100a11000000000000000000000000, 0x55069168044440000000000000000000) :=
  checkBlock 8 9 17 0x8e848b0e061c31523a9323a2247f24de68b3dc7b85bc063e9681178ac7c9af33f84693e45d031f1dd1211595c1d26c3519011161c28b44c0d6647c7707740d220973bbdc8bc1e3a6f08f9bc3bbcd223f8e61fc799ce0213983a071f40440d22815b9f447c8fa2a399dc6d79a164984988724e0e3b9b47f3e825cf6f726d078e83cd6e4bc7c3992e770ef79a170348b0d620bf030da9322c24e6681073778799e47349821e9321c9f91d2447e92f381a6d4e23ab321eb10eb8e86f11d42a069f11d42848ac65ab328e3642d1f86c5c1ec3d9dc935184361703215668b081a4e1a478fe1fc49e1a8bc0449e1a8d93f1f11547a4d4640c4552d95a067308fa465a2163a81c6c968ee4991b8e81b4f71f0a216e6d96ca5230d58b0c2169311b61a17033687310f86a4d034da9e0a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x400300811040000000000000000000000, 0x55069368000000000000000000000000) :=
  checkBlock 8 7 13 0x119087c0c44af52a9b27c06f43cf6951b49f8183da5444e5e2564d3da249f5eadc5685ea54254779ce8a8da6cad15e8f4484a84dc3d6e1df192b53f030831ed36459074faf53b0b0774a84fabc21d2a4f9372d5993a4b448d3e4da3c09f96c8cee9d2bdde236a512d94a369507398830ca53689127778799bc1dc8797cfc3790eef4d887cbc9f136ef5ba757b01013194a25466d276064d89d04e8db033dadc854a8850e66d2069d040d3b314a65695083246b71c65a8f26d3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x80400300811000000000000000000000000, 0x55069368040000000000000000000000) :=
  checkBlock 9 8 15 0x5e926b327c83abc40d262141fce6a124c2851249af503598ad2941851218d5a9357cdc06d529ba56a4d3e07349a7c4aadd4212689ab55e8f0a55e841d3d9d9254f57a831cd3e08552a0d5e22c4a823a8536cf5425789527cdd5e9fc27c955697a8959c6c0fea55ea0624c14a838daf5034f91323a17aa1938e69312798a33035ba742b6721fc25a7f56a8cef12ab79b89f0ad83acc26d2a20e954fcb46eabe3609f81cc427cfe4dcb53a09d1fc20d3a9393a7c2b502a309f9390ab305ba753f2d08377902af9e823d0a6f12a23c9d4fa4c568474de9542926b31665b93f0313eaf85ac4458a38d827d4a854790b1b64ac753d2153a07349a8cb10955187f4993609593a6a6326c0c2734fbbd1ead1624f89f06d498d28da8e4e2b4b14d834a7dde28f1d2c56e9d9688da8424e6ead57829ab44592639cdc24a9f39c6c0fea19389320c77a4aa54d841bbc39c6d3e42d311471cd271d5ba757acf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x400300811000000000000000000000000, 0x80055069368040000000000000000000000) :=
  checkBlock 9 8 17 0x81a94dd103529024aaf4114955092626252994812dd7a2fc4fe469b09b5e9024aadc30a7e069d1b68e89d92681accb76e92a142db2dc27d4a2fc9b5bc0d3a13ea12cc236834f95e59cf48d87f23a61948778fea52dd3a9b5ec2c4754a96848ce6b70858da1e77a16db2553a11d50adcb321f290429fd3e57842cfd371b08ea856e418348caa1295369d5ec041bc2151f1d52850adc2154a143271429b51b6c9527d3a2dcaf27c1956e41926a110a10e611bd3a399230c240ce4206730f9490f057c3d0a631cc9cc8e369b5eb3c8e8af1cdba08157a24952857a5289f12628536db1135bbbc21edb4d887cad6ebd0b79b8ef26c2b93eb792c0d3a0dd2f4db93cf4ef20624c37a556652893040a2526bd57881a757f37126206ef4e8b36ec64252b3369ba93826d5f2946c49a7c1fe8a1664f91e4e57cd57a2b45fcdc9d0ad6e94a4ec66062fc4d9c424e9f5689f5fb74956d89ca849c93781c650f77d3c4989ba4e6515edb1424aa4d7a3a89f10f4d97edb3bc2fd6e4d93e26d4b034ec961613e5baf48e827d7a4acd64f0b10a2867f15f0b6d93f2bc1bea69f5ec6c5095e13a9baf64e215273be1e01cd3e574d9433d4b4af1293f85e95f2985b6e374f04dc752a42c8590adb4e8af2cc87ca436d425290b1b0db42d365ba757b2580850a8c4f836a7d4249836a855ea50a13f81be4e87a6c7f6d96e2ddde9d09d27d1250d014d857cdd2f041bcd365bc9e16095404de9b27e36878a110b41a7caf2dc5290f13f1b204c6399069b92af59e8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x304811000000000000000000000000, 0x455069368000000000000000000000000) :=
  checkBlock 8 8 16 0xb19a816e9599c85e626ab128423a9b589f5b6025536b7284af94a4c0e6b790a7411f394a9298c95eb18bc1c15e1e68b51c7e6e2fc5f8f351c7cb14ec0c1a55a5e83bd6e7d0855696e1124ec9de68ba285993f3b16e5993ebd24d039a877d1413eefa2a2e1d49359a150313e1b69b27cb34982fcc68181cd63217a8513521643178e9372744f822e769d5b827d0a46922509fd66ef92c2c5e88ec2d6609d5897a9f13eaf3785eabcfaf7103588930734daf56e0938fa36db40d5e17e57c0c0de9b5b88da6d5ebd0a14d824c9b4491a6140c4d9428557b6c1d542429261424a9743a88d4d97e4a9ccdeb39984aadc2744fa4c4faf56e5084a95c7359c2c42d6e5782353aa381857c6d7a10b1b59bcc1d44da748d284955197a07d9495c2f512469948f57b6d1701 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x300811000000000000000000000000, 0x45506d368000000000000000000000000) :=
  checkBlock 9 8 16 0x58c6cc62fdb62529313b9cac4106854fa762e09331a7dee2bc1168742b6c9504793b4b6dc96022fc466a68d84f89357d4c59c6e168fc5c59bdc8b56c748b8798f34d96f0327cef4e84a60edb08fc5d3a244890da7d94c0d6204ac3d3729081a1d36ef11b98a7c046a2d37298f91b59bce0209b8f91f2540b30b8c8ca42d2a9f09594a16b722e8591f43e529b81a7413e8577894a6c9f818578a527e76ef1d49d10f4d84aa6d3b0385c064ab51179484cd1794a4e0641dee679130949fcb74d840a4ca5579f441a2652a2e160854ea530702dcaf3eca52612ab74ec0ccf9685aa54a5022d12206895b9953642d3e1668b1f52a5282955e4fc2d6b2905ba55422155e05ba54fb2946c2556e9d9989508557b6c9d0b32be3612ab74ebcd1613f1b27424e9b3ebcd6b2d8089d12a9f2bc2549f3facc4e8274c2834fcf4308429849f8d94a1f4619488304f9ce5252d2c408e68d96f236781ce66b72d442a953a9b026e168103899c734dca5264ac8ba1610ea52844ceb261206529b4ec0c42d6e5995e40c81c3ca1206057a4e973385d7652216b321691a7c53dde09e95d0b0f85a529b8d885a0c28616b70619492946e462d4b7296169b4ec064a15f1b13f2910a9d11b20446d667f85852ca52644c932dd3b1704ec1c7d49814b29499f55e599350935799f0b99bdc13f4dc6c9d42859a6ca12252a10a07337a252a49acc42abca12941bd6e52a766611bb4cf48595d8da4628523254a52153a9b92c063abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x8100813000000000000000000000000, 0x55269368000000000000000000000000) :=
  checkBlock 9 9 16 0x852169309da4c85912857091b1c31342e6a9f0874289508742a05264a48750acc142573fe42a5020cfe519951a1074aa36069082cc59c6d3f3d1664aa356a08ecee8a7f4a50b0934a80cb3b2965323129308ff1b4683fcdc1fd27298590b4ee429f0a79189ba4c25546f346840a4c2065239a369f85c0c12a739189385824ca13dc8c49c2e6e7983fc8c2354212a7f49a074b081498e63fc2e5217c7f10e3fa7e36b356c5426af342e0607b3bd244d42251af346d46589df1f2161fe8d519663ec0cbe0ef1d206931267f2440894696cbe1125b4f8fea329e7628c9f09fa583fa8c49e3a953be767707f3bcda2325151c7c28d2a44885a249f0ce8d3485b3ec0c538a4a73359da2624f3b1cd2a4ed130b34aa064fa2b2985a4d5a1229f095519dc1fd3e5187b4b9137f93512e77465e71f093ced3e3b841e769f85a4c83847e6a95519624b8ad539270352820e173b1357987b3b9de4fc7c4f82ccf7290fb191294bc2dfe112a312e518b12251a85a542550e1c52eb379c0d6b0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x8100811020000000000000000000000, 0x5526936a000000000000000000000000) :=
  checkBlock 8 9 15 0xff4a4e121f0d057a4c25e170f08d24c872aa863a43e1abd04352ebd214c610aa10a18ea1a3aa5dfe1430b0752aa1e43e3a8143526dd093284163034087350cd43be46799fe25d260ff318f673509d4956e90f40caf01df352995616970ff3a81a4e655438f649a8406d779ccea8910f8ea0286a557aa70a74481fca2654a842a7c978ca0227c81c8c56c2c4f89f02da7e968d42cad81891112ad07b7987185a355f2910e12342d1a9f81846a7c2365270c2c1468d2bbcd5f1b8a9fe4a411a4892652af1294a9122252ebd0f68590b5ebfc4acbe4adfe2244ad1b51a349757895a029525c895ebce1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x8100811000000000000000000000000, 0x5526936a020000000000000000000000) :=
  checkBlock 9 9 17 0x44a9c25d4e0a79d9855b354544ee1a0e1909cc6756a5412ea52761a2c5ba25439ab42b61aa553a7c26b0d11214b29226324a443cf6ad41c20e5f8c91e6307b2f8974091f2b8e82f93717e6a5512ea5869f55e09f39c8c1d4e64b95e52c648793e9e91e0da738cb742553e57843ca6554094a12a3f09539a7d1f1d0530619aab4aa1cc8eab52a0e2af25c7952c354ebd21648457a06328083e8ad5394aaf27e5209f94c2e2a48c8ac2c47d4e5893e8aa0442d7e9d6e88a84fa0d4a4e95a4a9bc14d7e7d1219d8734f8bd57a9e1b03049ab415ead40c0d4e2b44548cab4af5f815e7b42ce73511f8c848c6e2a812028aa554f036e82955e4b9f4b502b66a692bd0209d254aa529bcff12eaf16a6181a9c21609d37c0d4b335f84b87d52ccd5e5a844abc225ba8ca054e8309bab4b12743b8468ef035292a6f998207374ce6aad2c4274eea5254fa294631033dc641ccda2055a52839a252b0b53a4e1a02d4c27d4babc3191f81a1611273206328092f15f0311240c6449e37016e85a94a97112950af8da5f0b0af4b9131986a9c2155e1bcaf5388ca16a76e825e16a70755395f194093a09799ab411330cd499a94fa44abc464f697881abd2f85a9e1a935ebcc8c88d11a32bccff08c9dcaa9d19e7f88ccdde6ad8691323e5793af33fc2b62a02bcf735799b4ff6ec0c8192647d033d870a4cf31233ce42869fe3f9ed5a9553923070bccf6950ad2762615b3b8188d275c29f04aa36060a79aa1c89094ced068d02028946c0caa95798ee4fc356aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x200104811000040000000000000000000, 0x5d269368000000000000000000000000) :=
  checkBlock 8 7 15 0x9540a2a49ccc7b42c8787fccc99c3cc23fc86a54fab101b5070b49885b84214b71710b98882c7dc28b56a7c22e8b39e3206f8aa4c971ce8b85830a348a8359cd1a8280aa5b40c951585a4c0eb25858868da48a0c9746b6c1b715308fa9b58afc2a89cc55c2023e6b5fa7cdb46847d7e8d7f9368294e4a4141febf3a815cbe8379a34439029b0ff3a873835b9c93878be4fcee2ae145a8c40885c14e7778671df213d88ab9c9f3fc1fe7573a0b0b1337f882c7de67388cb9d0585bbc464ea47e0a4650d8a88ac65cee14591505537a548b12140bbc1166943cfd363cc255c2e7026e66577f8489ac8b73a0408b73c56324da1c102f38f84dc8c70b9e1e7f9ed46a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x280104811000000000000000000000000, 0x5d269368000040000000000000000000) :=
  checkBlock 7 8 13 0x12d3ac6430d4656c140216872b2fd2eb392c2c2465a23e96a261a1160a640a44eb0b4649b08185a324daf64a08b9bc65253860aa7021f334d94e7d86877a5c51a349da6c25d8651c7c5988caccbf4b91a4f9370b92848acc8d816d466d8ca9c26319518ef61c7e0ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x4200104811000000000000000000000000, 0xdd269368000040000000000000000000) :=
  checkBlock 8 7 14 0x14642c45a8e6627d1f61a347d12a12591a3480a54e1519362f424a978584fcece18aa341e53695599151013e936404136db99c55e670a350557a4c20a654582fe77230469557ef33841952270a2c708255c291c553e1e65f48d058fb0d4622a267136dcd41171f9a81dd1b338abcd0557a242aa0a1f5220f71506f43cfb014a830e165f22c4da767d2f4119499b617054543bde640586498938590f4d88593f2728d2205d4d99c43caa519369370a5512a70af0899a9b4d219414946c5616829bc9c8449029b4aa9c9c80de9b2ec551a079bbcee18cde9b3283ba6c10e639d9bd1f272ef4ab0d220bf9989b6d9233b42c4b6461264dccc9185c94f301c66a6d2458643c21f2d28a44734da54fab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x200104811000000000000000000000000, 0x40dd269368000040000000000000000000) :=
  checkBlock 9 9 15 0x27dc2ad11982a46a3070cd60a90a2417f214155b0b1258784dc65de20b191194b9ec8292170a2e3e08b36a24779d49108973c8422cea2f6324dc9415a751168936891928499d6630585a9c39d0b146759a81370b48a66531ec26d1a9723ea3928496bb190ad24d4e8bcc60ab108aa556611613ec34aa8caf8081228b4fabc454aa1d46313ec348a8d1210559a5436d229f0c261a8d6215f214943189f70895b0c4391a8b738ad13ec36d92530ca791811a919aa2e2f1522a908bf919e68b84551ae70a74c687174591511736a4227d47356dc0424d5a4b94208ca4e6a6d538369d50559846a32b3778a70a1256022160a6d2c42554e58a453f0b3981ad7ea30758c9c2ad0a382a4289045c155a24a611264b9227559c2c878e112170a327b22e3e09f739b45e8918cc9492931369230585a9c0ea551f4919a86dc7c4b85fa4cb39984bafdb70b92828cf747049cc4db0b82ac4186ad49856a4c9758843e630b5390f26b19384c217e25d664fa4c4b8449549149ac51a415350539873573a0b311195392a5fa442258643d4ee151c55033717e24461a5c2fe2a929e566232db12a4666af30c39ac1425d5b0b17e4893b1358fb0d4715448c3098b0c7da8bcc90a2b1742e024649a898cd6324d60af306f186912bd368c8ad09f98ceb190c356a6d4715037a5537010918a9664a82552351829350ae8b0952d8814bb0e3e11973c842cc9b4889b5ec949577c2d4e24ea71171254dc2cb66f1e6bf105a197e10531c2cf3202c308961b6cb6972bc13944a9e0a6d20a29c79c7caf98a8c61853846bbd365f8bf59c2e4a9692a17eb31ec2563ec31e66198c4e52a92a6e0a0bf1bd029b10229cc64da8c2cc59b0e6a25c8bafd028d8aa45631b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x2600100811000000000000000000000000, 0x5d26d368000000000000000000000000) :=
  checkBlock 9 8 15 0x1869144c6d2b04fc6d121869158cd423ea730d1295ca422c61ac63622ca794a942567213e4592b398d8a722652b50a7948b305b4da9c4e58653ac5227084654f3904d9232530c48a9ebb29027d3683122a730ebab15286111f94a6d1904da0d4a48ac4895ac3427db60953aa2c9f24d86538ef09ca0527171c25290d4996621a934fb0c2258605b3498d264594aa736822d028bcdd298790d12e53853ce5de4d8895793e735aab40ca9f36939878989b50f8b8af25d6a10b312944c503174341030f9890d52a2d261cc2266a92c352901a53ea1224e6056cd512694c529409b44d81375334a63392632940c3c52838a6e5244830ce5292261a2529515e8939ad54ebd01b52a5fa2d6e4192e27298a2d4e0ef418ef5a922a70832b53e5f848afca12564a9315a2b57edb2685ba444c61e2c5232508b3692587a622844fc9d22a70898f85ea2c9736e1e22d3eb5948e11de3783daf61e22d6a9b09f9286d37afc21e57465163d88b4da9d4a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x600100811010000000000000000000000, 0x205d26d368000000000000000000000000) :=
  checkBlock 8 8 14 0x9d9c5372952c3416ebf25526065379dc814d82fd6e93048d4a59256a296a6e3e9d056a754659848acc9d2b6360832567e9d2b5371712286824cb6b33690d0b6914d89324e13b499b4918c8974dc354a13e730974dc3ca303a9cc81319de6d56a9c8681dd6e4d95c32c35220a79383bcfc3dbfd6e77a443bd0e1ed6e49c7cda29c0ee9194c349b5281b512a72949326c36a8d5ac305ba55865180ef2912d94add86952949f035a36570ff3a9cd1252a8cda09b4892a24e6996ce5190255372db0c7c07741936715292b29868a3106077949552a77a6d3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x40600100811000000000000000000000000, 0x205d26d368010000000000000000000000) :=
  checkBlock 7 7 13 0x2620ee48d465711209a8951a9d2212ab72864d6361124d1369539a9d6b2d16a36c449b657cc4a551851a9cb59486d95e698d814e8198a8cb58c84a9022be36a74dab41c2db12ab75187990ea3538b71c2955a836d12a323e9b34847d6e6d9e6a3020632709365720d46a70db2695a1225d4aad4f62d48b044d2e2e2556a5294ee108f92aa38b96a53add3e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x800600100811000000000000000000000000, 0x4205d26d368010000000000000000000000) :=
  checkBlock 9 8 18 0x3da8c0ca9f36af4ad0bd458bd2b50226296a2cdb26dff1705b85f06b368489ed6e4d95e5aa32b52ac31464d90d0ef2561a2dc8b5ea6c1b687ae8b716e6d96a1aa32bad4127619b52a5e843d5ebd22ead408bd294ad029652a34a8a356b0d2586a4c2452a1ec8b5a8618b7458f68926e5a16eb55e8f330c951462453624ef35acb43cd6abd8d8137293cad494a94951220b74499c8b28d3670824537292256a5e94a122a58c95e1a4a44d9172d0918684d916890116b73acb512a34a85ba8c0f25326e5a4b61a8b5a8795e95c255860f6b52b5460a53dc64b707b7796e57459b5fe146890714596e4c61e4daf470ab502a708b28cb54f8a74dd2226c8b16a489ec9f52827d6e4dd0e4a1bc37b6c45a4c3bd160f34aad5364997e1e67fc65275195cb716e16e8b5194e29491122b75a9ec29e362fc935b9de9f9485bc5c26d2a36a9cbd016e4fcfcca9113644a9ebb2913616f37459de0f651934ad53c6427cbf5b9de1b691d4c4c647291532ca953725a88a70db939ec8712329079a2d4e4dbbc136952244f9b6620ee8b01b4ee44a55165a9ec2d9169f48adc0ad45ad4b74f94f86b865a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x600100811000000000000000000000000, 0x84205d26d368010000000000000000000000) :=
  checkBlock 8 7 13 0x254bd09b5290f5ec94ad21a4c426e1aa5136ad4fb0c2953e51852c340655ba8e6f194885f9471912a43d262849551adc4988798432a44ae0ca30c3ca33d9029b928254892aa8c448a19552a9b12a1165ea2498922953d93eb75aa743789b10f56abd2626c26d6ebd2742f53630ad41d50d4a9233cc22d6e20536ff4ea8c4d85eabd263bde7532b8ef0555e95a610df2706f24eafa98c2b50b5868da154102557fc649b4e86d2bd5aa33d82553673056a2ce64e94a6d1363bd3a52a4422e321230d12abd4d95ab54f81de5b48cb41ed469b21aa5036cc4e67fab586a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x4200110811000040000000000000000000, 0x45d26d368000000000000000000000000) :=
  checkBlock 7 6 12 0x45a6c4d8ef45adc1e68b116b74493613628cce8127d4f1504dadca3998a30ba51a6d4e08b5b9366f0f6a70459366f5b94644c9b5399d120fa0ef229dd1651adc2dd3651a9d229513e0ef459953622cfa53845a9d22a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x4202100811000040000000000000000000, 0x45d27d368000000000000000000000000) :=
  checkBlock 8 7 14 0x106b514abf0f628d025297aa707b20e3e2957f0b1078f84056a6d36d120815194b335fa34216835a8f60f71952bbc242a52d5de06f29e671509753a544ce9aa081f52b419f825cf643a5652b50a6cce4294a949214a7d106a710e4050b4a4deb50529f50e5f915254de1de4a9bd6a5b0913e85e8ef1dcfb33528955399c17e833094ea39d89520c4ba9cbd2b43791a23eef34ad424301afa325387777a95169b1014588b116a78a8409bc5386d1751651a440813b96c6f4d9267d4a8439126d069539128b1f43e8ff246ef398779a52937a6d6ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x4200100811000040000000000000000000, 0x45f27d368000000000000000000000000) :=
  checkBlock 9 8 17 0x11b01133909f4102b751a9cb50a58785fa6db624c1ddde4aa6d6e077d354b218085aa3451adc2d4a79f97e9b8acec1028d16a53add462d4518771023b9a56e5291a162670eeb72944a94ea39dccc77c7d36ff42c1ec3bad436e1e0f69b7fa8c2243ba6d6a37adc136894a89b40a9caa0ef87a6c49916b729c136815b962951365b962b53e833a6c9328c7f9152556e8b17e146ff4d87b77a16077a6dfe7709b40a8c4d8ee8d5bc942324d95d02136a31370b5b93ea703b9ed364f96e46ad5220934f97e37a0ca71f420db69b06f5f94e9105f9dd1a3e9deb152846afc3eadc2fe4a4ac2c245025a93b4f853bfc9327e329382057e5329d6ea30ef5694a5b8328fa7b5a87b2ddfe1255fa44185625b9f50208933a9cb50a733a442287b489620b6b72c5027d4aa6c4961614a7d0ff4a9473303ec3d33588a551c941127d3da161f5621f54ab54db6c7f2916a43cf65284fa0c2952719053a8e76b736cef2522354a202a33bcc20b14aca42ca94fa0d24f28d4e1a41a51a529dc955aa6e4616a27dde1de652d4955b91a8b0a75b91aa316a12a672fc2c52a4b6833f99a3e1541ecb19292a7d948a73bd4a9b7fa1c24ea7043e523b09594c0536b52a885a245396a077ade6725112a77fa169b36cd210e194f69b20d4abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x4200100811010000000000000000000000, 0x45d26d368000040000000000000000000) :=
  checkBlock 9 8 17 0xca810654d9267d04fc2c53a6d031516e16c2361e37818c7a8d2d9c53629c2ca6ce61de8705b3ba0eb729cda033c2cdb2de669b06dc9c1fe79d748a774d9f4398732247d16d36a724e25e160fb3977837a5c91c9c779dd3614f23246ef42cff07b26cff3b96d6ec348a5428c29cdb2d3480773d8b66d1cd8653a54246f3779b63cc79b6d5e14f0b3fcf310b8d9e6951dc144ee235e68588ca46ef9d83bca5feb72d857b6d0b3fc7fadce69b3e82373977a0c469197996e9182d9f4654a8654f82de6b2d11aff3ba6c1258fc8c1fe775bbbc974d832a1c1f64e3ba6c974ab0c0f6af31837ced0f23e8312e954d93edb48ad411f4da1e8292857c651f7982464b3b11b9dd05193ce160b67d03be973b999b42549321cda2fcad26c95469241bd3653836c954d94e6711949abc979989b51846506125363b5a9c4464da328c377879a0d1a91948c30974dad447ebe23f4d8cbcc4b8c3469460339dca32dd744385b468fab54dbfc14eff9497e0ce95504b51062bd2629d866d9d832a440e29babca426db6b592c2e72057b6ca39d98c3b85396a8338c6436e4a618975a84aa5c673b821ceeb530d469b42c5a986405e630d2a2d4c36da362aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x4200100811000800000000000000000000, 0x45d26d368010040000000000000000000) :=
  checkBlock 9 9 18 0x1de5b087c9ca32b9ec5991f49c2c21ce61de5b42c8b2ba443d8519ec5b339864581ed0b2b8e64d49b841cd0228cf643885c9c33a8c7e1cd2610e5742cb64cc408f6a361840c8c1c4ae39a2412340a8cae8593e2d837a05872948807b4bb0e4e3f16cfa484a09358f85d90a242458687927294540f240cfd6e3d986252811edfea370a6c61821671809b52626ef33fce14583d9064d0834cc8b249232908b70c9d158c8458ec12e711f4923ca4e0f33c8f6952aca409599c96467984a956430145536a50999542dcaa9b4648940833acc3c8e69322c2172794a02217270ef859e7013e819c7fc86668947c38ca5c29b4a83ca4c8b20225c832aa6d1952af44581e6028b5285bca515488459b40a524a2e52309f4918c82d8b7458f61667b80a162168b3e95c22d15348f380a1617a8b3e9cd1207f3f0fa7b21c1a56e3daf40bd39d4d6eef038a46528aa029f02b87334ade6628e52ff12e21c5b9bc7b4a95e06f34a2457c051f5e818d7a7d0de0de7d2b8d28925b0177bcc4586917a71529124a82da54af1013794aef08b41848cc263295de7f8631ed5ebd3e827e47290c67d48c2d36b50895a833bbd2a04dcecc281112b50f30633cd270b40c54d20af4d9173310289a24611361ed16b53e9190499f492045c9e425136827c63859de8b24e9b3cca5155281873394851a6c8b4088b2051252cd406728c7a81948499cc8144a55c2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x4200100811000000000000000000000000, 0x45d26d368010840000000000000000000) :=
  checkBlock 9 10 16 0x24ab31de951f41464da34952a89711a25cf612a6f2bc3daf61661816c929522c48e6abd79a6cfab50bf79a4604d94cc32ac8e4a0f345ccd3b11b4d85aa6de6ef0bf26e930b90827c8d5aa6c46b0c21e9b928c39ab6c0c34aa8e6a5f88b1239dcd536f38aa9427e160aa5f8a81f616242690fab7809014f9957a42c2d8bd09b85accad33b84598775b842d665199cb770a2d0116e195221025b7084fa8c26c36a2caeb796851ca602c34a86f0af3790b09b90a2af33497a650116f334a8c5e9164aa6cae0469a672f3187298acb43d8b722d365692e25c11a7918d3661bbe167d043ccc91cd45b89b61a1628c953d91b292a88d16e9a88d16ef342d7a45a6cfb015aa24226160af36ca4fa0df2908fd04fa5f2a84dd1399a341034957879a34de89833c2ca348d86698a84091b3316e217294055e7d040abcfb255e879acc093ca5b6a38f8de39b0c1cd5a2665b5985f0beb32dd1620eb32b41bd668b1cc038cecb64d47336ca53ea361b847d4a9233ccc31c217de661934386829080daf3579f4830f325ca6bf26c2c709b64ee4a45833a6c234fa56abc20cda3cafe662b4f3385462fd2226c30d471f0debf0f3859b6af17e26d072fdb6579c9273843e82a9e5c285d044a8ad1f55e5fccc85936c390ca442d219289b61893a169ad3c85afcdb0103ca551a048a7d1b23048ce52946c2e4a11aad4581a55a8d42c9b61c554a93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x40200100811000040000000000000000000, 0x445d26d368000000000000000000000000) :=
  checkBlock 9 8 17 0xa704ccce4fd2cb52c5468d05a9d546b70b73789b122b71134492aa345851a0cb714a9b5a887a8c22e32e727d4ee1119122959689b2dc4d91a6f2fe662542dca34aad4a7a385a93380cfc5b94e739bc8cafe76f3040a248351821cb127cfc06f329dd620ee6546a95361b6a326c205468d39c9f708770b19da8c405128b13f46a6d6f170f33784aa2c9b5b89b0b7739d4f35f812a8b96d2673cec22d6ae14fc2c27cbf8591705f9d5230b459c21175fc2db639c85c3cdb2d46db84c22441073b738bf2862e8b0489ac835f912db08358a051a03d955032304596a6b4f8db08340c94b591887b6e2e8d05fc8c8b9d8bf8badc25473a9e768bb854737053a05366d84da1670ced162169b080a94bf9da2c42d36a72d8b106f4da9c116452057e4fa352201654a8b37a6c45e16255c246a7d6a1174f9e66d9142367691c654308b43a3e5fa6c0f6952f84aad41a4af174fb85471b22e85848a54ce36d2e45870a6c7b5b83594e670f326d6e53a446d826c8a578b92a16ef30892b8d69b385161c28cb9c9b53a8c4a8ee48d3620e9570a32b503da554607b4aa8de65f9f84a8244ee44a5444a0516b706b738810e744b851912a448ee90ade9658a8cdb2166d8615a9168b8a495436d461bd6e811964a2054e1032336c1c25d5a94e7b0b7409123dc2c244de5aac52a9b878b720c2dce749c951710626d6e51885ccc85c5e6206b4d93c4dadc0d68d29936a348a042052641841902b14db6c1bd3645c2056f0f4848b88d5ba461608d8da4440adcad28dce8b5f8a517e56a2ca71b616ee74594e5b0a58b94f210bf458ee6d94e910122814696ebf2564a70962143acd2cb18ba8c4a85b94a70924913291a1c2db30ad53f29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x40200100811000000000000000000000000, 0x445d26d368000040000000000000000000) :=
  checkBlock 8 8 15 0x8b9dd632905195edb5889527c5f9371722c5789b3298606f33a6d2ab194817f2530db6b18da340b78bcb41d4e1598894aa6a8d3982452ab10898c81ed124d4889b70cb415ea30f295448389dd620f34aa8c9726c26d2ab10b344abc9f39a365209179c65353840af8ba8d124d86f0e6af5993e22e9aa17313852a8d8dad42951618687234955884fb0cb513f9aa325fc8c15ea36dc5c4cc9f2484595e6f27d6b0b39833a4c49b0c8b0c6a3067499466da344982bcc69327e1651819ca36190a93469a5021629508d24836caa891d4bf5196a30c20ec346a24b10a72d4929f4aa427309f6194e2fcaf99853c648d26e1e0c331cd427d868d26d4681948a50894590e4fb0c30e92a7040a25868b847d374907b40abd4ea310b36d121cea353885a24a734ad636ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x200100811400000000000000000000000, 0x4445d26d368000000000000000000000000) :=
  checkBlock 9 8 15 0x47c3e9c21174fb862627c2bcd28325427e373147e168905bc7d0225444d5f3345c9f94a4c08b8f9d5020afa1a3f0b8d8a50812a94aaf1c31f94a9c41827cda651b6b54e52108dc842dd36b598846abc9b3ec2d120fa1d5030b0a12aca52614213f0b52ca48907d44a52b50574491f3ac853953c645a91345d21298216a7369d49521622d0b5392ab5448af1129f32814e7d85d742255e77ccc0d6654581ed0b3e924b74d84c536650c27d4484dc2c42d36a711f988b73ea26bab511f27d42085995365395e7d44c8653010215c28b12a9b2b812ab72bcfa70ca5264a40fa895a8949f52a9b01cd128b7fa5211f5abfd36b707f96c459cc7fab4ea26d6ae1539311a529025ad4d24aadc26cd244b853a039a856e2663fd0f4592753539d43fc9d8fa14116574d83fe3e8b01d5175324ca41cde67fa254e1c244a2c44a6d3ab58c836e42e73cc08b539d429d369508973ad4fb2914f77890a9cb32bc77ad5e6949b71b16e12ab712aa72d5e66da4694a76032d085a5c40a4d5e5084fc5c2953a8dc2cff10293538ff0d2254a725ceb0b24d661429d09f4e821f37579f52625d670b9582bdcea72662853a8796a07d73a2d4f29042abc1256aa73e84ea7c1f516a752c2e3203ebbeae52d6b0b05abbe4657c6c3e88799c7394a4c042e031b318438f64910b318f66194ad4fa0ff2ccc4217018d85b949f4814a88585a9c652571163ebfd4aa704bd4dfe11b178085396a8d9a480c5cff9fa1608a07b50914653096a40d65319485aa0c8705333a147b11625d0a6952a753725 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x200100811000000000000000000000000, 0x4445d26d368400000000000000000000000) :=
  checkBlock 9 9 17 0x146b72b9363bc16d363c85b937534887d70ca41e733458912256e1eca3116ad7083cc7d36ff0d616eff45936112b72b43eb849b949cd4e1fe690fb2913e4dbbc518a3539360fa9b27d22e104a912ff1132c9128b26e6608b1aa4652b74e8a326c22d3651bcc0873691b315192e4dbfc43e2e2dc9b25de608b26d071716ef38f8a315a9f08b5b8235074b3cd466d26e529d1e6117170aef34e8b703dd1e36f327ce1116518a322cdaff8f80c27b369f49f13a3eb849194a9c2749b2d8a728caf798489372909f41936736d808736a24e2a330cdb26c29cda2965b5bc7c29d22368fb297fac63209b91cc40778fa1e9b9493a29c77adc4bb0dce15e25445a6e3f2923e5255e235df1b04aca5361629b5ba75e67d80829dff334044b846d2ec312a12b29859869b80843b0c47c5bc5c9fa3edb9a823e5b2a922574a82166f2da563605194a54a57fa6d620e68587380d3d2903f4a95e1de8cc2d2d48e362c458a548b7fa6d4e7d12909b3ca54758092911b6d8493bcd412e39a6c9238a55628d0486167521c2c8fb195391a0d2778ea7d4c4a75b90b6d80f7194192a5512ab7235461ff332364062e6d9ff3f42c7f851c5c8fbfcee85880a17174584bbfd0b6da9416317328fa216651f5b6125160773e924154de3da452b294da764ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x8000902811000000000000000000000000, 0x25d269368000000000000000000000000) :=
  checkBlock 7 8 16 0xb51293f92ebd9292d8085ac5c22eb1319dc2953a8092ebd86ccc44810a5392a951717ab54e845cef0d4951f58808f869f453a590a82a9422e7786ac419d3ab53f8bd2b40694ec354a569f44ead52f23026e2e52ac48d89b5ec2c21a9b5ec066620a8989abc4685aa5c0c29b9484b9a6367f5e84950297092af5364b9427f6e83fc94b58284692b0d8092543562b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x8000102811000000000000000000000000, 0x25da69368000000000000000000000000) :=
  checkBlock 9 8 17 0x21acf4aa4c43562b3052c8cfe12a23c4da749333d4b1d09d52c36827d4540973bca51f86897c35662748f8a594c3494c5546b50ad10b9b8896eabc9d498509fc93a4c8d93a37553938954dc7d46434167394dca449d7e143290fe9328d369d17a0935e9169b52810a9b49af55e28426cfebd255670b04da8d3a2730d21a4ea2d4a09d4ba844992324e5286a6d7acf929371c31d0ad57a5a3863acf17a26e8f57892c6d670b8b891815b298fa2546574344b82f4ba7b4a85912a770953f8954dc7d4689a756b051235e8a5374bd24ab382848e0aa50a391b74bd47839d16a34e817b3322b1757895495670d27428d3a4cdba96a4a11b92abcb35ed451a058b7505a599411757a15056ea2a1fc935ea3c45d4a508a55e84ba8445d7a8aa96461fd1549822dba8ba4b4b1233bc55469d11a4a53a5ea0a069459642752e7d528255665e94a24cb382d2c255665295e459498bc549996248cc624a8d2556697afc353609b98d2c11eaf9e891a7536972cc45cda09350afd3a45c8bcc5291265987f4b84d9673d42c957b050bf588a159b76170108584ac355a5298e6610d3eab4a5284bd89813aa518cee96901428528a69d5e85285a9848512567a948f5e94cfe2d45a95abd1dca108192a15163750d4b4294cebd11233d4a5696a634bccd360e1569365084bc351d52ccd7e1b46e8fe9b0a586b845091e102439dc694d9c221a8d494e130ccc9289b09b99b7499ab4c224a9b5aac420b4b25cfe20a8b07b4e91a6125d370104e905569a65a1370550b3d4612ebd3748b8bd92a348b846b743faf6669b04ac355a136610ea971294bc95176eac4495ba12550c6d7a2371d09b3797e26d7b250469fd7ab54bc2d66ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x8000100811020000000000000000000000, 0x25d26b368000000000000000000000000) :=
  checkBlock 9 8 15 0x12a08d57af64b0b12a137255e846abd6b010bd5aa2e4b56245e170502bcf67f5e82f4fe9b255ba2b60e2dc284af569ba12a895ec2c284af3fc94b122a1628515aa12bcbd85c5e0a6504ac960a045bbcf244ad4dd2554e0a794c14ef58a2a0b589c144951a448a74a84491abd5ac8e030d21a8a89292aa70a71d52e4a93611742cf426d0a4b97b1909b5e90a1fc3ab9d290d2a2af52f256ec2dde45424dba1ed7a77c2cb70dd10a21526bd859632522a2b4272854992b1d126bd042a4d5aaf85c5c12e936e8891260ce9385a5d7aa782a042563a22c21e37255e96a86816ea16e9122f56a61232979489b0814d94e46b742565a73ce4256e79294e8da5c10b1d5689b077468ff390772fcea976eccd6216b2d4950d0dd50821e671b4da144697e2c536234772fc4a97a5aa6c9297808284fe5387f0ff2b4652e4daf47393322d0a22c2de927f292a75ec7428b293f85e9fd36137254051d42842c04bd11ba4c741d5ce21475a48309fc349d57b254bb7616ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x8000100811000000000000000000000000, 0x25d26b368020000000000000000000000) :=
  checkBlock 9 9 17 0x5798e76494215ba52c046e8538ad5798ca182a671745818d5a854a84789d33d2e13b4390a2f252a610a5294c1239c98d2a0c69752a9d338e840ccc458712059e4e899a2cff39034a7418c8b2bb3d4a850695a94e14a7f22d9e204c69792bfc4e4974e83fc5c4950a3f94e9d52823d6a4f422e3b396788b0af23a8b9ca054f5331847a74a7102cf04ec952e3fcae47055e831abc8512a8d274067538fe14a7f4295c4eade660ce7b12ea71fe46bd010abd99c668a14ebd2164add05aa5e569484f64a9d2b4b507b5396a5baf4a191c15de12f2110a22f3192af4458bf056a3e76952bc4e55a6ea7a22b31095a1ce63a273374555e818b810a674dd4c2b55e8b0ce1ed162bc36a2c44a5d021b51ea7014e678ed4e7213629d5f5347830add3b175ec15270b057c5e0a7f886c5c4742853acf4062f0502d4d31796882c5d4273bfd164b873c9480b750507f99e5f4596a26d4e1ceb54bd0c83b852a4148aad4cf05aca5fe80c8449e460ad53b3c2754e2c56ab7829c24b53b09cadcee46ca5017fc3626a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x44002100811000000000000000000000000, 0x825d269368000000000000000000000000) :=
  checkBlock 9 8 18 0x8b4e851c1c9b4a89ea248d274b15aa4416e8b4eb840a74ea045aaccfe0de2356a9b09fa6d6e57d4e9d0fe19e8304e9be5f014d94ea54582568b16ab735cfc1c31ba5883ad50616ab336e467f0ad53852a6c8345b3d461c29d2d44693a56b6c107a4a356a56ace5a690c35194e2573345d3a26c6956816ec32c6665382de66c3469fc61a5c1fe2e5a844a34b716e7f61a8d2a052a6e667f056937239d843cec8c936b15aa2ea36d8cf0b50c34da9506186a54a92f30e422dc8d08d30d36a580ccc46b7414735489c32d020522a34e83da249d5a95a065469868352c6419d1a29c3cad407f9ac04cf4d94ea599880a765a29dba6945c7c2542452a6e93ab14d848b0d6e529494048323ec313652ab41fd36b30cf4a84a9fccf4eadc20cfe4053a8c87f56895012a80976bf1f3fa9586678cf034b74d64aa74c35bccd16080a953a5999e8b2c41228d5894ac34b82b4feb116f1704e9a63e47cf68b1015288909b4094a7f4a8459fc2052a9b4655ac3519dc2b54e294952b41dd5a52cec5295a9729cb70a75293a56a2e6606b5fa3446ab41b64ad2d1b1702354a953f8234ff338f99e8b0f64655aa751a4c0b16dccd17448b14889a9c2318eedb02fcd459a4cb1489c31711b45d6645d268b46820cdb3bc5c11748a34ca11a6567a2ca7528116a34693620417e2e45a3526678295274b85d24136519a5194094aa744d5a29c146489ee36892948d2b41ec38ac5361a426c979799d1744b6c2169b3c880a6ca70d27b4492209597cd21a5224495a7f46acd6aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x40002100811000000000000000000000000, 0xc25d269368000000000000000000000000) :=
  checkBlock 9 7 16 0x10b90a2cdb5a9cc0c342c9c49840c9d5e61a2e4282849a2d666dab456849c2c73ac4a31cea74a9336d861873c9e430b039e4f0b45986b336d02dd12a09159abc955a82be2e8b2542252657acc89c6415e8b8b85aabc9759b9d5a39c39e4e39d2e951ce539428b1ce39e4eb36e8a325a4b566579b6b512b4d89b254b328e2e12aa3619b65aab44d83fab439d2ec32dca34a9b6dd838a301fd2b439f850cd4652055a12657d1453a8dbab30af5ab6e0b292160e75bc2d165189b28ce75a820536ad15a4da9c28dceb5127739554d834ced6e26c4da1453a849319e53b9e168b908a314e51b9c20eb73f94e51a5429d420e7539426980a2e2e2c4a304bc05364054656a2c0ff2d83c5c1fc4163e8325546b56da740a745abcc32fc50b7422d5e5fb9c5293a6e8a14ac062e029e2eafa5cf4292a125696ad098a14fe4b97edd28a11a9395dbb010dd4192b9690a12a56a2cc3508ad202b529d5f05598950955693d3f93ab50af8bc05b71b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x40800100811000000000000000000000000, 0x825f269368000000000000000000000000) :=
  checkBlock 9 8 17 0xad4995e21a9b4ac2ca31c246485840abe26e704bb9d19859bd5ab3051c352a10d6eafc9da6ce72cc21a9326d5a52abe16047d251a4d9c24ee1b4b4a5b62bc5095e914cc073a7506b13fb6c5f93e2b55e042a6ca125692ad414feb3033db68f5288f26d3a568a541856a7c36d3a9a92a8d03fa7d3a4d55a69968ad275420fea50c667ab55e1c4229fc274fe47b6c23cfe9513927d4b3519e106814e89d4ab85cea38dc5c10b1b086c6652af4f89f0fe15b3515ee1086a0cfe073419fd5f170fe1fe2ee74fc6d4608956922709cf2b07357c2c12a6f8b84ee0a15e2e7f4f82453e4ba14a495a46abe171b2360af2329f3fcee170d598730ee73a5c20e4f0d0e711b2d384e625c4ba748f8869a4a59d9c2969fd0656c6c4349d419293989d0fe7350d2e9b09f9389dc9e1a10a2352a7f08d42a5a9f8dacc5682952d254fe4d06939e6a0d27f8ba34ad8d8294ee45cd27f09b34ac61a10620d367093c4483a9dd06739fc9508d385064aa7d3aa36dad4166a18585894a952d42cc955aa34266e74ab752e39c24e569d936950e79f926db040a54ee4ed2b36c6dc9c9749a7d464b4296166da5c9984ed26957093b6da8e1a284ad0db85a5ca311e59839ce6b527ca14b90d36c23db6e727d468902fa148d4a8db518db0db47a151f26a23db6e74bac636c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x40000100811000000000000000000000000, 0x8a5f269368000000000000000000000000) :=
  checkBlock 9 8 14 0x9f12d5892623c146656e8a356cd447a4ca74fb0c9f844cb48db758656826b2f969cd6ab3093538955a8349424ac9d861fc3fb0caf15eb55989f0489d5664aa84936e849850a5587454c42cd5a2cd6aaf9593106ea448541813ea59e93a833f84e9ba9150c6c5284f84fcf5671b5aabe2f0b0932bd4a2744f8ad5793b0b5a85696a8904f9cc56a3c56a4eaf0b47d86098b863aa316a2169157861cd42765a2d55ee151cdc23d4626b3d3f828d9f3730e5a08144cdd5f1b8bb6c4d813b0d46e667f58811ec399a2c08f6197f3b869438d9fd4a43447cca23e3626c4987f6188d5899f3b86a942349b34a869d5184351a23536dd0bf9aa955e2d4869b6c31662cdb609d82a8d6a25425db70d619dc36d1621a4ea554e21b235a811edd9aa7cb336d1b28a11ab12ddba5ac3586898982dd3b2114e11ab589acc3751e4ce2e23c99c5d2a48d66c3028cca5fa366e44c4595e246a34cd1b376e88ba8c22c8a8d4eb6dcf01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x400102811000000000000000000000000, 0x4825d269368000000000000000000000000) :=
  checkBlock 8 8 16 0x89a2c122dd7f81a67a8695a575aa8c9f0e15681bb4b94bfd46c32fc51822d46a12f40d28b5196a5fc7cfe08345ad5c29d08b568fe27461ab53e5a82751610a7f5aa0cad116bf10a12a7f52824a83529fd3ec38f96608f39b0cbf0375166d56a244764a45d665f9fc9d50834a5d1722ea15e82d4fe7309ba44975a97ab357c2c618c3968ff9291d23add2f4a50a5579465998630d2e7fa1886c7c22cfe1fd662cd7ea12f4116975eabe17010a52f51e274bd28d424a839abc1429d2bca534a8e2e147250809b542a50294d7014baf451a5516cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x400100811000000000000000000000000, 0x4825d26b368000000000000000000000000) :=
  checkBlock 9 10 18 0x23ea705f93e8309d41a3a7f9d8ad57c5c1ba8b4182d6769f0a527cb68b8f81cd3e41ad55f0d08510242b3c9dab89f434fe067a04935304ab3c927315e112654953e97a0d1610238a2c91852a7caf4196c4353e7f5391d2946e91e52a867f8b88523e954342bcc615e639c9a420d1627cfea55aaf427626d5e8123eb50295071f4d85aa6c9ca5aa7349011014494eb52b420d4e67a955e8b8680fe419a5424054a9b10b113014d94a2259eaf04595cfe20d2e1fe1629602083405129b2955eb50af25c7fa28da1fcaf25d6a2744ecec3fa850620c1ed3a971cc20d2e57ad47f4d833cf66d0ad434f21372d0da734492a4e903451064ba1a3fa6a690695a8fe3693aa545a9d7af3067c75160af95c4c47dfe8b02563e9d95ad53e13f4747c51d6a4959f273842329d4fc1c15a69538af09d48a2ca52d632f38683fa7caf23b0103fa7e5a57b3c19f51404d22554270bfe2ea304f4fea52b4a18582033b5295b0b08f9a56a56a261a40496814b0b459c25b86c7c116898fa1414f2d3aa852a1360839dc363e428735a845d0b3710a9556c2c1fe3e044d163fcd4af1f23d5a890ad39a9d3ec309b428ad186254ad8ba14fe12e91129458dd8b9fc895091704dcf62e27a798695a0e25744ad55e12eaf27c0d25795d1621b455a88ea7cdd8b9fd7a23a851d4c325a30d429521611d8b96d121ff3f13d39a4f173faf427a6d04d9e6170d57a5a252891fd7ab5808ff15e12f36c2cff5092add21a1fe5b968154859ccf6892455eb50f33fd0b2549e96e8a1c434a7642d168927c1fe37a249f1ec8b39a84da20407b6ec769e2255f0b3fcfe4f438a2c0d28b2b845bfd0b39a24955aaf54e12d2462e61a14518225466996842a5586ad37562b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x100100811000000000000000000000000, 0x4865d269368000000000000000000000000) :=
  checkBlock 9 9 14 0x42c22f0b4dc84908af51a7cc3254485074289d4b892916cf0976797ea12be16db06dc94a334a8a8e8b3097589471f4a95e1870b26c30e1679c7c29de612ef377a4eaf52c343be160a53ea6d0a0779f5370b57861bfcf31867993e9b1277993b98acc215fe25c4283196cfa9b29caf79bbe5a1e71f04fa0c31ace162cc23676ef295e6af86ad422f255284fa544a6ae90c941ecfab53987f13192ad427e4b2912e45c8ba7cfe4ea950614b1d15139899d3dde86c96462bc3da9c57c9c22c7f95e635a92a9b0b54d965554b55395eef053d254a9084ba945acb5df0d7983ea948909712e8f1fd4a46912af6d81de7344a9c09b45bfe3a854341368b0aea796839a240de7145a6e3a9500953992e89a98254e68946bfe5ab50753490a8e82d96a7123a950d216d0a5a9274a9fd372559af415e8b2844e9425195edba28a1cb436cd250834ac490a856622ea112779a9d7b553a8034a2536bd45de61173fa85b6af0875f93642c3fa6ce6b34281fe426dd0c5388d51c7c45a14a1031c2d3623a8b45d6650af52add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x80100811000000000000000000000000, 0x4875d269368000000000000000000000000) :=
  checkBlock 8 10 13 0xa7799fcb3226e113a67867bcd4f1913677899b849b3bc3bd36974e859a5c4ba6c2827399bbd4e36c2f54e77c7d298cad473826ddf3309b4a93eb19689b46891a8c51b6ce74e8972720a5abd252f232321bd42db0754b81fcef99a168cd3d4eb35ec946d8a74a89b1173fac46db3d0a1b6b1116cf045b6d9ea139d4a1fc1fe52b326d7a12acf04ab9d5a14292a5d9edb2cc50c9994e13b4992c8d3612aa749566bd85c7414ebd3a859a151f39c5994ebd0ad85844a8c9758b6e8a0bd53ca40db58cb4b67397a95214a4899d157b0b8e82529b3f826d0a5e9fcbf4bacc50a7412f0b5ea2e2f5de39cbd8c8ef2f536a71de1cea317e976d92d59ac64add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x800100811000000000000000000000000, 0x487dd269368000000000000000000000000) :=
  checkBlock 8 7 14 0xd2a326d3b21044ad427d6b194d91959af428cdb4e93585830d5a11eb151b6e32dd0a54f86eafccf6d8588b14a942ad598678febd091a94dd5fb6cfa15f2104fa96966e9fc10aa541b6c5e92a25562b302551335679621354f92acf2c54aa38b82b6168961c7430dc2106bd0835aa469f2544fb6c13eaf5a97a4aacc47cbd2be6a136bd4ecaf5aa261617a2d4954dc2c8fa8d3a04fa0cb30b541a8e760b59d9bb35969a413f1751abd624ec2bd7a712542957edb057cd4958ba8d9f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x2100811000000000000000000000000, 0x48fdd269368000000000000000000000000) :=
  checkBlock 9 8 16 0xfab557a9c33dcf1f4c429d1203ea5ceaef2be8a26e12e752254f4567a63190a09867f2744a8955ea9e8a39c911cf3128414e834bc7e6a12ee701ce8a9a92ee753bbca2acc599350979a9d54ebd8cb742d53a6784de92a507798682b50a514b0b38697211417785069eb52961739008b3992f3353bbd6b2d3481b6bf9da1c0de615694a5a81f6764f4aa6c418465073b77a9c4ee72041b6e733b8ca8c0954ebbc4ead536274cf5194a1414d94653ad453a94d28b0a5249354096a3bc30d065f4a84ead4a51de11a9d5a9a516978f877c2c971364bb3c1bc979aa9c08b5194e4bc7d121367d58b7422d9e25c232830fa979ea2d4e12eef58a942ce7645845ce4ef25c45d6677c2d12232a508937accef538308184fa634d92e6dbbd62b5578579169b030ab4b5295360fa7f112b54b84ba24a557c2c0ff0b5a89cad5de4aa74276ef3089d5289509545a952e2929b2669757b3c1ed2e13d39a6c1f61614b3d57a5c95248631ec1ee8a6f1394dabe760fa950d20e6691f5124ead41a42325d248d27d9e93aa545a9d7b0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x100811000000000000000000000000, 0x48fdf269368000000000000000000000000) :=
  checkBlock 8 9 15 0x25d9e3fa6caf04ba953b4d8eaa706344a7a18d663a8756dad425d5e13e852bc254fe8d5993a07f34cec25d1aaf215360a567a5c3293d4b8b50854f9424a9fc4fa9ce601850b454f9fd5eb30956784a5674b04fd9e932310a214954f8d2833f8b314e835788103ea968a7b0851f54a53b3d2e9b5ec940e18ca14a10449034553891a864abd4d81d50a51543212f45383aa5d0a0854d9fca75e9432559b7405accc83a09ba699d8830831b98410249a292a5aa4a16b33479cc5383e94f453d8529f4a724b3367a5d7a0c6a71339d8639aa4abd13e232b131ad55e4cc4ed12276899ec5c8bac4e107f5a9ba514448914fad4e15784fcec25e8a4aa4a0a3455a9fc4092a44a9d7b0b5981131345c7d0b044a5e16b313e18473166898588598c52c5d62af01254a7d4cd255e88b4fb3db70d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x100829410000000000000000000000, 0x55069150000000000000000000000000) :=
  checkBlock 7 7 14 0xe23ad034f838bad26850ca3ba54798215b6a910a92a7e061533d4642250a933be1e1bc3b88b9bdd679a4c24a634293a3acfe13b038ca7e0a8310f828399bc1338cb6d2337aa49d1f6067b84a9844ae4a085479be2f050429be0aeb12587bdd268d07b1be061067b087a072395a5485828464df1710112d37bfce2319e6892554eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x100829400800000000000000000000, 0x55069150010000000000000000000000) :=
  checkBlock 9 9 16 0x54b74b521e1ed6a1269b2a5bb010b59a85aa2439a3e3210f42a6a8908a8f5492504495e32b50898cb749b3d80eaa93796c02d97d0a6f54b747b26d3f0307b8b8a09bd2e4f8999bc43d1f4493647c5c47e2e9f6eb848984993e4abac204c7039a8eb40c7584fbae464e84f98e073d9388f89d23e2e13a854fc0e3240c2469327d03428814ab742547f3dad537053dc4292a21a611038cc14f2082a2e6a532a42128eaa4ea891264151644c654209522e6a4c41ccaf351a5127107ba24df191fc207292b881c8d0f25a8922cc69b5a92304d985270f1cc92893918449cc9f81a371f07d21536136b58491d06391a6ca98dc048c84dca51f3492646443d3663089549368ca4e5e8ebddbaff08524e8c9e49d9e810b3d86c8d1944c385199788c9366680a270940d2e22f090a9499124bc743f903054a4cc7093aa33351192328b2127f9ec14955088b044d16a19a94c31882a1a693fcf4819fe071208fb358083fc9c9784a242860613a449b6121130342666143357bc656af3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x100829400000000000000000000000, 0x55069150010800000000000000000000) :=
  checkBlock 9 8 16 0x2a45a89ac648d23284b753e1198ba7dc22d5b7033bc046cb56b294d88bd2d3eff0309049b46837a349b24689a56eb50820a92a34c239a85fe2a408d95c3d1350c149682aa0aa127e12ff8fa4c24a8375845cea7126c7f6e92e09ac0c851169b8bb751207b3e912f31fe43c4b6369191b0db231850eff44a6d6a0db4991f2f032cd6660329cc7d849d65a2247d1e71d6d93e9703ad26559a90add548931264b8874f9fc0aa7549aa4939524b90e1547d0dd84a1e754152609791a0af33fcf4226f34b86347825e46693fc3fd0e9f3f9944f84253f237f9b61526d1ba5504fbacdb0549a6c21245c26697349f43cd2f0991cd4ca49c79bbc4b63a84aa4ea12ef306125a874dbfd6a8950c0443cdd9288eb744663a9ac25255090910249c94475ba26a5584881c6e4aa10616ea1e2326381ad5361098c825613378ea85e6f7252232711fe0a798eb08392a3282c5c7fa2d1a12b053cd2e049c05b70f3cc9f12627cc28d080b6cf330880b6c9f12d3abce129754821cca8b0654a8eb0909310f49c5cea4a8950a9309d469849171d09b81843a6c937f84399481a026d1fe81a12756dc941fe6dc4c38a4d162348b20c3be128d8fe41a1c338e23f92e938f91d049c3d37170f334a2e03055081a61a23e0675c8c11a8cc6e2675a06871d626d0606d47a3e9b81881a3420e069b43c5c3f83491b331ed2e7bbcc899e601a4a687236732310594c0d36ff0873f882c6d1a1138fc164e20a46c9c799fd2e01ee472987c141428712a449ee53034db6d6a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x300821400000000000000000000000, 0x55069158000000000000000000000000) :=
  checkBlock 9 8 19 0xb543a6c2341bcfab54dac49f10f5884ecbe668f81128b8fb74a15481626f4dad4a177c244d80a191a1e3e9b27d3a4a454a844a66ab50a926d02dd539630320207d58a4c8ba7e1a23a849cc26e128084266e758ea754209d4dc24274a759858cfca706fa3c7d370d5a850a4c1128153c0d010b1599014f94e11f2aa4c9f548459bcb10b19f9fc9f4dc35baf31524f88ba7dde13f1b4360203baed3b0923424d1af7878a91234f90f48d3725254a52028490f253014264a6521e0758ed15253be129d50b3c0ff23206874d8ef14a8b4f9251254f9847349c4be2611a9f294a193a2d260f70f08136a3a7f06d4490210f1b205ba43d6a4ea6c137539183cacc8b49849cf2572753f295388da7c93039a4c9b37843acc9d77832c349d4fc5c234deb50fe1fdba4f9361bd6aa7009d20a0c8946c5d09498849fc0be655991742506850c29d4f83788ec5cb58d9b437a350d20421dde878fe9d4d81b5127f10f44a6d4f3d10d4993e2044f9fc87a6c1fd122cd02dd5388721e43e469b5aca56229c1129f4596b1348cef43c97837a2ca74fc6c166b522e5e22d3e0529ed372377a7424d3a5288da4e9f43d3609b6ea149d5385510f3da956b0d8084dc3c50927978435372387c950906f1fe46a73bd762742a83d9172b2569e99e4e3fa849188b95c9d4588d9b4de10717039d3e36919238b90945e1e6f5888b018d126d378ff1b08b43a75429b093878879bc77a741a4fe41a864a0a197a6cef84aec2751b436462752626c272694294b0d093a0cc29d8b89d8492f14a86c9d1721a8ba0d1b45a7c127533c845cae7922e46d2345cf22da24a13888b9cd0f4da9d9f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x8104821400000000000000000000000, 0x55269158000000000000000000000000) :=
  checkBlock 9 8 15 0x53d142d66f0907fa2c3418c4392eb397821ab54a92eb326cfe07d31ad49747d1c3f82556ab304aace5ea723a40d6a92a3e6e0eaa12d42ce5e3fa1d2f350309fd3647843cfe1fd2e615989b21e8f25d5225487a6c890534b9362ed0a9283fa6d2a7b09b23a1d4e810bb1669729c12f1959a565f9784ace64295337017ca68159942973f8bb092a133795a4294a061e050a24da631770f47a4c9a885a4ca98e84acee7f15d3f8e68d2041627d47aa421621e567f59926a1021e36a13184ae326d42d0f4989fac6069b928476169326d251378583fc95034d86d13644a1526a924a1431d496168cace12081a849e87214771428f25226b1b448ae46458c96069b5a81ce1621552930fe8590b4994c2371d4a4c681a248e82c66a6d43d264d446cdab5475131911b43c548e72f42cc60de6349837c951981a6d4eff042e3b373983fa55622155240d0b01bcd6449f66aa94b9190ca428999fd630d142ff4d966434429032161a9b284898f685834a14184d2379f61a975a92f1353fa5e4be428111206d379ce330340426b3747e3a4d5038cbfc4b8b30f2978c92a1ff3b4bc58a04974dc354ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x8100821440000000000000000000000, 0x5526d158000000000000000000000000) :=
  checkBlock 8 8 14 0x23d2f2102ba3e4f3708f529334b823e073708f3aa5c7f50c644d937274fe478276567f23d2e25297142255664a52e5388747cde6a8784dbbd0f035bbd0e61a5c27a938f7039ba1e8f52c949582c4fa8f3be828c847a5c25e7b374666a1364bbbc50606206579b92e8f52c341130390a021428f2cc42cb136a9c9b8c80b14e94b1927d7415d2a5293626d868521614e4da1c8f1368d8c9870392853c4c29d0ab330c9b09d4794e1874b4dc0e1aff07f4a83ac647f42c4fe7a44c252e0c63fa9c9b7f83fa744aa9c3f837c7d86216329b08d254f62349b3e87f07f619bc7b294ca14a7b4ea5e1af3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x8100821400000000000000000000000, 0x5526d158040000000000000000000000) :=
  checkBlock 9 9 16 0x14e1be0661bcc61a9e44bfc4b84991e6d9381fe4e7524c12ea961a25e67fc2430dfe09314e5b2088f24c47c24db3585c941267f798932367d12ec3678479bc255e61529d1fd9e9384814d269ad3c10e49cd54e8f29425d4a47b3e16047cacea44833d272b5dcd4113393e94e9a939516130b0c3928ea44aa5ff1d01b5fe67a6d62095c75fe9d59840dfe9b0937f9e6a93787724a9b1fc226ff3baa4b36181e586a5266212b32a64a25e935384be6a86acd0361c2c075599966e0a73aa9509408a507f54b0cb3040934aa2073352a9d0986bcc3ccbe05959c2e4a08552c34de24c54cea59bcd4e234891599faa64bde64fe2685a04085a9ca52ccaa81214bf0d61c752e3fc3f89767837a5c937991e126757fc2423e6e4b8897990b7fa9c23f0333de6077a1ce65b12f39a5e161364999c737fb0c3f894d143a8f236a950985854a728d0759a88d37c6c46b0dff2509d6798602aa3d9e6d1264cd1e7993a7584814d270908f4994f9aa9cc38591323451449954ea44c2451455a9a7ea70754487349b0dff1d50c6459846943374852610a8d23c9b09b50a949707d4684652b2facca11f4a54ba4e4a06f8ea9d0914e3494a07d58a4c126853facc9b46885d0cb311e4d96694cad218dc95fe031c95429b08ea16530faa599850ca4a9296269704ba94a194850a4246a740a5999dd2f0d8ea4d9f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x200100821600000000000000000000000, 0x5d269158000000000000000000000000) :=
  checkBlock 8 8 14 0x834da326f04ec7cda87a9d0921a43c87ccd094186902963f33a0a1c1bd4a539ed2e08fa0aa48710d99a9dbae10a74780a54e94ddf2514a47c3d061843bcfaa529c3ea1d2e26e7d07b47a3ea72321de8326c9752a47255082953a8328497041a75026107b47a1e21e7b5092ea74260a0895392e50c7c4bc3c509521c27b21d4e8f6ec2c4a51647a1614f19036c654e116a52c4814d9be0a0db054852508b8c92d4d64257089908ef92a1e14e8923e0a6903ecd53653c2d42ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x200100821410000000000000000000000, 0x5d269158200000000000000000000000) :=
  checkBlock 9 7 14 0x21e8f30c87039a25252da1ea7024a24da47a7c39889254b6204da1126787a6c4282da7c8f3a827e130b45e4a04dc2dde0c6854fc9413b254d9250969d4f9b60a1254141be470d33a6c9d0fa24a7d32a328f87a0c275660709bcca670e69d10d378154fb239a93112d2d9f47392aa51e0ff379b48f0de1fe6f829cc30e1a4a50d1464a496324c47791e8fc8cff8286dccc1866325263058799d368d0929be367f86f06f8d9fe9b5385384dc1512ff4f84ce1a65224414920fac343d05869fe9b0ff4d9024152a1c31742cff47a9cce19441c143d81bd1f356d9e6859fe9b24a4651e4090e0e1379d434c15121ff0d4aa9ce60de2a27d3851e4f99436cde7f8814791a4fc9552dd09e435de378213053febe5b4cc77892c2e122a9943881cd1a878b83dc1443c8e1608d3896dfe9d478a398c4483e96e4a87ca48ba16369234e830ca5fe216ff3bd3f2da1c3d88921609e4b7fa2e710c6217257fa2e7d2d837c5cff39a3d3612b0d23c45cde45c18e7b0b4651e089379c49b42dfe5b08ca1d1e8f83ac64de01f4c7379aa3e167988926c4d9bc8f23244a16877f9cd4eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x200100821400800000000000000000000, 0x5d269158210000000000000000000000) :=
  checkBlock 9 8 17 0x9b39a24952144d82067b1926d4a429126d1173fd370f12924a7b8b88f85a1a42dfe22f19043c8d1e23d3f0b3fc22d3d5291e10b47cc5126d0529027b85a46379ff0f829e47089b13ae13d88f43e1620a9d7988f12170cb51941586052c7e830d037c34d2f342c1ce7e0e1379ce3e47b0e6697034a1c21663368d28f07f85b54a24ae1194396c6d07fcb4b60826336a24e618642cc66d479d47f86342e7a12e75031cf51e6d8ca02a59a92a0a8cd5099ba1f0b0859047d8d986a90fa09f36cd52385cf42171b47885a94f21868f25ceb19928c327c4493e7f8c30e64fc2d1e6d216919ff0f82a844e91e3d84c66a939c444873478aaa4b53047cdcaf3d4390f27a6d3dc641bc5b9493a3da6e2e18c82a6a13d3494b054e852c6437a6e1b1f798a1a6a8c95c143372b8de4d84d95d171f7f82469d438ae3993c14b1b9e81cd0e09e7d49cc63dcd4253359ea32a59b89398c7b9192e8f11e4bc3c2250e4da320952266e5721ce687bfe16b508cc14de26b1f089549c26f8b84d63f19485e68593304d8fc841bd3645c8742ce6459b427a44c5c9abce428584b9bd0f99887a2cdb374084d8a98ba026f47c9ac2e3645ce121f0b30c1b60a0db2385a841426d82836c144ba04b5859527093410b3d5496a2060a7084393e852a43186333a1e4ba06171907d4290f8289ec142167a9ac051910591c26164f5c2894788296a5450b190854fa1e9b868137a99b51719224e107511f358ca1a06da8cdd2326f1943c9b92c2dfedd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x200100821400040000000000000000000, 0x5d269158210800000000000000000000) :=
  checkBlock 8 8 13 0x4399d4b250da858a92d8859b60a9f43c1de6d1c53e599841370f6d82963f194fa2c5984facc9b1234f9366192842c943dacd0527e2e1ec0d3054fa1eff36d168d1094a821e371724621ddeff08d4249b47b6e4a1168f0246db249a53687125859b44da2e478ff36d170f82a840d30f9181a53f5743c54a0421e7b4d952a585840c944393f058492506b4fc14db02a6470b92846a7cef8296c11b2d799b733092a85b70f308295069f09b94a0adb45a5c8590b47e4606150c7c52c2d0615c52c2cb61a51601c543293dc5cff598359ec4b5338c84dc9446c04f71707346bfc0b2651d54a849fe0f64326e1a2631748c3d90e4a54138a960b0b4783bd0e6b11e2850612394c7ca543c2c26e1a20c4d9067b2363e77bcc07b4dca50b87b6d2eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x200100821400000000000000000000000, 0x5d269158210840000000000000000000) :=
  checkBlock 9 9 15 0xc311af3009e6945a1e6f21e529b079a5dde0a09875782a420f6651f4829a56b294da841219ab0d2e4daa41357fc14822367fcd420ce20ca7145c14da0dd7089794cd4ff90a7c2951e4b84bd5d8699a2e2a447a5c1b4c62466d47a8448c8347877a3d2eb584a5210a9f2d44f96a5086da84b327e7b096e84256a1b4b56188513d42a32b519d4a8f21e0d2ef30d42b3023d0add20cda14aa9232508a152c6d2906d50bfcb69f0834f87319481308a12cc8f26f33618fa094cd4a59ec7c52bbc61a3cdb5aa5e4a2124fa5c06d31cde12a12422369f11e97236a184875152970ef84a85871921218d293fc8ba3d42b5047cd55223d6a4f83ab863227a9f09b25e9ab52a612dd0c31b6ae8790f5993108f3692f3548d3e2cc9b0ef39a5c4262e8f5ac15130b10979861a7c23cb34690a0fa6523d4a979187988b4fa341bd1e84aa5ba2347791f0b04f51e43c2e46a55a83bd2f2304bc8e6ab54b41429f20c4f61697918a9968a16ec6c469862353e025e4b0b91ad50f5282a91b170975aa5a87995428f3a822e6750854a34a147885a849709b8ba3d6a96cd411aa991846a7c879429b212a98b884cf461cd61610aa9216b58db751301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x1100100821400000000000000000000000, 0x25d269158000000000000000000000000) :=
  checkBlock 8 8 14 0x12313654c342c61697a742482254f0b4793a10b0d133a9c94ca2a419e9f42c349d96854c3449552db0db8dc2e1e9711e42c32bfe6a07f9de6528cd65a8788d89fc6c974dc8c56636565ff0f92a8423b2d42850917270ef5095297a987f3bd3a14396c3c1fc44a9e46bb7fb9c46e1609b4592e9f21a26dfe7393d85a9c24dfe86aa50add06f4782429b87bfe5a077a168fa9b9d1b10f8590f4fd3677bfe4a3fe1a01ce16754b916e714e1fca779825cf6f32c50b0d3fe6ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x1000900821400000000000000000000000, 0x35d269158000000000000000000000000) :=
  checkBlock 8 8 16 0x7fb9c27e4e13e73d0d2f0522e435e6205ce0309d5432d0694b93643ad412f2597b9db608173a5c0b541a5e866dc15178f9fe9d009b6da0e1b1720ae78785aa0b3516af33fc20cc347827507433cd3ee73fac451537928811d46d85096a751b69d73c952e08f41c6450899a6e7f47ad4970952869f3f883112a127a0ca733a8d60e74344ad52ee713713ab52843aa5e3216a54e328f25dcf258da0a2549d26c59a5c26c8f9991b59b6c23e9726d0636d670587c2c105939fd062748da7dce10b36e6649de67f50893bcc25adb979ce039c64eb2d79aa4275b67389d41a0a26637c65e6a14bb3c4168a04dcd4a98ca0c92a8420d3a26f199a8274b68340c16160859fc8f3993759a85fe09d4192550c2c1069d106a185c159e20c85acc770893f83f9cd06a1087975069d2a441899c2c92c3d6605b2ea0cb34ea5dcebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x1000100821400000000000000000000000, 0x35da69158000000000000000000000000) :=
  checkBlock 9 9 17 0x3faec9f17613b538c8fea1a9e36e712626e2e739b70f1ce6d85d853a2ca18da2e6db9e3213adb3f86dc3d371f021c9d36d4c26a8b50962c373a260939e8933fa7436e8a9b87b3c23d4226c8f26ea724cda29c8f5a849a841a53a47ad52e09f3282d52e539273539943371418990659a4649a74fe142a747ccf23c5991edb24e0aeb520d1e1069f29dce24eb323db67f14391844a0e6a2862ccb5a79fccf6da5e361668107f49a3c2852636a7424d432cd3a8dc5c4089ea5c8f8d823f453da0c9328a1267fa7acd3adb8789d25625713979ce2049312f2b2863e8dd1433e6e2c4a1959fc49c3d770b0a76e830e567f82820b19a99cc53b0dce07f4dac491b9c4ace623a828ff2b49a85761133515323047cd632b508f29cb61b691cc4fedd13e08954cd5499180da4fa9a3d4339b9c318a15992b4785ac8d364980fe4d9847550d24db8e849a84225368529c18d365392521526a96ec3c26f0f8e81551b3f9d66a11b539cc2c52a4ea1dcebb8588921ea713f0226326f61a2e3607f4d927238788da2d21075478fa1a4ff2324221f238e8fe935da859eff053c153a13b2f9992f858e76784f9d4a105acae0a9d1264153b0b02553aa14994f333f84ead44987f53ccc82826a654fc9ca773826d3b053fd42cf4592f1161264767a16b538c8db24e1b2f069958ee475b6499fd3b332560733fcdc24e0a9d93c2c1fd12113351fd420ea85cd55226c4484dd1396a24515166dc64eaa939842dce07d194b67554cd50220440aa61a01947796ccd52858fe7510b26d4e1947554d14538509fe4e4da17054eb3d2ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x8080100821400000000000000000000000, 0x125d269158000000000000000000000000) :=
  checkBlock 8 8 17 0x92895a35625392570a4c49837a4c499fd1ab326c14e9b869ce29e2610d8b94e673847f49d2c2d53a53834c94a72d5622744eacc8ba4a2cd16934683fad413b05afc95360a740c95c3390152dd2854f4936e3a12b47c8c0a96e91b4918e469b0a1254c6b3136908e1959b612b46ac4a9284fe9392c2c2950a549172d512236261fc1fcee9d5987708546844a355252c5ca11253b9fc4be0a53d1a8b4982a51e3fc8c215ba5091693054c865a82a254e27e54a9c53852cec52d0e2e494fe930449bd4e478ee46a16042b754e5091a692c41dd629342cce126773fc8d3701142548294de284ff392a42a4df17918a109b50a342a54210a92aa450a2d1b17498126a98b99c42a2c459271926d4ecf0b19196642e3a2c4498fe0fa7f23e561026f4dc8c549431306f4989524cfeb39288f27e8926c45c4c12e3285acd4ebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x8100100821400000000000000000000000, 0x12dd269158000000000000000000000000) :=
  checkBlock 8 7 15 0x1671702ec16b2e742c73a161172d506ef82a941671782b6c046ad52ee736cfa02754adb4ba6c4bc2c275ce1ce9723db60fe142db4ea6c26d429791966ef92824f3933c8c48e4ee736d0b6e89b13991bbe0b29077c8c91a6c4d952a72cc4d9668b8b8b508f15dde8bc950585891cfc236471767837a848b2c43f81fe4685a2e5b25e8b9e912a924a1fd3ab3097b76662341fc8d34953234a43ec2e4a976dc6c136a79d84dced262769ead4a7919230a93beab390a7919661168d49c9e2e0659fc8c22d3654c5c25d36a76792503ba34d29d0ef42a4ab111722d3613a9b4ba95b70d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x8000100821400000000000000000000000, 0x13dd269158000000000000000000000000) :=
  checkBlock 9 9 17 0x29507332562752b4295323052a0c7b3384a5b6675886dad46da0cfe9b0409b69d284ceb3065599420419954a50d14fa20d6a2d4fe14a7b2d4548835a966db4ea5c20d3a25d665493611eb13e84cd2e7d52aec8b852a0c8d0d2b56d8234a937a6c4d8b591a67172cc1dd2a0fe9d59848d6b3d47d3313b48cb5419fd36db589770d0b3af81433b4ea4c2ed66e70a549b3d162742cdcebb12726c4da3542cf26ea0894b9c91c2c2ed3acf9c9a4127294d89385a964a02168b0b91a3c25e52858da2cdce9d5a8126674ea349b136a708f4196623c26d0650a75270b24641819d429d49b3e2e0b15a94f23162cf125499395899e8d0163235aa2e9d2eca73d83ca9d254ad2645ca767c9c45e7611729e76672ed2633c8fad52529c2a29d5a94f2991a6e1a16a690b35ac9c16a67a583dad6469b13626e4a1fd169307f5a91349c7c1fd66498c212627566678b81072933a741fc7b4eacc2cc3da0d3a975ac2c04ec94ff294d81ecca4ec948b4b84ea6c9752b3db6253251175096a8909b8f88129616294b36d9ce26cb38b84d846acc9b6dc2ce75aa74217234a86f5981066f1eccf2345d36b12521cf4392aeddf05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x80100821400000000000000000000000, 0x925d269158000000000000000000000000) :=
  checkBlock 9 8 18 0x6ea0a42d421ce7d1bd524e885a756a8f1012c50e2d53ab3045e0acf1bd1a11737ac50b6e81be2e89508486026f1532bac49d5aa6c464f21527525438c150b0634490f19508371199493612a638596c41431c2cb6a58de8f9b5ba18c1bd1243acd171364b41bea69b80a3e11f35859b56a09d23cdb191864fcc68973a9c48d4210191a6dba374e70375625391a6c739450e785a1450aa64689a7c828b14f9428093ab39289f13f4db74e7092c2c9f508872470b2cdba26b1941525739b44489b217232cdba8289294d431d5384ea16b326c42d662cd3a58885c8d362470b27eb1184e7539b485b6d6a03892dce1128d59ac49584e4a323015cef292791d9f96c389bdba24a6d5aa6ca91358590182a329f080b75124da3282a9d867f07344d3a11b134f9b6618a708c90ce14953b1330dce378618a14f96a53cb46191330d3e53c1427ca12a5866f1522a42d5131353a4a61b9e3e054d365095d295aa3b2d13a5384fa751a3f837d4d370505aa254211750c148530c96ad53654b760228609296d36195526f23426b21378e31961a8414a6f318e623c389bc22e9b2da95870567a2c2ccde1666f5384d94a599be4a12107f45accde91cb48c9195989b1bc8f91c954225413a8723325a9a2c7f054a241bce719496a6a748dcebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x100821400000000000000000000000, 0x92dd269158000000000000000000000000) :=
  checkBlock 9 9 18 0x1371da3ca5058a6c4bb6ca50fe0a6874bcdd6a16b3d09b54d3d370679f4b55282153e293412959e4310eb3a789494acf4da5e4613a7f2ec0ea7d2d54a9773843a5c3fa7c4f8cf4b91a9b12eb31b61b6754b8fe58ad633250db33e320b33fa3666928bb1b6cf0db4e976034cfe466dd459f3308599f234dc952e8b8b109d26cfe2752f0b5ac3425e3faec9f12e11d4ba7423d42a74f96a25d8623db7291164b8a726a52a2c974f82253e7f25d866dc7c4752e26e7f61a4acf8982d56645d426793a8722e22f475a9b68f18616d1e5aa3e67a9c67a3a1cd4e419b609f44cd427e1acf36d8614a8736d6a970976791e23e479b54ebb08fb754e08f368ecb35a894d0d8627c26cb32bad4a715191b0e1a01cd2f4f61acc53d664644a4e74f4bad5b67f8586308350aecb11c4256bb508834f9fc33d1e1069d33d3e52852c647f5d88f8399bd7667a8441a7c5da96828b052a7c8f4e976142399b4274e74344d9e13e6d474830cf95c4cdb3fc9445c5c50867a2c2730b9e8a122d258c9ccda33c10e449b63e2259e73a1844cd451cdb191fe26a71136da3e11f39cd50b1fd4e044c2cda589cc58c4ca547ad45088f1127f47d195381fcab350224b6739aa9d621fc21cba234dea125c08931cd51939a9c16d2ea567b0dcf0500fb294bb6dde30c86c945493eef11d067a6ddf253f94aa118643461b3c9f52814a436dd3e4a21b3309d988fa5292929edb99c95de9791829e7f77825dde7f86c2d6a2464f493c8d6a8ec2c4288f21673216975096255552db6e850a3429cb536eba25d0d36d87130a55d92e25d6a2732529452ad61a8b84792e3fa84a56dc2e0b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x8104821010000000000000000000000, 0x55069150400000000000000000000000) :=
  checkBlock 8 8 16 0x1364ccca53d14127414a537251762d62a12265037cee5e3fa6e1a95048c654e4da1a1254d92a8147a2b0313597841a3cfe87821e638da6c8d27631a3c21f1b4d91e953781bc7f39cdc4aa3c9d43526a912a1fc1fca640a74872442350210f30ca53a939280db2731a3249a449553acc49826ca3329f42349d4994610ea34dc941f546b50519968228261282874a64a8103f936773e96a53a561a29c0eeb5519d48f8a714e95136b543c3411e8d519195393611aa30a336a9c1bd1e9b43c96061133bc94a712a26ea324c6f92a033b5488711b0346c4a6321fe169d24c196321951a2352621e7b24d3a5498411c518fe75439264aa9d66ff057a548124e1a81834d2b0d12a12b4186a2a9b21a8aabcfa13a0d395a529b86a556a598ff1028ac0c2d63212f69a54b54dc354ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x200104821010000000000000000000000, 0x5d069150400000000000000000000000) :=
  checkBlock 9 7 18 0x70cb4245b67fa0430cca1020ca478f52296c5c8f87705546a3db670a8c06d489cc8123e7a11eff51a9ceb35096a8dfe07fd654e89274da6d8db3fe1eb5048b84ff09b11f0b146ffa89f4122e13fea23fd46c332861d4479ccd0f087b6cffa8a6c6d94e06321ea335619e691061a83473ba561233bd241be661228726c8f6194f35a889b87b852a09b4668e87091578634db6c093474d9a6f30ff4d89b5391f0b5ac3445db630c3ac2d1724f0d9a9e626a799b56b01047902911238da6e7a03ea1d769d10d204de9b102204246c31bcdb1f0df0f48a9c0ca914d8551367d275528f09ba050d3684f506534e82099426d026d1a69d48a7e1608346a8c21b0b2a5069f02067aa345d1a4f5521d4276b22a439a769e6585a328f21642e1a31a2e9b6d843a3426a912748d11a8f3a936244245028f43c2dff2514e1494c51f61029ce64f9be6e8682450f4748d3745c4f9d51f3585851c8c4dd46c31464dad442d3a46411f376196b355193e7511b5784f6670b4d51f176d8c34cc5993e9d79887a6ca323c42e1e5790d37ccc1472342d1e2561aa70918691b37848a563e0ee9111aa347b0c2be6e27a8f2bc4d6c2490db9a9d52209b98a3c4c51e9d87c5dc31508d4d93e75843e7b2347c2053e4688723c9f4ec2cff928254de8f3fc9f0de12537c6cff4d9664e834a049d1198fbfd3e6d098a551e2053a7fc3c4086d4f93a4dc9d2be8eeb8b89f26c9caa287a243fd0e06f8d9fe6d205122051e7506d2a95e13136a1e634da554e0319bcda870369bd12a726cff23c48d1e7fa8d8705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x104821010000000000000000000000, 0x25d069150400000000000000000000000) :=
  checkBlock 9 9 16 0xe78db0c53836a9dd68aa7c29c53c56168984ac2e36236a77588111b61a54a324c9d95acc53826cdf0b03fa5616c329e36247258784a52aa775c3413e814e88e93536c2e368a89313a49a041a727409270b13a24c20d269d2bd2b15878256726f029d024e9b64e9f037907394aabc4e88d2756629c9b09d3094f2752d0f40cf5d71708ab0e2609185b4c23ceaa74f84fcd48b84ed179aa3c9d8ab9d521ce8d2360934e9de1e13b0569c5c48842e36873aa9c2362ac359832aa48bacc8babca30659c86554a170f30c39d464d55e4d4ea11ee761821b3599abd0f8bc55b7010928df0b6da2e1172ba166f4d986438a9538c311a6f59837b0c4daa41ce4b39b6ca720a70a522033991830a54deb33f8a7494e110191acc11ac32d6961298cd2cee0c3a5d1d1e3f81d5871973b6d46125869b68ba4c16b3b86a8c4992a46acc92c2c4356a53a2e36e034b08d26e1a36c8ba349b4a9c236cb380ce41b6932ce16a987bfc36d3627413a9b708db2fc350b09f95966949b7273f8db0573b9364189526db62556a53a2f0d4155e29c13a9395c5422a9f8bc050511f4a52a5a88fa4c4aa9d172d62b0d698b309fccd364f88b994919338ba6d2a48d6b0d415d6f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x114821000000000000000000000000, 0x55069150410000000000000000000000) :=
  checkBlock 9 7 17 0x42526c730d2b36c43d12af42c1376193a7f31c8b89a2e28ac304f5b69d3fc2420486a54fe36d3b1b22a2127f4a92e27d3ad385acc8691773812ac78ac5e1ea704ec6d0f86aec22a953786d2453e1b68d2129f2361233c9d48d47b0c2670b23d174681173590c7c0c716cf4ca46c553ea904ac7e2e2128bc7c47e2ec74fabd1204fc260b15011f176dc551a4543b8da40c5c8b4faa4123172053eb34e84e9245b24440a8c4a91f45642275231705b478958f9230b0c7244814483a9bc4898e81428852452a03acf62e85a053a9f0de0ea91099cf5230928c4292b214082467a812551e0818c936852561ac35388a9f4911b4454faa32cc0af5340a9c20b09136a7409670b5dc0c0c792a4c4aa9e1e59822686a727c4f89106fa7a329f53c0d1b8f9250a9494feb326c12549cad530f09ba9e1b0385bfc13a8d27e4e42c45a7c8d09fb0d2eb30c399a9c2528d3fabe1a27c4fa3e9306f499154fc2c8a9452564209f429031926621e5e9b86a9da67f886a342064245d3a9f04fc553ab309522e3e048cdd0d40c7d862542164248a049d4f9fea72be06f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x104821000000000000000000000000, 0x55079150410000000000000000000000) :=
  checkBlock 9 8 16 0x75accaf34c2266a21b1f7588ea35a657c5c2851a10d46c5475a255e8b08fa2c40889276324663e91c16063f89d11f8cc35031034093a86c15d60eb82c349d08b93a1a136959080d305459b5212449b81a05a6a708f808bb28e0a0ff59a2f1d8482cdff2924a42e2f0587851c045394705051a3c9fbfe3b094f8a913a11754a3e0228e0b150117174ec142732992bfd6654c3d1ae713e4b8f357842d667396aff1257fc3d15080c25fe8aa1e27c7fa54932164f926a159c74ea12b518a91670f85bfc28c9d11951c3dff29408495670b27459c3c57bcc549170a32be670d015f1754c6e671d8aa1f010a34e87510b3781d51f338a88b9f46f80a266b034688d21e11a1d4555094c658fa748e846a6e1e81a2d151423fc3885521cca41a05121027f0834fc9d3a49c31ceb1f8ac2408945c4e2a8191b18f1510f46cde46e028aa251aaf008d509bcff0b03fa7440a5e170f9289d24e276170f8b851c9c0693fa7d3a093c8c97a79fe361314aa044f50a4ba761f0b84ace0adb08fb6d2b4a89aa7c21e3edb11a234756d93eff021d1e8f93f1546848cdb3aa3c9f0559a89f46c7e0b0344823e271512a50bfd2603fc6d156da06751fe20b1b6d93e1d6068d80851b6d6a49c9f36c21a971be52f3050c6e0a1422152e6f27e067f884c1449e0b1b4cc21adb82a7c10d6da7c1ce9f1b82a5cff0b0436369740d1a5a91b50c042052e935982370112242bfd664fa06750255671b7f8464ea9123e28e328981a0407f28ceb358a9170ff5092ab38d847d2a4f9fe5b11b26e91c9c9b9e89186f48e373d4953143446d1f3793e47cde166d81c154ec3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x102821050000000000000000000000, 0x5506d150400000000000000000000000) :=
  checkBlock 8 8 14 0x91c9dde3ce12859fe7f03fc541f66609d3e91a418833fd36470d77c3c31887a46521070f3b8949fe6f39c0c4e9170998ecee7d1fc1f4ce3fa349d86846c9426e1b0f13644c25fe10f3ea6c8981a8c22f098d89b2548d29446a8c63868a5a449525e9b1154aa1a77899c35370979843cee912549b08ba354607731b1d224a93715087955365290a22e949dc9b4ac949292d4dd253193d23e9b4661612543cfa9b1273b86f4da44a59491f79c3606af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x100829050000000000000000000000, 0x5506f150400000000000000000000000) :=
  checkBlock 6 8 13 0x871ee464184ac8c4351a48dde874e95e8f08c9bc7b47a9c0da714492aff14b8a903418939cc834a812735c2481c644669b152e9fe9122a895390ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x900821050000000000000000000000, 0x5506f158400000000000000000000000) :=
  checkBlock 8 8 18 0x87818a54e82466a52c6d5e6182154a1bc81a367b95e634d92a7d10f46d0331a349d47c2c2670912b91c3cc34784ec3c8dc2546e713a0874d9467f8d81d51e26d0f0b81bfc808465364dd5e6510361833a9481c8c48e8b0f3192a1319b98d1a8f8588da8c8d80ff1b9aa8e1287a024051a8f739e623c5287f43e4610f23519a6e71a63fbcd3b1501c4cf3393881829683031fca0bdcca07ba06832ca96328f0a532811f1b9ea966e24632af15e22aaf8d824b4730d05ee1253e96c51e2b232bd1981a6e1624a8f84dc2d1f43c0dfe031d06068488ac8da69b22a8f94aaf79c340a343c7e062941c433a966a51881a6caf3b8774aa351e0eb4aa6ca3049d3651c8e1e26c23e4f1721dd646606a58688706b43c0c43a0c7587f11e87918f3206871dd4a7fa6c14a7773a8d3b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x100821050000000000000000000000, 0x5586f158400000000000000000000000) :=
  checkBlock 9 8 15 0x698519372308d579464da961f0509b13b3fa8e1e0faa330deeff23e2349b2744963e4655f0d8585663f2d2bde6071869358f9257ba8c49452a4a879aa6c4493609b92a1c759aa9dfe08fa95fe0b71318d1241a8c21a4114ad34691211f278ff389a6a543a6c20c86a6d1a44946af09b1c50e3fc378699bce67f9d50f44a9e0a28e9b057252a52d9464ea3c578a50a52ba351e0a543a3d3b170de2945290e7d2340859ea949a46c151ec31462832b4661a22ea510ea326e0a0718c82b96d1a8f10d274e2a30c31ec86287254150d43cae9b9488d09b368a34ec6412ba0a6d3594a4a8cc35eeff3bc0c8d889c9442e1e84c14c339cff4789d1338abccc307ba1e6d92bfc21d3a1a69d46cff36c153608f9ba1e6311b0511539bcd5e057bccff96c252521e10f3ad1a8f10f4da74ff9888fcb442d1e9d43e13058b826d873309b8f843a3caf0734382aa748d47cac2bd1a3e93a9b8582ba3ca70187392dc8d0f94a6dff2508d12b9191a8f34caf29a4ec3e1612d57ca51f79c549c83fceb2beba8d949290ee8f10b47a744794e4dbfe6222b2d10b47a7613058188d0c26520a770f7859fe0feff1230b32a0a0469f4aeff414ee8f00fb4731cac6f85a0aaf29c03e985037bd04918590f3ae0a0af7583dcfe4b3e9234779816de6f7018653253ea13037fa6e1a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x100821040400000000000000000000, 0x5506d150410000000000000000000000) :=
  checkBlock 8 7 15 0x79c0c0fb35799157385cc54eb82bbc8190308d45a5de70d1e6f736c1cf01061c0d1f0b36845e6b0112e11b77a5db70b3e89710377a3c3addf018280f339c97b6e6a654b9744590b202e73cdde11b77a5db67d8a9d42530f45846a8c7d1ec8722e43a529b8190f04da1e3f0382828d370f091a6cef3ec0e1a040e0a8736a6c266236069734d0e8b79882b4c8a8874ba0a799a63ccd345843c043bc1546ef7390526642c41c14ff33c3c8a923438879dd170310f7fa2a05787a6c7106d4da1e0608d418e30f116779dc8782a8c09b9fc549e42c1ed3685ca442cb3058787990f1543c4f62b0577a5db69d0b606997e3f0d3fde641416d370343c20ad34e8318f71911997b4c8f9fe9b86bcc87b9d16a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x100821040000000000000000000000, 0x5506d150410400000000000000000000) :=
  checkBlock 9 9 17 0x4ebfc10f96ace530102252b0b9ac5434c275a6a325dde0da43cee9d25d664ac778875992e894ac147f89d42e060d273a8c12a9726cbb1505092eb38d9370b034a8c50b1cfe25c7fc0d154d9de9d8282561725038c0d0f1e681ae53b0d025e37258585c91915e5198e1a0faaf255e67f2241192fa8c972bc57b1d13038acd48d9411ce6d254506ba262793692b0343d464d81cf3d36a24712069b1064da06c74e81fd2a4eacc2cd12af09d5995e4bc3c1cd5e4bc0e164b445d122bc34a8e3663cd4b9031a26363cd8e166795ca562b0546b6c96849cef0311581b6cfa1b70b167014344481d66b2580a1b03080a5cea146ef3ccfe25c6da3f1b0a377a3c954482551f03436531507f599de0df411ac7f8681fd664ac35e61294dc34b37fbdd1a1fe6d9cc0da21c7346a8db71b1164b41b4eaff36c96a1d464a8954b93612d3fcda6da8c9746c0c255660eb277791a09551b9cef146b96d92d0db8f823ea33acd43bdb6953991e8d44c541fd666d836d427584889097378fe4aacc1b42ca5cde3f92adb8d81d4da8f02c9ccea47a5c9526e070b046ae5660a33ac9dde173178dc060ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x400100823000400000000000000000000, 0x5506d150440000000000000000000000) :=
  checkBlock 7 8 13 0x6746b3c27cba8e9b74511a0378ee958eb3c9395885a7db6970e78e91aa309ac5c378eee76789ac2c38846cd53e2171d86b3ca74b8db1361371d2352a23c8d4fa1acf2c5471b046d1e6d9e886a14508a14792a1e5366d25d4e0a29b23c0ee6d4d88f51a356303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x400100821000c00000000000000000000, 0x5506d152440000000000000000000000) :=
  checkBlock 8 8 13 0xff1ce2048f69869c6c8f759b413ad30c610ee7699b4af8da2a06d3cd0cd31fe9509ba184ecf5a68187869c6c8f0a14784d9bd02cf275d7170b18585d98c40b4c67c4e360d39ec9ce102ecc69545e4649a6e1e232852ec42a4cf31191c59e11b9ca4ecf4d9e41030f0da9f58b4dd70d08f9e84fc653d8693a43458c5c275030b252ff878869c49b21a79285d604d9e4bb8f9435323e1d46f4083d917517f93af309b4390a408870de8169ac4db03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x400100821000400200000000000000000, 0x5506d152440800000000000000000000) :=
  checkBlock 8 9 15 0xf38acd439e1e75bbc9393d1b4eb779d50d12908d3bc361e75a2a34ce136c34e1e75c34938db2030d8790d75a3572931a61fea313677c3d2734ceb869021def339c20db686c6c738936dc3c1fe9f06d19d1adb3ceae51c0e3e3fc12f0d46851b6ddf0f3ae0204977994691191dd0a1a69f22e34c8328ddee71dedb329662a9d04ec3d1b40e1a77889c3c26eae87973037f8275a6ef73aec26e962ec276868ba0c20d1a4ea8dde7392b083779369d1de13546a3a4e9264eb979816dfe6311a12a8d7f89573a8e36070a4e1a09549a349b50ce192cac385264ac9b51826dfe5cd34519269da1c5c05c9dd2641a344a49d45d069ba5b6e1e1031910623c818cce441a144ad2a8ba1e3cd07270838b92a5c879a7c6793a1a10657204b942a3423a95958850f327868a320c41a762e9b08393bbdd6cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x400100821000400000000000000000000, 0x5506d152440800200000000000000000) :=
  checkBlock 9 10 15 0x10b86a7c162d37389728d1a34c28e26cf9593a0cfa39dc4bc2d0186873a8db71b0cf384ee4d90b39dde2bc47d3a20d9ea312b89a961dd46936dc3c4d84da151a20ddeeb09b11adb42c9f4e89b5d819d368d21610f0b28dde57842cca6d2153e8358c0c0b11069d69a7caf8d809dc2d069d092a0e171b4fb4c23e9f4e8ff236af2360ea8113d93c6c38a75069f58c0cda33c277014550b6da4caf878ef08557906cf24dd621c93a2a9323e11f389b48146a2a69a7469886b4d0e4d9260af819b48146877a1c2762a8d84e9c6069f41ac41e46d93e8d204e212775a1f2341b3d471719e15eb14f857ac4cf868b107749c344b8bb69bbe1e10a9f21eef11b43e1acf7584361640aec08385a3c42a7c9a0817f99caf46ac606143679a608569ac5014f891bae1b1b11a1013ba4cd386894c2ce777c3c4d857a050d0813389557a342369f2ee4646457a549b85a1a2edfe6d58c0e4a4f4042a0e166d4f832a0d5eb133c8d8ff10b418ee11b70a0c9557846e7a494d9b56303454216810862466541a066708333a0669a6c09532a0e16af5888110b41abd9e033ae62a9549c3c13e858da0627c93043e1a4136a6c215024fa3e7a14339106af10f58a6c42a4cef67bae2e6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x4000100a21000400000000000000000000, 0x45506d150440000000000000000000000) :=
  checkBlock 7 7 12 0x53a7c6f1250de9329e5ef702ed532323f0ba089b12b2308fa067b0b53b841029f8f88acbc22a8d95a331f498ef1deb11bc0def73591697054cacde2332f06b4288d4ba331f45a4e6652c0dea98f89f4e91f2729f58bae2e12c429021b48510a81288533c8fb3d0874a93e4586f1b5021a44ecde45cbc4a46d27a7cf29b13310a4bbdd0209ba9a2e81a0442a2e3e1bc90a066d4fc654ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x4000100821000400000000000000000000, 0x45506d350440000000000000000000000) :=
  checkBlock 9 7 18 0x4f9866b8086f0fa70a3cff30d6230c1df154786f3bd8648ac49d33c0c77830cdab14060636c6dc0c3853a19c8730d620b1999f5170cec367bbe2aa302c6069b8f93e45c3be4a850a377a024faa59eeb19e1453e83ed466692b3c9d7784d59e498def30469f59eef04a66651b3ddf2519ec329e2a07b53bcc47c47e829d3e83da054ee130e069716226d9e498454f77795281ccc11599c2d7614185aee0649b8449bcd1709e8a8f75d95ecf3783ade69d097c566615f1579b3d160a9588cf49922f722d861630346c85152eb10e1d69379881ac5c21ef3911e49aa59f33152274b179c5c1762a11540dde7fb844389f819d6f34e854bbcf31354a6661df3379c559e8b012945ccd9eef8a840a8c918181dd2667102a37bb0d1a07735bdc102ef5db847b8958eef70a9a891aef99b3c5d82362b33678db818e10679951b332530379a2c5787b15f030f68b7999ea700ce5f99a04777ba0608ea34ee4a502f767b0d2f1907d29ca0aeea21469b9483b9469b8089d13b8bc043ebdd1a25c137415d9bca710608d4d99ca308aa3caf419471758976ef24c14e4a4a75dd44f2ff70812e8d9987914628e2a8d22c8525d270104a6829b0fae181822b173295dde25265266e103db84ef94a2d2e028e4f158bbbd034051a9d115519261c2650efa0a6c33a34fab16d897a529b0235534d9dc5ca7054c8ca38b835d444dca68244c958774d916850a3458faa946bfc9284b926549de660ee972044baa48d3ebdd9f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x100821000400000000000000000000, 0x445506d150440000000000000000000000) :=
  checkBlock 9 10 25 0x14f1f08153a7c27d4e4ec8419e19e8f6da5c2a59eeb91c050f0cf4690b73845a84227256d9430a322e96938b8db22d42cf1b70b87bfc4d82e4ea7d1e6d395811f2b9985cbcda690c2cff43c05ca5d9f3f879e67d025e273f40b0d52f709d0a74fb9c2353a48c234de73ccc27a8399c5d1e106cf27a48c2a4a733679e66f1250a7c6d372e529678d64eccd219184f6364eccdce1945ca761e7d4b8195070f5782a67a830a9999bc4185cb861e27a83739f57661bbe1604bb0e7b0b1c207b8587b6dabcc3469a6b11351c2a72c67a10f8bb84578af4a88bb848354c2c618549f67a8cb6d1a8f08cac4ee0db87c2cb13e848c9411e679195e879dc08bc3ce2e13ccce954694f290a92bd1a698a108d8ca470b61811aa33ec8cd370919051a3d1ab16dc6c30c25d767d23616b90a927d06468549f48b15213ea946832c85a7177084bae44a51719172d3798e109f29a344d82a5c25742e2e2527d4b8229531746c3db69d81830e2697053bcd2e9d0a4a8d9e27c3e8cf54a8cc3099bbcfa976dc6c61879a34cf5487736c23c9746aa6660ef7999e972ee4251ae45492f08b97aa426e5f2512f2c44c5de54a353a2a573176dc3c43cfa049c5d5277c3ca3468779f51da281e6ef459dc12f332470f22ea324679a2f2177883549941267745a353ae780847aa495041bbe1e7d0779f44ae1e8cc2e4acf3cca712a11b54c2cf38cb0def15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x400100821000840000000000000000000, 0x5506d150440400000000000000000000) :=
  checkBlock 5 6 9 0x22a81b4c31c22cdae70869fc9681b85a69f0955087b8693ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x400100821000040200000000000000000, 0x5506d150440c00000000000000000000) :=
  checkBlock 7 8 12 0x3ad1a9300be8d87a4d661270f09f49a8e2e05759a35dee711a1156992e935c94624ce73bcff5db8426d1a41817ce250a35fe087c7ce28d49843d2e17c2568587c351a935c88dc3484bbd76cf10d3281fcca9f4491e235423b83bcd2a143867a04438ae8d4d824a9f3aa0c22ac73294227cc786a3572db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x1400100821000040000000000000000000, 0x5506d150440c00200000000000000000) :=
  checkBlock 8 7 15 0xb913e07f329d427cca955c90259b6c27d4610b5da05de49c8b9dea36db3c36d9e27d663bd76e123e858eb23ec74984dccb2310391a6d2a0ef299347140ac4126b193849ac4cf8782048344a32cf4551f24d462ec47d465d966216bb27d06813fdde0ca9f0834f9270b21eb3027dde3fd2d0f06932c9e3ea36db9c738754f92a0a64996572408e133d769712a06949a8c0d27f25d270b6d807f939de6951b6d9ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x400100821000040000000000000000000, 0x105506d150440c00200000000000000000) :=
  checkBlock 9 9 17 0x7f3bceaa30738590f51a0621b0b5ca341fc8a0b38da34daa108142c234ef0f868a304091b3951c3db677927040a0d46ef75b3c2cd1a20c3bd1b2313659bfc9f81842d3f2b31cef40da6b113e34dde20440a6c87836a846526e3e8d3bc13f0343e16b96d97627c8111d4bc3451b6c2048d868a36dc3cef13e2361a2052377bad9e1cf2b31c4690b39dde95c3c41826e628d9189b7f93f030554a92377a1a8198e2541de1f0d256c749b4d626111a27d264088d27c9524dc211f81a368724c15e1e10e538fa2a8d6d8db0d26526c246837788d6dc9c205ce04495ce6db27d1b1b1260da8d24db607133a340aa8926cc28340c3c4644fa04c225542123779b4449064da051aeb6783b90b49c3c8d89f5198ee12361dc9387b6d6609549c3d1b03ba4d2a5993e40c20d2b1563b8411b1549870a1d4611e8d04ac5506e163b6c36e4e708498834fc9dd6cf5c89306d9882da3c772ce460ca6d2ccc77f863cc52640a342054621e775993621a4f9dc9549b4c205460ce6d4d8ee1fe5f59867bad0311b85c743be4649b850610eef093c34f643c8c18eb33d90e21c518ee694fa05a65312610e9b049c351e36b1c8146849824d3e63d45d6819b44da5426e1e93a047589b27d0207726ccf0f27aeb49c7431d0e10e9b21f0d22a959184dc3d26e141843bbc4384acc53f2314627d064a8874da042f8ee63817d067731e1e1c47705720a0d3e93699856317 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x100821000040000000000000000000, 0x45506d150440400000000000000000000) :=
  checkBlock 9 9 17 0x18f174fbcc879cedb039d66f309f22d72cf22a341173aa4c54a34235ce96b6e024259e39c4fb4c67a8469807d54cad2f0996807f49cad9ea92ccc7509d41fd661a6b95498e8d79c744a40eaa9329f42a65b176d99e08f81c2ccf09498491bbe17252061de7579927098c8c719e24b236d9e640c36d1e5994649c3e2e45047bbe16798db33e4a041b6d1e49c3e2ea94683f82672387a368f2ccbb77c2c1de1e051b6dde93994fb010f35992a0fef32ed526d88db6cbb28d1977c25ce0255272b40e4af70549f602e7096a669b3e85f1014fb1c9b8bbcda6b11334ba2e4cd17738b322f0f48d1a8c854a5c8336e1207f27e4ee71524fb4c27d5244dce8cc25e645c45a43191235c88b4f9b69708f638c758810ec78bd1d3ed31664b62e919166d836d2e45ccc262db479664fc5d528d81b84026e072951b6e1e2129f08177aeca31df0f70891bbc77849653033bcfa40612db1eecf024de765a2a3a1e72d24dc210aeb8b870a4c8119f0f84c656221e85084a7de643d9e8108b5d8814f9b608199a12cf27c84b6dde5383ba4c45acc49ae4a779b852e1e71d1e6db0f36d90254b3c40e46126a3126b336ca98a90ae10245fe8791881a8db643c3dd0b2b21e475629b67c940cf36e2aef3fd463cd8e10af32c5d613ef38c8910b177b84292e177a02db12626d46cf87c5c5c877c3db61d6f33fd9e1feb306d9ff0f5ca14598b96d9271570a2d1a24abb47c7f2cc9f45c22d4e05f46a4cef02068295195367d09325a9f75c5d62f3081859419181fd6243cfc4292a811725894f2308ac5d3e45c9f0975ca2e3e9379b85a70d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x400100821000024000000000000000000, 0x5506d150440440000000000000000000) :=
  checkBlock 8 8 13 0x1159e0db0da8b0c7172bb3d1a61a8c1e70b4f86f10b4a502db11b709e684a7d125d820e2f0d11741a7c8b1bc0de638d851cad0d36e1e0de6106195a2c319071775a359eaf10d69a067583fbfc81c358621e5786d3cc5c928a387857c5d0f1027975c359e18f1d40c6792381c35c2a715e22e7375a0648c86c0e1e2171b19e85c3c4c62e87bac31a1b03368eb0e10afa3c76371710936a53033bc70887b862e087c5dc26d3acde61c350621222eeb43e3a3d037a0643d1cbb8d9b4538eb43c87c7e3a40dc30d698d31a63fe070f0699cd03368734091b43c43dc30d21eef0ab0330c942be1640c7f857154df1b36857c6cff87867c753175c5c8fb0d1ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x400100821000004100000000000000000, 0x5506d150440460000000000000000000) :=
  checkBlock 8 8 14 0x22a84a7d5e59994a721e81bfc0cfacc6d099a8cf70a721cc39a9d39070cd636c308dcd49385c25622bc42e128bac4538589be061a6751a693c2e12730cf87851c7e06ffa69b40c337bfd4e1a687b9c8db0d6633d5e1cc53a7c22d4653b3c1b4e64b915599de1df090c67925d46c33a861cac1fcde419a7310739c4d38fc25632d04fc6c75acc40abcde1cf1b212814b885c6c139859b6362be1e759bc8d843e6f1b49e1621e8146dc2838b91b454408c34bc9c33d06e103fc6d0f3783fc2d1561acc84884a1e6f4099eaf6dc745995e46cfe206af2ccdb878759cc3790f85a2ab3033e1e75a0c739b91d039c74deb136d1533e36af0af39870a7e3615f0334e3e1d67318c32a3e6167a8e2e11b439cc7f11b368ff0ef419b71542cfeb31156d9de40cdb4b836e3a7fc6c654fa8d868d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x400100821000004000000000000000000, 0x5506d150440460100000000000000000) :=
  checkBlock 9 8 16 0x15f0b2ec4752e46b3c1b5c24a63ab122a1a70b18e0e146a8db715498eb08e9d54246a8c4fabd9e0e6af093398c746ceb4395e6158c5c2cdb603aa7e4e27da71d859762048fb1d63091763fc7f49846ae4af67a2c46cfe4b825e2acf24d420db8a9fc935981fe3681a35620469fdb7150ff8db3d46c313e1b56605ca7db670c245c9462cca36db0c235426190911b0f172d35990957c2cfe2127f3ac739860de7f1cdb6a111d6d91561a8c8a893a2adb879d663acd265d86190b25b0f46d426d9d6b908d11ec331916a30b94f92e45abd9e0af8798f170da40c8dc74204c667abc874681b4969f69a12610552d8fe435d622ad331c18f1769bae3a31c8d02362ec7a3acc9f369bc0de733688da346f3fb0d622f0639732d4f8ef05653e5d93acc4adb6a3618e1172236a32cdb6c346816673a6ae410d28a7d86102e146886984185c28d578234de61a2b4d5c9fe165d88bbac9746c4587590f2bcb461a34db5ca8408ac5e6e8d2aa8a45a8c43ce18685c9c2614f9164ac418e68a9d66f061369d6155471722a4550f5c9d68b46abd9e3fc216b32bcde15e610731b4af37c5c40cdac34695406d81b0d25a6843d0337d05251458db0e1ae112ba28af14d93cdd1b8591f23f234d4ff96c25626503bd867f8a88da5c30bad9e36cc709f61873b4c7949c55465d89f0e186841c5d3e0de631cc1bdd68da1e8b46b3cbb57834e3b1b43cef40d2d4346998e6789336886c3d5e6f23615f0334cda67a2a102af24e1f1711e19ee711a7f8d846a1e06c34256277 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x100821000004000000000000000000, 0x45506d150440440000000000000000000) :=
  checkBlock 8 8 15 0x10319e33c45e2a40d86b10da454feb3709948a99e063679268f548619fd0310347b1d6277070c0c67bad629b1b66199e1e7151521f54648de6cf40cf74692514e679529b70a5c4d8549dcfa13612265037c8cfe9b77a121fe779f51ab124db609da6c7d5197258a3428cfa093959bc31a6ca346840a0d62f767828d9e58bfc6d822f1577a0c81abcff5899e6506dabd624999e771622a4a72c5fe8480df1f4cc0df1f33a36461153fa0d336dac5de9b70c3c476520def7122650918b90913e77498fa53877c24998ef8498421e7e3f9f424c7e0e63d40a9d36f35884da1e63d0491a9c1171f548488fe9f24d4e13b4d9749358bcdc2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x100823000000000000000000000000, 0x5506d150440444000000000000000000) :=
  checkBlock 7 9 15 0x226b3018d169f5c836d729f2c4ff2713e7788f9cc77a2e8f6da8c12ecf077869fd3e42c8690108acde6b0b10b93b6d3e7f9fd665891d11f7fa6a9f43423e2a1fc1fc8a4fa263edb51c6c27d7209f6d84b50e4f825b4b98a6a5f7f9b4db8fa8d0b448869fe6d044e3e8736a8d6303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x100821000000000000000000000000, 0x5506d152440444000000000000000000) :=
  checkBlock 9 9 17 0x95bac081a848aaf6d881abd3f1f044abcb36d8b38182cd02db87c2c4280e6db85c6d0f57b3c5998e206813bd36b112e0854fc6d0343c9759851bbc2ce162cc3fa8c9b87b6e020db599470f4982052e9f136a32bc4d95e2bc26e72a36dc3c26c36bbd4657bad9e1dc69accef10e166ff51a1657c0d623fc21b0f80b6ce1075a7e561a491a0dde1370f6db3c21ea16d88304fc6d42db67abc3fc4da0606102830ff369029b7784361e931958eb1308e10af2ccfedb04bacdb677c3d0321e21ab92cc25d670f6d9d70106dace1e75a4c87887b6ceb57b3c18e70cae1e1a634e1f0d08f9b64685c0d36b137c94599d6638639bd3e11b36b6d462069f3ac1bc9f36a1e11b23cdaa16dabc2364b7080e6af2b898cd4e147915b60184af1b36b6e024540f26d205ff038fa8d1209f63ae4eb1020c723c8b156d9c2a349875a8420c308eb418e68136d362871b45441a053eaf023eb2349b5d60c28f27a0d28f26e4aeb061a19c30f4082f88340bad1b4f91d21a3fd0d70c3d271122f8225c24547c6db6a36790f06187847cf5d6812cc4c4828c86d4184088575cf51547b1c43dd615f0f3b8096d1cafa79bcff8dc0c46d0f70c34da19e73106308e675a06af40a6c194da13632ce5023fc7faccef23c4648ac71d64f64e4f61e819883fd665331e3a11e206b37f98e5733c38a4dc2a358c5c799ce1729f6d89f0db8fa8cb31662cd8e0a7cd53ef3385731549824e2ab9087ace52e7092c3450ae61e44c1fcd2a32e636db808eb36c24ef31fe2a08141c9dd69f03fca5e6040c6cc7438781366fa9c5c8b9028da7dd6af25210d38cac9b09b8bb6e1e13626dfe57c5d0d4d4185428c8cadb8d88ba6d3575a8d9e8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x102809410000000000000000000000, 0x55069170000000000000000000000000) :=
  checkBlock 8 8 14 0x8581c6419e1e03ea3d0f81c650a6192a9307d3187f4198609539c8d0f06f549ac35cce0649426a8f428104df3d92c0c3fe4a2ac3c954990906f399252152703092a4e2f0f57a3481844c0ce6b50b57986f8391907f2db0dfe1c2b524c44c04ff87820e4b0f13510b0d9b88f8090d4a8464d68f929bc404de092d3e466f4a899c64a3a668d3851ec321a4352a41ad6061941526596a0e879d443dc23fa749a824b039aa3492a75013290344c4cd1a3f9c3231c30f3aa3c43cea43e024050720f1961889907435aa249a87f91846bfcf39689d11b2d047c0e6a709cc23e06c399a1e226c380a561297 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x102809400000000000000000000000, 0x55069170010000000000000000000000) :=
  checkBlock 9 8 16 0x7fad516a12a440d2aaf10f4192a10391cd42360e81a0c84a556a50a6c13695829131370f30c20a8b939864744764f0f3084863a7d22cc34bc1c25e1e398c2ff1254148a41e1e0ab53479fe2248cbfc2aa3c9b61c0d4243c42b743fa0c9b20a21e951353e92a4dc0ceb468a907d4966b03415baaf23a978dd24e954d41e48b938c2770612a8613e9fe0e07554c84afb75197f861c949510f2b986878183688730c24531cc1e50f0341e0aa18fa4c2128387881a6c8f4b86922e750833a8654ac2443906424da22f130f341e2e833a824cab274ac745484dca51f81a1e0de4bccc25e670f7fc94898930fe8b93843d27254d9270e23b8fe9320c1c52641a069b8fc154220c7b0ff41e527f234e11fe20cf39387110d79a266921cfe4b91a70a2c81886a5446c95fe10d46c1c87c14ff40e3e43421a6999bfceb0970f68347e1f0508750a4a12a449ec69879ff0394a6d6a9d1e612f38a1445cca13349c3d0342a6c1fe6681843d1730a6d26956e826677619d489020f21619a499c8cea49c2411e7561c0c459034983990781a4e6a710dd8490949810730c24aa9707d3a8459de6b2d046cc2973ab7445c14d224c29f234b4ea4aa5c41e461f44787d4b9d643354163a7f01f4ff2140c0d261a2646659a884bfc43c8d0f92834a7491bacc382a6d42137250ea44865848fa25a758e84d4ca751fc20e833acb58697212123819f5099a9099285522606f90cdd2620c27a3961c852d4252e758ea8422e3e9566a42b755301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x810080b400000000000000000000000, 0x5506b170000000000000000000000000) :=
  checkBlock 7 8 13 0x4dc9454844ac526126954f84aab5371d0494fab149844cd5252153e27d371910344d1a1de895391909f89c752620f1d9d82a66a891355488c98d1a3c92a9f1dc80a1e360872793f2308d0ce3ba4e4644bfd36a121211a20e6b708fe954f844c651f247012070d49427c8cc0d099ab8536b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x10080b410000000000000000000000, 0x5d06b170000000000000000000000000) :=
  checkBlock 8 7 14 0xdf070439fe0a41441d0a8f5aa54a910541a9c47e0a119a39032f415e6838468fe03a9de3a7f4a88c9fc895396dfe97015b1f46c1483912b525eb61de414779fc734795220a8f0ff3fa55268d0e64cd1eb520e26ef341d2a7f91297958a911e8d12b0511eb51e67f82dbfe463ccff4963282a5e37090348aa854792a25323414998424830556a3c22495414de1ac2560a26f05358de731053599d1e9346892c7cef0e139a6683a3d6a226ff039a36568d8f683a543850a44a66a70a79b883c6ca770a3d2f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x10080b400000000000000000000000, 0x5d06b170010000000000000000000000) :=
  checkBlock 9 9 15 0x1370945c5c6eb85230b54d86ea7c9726dc3033bc14b6e9ad3e1ba9f2d4a14589508d5a943294dbfc25e0e26c07947c14d64d88ca249b414b68d25e0625c26e46ff2561b4236564dc151e073828ea414f814e274b4adff03508ff1fe1cd2a89c241ccd64dc0c20d1a4baa40eb2d7f88e9ba82cad1326e1210f2b81a863e9303fbccca12e754244dc0dba0ca1adba829fc9b4a88d884a3a5b449d47d08d9d5123e9372354846de6891fe242ff3ce363d9fc0c31b3fa7c8184ba25fe82a6d6a20697031a3c8ea5e4e1238e9fe9723a8754c6c27c21e3b1b549de1e735212b54580d243c8e6a650977fad5368911d54881c8c40cda549036e955054d9169350c0450919285e60c69b152a1465fe1428c95b0504fa0e320a94bcb602036a85069f25c50c047182bcc3c90a07537a254207f4487f4d90a5b6e8214fe5311d3f95289085414d231a6d194bbfe361dedd25ca12244650579880c8d05465ff1b06ea04897fa6e1208f9e8e277936852540f64db848d8852a65a8cbfc4dc14829707f94e4689a2e416760ff319d48fa5c950c68f8da8423e7b8c93611ea11273bcaa4da144b9271f2560a11935c7c9b7f825a89909d40bf1748c973dc7c10a9b77a3f3370b7606a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x2100809400000000000000000000000, 0x5506b172000000000000000000000000) :=
  checkBlock 9 8 17 0x1fc25e5a3844246937c356a8b119379094842aa55429301e5c2b54f8972843bd068504f9ae765088927caf3dad63246413f1b3aa8413f378d844c6cf608d9f64f35459d6b584881a368507d5681eddf1b40d0a970fa48c1ec9fa8c6cfe1549d21422c89a09f6324249d77ad61a1171948c8d875a3a3d9bc22e369f9389f13f1b42632142eb08334c6cff372320a66f41820ea31b49cfe06f25cf70377a760a13a46d0a45c35030ef2370940d061c2ff45a5c9081bcef41926758492a81a847588d91b4598e127f8274a63ad128312f9aa2e1ab599a9c21aa78da120bf3d13ea782881106950849fd2a4b60a934681edde1de7b8da9c174ea414758d820e5a75041cbc7fa3c14953d927094b89f0a7224958483fa5c5393f2386895829eca38449eceb84875a9c31a5c3f87f4f91a7792f238688dcf51907f4b93f2341e0a835aac41627b848849ed4e0ff09084a0ceaa92c4429124592aa79692112a8b049bad1b3a92b1d2061531b13e4992aeb8ec8c112a78d83fa9c93a4dd606f3f92e8d994474fe9545cb5420e29d1269504f53f1b3f8419fe3aa102767a419381fd3a830a6a175a9e0a14e9f11b778539ac435de57c6ceb978eb11b84a5c95274af5888528446e127f1c53e8309727e468d81fd2b091f4ca07f918dea7449ec27e6a14e633e8fe1d73504f9ac979acb6128b5ac04095bfd631d27d260fa938c89f0738488cd0489c24b62133525448d193e8958496c20e5554bae3a935089f031a24959aa9d6af7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x300809400000000000000000000000, 0x5706b172000000000000000000000000) :=
  checkBlock 8 8 16 0xb19aa7c4ea2ca926c10a9f09557cd49aaa5ba9313509f93a9dba1069f1360fadd2849b8fa4c4f55237536a792c0c08324d12958f9622c49d5a853a06b54d858ad66a4d5530909540e4a459251169526d5e49c13f23a8c94469278ea2d4225445837c9d0349a842353e4dad53a0fe77a0c04141bbc7f4e9367b0419fcb64ea7c4754220d3e57a4c41827a4da0dde3fa74953d8475432726d261fc38a6d3f295388382bd1b3d8ba129307f32a0e10738c9d3a9f093468af5a83fa7cca83a54ad13d0e2933bd0a5692aa75892511343ad424a979bc7f9395e83a4c23a9354d07938838d81ad6b0789a7c26d0627d1d50843a6d6a1428321441a7c1c53a4a9ec1ee4e9304ebbcf62d428a153e9b53c8e0305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x100809400000000000000000000000, 0x5726b172000000000000000000000000) :=
  checkBlock 9 10 15 0x142233290dd9ac048095427b195391a12546a3d0f589f44661e4f91e041a3e6a92c65633b2d82aa9c388aa830894fa3210b3d53b7492885418e24791223c85255628d3d8a1a9d17054a25ba8c9ac0d6a7338509ba4696d1224b298ccec254a14682863287c9411937bdd1adda1cadfe0e2a1255310e243c9acad1a067509bcff8cc940e2af3da32235424ac7c1c50a085209bc1ce7b0946851d5e8d4a92e042a34833d038c5e6284c6506b11021ace23d81c50a509064e0b14793f3d08fa39fe6b0411567a389ec0b1389047b3681ed1e57cf4b12acee32a782803ed1e72b142cec0f6a720e469714e1ac7b4b91a13e9708347843cfab129e668fc650b2d021e7da0ac457835a0c9758ccc8792e3da9d0a20f0f4ac34256128b81bd0b214255209590a12f745d5e0e69f15c3a8858ca3e7f9ac3a886c7d0a4a9ed4edd708a116a21e8727dbb0111f3d91e23c479ec2d663232064a9d040c3d5e202dd10ab54fa9c4050a2153e24b29033c6506af4688f0fb255092502aa635523e1f016ea4c08f3883da550eb508d4f846c3c30a7d429394809d4192eef919ec1ed0242a4c4a90a9f53c140fb2d8794e2142552691c351a12aa74b9194240579ec9f44c86aa31a9dba4ed2307b3e90aa723e3bd0e47a756ae10b592a1a10f3192edd08931ad54e4650943413f2392a84464c62471b92a1ab524a11b2b93f2508d8dc650d31b75ee8f90520a92a8443889184fa398711cc9721cd24fad424e4a08da7e472506749c14c224aa13e831bdc38a756a8d94bfd3703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x10480b000000000000000000000000, 0x55069170400000000000000000000000) :=
  checkBlock 9 8 18 0xb309512389c7d5a59c148e848652db212ff34cef40d0220640dfe8ecd409fc74eb09435292da551a2326991a2353f0709f8bc0c2360651612ff568db5a823f0346cd49092e6dc742470d77816cd69f23c21c813e93e12d4f9de5b23ceb3502dd1d3377c8e06e1040a2c9f9a84f96c464b7296d84696e3a05533a360677a12ad2d62a891020ea829074ac7fa0a6b81c7c10539c0cd6839071546838a0675022c5d0583839a7c8f819fe84a354213e8fc548293b36d1e095b852b21095398eb154fc1c11f153a84651e8d13e2851a8cc7e0a2546da352312a254e612a4496c913aa7dc30304ba3519044a7d1a8cc0e3eff518254a181c5566930db0b58bc852734c1b6a13184852b13699fe236a159c74ea11549e3ea309a9d62aa182c0409b91a16668f91f044cb4f64dc8e2a26e1223e9db4c04ad2cb71f8ac8e0a26c1d66a698b30b6852b84fc5c77c8d1b08f5092242891bbd3669236247372ce4e10a5b6982dc8dde7536842c648db4c9b09f69937170544ea639acdc9abbe2a06b7792669d2d1b0934292a7b8fc141472345e2a2467303aa14a6938f8224ce4fc56761233d047ced0b19359210c245d1e0ae89255df150974292a096c8dde732467944c7cf62144867622a7b91bbd36e181824d371d0969d6520853f9d63a2331f82c6c098a1633058fc0dfea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x10080b040000000000000000000000, 0x5506d170400000000000000000000000) :=
  checkBlock 9 8 16 0x25a6904f95b0d3484f95a6942cd51a70bcc48a5a2452a11b1e69f9ea0c9b1663bd36910245b72b968ee952e86d8b94fcd40eedb28a551a12b2b04dbbcd23a92a5756c14142d38a9fe40d0912e1de874dc34818957981365b96c5c11ead2fc0cef08396d2ef39ac551a8920607f3ea5c9f24490bfe5a244d30f23b9fc4b9d43fe361ff1b34d3e1fe7f4dc7c4b636a182c0434e2a10a7f1034d93f0d2360949acdf0d0ff81acd5a40c35a366f3fc8182123496cbead2566b154fbcd1a10a12a8d8aa7c1de912544a49e48dde21cfe7d02e9852a8d8aa6dc2f70c23cd120db050cb0d429250d6ef2526f81886c1477881c6dc26f3b82360f053bc83a0a8507b414e24151a77883c55c30347846c14435064a90542bccdb41c79807b3ba565aff3ce561337fcb5b70920e3fd054350a07b4aa350d8f84688f9c60f0536cf326a16c714abfe5b1b096bfcdb2d846c9470c7c8293346bfd2a096cf4830547c0d2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x10080b004000000000000000000000, 0x5506d170440000000000000000000000) :=
  checkBlock 9 8 15 0x7fac43aa264d859aa49b3b82cd527742bdc4252a212771b7032068558c3494847c5d621499e9dc4d4b63d9371f7b9df1503ccbe857b87ba3e5b1ee81a144ed627bbbe1a0a340ac44f9078987f77cd42f84dd1f0358b6e2b1904fbcc20ea93bcea3bc799078eaa51a5b22e2a46c4f891c550e5181d6268acd444d0f1b08fc4e6aa489f3fe372346a324dc75eea123e5888da9c9b81827dee8d2328183ba2cf70fe7ba7d1a53883cb422d7240e3281284254fe13e89519168d9483bd12a325563157985894ef30f20d6814283c87b469031f5194210d3796d3e0d63fa54a74dbde3ad309b6981953e4db4c8984f9a48520a366a13e8d08595a26f33bd174a81fcd32d0ef8aa140d6754786b4892b0311f9b8750b66d819e411e48ca4d203f96cea95136918f81e6368f0da918193d0a245091c7d3622a8fa2f034f96d0ad35388510aef11e1edde2066b53a44245de9525210344e2b3106b81c2432a466a01bd0e65818ee918690712d8e9fd2a8d10a1ad223bc3d8d68d51b4d6305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x10080b000000000000000000000000, 0x5506d170444000000000000000000000) :=
  checkBlock 9 9 16 0x89acc5187b11951a3c3892b5c9369f12b5c966ff81881835c0d3eb98f8284ea8f06f50acc50ae411ea38183ba848f899060d29f0b61cc8b348aaa15ccd62a931030cab30ff599fd1f4b90703bcbe2606d379ee0683acc1ae2a21a4d1c21544ae5a45434e6411de0683a3d26b102ce071528d12152ff11f3d81ed07599bc8f70c0d2607f479dd1f10e47c0c2a5fe0de7b23e0693588a911f1e72d46a250129c41cff289c20f7098f90a0e137b6d1f3fe0601ee57097fa535f21c54bce5ab14b841d26449e6a30f344a3a475eea907b7ba0e41e2e2069779ac4256a323ea949837a4d62243152c5e6107378938faa44da9c93a0e24d238fac606e16992707faccda1fea33b9370310386a9c25a7f3b844d073bcb437a4da61fe779b42b893369de06b12060ee8d50a0e07781c9c81a34d3519032069724c49b4d4e22703207230e181a0e41d039191d41dfe9729c1ecee83a4d631f09349d66122b30599fd073a8ba930baa7212b196858bcc59c1c162778982ccde9383b8448c935894653b4c83a6e3a0db4fae420ea1399161fd66083c5e56730d620e6139a7d469307f41879c75073ba0620e7349ac51b1516626b13050ae646ef41c9b96883c9e3a1667f16225a5d8f87550c9e36083cd4eaa303fa5ceeb10ef45cea1ed624d93f1f29c9369c060a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x102809010000000000000000000000, 0x55069172400000000000000000000000) :=
  checkBlock 9 8 14 0x24c2470341d1e57a342361e48c731c3033781ce465d2342691f03083a07353cebf2d84a5c24d52708930919c30f81a3d1a103879ac4a60725107979e62067b91c252e40c27e12f312981883a072d2362e2a6128308b877799fe5a1030740d1a935f89708bcb43ebcc655f9fc8e89348822b0941afde68d08fd060e28c8792381a3d1a2066f041cb4cb092552ee186a7487a32274454c7033fcde10a0d26b8198c4e86386a5c9f5f8850e64d62a8bc0c06f47c0cff99a5c22b032da8d1aad07d8aa4a41cfe86877468234f6f310f115879ecfa5fc0c8190d24e79c0ce695579292531505fbce1a879fe8513507f3bca52f418e61cdfe2132f212869fc51d1a42a544a61a8386984afde72d21a10735d7ce14a87b0224d30d939c329878399c2957f82266e38ccc21a891f9cc5b20c465e69aa366b5fc0d2e04ec265a42bcc4281a4eb2d388e14ec1c3cc4b62a86c1d1938884a332d70c0c40cf60e6ff22a79a14af3f848c55c2950454ea83079a0e5a8538884bfd0770afd3eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x102809000040000000000000000000, 0x55069172410000000000000000000000) :=
  checkBlock 9 9 16 0x4942fc89c0e4add24a2fc478f338a15721366911344972873cd6b0d01a440e2a92ae56a9f05aa7e0e80b74e204fc1d72dd034ae53eb53f881826cfb076ea8d0329056afc97938ad4d94207d419272d15a81285522e408554a0d7e87923152bf79c551b1d12625c20ceb155a8a309f51c252d2145f8bf3084fa8c33afe121ed6b0310349887c1d46236835ad4440d7e3cd7240c551a37440d2ab520ca128c81a4c20d468116a1470f142bf8fa34126a180808b50a8cb587a071f46d45361fc25572932042fd3e10f37ae4bf49a2c08b869a47538ad427d720a346cee2e28c91a272d8482272d5ca7d6b1511a0834fc0d465c9031134f89ec0d1349ae427c4fa0e06a38484fafc41d729302348e9f83a8c1069f5cc4d161370344c2b626046afce26b20e063fa7d6b1f93c1409f40c162a11e4590d96826e2f0f23e0649c551a10f2131549c1c94bfc7f88d2468f27e2b036e849a069709347823e1f1741a3449849a362a5544d849c5d1b1527e067f845e071543d1f84b755220e127334681962f038ac3c034a161a8d45913254106874ac5e2b0510a126858691703491b4b8ba4ca327e2a24dfe1f499c344982351e87a4e2e4fc560610386c7e0add5c881a6c20cdb051371506e9732d7fa2a1371f828349f49511594a6e068706e9360e798829b4751c48a995078188313b8aa0b034a894c0c81b744ac144a91f839e6484951ae07155ca7d6ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x102809000000000000000000000000, 0x55069172410040000000000000000000) :=
  checkBlock 9 8 17 0x93a7dc20fa692548512aaf12ae146ad41028b0838baa5ba0e65b01452a5ca366a1ba8547dc29f5ac1c3748d89808f39a56124fa3422d2af345d5e0d297075419074a82132b96a549b2ea7c1729f25e6a09f35c4cf320e614aa356b05051c3e0e22611751c8d2a3e857a6d6a8d3861a0af4a8eb1d093c25464583aca470c24eb4fc1c2354617f1d38612ff10d4251a27dc3036e88bab428e3a709521471f468476131f2153edd10689ad445d5a15e8d5abcc1192555a2bdba0af9db74bf8ba12031d7cbe9726d6a8d9a902212a308ba3d1a4254645d5e4fb75c3038aa248a88191746a8c9b7080ae7b38abca128c09b339c55e509470310f40c33a6d135794251c240f335a7d720e670cac1ed7210f958e64547abc8326e2e206a344c23d021c55eb984c541fd4222d465793628c81a6c5195e8b45c28cee70937098f8579bc20f1742546033cee571722d5e8d8aa560a26a22e733ac8403ecacf6e151942ff4144d572eb109075416128d0309fcea425034147346a857220b3510f3ec642565b7f9058782860b091f6068d5191d00fb1792a366b0322617e852561e11ab925607055788921427b2581a1e1429584a3490a1292b85531f11a38438677175484fa128b51857cec2267608f9bced5e4dc5c0224deaf389470f9d811b0f2baa42250a4a936af8bb860613ea313f130e1047cee6a8d08f46a555f170af8988ccc6070982c55ba9307593f3509f57a6e0a090d0ce2a3142126af3f8a14dc7412a935794643d360958aabe2f052a5bb01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x114809000000000000000000000000, 0x5506b172400000000000000000000000) :=
  checkBlock 9 8 18 0x7baa4237034eacc2bd661eea30f781ace467b0af4481bda6b90f6b34ec5c4d88cbdd460eb330256470981bdd66ff11b7f828cb386bbc4254642446a3d3a16a9b2ce2f038aa3e1ec4550a848ff8188aa1411e9d91c0d6a9b0ff426464647fc251581a8c1d61209b5ac8e06b37ba1c3dc8b845676b57b81acb6215073b53a6e0604dc5e2a06f41c5c11790a0c958aad53a0f23acf4216769b53c0c27aa708525ad67604b9dad6264ae121219da9c4d9353a93a27b3b8aa3e8cad50981bdda69f20e7b93b87933256f77f85cc948b4f895bfc2fe460dabf2be128992b12a0ea92984a995c25137fbdd661ac0b942cee1b0f10d95936ff03ec35054e90f5490f57c7c0f6af27c519f6764d8858c87f9d612f72462468d51813a61878de2bc6f34ced2305495f0f2cc599bc7d9da36661d447e563ac8e1221ea911a22411e6f2da355259846cc55e4fcec1f572579ec3080ce8398c3d5e4f9669b8bc540ea893e93b08f2c9a5194292a276f747e820531aa14954f823e75a39fe5313b42c64d61f41d6422e62a13eff2989ba76618ca149506f23e2a4295e418854f90228d2a893d81862a82a42243333ca14144ce3d93e484f230a5536a78184da9ca310995936038a2d3ab98bc1c41891a2f153e808937cec9b8ac5d09548448854fc54479ac22f0f8aa6d4f030839be420fa4a96c07b3bcecfb152761d47d2357e47985464d93e21f2509f43e566f1364ac2552085224b73b13e9b53bdda693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x110809040000000000000000000000, 0x5506f172400000000000000000000000) :=
  checkBlock 8 8 16 0x3bcf304550ad340d36f7022cd27d79882cb5a63bc3dcf6d31238791e7784aca62a7fa0a9b81a7412af35792e091c3da69b2bc1a72f48d3612343a6cf32bd2b157b859bfc4a56607fa6ce32923cdb0306d8187fc0d6679c243790322677599724dc540913d9362a2069b36c153a8d29c276f78182531981a12a712d12a8d0466368381a5a9d37c55e61198ac148a821e8e5b4787104b9092b1547d0611510a47c649b9d96d4f0313b8982fc9b42a349d0959bd1a041d1cb7434ec0d1f8abdda69f09f29e06122328fa7b84848964951034ac8c2069127cb213a654aa0e2a10948a9c4284a9b66a2144ac55097b88c81be0a6d4e836cd4ea830838aa560679a7da6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x110809000040000000000000000000, 0x5506f172440000000000000000000000) :=
  checkBlock 9 8 15 0x9358849aa4a32c62e53c0c1bd663d93e5396319021d1e44c0d465c845e47034b56607b7793f0324c1df2381926b34080de8f8197293020e2e6f8183ce3b2b84acd528d16611b59926172933dc8c9f81a0e40c4256653c641df0354cb5e69708b91a93838870b6a724dee08f43ae4b11264ed1b4192a11a93589361ed660f6935cc5c47a9e06d303d9bd264f8b30b30fe9399c5427de68558812aa9232b149c0ca38783fe06b3166b102c4df034993645a143ce122770313341bcd260df0387877a6d3d1666f1071725a2cc49a3d1f81c2647154684b6463fd26b3024e671594846a6c937fc0c1268b46eae127298188d0cab329cb196bcd2e167231334292a2362e9309504d589f526126589f64653c0c40d7251845ae4a3468a74f96228ca79189508d8aae44aa7c7f49bcda70d041d268b69811726c0d068111749a5434d161a6870d345a4d2ab9065249220df174091312a6f49ace2a23223e06d35390334c950da09a8324d464a86f0f69344c41d2695698ff1ec20cdf0309ec0cde9359c5c4ad2a13e8351889cb43fc9a899df0359c256305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x110809000000000000000000000000, 0x5506f172440040000000000000000000) :=
  checkBlock 8 8 13 0x212af16615eb310616657c0e12172d344d169340c5440d6611427a7584c0caf518309ac16cb320a0c3d8bf309c487a060e30334cdf0d49ac42cd624494e1660deb328d1315026e67298184a66684c0e2a9301dc970349899a130359ac51a08d49a8c21d3610e830e28d10757887589bc11ab1359727d07b44a9d2703878851465496211b158ba4c26d4e136a71f5261627d424a791c0c4f89309346aa4b927e2a246499847d5894ef3698af09f81a9c49869a4c146d349c5d0929e3a2cc579662cc9cc0e121a71d8ba4d1b150de11b093b83790945ccb0341d6606d9a8de9f1098fa068b9947741c4ae3e2127781a2e45e0e9369ac60a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x400100809050000000000000000000000, 0x5507b172400000000000000000000000) :=
  checkBlock 7 7 13 0x49c4ba9d1908d38afc4e91a09d9ec9cef2990d8c82152e4e91b1b5f88dafc9f042afea30d3bc5fc0e46830819bc254bf429c53e13e8f2328553812b3521a3c8ca9c404714fafcf61ac17e8d464ef81a74214c621b3526abf464e29f254778e2a741bac37892d1d0e0da850da40d3a10a6d9a885274de830fe43875cbcf339a553e1bc8d923119759bc9a46d1989a1496a9a912554ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x400100809014000000000000000000000, 0x5507b172440000000000000000000000) :=
  checkBlock 7 7 13 0x34c6d030ef97b4c40d135184a9bc8d1223fcfe0de5b46cb4a3c0d660eb40a7c1fcf623a734f9229569c5c3fd135988d7993575813eeb4ad1d3d44da61ec9b84fb4d2b2d45ceb0699b5020bf3698c8d9b9df3d08f44e6a7792b158183fd028d1233da26d38fc2407998ceaa3215034b81cd2a4885b8b9bc10a6b1ce5e3f9de81bcc3083cdd6731bd0a40a7da6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x400100809010000000000000000000000, 0x5507b172444000000000000000000000) :=
  checkBlock 9 8 16 0x13d20a3d19057ca67695afc4388ca4d1ea300fe06bf49946d304365ab34b8389150d1a6244419b42a323166ff9aca60725499bc081329ec21e06b323d460f6bf0819d6614287b10aeb8ca0e5fa0c134aa1ccf61024d7594689a3d27170eb4184ae5ab32052e47881a04af0db1922e8f10f699fe46425ce2ff81acd462072521e27a6d246929dd19818bf799ec1ae0679839914e21b47f09a6f5981024da3c0d1f2b16647a32eb49c2486838a4c49a0683759290bf7fc6c1c64eeb40d6624c43652716993b06b5fc6411e5530a344990f1230341a8c2fe0643d2d3bc48c778e3292ac0cdeb30efa3837c0d2609196c8d66131244de24430ca527035fb4e4a1a68148c34d0e48a8c0de7b69a2613e42cf5d69324623546041c64b7030593791aeb49a3c1272f0489bd064fc6d2b69afc3d819606570d27f20cde16495afc8d20d26b38b81051a11f035f9d693103939de206f324e2ab30e2107279686f1de4fa0e06041bce4f2d0935f9061bd1a77c0e7a12691a0e3e6d17e2cd2e1deb346424cee41cf606092afe06938f8b3077935670347c8338a06129d11a40c4ae1e9327da613a7723a22b0332a0eb310a0f6774993b77821e55499dc6581a0ed33acde0f6eb0933f8236067b22a819d73124f1d37acc10332cc51d3787b0f6914753e83875a0f2b49b4e2e226b33cc3ad3ed326a7783a9ec77bae6247a264c5132762b030f375abc1ed3f1f26a6989d4b6061b52624d5e1e681cb4932be2a12d4fb4e3f2b22a2bc930934ec55e68f83dc8c1e64d95a4da67784a54a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x100809010000000000000000000000, 0x45507b172400000000000000000000000) :=
  checkBlock 9 8 15 0x46afc3ea5527030878de84a3409194a3656bf1f83dc3e2e10f09083cb656974aacc40d1a77812a6f3fa5c213354b92a8d091cd49512285469de8c97f0d59ab4b50ef8c881a0d7e6989313f9687f49b4c24e0e81afcfa25a81b4c2360680afe2e091cb56649a348183acb4935492a970499165a81afe121a67d0a93ea124b897a0cb503117698848fb190ee4b506bfa385f9f44250694cb477a53039187d2123e9fc9f09dc648d41afd27151de0d2d35fa3a4b62e34c24da63fafcfa85043aa412649848fa8d9184f903849847d2760fb3b3f93e9329da69586884a4491843c5606a3011b2d8ad2495436122241fd0a819de7f9ed4e9713e0878aa449f3d88acb50312d8aa3281c2566bf04b9de124281f51b492049510384840c25465b22e3ea762a25b090953fa7c81a9c25dde3f97e10b174f9032154f2386b4d5a04f93a69d64db031033890353bfc2563615f271fc17f038db4e53010834b92734d2246881a7480a7cda1a71749d2b0912a4e87110a48afc7d24e952e838a9c42afd0314eafa38a712a9f40cbf9182d9747d08ca44ba3e9034e9642752d3291a83a550640c4a8274b283106952ea7c4492a42a9da71505392c4e94e4bc645f95e8d3d85363277a24952744aa344a93a778bf4692d060bf29e2a40e322fd1a7b03e9a4858a89717f038c88da9dde46a0c29c9f8db4e462527f12e8d7fc356af3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x100809000000000000000000000000, 0x5507b172410000000000000000000000) :=
  checkBlock 9 8 16 0x48e131534cf7017e65a0bdd1a2fc40d4ed34b453c64204938b849afd728d0a934e5a12640a8c24e12a946c762a9d034d3b298e869869a863b097b88cb4c1fda60ea89236d31ae121431345a34a711a40da6508af2851622d4f29028c8b3ac252e4257e5085388d50c25a71d8aab434e7a0d35f87350a46024b481a743fa4e5cab62a08396a070d1074192a2e4834ec548688ca0e5fc366a9181a55a5b20d0969bdd1ab503fa14f64588569869a441fe6e85022cc7378d9d6a109acde361a703919d41071b3f9a56a0de69106d340d3a284b91275ca2c69a5449856cb49345a060d356972690b9419a7035aa74699061a65312303464465060bb1b45a856a4a8256067b22d5aa7948831352042be5644e0e710719aa8572930aea4d729d2b44ad1a113254eb2d2855a22c205724d5432b15e9549840a351908d51a4d3b092262350638857cad074a89aa0cad25434d2a50cacde11ab911a34cb469c0d3ab50d320c2329ec9eb2b5254ba4092608b9e97442ab4959a87b34e06a78a85c841a154e49a744d4d3a28419d43ca7aa74291b0389754e8b3ad4257ad60305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x300881400100000000000000000000, 0x55069178000000000000000000000000) :=
  checkBlock 8 9 15 0x10b2dc144aa9c6f0952954e82a2cdb10f528a907f4fc8e4a9689f3cc1c4de91c9e0a9b07d80a12216b722cbb085bbe461530f09f3fc8e369b928389842da2c3f830c4d453dadc43e4a49d1606f2964a809b6369b0fe091a6e527f92a12bb8299449409337d063b0f7b8f309b77c961616e49d2c49aeca905bc8d76282558ed141df2d97a1687a47258483fa6c499253bc834d9bc49a2c20c893d916a7071459de22506084a246f135b81bc5f468e32b14c7724a0a67b1de2eb7498833bc24c8b254d98426d264185ba4c30a0e4a26c5ba4c494c28384aee0a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x400300881400000000000000000000000, 0x55069178000100000000000000000000) :=
  checkBlock 9 7 16 0x10f116f348d6e9d045a756e18c46de68b24d5e58a5412679a24e280845c6c49c3d174a88795c23a8b389de8924679a556e0fe711b47340487a0439a556208724e5325246499e67f1e68b52893c8c7312779a1e91adc3cc9393a9421c9392aed3a9b15e798591175ba2495398d64980e69d8ba24112734a93a1132377ca481102a54da9c2364a54a85a549f458254e645a7caf052c9cb786902938b815e534495c5b91b79a2c9310a24c8b2995a8109f91a2606749a253d2b64e10e4fa1b23116818590b45d130cf23778a2886c9d2345d1d22a256e73539e40ff178984c6124539881579624f9170c2205261dc6545abcb14a80c2739ba1a9327c06139cdd2709568b110956a4a58c2c16f2377a4a9d21e13f91adcaf09357c3e4a10f5798c7345ca44ad5e2bd168b88b4aa0206f31abe4b1b1de246b70699cabe4a1238d9a51d0b78ea4e2e1b6af2dc7345c35368d0a5212426169d5d8a5578a1c3c42c8c87a4709091cfe1b174d886a6c496160f71377c247781ee1b174dac421a8d3289526d02af0ef0ef3dc5d3a94a1a1269b2764a9f30893a1e8b813ce27f52a6c43d36498db3bd3abb07b8babcde24e42c34812748584ebce4e8ba7c426168789b40a1a79abd161168529452a7410252a2c9d9b9518b889a1691a75de3894c4fe6a13f358983dcc62e45a1e21486c5c9f08127a2e4e1168527e162741ce268ba169193e3377a24214e640842c8cf38683d87b3888b4494b550f6854ea6d4e83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x300881400000000000000000000000, 0x455069178000100000000000000000000) :=
  checkBlock 7 9 13 0x4d4409090ff132561aad2740816d9ac8081b4ea738ea1a8954adc1072530844a0cad84a7c2149d928b702726d38c6d3f2580a2e404406364ec961213a2373f06b34902b79287d4a8ef939cc127091853e8586a6c1b686abca946852ca54e2ec9326c1531d499764dc341270d57c95ee1235da744fc9f8eebb4e85dc8d1786a6c4e856a4c80a6d0a2164356e9b274a992a36130f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x8100881400000000000000000000000, 0x55269178000000000000000000000000) :=
  checkBlock 9 8 15 0x1bd5e2554abb12b10956bfc9d13a15e569cc44aa66b1949846e469f11b87abc2031d7f9358ca1af34d885ac4202738daa41dcd69307fa373511b4750927c95629b0b63992594a3a11d9a8e70b137018da7c1566a08985a1d521941d6128eab53e589371961a348989bcae128089ac0423cfa848469444eaa47d2964b0b4d90b07d8581f5ff454dc95210891f616495360fb0b09d92a029b2d89b90c25760773f952a51018da169509a96d1a405528597626b1b4fa244a84267eff42e4a194ff80a6d8601d5270956852a4cfa47626f30529f40ca5399bbe169b03d9961246c7b3781d55b1d23a85abcfa0af3e95b3711e1626f92c8c07b57d04fa84c4cb611332c252590aec0f38ed154a27c9ac4d121f4814db0e3226624729095214c2632964a9b22642c9b8e885c76120a53ec2c528214c23ed14ff46e469b92aee1e9706f0612d90913584a672b8e8424953acad3a9327de62947783be36949f50991cd47f94a3fca5998529fc29a3c2a6369f91c942131d7fa324ebcd36077a6c938c9f4918194df2347847c2dff0924606f91a5c933e813b459ba4c1d53a2247547c8e131d07511b918c67fa6c953e8f60a926cdf234784bc8c4794584a1e7fcad27255d8870f342e6a970a54f9364945289f21c979ac2d07404cb2912e54838aa5138c92304ba1d3f0b9283c91297052cd4b69f11280c8e3b1b1235d83cc2cbb153230891f66e1f64a1e65b8ec652e4942ee02929bc549dc25e4b194dbfd86a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x1400100881400000000000000000000000, 0x5d269178000000000000000000000000) :=
  checkBlock 9 8 18 0x4e81955e41a5d02087a9cc6a2a04040ce53531d4e4b1b036d4e4a8f28887a0e2e9b26e027cbf3744a2c9b053c2e6e1ed0b4e84ae7b370a79ea75166d13a274894f9264d9fe4e22c06b93a4e6e8588989893a6dde4911995a26107137788b2468344cef9f96c429124184dbfc9d509fd2e1fc50a5ca709750826ee79ac2d4e8b26e3642c24d1313049c4cb644c89c9d2b85a0425d4f1b57bcc0c32b50885a7c22437a84da8b29c08932a0d3e7f246285160caad3fa3e4e0fe6523c22d3e859368923411e7f92826c928f4689f96c7fa6d0b44ac4217373284dc8dfe1138c936859968aa14b829cb1479372512e44d3e4d91653a2407f47ac52e4d91656a3449ca23fd1a4d91d4ba8636c3044a0d163bd134e825e2689578b703bd3649c9d3a7f9fd1b127499068b2261e6697f91e217231def30c31332883495131453dbbd0b4ea5d42db041a76169189d27f237f8af1de9b09b37ab42466156962851264d91942c9b3bcad4b906891128988f85889a3dde5b93641a7445831a2c1de634b9167b3290612b44dde7b04d7f91377b0c1bd1e44d3a1167b32d0512a1a28e725c20d624d89717d5a850195632d4b93657a2415a4d479fe08f89b6cff328691b636cd31320d12a13f82266595cdc41a744080aa654e95f532850691c2c1269d50906b71024292610b9cd4d3f918206175341a6e1ebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x4001000100881400000000000000000000000, 0x45d269178000000000000000000000000) :=
  checkBlock 8 8 13 0x9fc36470f06d9768fa989cc8e370b1134b899cbd1b8c8b712e13b659989746db66183ea0ca15dc66162169d08399a8450b0dceef1b661839ac536058d4e372308131c3c9591b8ca1e2327358b6c9312312d46a6d195889b53b0c77842e4665465620779a65a9d4d8fabb4b80fa6131c3c3fc8c042e370f4b98e6625d26db2661f487a4643e32758e88b1399b93613a9b3be5b3348cd2bb101458ee11ebb11e973ab0d42ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x400001000100881400000000000000000000000, 0x400045d269178000000000000000000000000) :=
  checkBlock 9 8 15 0x5894f33044bcd36af12316f0b4daec22679c044dc6ce62569336c22602c33f80ad799cca986ccc44d864dc6c21a832a5e6af8ca3425f01898b113795b0c3be66db7f84055e569374599422d524195a080c766ea906b44e6ead39853c75fe75798479fc0fe8d479770b080ac4caff05693e65214c213e654490d3fe02f303fab48094ec324dfe6da26083a29cc813fd1b0cadb799d646039cde173d102b10ad13356bbc839e820d5e54bccef4496265085a36a7619766d818747a5c4ca5a36a779840a9cad0ad85aec4ccdedb779d632970a79e93d478405366d89b24d76517f8bb0499fc61a5cc61fc935dbfc3f87f4b84cdde6709e8dca27f5da3cea05d9ba5c0be9f9ba2c1d50b3183abbd013db6c3fe467987fbcc42e329777a6c10b79cdc9bc051644d014bb0c4de1646e0e2667d11edb30dde20e8d98d2309726d1245b0dfebb32a840af40a5e8a0a177a5c449429f0893992ea78d84ba9c9ba7ca1418509132713e20d4e4b9cc4b885c854e8126e2a48510b3aa5d4e50c6d161527f0f6971e6112f354a2c03ac4d529722de71b6188dc1c42c99c6dde971161194bbbe3641a8576e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x1000100881400000000000000000000000, 0x40400045d269178000000000000000000000000) :=
  checkBlock 9 8 15 0x971fc91aec22eef6da461427f14e77a5de69d0a745895a5c8b61877a5db623230ddea15dbfc6d90154850c842ed427f4785baec4194e73bcd3a12723058b0d1a14ea996a329743c4b91943db611e976184e91f234650f20e8c9fd76a17fc744194213ae71864ea84da232a90617fa84b13e84657681054b0d02569194ea5e1a3cc10689a5caf79c6423ec32ee6e1768f3ce26a913626c3db6d2e25c30d42ff39d76ef0bb8c845aa42373779c648c9feef43d2f0d3284fb9c2a54e4184e9edde97022d2b44bcd2e0ca95a5c8b549dec313a1fe7f50858bccff4bb6c23d424b95220e463bdce0c34991e3fa84b17faec288e70fb2d145525b8732ec4fd2b7fa5ce78c83fa3c9d23211e9761a1620e932248f2dc5b9fd76ff50c74eb4514e246bb4da1609f4195a7512636d370f4682030b234eb1d053a2dfe13a9b49de60db479d5df2d1014da4e85c3d2e14e549cc49cf645a749392e45b0c48d5277aec13aa95d90148de685c75ce85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x8000100881400000000000000000000000, 0x105d269178000000000000000000000000) :=
  checkBlock 9 10 14 0x117036a854b1b014e728b1fd42252116695294c5294395c8c428614094e634bbfe4a0d22732330a5c15d024e54a8b1254587b1168da052ea712a4e52992cac10283a9c5e0a9b23249d3a5490206f91a0c40a2d36113949171d4356e294b716e21a77041c2e7a654b92624648e1a974dc9602142216ad2848e9be664598c2169722e669b24a25c2328933aa49b8e90d0a933c5c54c951a937f823b5357936184974ea4c24e9b0574dadd06294a149a2d130b721a8b52895abca54a87fa3413b3994add2724e85a5d4221a22ea6830a9a355e9304ba75425bc8d372502966eb741886c9d271782b6c0db8dc742a64614b2341c34fa43426ea6a1cac8309d49b6c08552c2c41a6ea61427f2dd268b44e0a08724e4609d2aa6c4a858a1c52ca4c67d22d070d113548a15b93612b52912569e49b86bfe6612f292470d2a6216a191a531b10b4aa320de9d03fc6cc237c8c634d837a5c8b1162567f22c6399a469b24d42ff04ea167a09d8e9852a36c4e9233283193b3936cf44b4ca4e92a3092742cd32b508378812362061697284c6499075313a2544a9069d4b96e1fc835081fa74871ff2b434df234dc164abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x400100881400000000000000000000000, 0x905d269178000000000000000000000000) :=
  checkBlock 9 9 15 0xaf0a136a9c18d424d43490152a853e4048e94a95578318e2512169714218c52c6489739b54e8b06940a4618d2350814f45a984049545924e6af4752e089579c424e6f5794223e974a84bcfc50852ce4df4f80a2c1169d4ba9de69b04abccde284f345822d129711645c319e68b24839d2c6f18cfe9557b6c9b8970db4a883924655084de17435298c4e936731370a532a0e95224c64dd05160774ba5448d2e9b2844d9426d12ba188f91a267f92aec739251c4a59aa560977fa3473c9c1bd164ba6d0b8e82026137a84a51cebb83829c9f3c9cce72849712e254839c49b50828a554a8b08f5693e089838ff8ea843ca951611ead29422516a126d7626d0b4b9268a05744a9c8d0a54d885c745741c26b0b9b8e24da026150a2c44ca7a8842a9ca110aa59aa1a0ee9b8ea5cb608973a9c9f11a39d4509b3b8ae2349b379854211f0b1429b52a2c0de8b42d4252880a8536bb368ff1294aa9426a8f56847cf54ae71bc2353e4d88f26d4a589b412eb14489f4d87fc5d0d5694a25c3ba544ba6e4a0f2a545c74fec3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x100881400000000000000000000000, 0x945d269178000000000000000000000000) :=
  checkBlock 9 9 19 0x7d08586a02f34949282b4e68f7fa0ec336c4f822ce33515f254d9b609b99bcd0761c6414adb4ccfa0a55169215252d952999c8c3eaec0d6a53eb6e4a01f6a3330a0a9525a48466a36599852a8a4997c8e169b09698c6956962928b1266a78955893b23378a29ac39a46ad44cfadb8691f266ef4dc9b92d57a3a5492d0f74521426e5aaf2a4fa11b2d458950fa2321a4b19f89d8fd45de9b0529f66e4a9368b998ef13a112633bc57c652d24a6c9a87d8ca2d4e10b5107d53cd4a91519bc65870d798296170d23a2a4b16dc943f93ec311d799de22d256dcb6022031d018eae51236932526607f4393a9b1964abb0548810853ba94b14d94e5b42e4a1374927f352032142e3ac30bb14ac39281f55258c95b7190ef0c6a706953a2de64cc0a6ef34a7421cfeb15d80ca3aa34faa909592ac448666ad6d845c940eaa9a494e5b09b4a847512755490b2161cb5fe97044a6c99aecfa232bb1ec5287f91a6e4a14a22c974ee33357992311d96b0cdb048e3a4d9f4fe47916bb8381f64a7784dc9586973cc0fa3fa6e4abb0a904ac752531b6d2e3bd36153250de95242495361943e9d552976193307d31a55133bc4852ba88637789d4dc9412b219a9254db0d772d03cddf4f96825d4a9b0de91aee4a1129b12d92a2c1d64a9761c65fe30c79885b0e7a44c744d9762430b3fd8630c36aec27ebb36a6e4b2312136d1630cea0bb7fb6e4a0fe1e6976da0f653e847a5c61a4e958ecb602a103ea5e320a98fa2ca084f9c425cea50a9d1719042cf450a249ea95171d79814a7f48e3a7d13590a2c047a566aa1052c74fa1c512a945b0e0ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x400100881004000000000000000000000, 0x55069178400000000000000000000000) :=
  checkBlock 9 8 18 0x43c21ebb15e4dbce370d047ae4922d8951724aabc872fde617208546d4e1a1c2b908d5cabc9d4aa4e1edb3bc08dc3cc6af4a83481370f46a555e22b371374094a9f12d186964764e8aa55ce50c6d464992726e08ea54c240cdd1aa31720913dd0d5e09a96c2992d2fabd1a235433751c6c13995b8438656671721c32b2551aaf4983494b4988da550d57a34a126d470f6d83bd367b0a391a7c27cf64d88c98546af0812567224c9f244b9042a4c9f26cd30d13798972959684997c0bea33d8c6db0774089ace48586c4c4d8811854649a5485ae55e8d08f4f8479ec932149b2741269f9393609d34a8c9f77cb4daa175c5c09779a6c738939ede6a377a2e1c30d8786d09539cc6a327c86887c352a4fa6e361029b034a7e1a2e4438734fc8ddf2d0a340abdd6a7216234fe50830cd5462eca30a373a3c0eaa37391a508852444d91ea139d77357787b42c4988f73936859fc20e93468f373a8c5287f738e777aed2a2e407f479372d2ecee1bd0a22a3851e07f2e98d772b08d9a94aa373a5447d4a13539974a302e66a7396c8c3fa951a50a7e36c3047e9613970cdca78da8dce24c9b14e89a8d5e142c308d35850b0e3685936f311b2e51aeb1452e451c54eb89cb40fe8112740a4de62047551b9c5192e8d91b75824e93519424bbce6e12e8d1fd0b30d720a393cd46d142102a33ad1aaf89cac859362bc9b91f89b9d4675c5d3e0a14f8a14d84565a73cd52ef306f39cfec304b3fd4226b2d096a103da048fa5b9e261139aa5c4e9fea109d93b9de6a31150b93dc4e6a25e3e044cb4eb2b44d4273aec44e5a26ca350baddf09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x4000100881004000000000000000000000, 0x455069178400000000000000000000000) :=
  checkBlock 9 8 17 0x9b34a04232875d87d5193653a9449884b0cfe077c5485255e613e5b619b6738d83bcb72d054a4e6b0903f9f6924a834cb5df155183eaa4850c22832d4d946ef09b42a6b097581467d79cb4a525a1fd4a934543ad0b7babc2366d9f66a709158f8db04939a6c7bb0ceeef8c8db0a98484a861215fe673acaf6da4c75a6c10252c6cff1c2db998938b8a984a8e1e8d11b26adb11b5d94610b356db85de08984cd49545429e3684ac52979829d37330956d936539531b099bcd36215b625ef3052d3ceedb28c0e6db28d1b2d8dbbcff01dc932a66a8d2c5e709919ee093548f36dcdc8491f70962058c7e669b266bb266db3bbbe3209399c74126a38983866e7d12a13732cb5c3336dbfe1e9721270893469098a8bb147173ad4a05da4d02612c44ce531509f759b65d87bbcc3fe1edb49a1419db63fd76519e6a52f810e4b94e3ef33dc4a51a939c21e6db529a44f847a05d613a47a05761d6f36da14385fe4cc21502f77985da66ff6da4e6e08d4b895bdd26f310b47bac0fe9342ca9385021dd4abb0215c2731c30fa08a57f9e675b6d72bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x100881004000000000000000000000, 0x4455069178400000000000000000000000) :=
  checkBlock 9 9 18 0x14ea50c391a341366f29dfe7ba5c09d519771b83b9c30c1c23fb9c8d51811e7346c8d87078d88508d26e36a1465ee1468d39c51849bcd2e093619e6759143cceb96cd51a23d42750f37387324d7e4b8619d5428584a7c13b09075a272b45d3aa139d2609384a5c28612144792860e7bc6c2132b4982fbdc4b87d43c6d42ff518e72842866a146a10df0f7f9d741051a8637330a309bcad2151a0e17d3a9350c257621ca300cea395c2526ff051c1e36e76191f0359d61245c286128f75a4c8d850c6c7f9ef13449091d65f1fe7bc4caa12647dd70908bc1cb6849431b0f77983ea1e36ff3a843d266139d2aa3050a8dfe1d57239c07d1ccb73551c1cff8d810a7f35a3723217197bb0d1a01d4519aa8dce46c6d0f1098785192723468bb5fbddc2a9021d42a32ec22e8539afe0e11aa307d46952970a93992ebf7f85ca4ca294a7d1492a4fa0a13194649aa50b99849c662eff879d6db030ceb3346811b37a95766330ca9508244fa7f14dce236a330c0a18da8dce859368d0236759aa8c46d2e6191b51aedceb18493329c3bd4ee730cbf04ea5d625c86511a28dce5f9431b17eb99a8236365c9d4a10bf5cc755228c1027b27dcf1b2e4236a373ac5df0979a1e176e7028dce5f972811366f1134091a7d9aaa49f23a232f31cf1b2e66a03aa8e36e72e439e362e5e71d54c241ce8127c9551c5c2355214646e27358c824576951260eaa38daa5cec336e0e142bb28c50bbc5f851a363a232f344ca19a89b05dcdd26a3548a177c241264a9cc24d2a7f28c127379a946a90b93abbe4626c1950a90a7c28e36a950b0def15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x40000100883000400000000000000000000, 0x55069178404000000000000000000000) :=
  checkBlock 8 7 13 0x573e91a48c2d16ef020e6b3d4f92af704fc9c51bbd1b80a162144684da3446936a14fcd44754321136ef7bc8c41841a2cbb83804196e6b3386bce3e08d86c1d2603ac6cbb3504ccfb2945846ca5ee47bbd2150c64172ef429173bc1de911dcca093aba2d1b3508d9748d45841c2d2e48a55421074fc6cef08b4688b77ae63f050a94597602ea55168d1490ba951dd16a98d9173bc1466b4a9168f8083fc6c23e3a08da2e567f28d1a95097a2c8f9bbbe0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x40000100881000400000000000000000000, 0x5506917a404000000000000000000000) :=
  checkBlock 9 9 17 0x215370d39c0b987b6e470114221aaf3bc2a49595a4c1432b3fa6de613a3de1b2500ce9d739430b99bbd766f10f414fe01c51a8f2560ee72bd4649826ca399d2447d470105bcee1a10d33a4d730f0838fc140ca5cc3e0282afdb71702052eef2544aa4de617e8528425e1a7b824ce30d142ef8cbcd0f4d854c1cf71ceef0bf0a92562ee7838af7ba031b04dcfc4dcce3e498a93be324b846aa57e405cef351891a1ef724615f2587842e0e818cc34146f75f851c1dcea906385935226a142e3213741c2dceef5d892a1423f490b73bbbe1a06951c5e028d046bce671905cc8c28e471780c3c1372379afdb67d02560b07468549f445dc29512b053bdce08f99bbc285070543e160999067d50813b5799a0dcf0b086c2d064361e11b9accc9373c1d0112614273c2ddf055d93313541c1d0b098c5e030f04ea0ca38f927041c9e8651c7e0e8da16578a30f2af8bc15b610d3ea344a66a08d8fccc08183c2e66af869b68312f3b91b50bbc36d725092a12b1b3bc41a74ba102833bc9d26c4688d50926b94f88d040a35729f0b950bbe9f051de3bcfa4aca93bd338d8ef099c2e42834153ae779a2c0ef82a153611f4d84e9030b10542a6c637792a97102af0932be1a50848bbe0a2671b25e9d73a2de6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x400100881000400000000000000000000, 0x40055069178404000000000000000000000) :=
  checkBlock 9 8 17 0xaf51929799ce8b20e1b63e11a8b73b0c2fd4628426e5cd75424d8a153bcca34588e8da83a844d5164bc7d869f09ba3c3852a8b738a32a293a2d864dc5c0a791a6e16405e60daf306f459354bb0c41d365fa8e3e101799469557c3448cfe5195e2be2e2342352b1f25c3cd0b32abc23a1b51b3725e8615e5379a8516db036d351622c2be82588a38da46bb44e1a5383855ea38b857926246bf24caf4281dd075328d775710a24649a157e4d95e518bf20d771f07fa15431704ea0ca3042a357293ab94209b869c35328e3e09d499473938450a3e9b9289328e2e8b6dc3c23d364048d9399ea02db5f83bd06bb3793e1069d1068f2e51610620d370d24eef538db22c950b94588b6da1437aed2622e42c7f6dcf46dc744d9160fe9b2ec8b3280c68b4f84d94db677a151e6d05ca4cde53a554211adb21a22e834a9bc1dd2a45d0b4183cc34819c88142a2c3cd164aa9d5eeb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x100881000400000000000000000000, 0x40455069178404000000000000000000000) :=
  checkBlock 9 9 17 0x3fd86519fc2a5fe6d9e6970976183e9fe0e09761c8c17723a7b6d17809fea122e08394d7679a15521febb404f36dafc9e9231160ea38cd445aa62ea314627aa945b0e0ee711623f4513a8b6d91309b42926a945c4cd13428a9465262670b46542db7fc3c4e81433f47c8c28d1e13747c8db64fafe0287bac49875a4c4b926bb0eec350a1e25c0ef238d90b5ca85194f88d2fc13abf4d9868508f7597625d86932bd52f70a330cfe3cc24aef3cd366d986854b84064a8554440526a975879ce44d87d51c7c79abc9a8a7578274ef3377a5c1529b798bb1465d9267d57986f70a9498549f5e6152777789bbcc4cdee8fce4ef1272707777aed06eb8c82767620c45a4d0adb2a44a45182ddb74591a0d1b3eaec204949e48b5dccc4d9290ca94a6e4a10adb8bc0415293a0846e3b415d8eb0934daec4e854d04a375a668984d953415dc74faf70933e845a6ca309b2aa024e9628d11a235368526644c9328cfa976d92b12e9b0973e91692a4d76ff87891c3c5d91f3b9522471d42bac4cdb6ff20e10b0f6d9fe85c5c5d8bb26c2e576937b9230779dbdc4dbcdd66f0bb2991f51854a8c9b798a9018d0b4154aec8d8935db6c09724d0ae12349b2edb651bfe1e147372e4837584da1477176937b9f57f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x400102881000040000000000000000000, 0x55069178404400000000000000000000) :=
  checkBlock 9 9 16 0x8712786a341061033d85954ef9288143d16bb27c45e127584591af321a10d3892a672567f939c30f05d4349f93bad722828321e84b857693065228da0849b4ca8d385064d92a0d3250f70921e20d1684b85765f8f308d91a3c44e1e5f976775b827cca7f2dce1106498459a64e1d6775b9641bdc21268d2dce1878779a48d215d70d0b737a55732d1de2b327106efa189511ab9799462e441d06a38b845afc1ce1670aeca38d820e672ed729326cb70bb4988d51a2c5b9164d926518bf2470b2dd772587887a4c42cb2bf07389adc228874d89f41a8c126595c820616594190b5faee131f01fd0ebf10e3f8e2a32ec146ef2e52544d1a24c77aec21dde92a8cd309116173614a4474b91c82acdd1324eb9a0a34bb043985465f828dde7b5d9a48aebae939027cde2e92a8c45aec11ab728c9e126552dd76272a320c611235b92593cb62f0f13616f170ef34ca51d16f253085bc8d76eb0a37790628c44e4e0feb728c9e1466530a36b21272508f77a4aa334c24da16f172a2172618b9d52aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x400100881000040000000000000000000, 0x5506b178404400000000000000000000) :=
  checkBlock 9 8 14 0x3ae46bb24c499e66f28c1d6b7799425d9468b0799ec212973ade6935c875a4c8105b799d6bf51a7c2853612324e5a9f47c24aff4592a1b4474e275235420fe6924e49d7e70a0e8173c6d460b984a34831462c53627d1a29ca324c2e51a9f13620d26959385ca356f2d11a24c8d3090a474968778e984854aa85d7170f35f8a31e69b234b93865a09b96bcc4baeca30f39b972bf8f83865a49a8c495361268b7096ebb87841a9c46e17411722050610b0f46a4c58824d1aa329cd25b842a3446add732d75c3416ebb858a308d8fadde61ec1068b488a151bcd0b53a2e1025b1ce24ee74096e509ec41c2c39c40a0e162dc41c7ca189aec5b839d02674b52e172539ec5ca2c58a6e4e11336a3422e4ee716ea151bce1249d0b053c5ce60eaa72de4610aa70da4a9d5062463b912b72e51b2d02dd7713228a3458a707b1a54e28c7b5b984bb368429ec8b2ec834aa85d6ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x100881000040000000000000000000, 0x455069178404400000000000000000000) :=
  checkBlock 9 8 17 0x1ef0f2fc77b9c4cc41aeddf1911783a1679873c2dde8d0a1838974f9b606d9e6859092a739c4b70e72fe0f2d051c5e0e7b884a2e9354a84ea28c1d5469f10f83b6c17eb9799b6a946c7412e95799465d84252ef3042bdd7ebb548a38b885c8c106815182333385a0ca35db9dde11384c8c106f384a16bf43db6b104192ebb36e5e26620506e785845d46e743e0e127097bb8446576539193e90b1470f7085dc244fbac2ecee77891aee13151078f8db4d840c64425029b385770f588b911942d768108b5d844c3db685854a6c44cf6bb77b845d84ab6c77aec4662a968ca9b10f5da5a329372530877b6c3be66bb3783865a87b6c419debb23e3ce5a54a6e12b14b9272a436d060e6eb948db70cb46d909212eb9182a5d6b91d64b5469b87c943cd36116f3518f35c820e5a246db3ccef0958851c646d8a3212db96bbdc315126071458eb549c2935c962854683ad6e4dd5485a14127153ea04348799cc22d526dae50a216f79283ad164f9a43ae4ab99482a5d6771466924c23db63b848dd67354a163a8d07d9d84fa1442a0dd611e8d1338aadd25127839e685a0db60db34c94834d87d23edb1dc1ccb63b80a66f3e8e643a3d0aa95dac57f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x400100881000004000000000000000000, 0x55069178404440000000000000000000) :=
  checkBlock 9 9 16 0x26c51b0ca706d1631d08d50a8c9b92873a842e55ef326c1fe7b5095ea34584d63e2c5cf5d06f26d232d0234dea145947070717fa5239e4e70c75872b07f244de08d73ac4a7285861c44b4ca23a7583a841232d2366a40b9d4717141799761c2b923a70ac4ee14e6f25c4b9fd0a518858a779a2e9b22c9ba8d5f0d045aed4222c309160c620e553f9848b46a85461471712e9f22c4b8fe1126f45ce6202633cd16055329131751a355edb0935d94615f1b11ab97985da84a37782450b579741c2af8d9728d6d81366f2355edb136910af15e659b832cdc46a8483b9e36a38b8912bca35390b023542b92c63b2b176ef1421729702ec9d424daee3b450935c820dce8d589fc5d82a2659aac4539626f1343bd765d96a44169220e147cae3a1432341c17e569346a8d87150172935dcb5162342c5225ccb64a057cae4a46d4ea3058a6e4abb8683fc8ed0c2055ee151c6c8348c938b82e55e9312d9c849a8e1a15e5cc75c2434e12e51a8b0af4696e708bb08d2aabca309357ae4e1958a325224ca386abd3725041add42285273854619c4ad1232936a357c5db70f0814d89b135958319c4814dabd1a2566d2354207b5ba840eedb08130a6cc649abcde0ef5c9dc22421b2d44a35465ca4cb1036d472d328126b78e9851e07b5bb6d72a1216044cde5e61419b616e8108d5bae52620417d12329368d0419966e869026151abe2e28c4691d23546a117210b799bd6e4a43ccee21a4f0ee5723686985371d0779cae51a42abd160e649c5c49a6cef057a0536792854eeb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x100881000004000000000000000000, 0x455069178404440000000000000000000) :=
  checkBlock 7 9 12 0x4d9867303ce364939830e36773f89351c5424d465887724d5293bac0c2f3a09723cd620b14dbcc77a16463bc186a93b95e8d2c4e18a9ee970af6d9760fb075b97293875a6c3e86dc1e3e4da8c4762620329759b6af469411bca706d9ddfe83c7436e0e0fe57b6ceb469f56209b58946db11a26ca36dbfdc30f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x102881000000000000000000000000, 0x55069178404444000000000000000000) :=
  checkBlock 9 10 16 0x1d70d00bf8dc7d2d39c9c44d26eb8490d040a449a2d9071f08abcceb93a4d169f25c434ca269090ff1b6128d994369a51e0c30d4d845e2b374340da409849f84a244350e9b8f90f10f40c2412d9bbad098ba0e8f49a8c45d1e0f33fafc0918bcdcf692884d04e2a38d8458448cb375193f1b051984fe42a3c9ca4ab975845afc2462e45a8c5c846e7a96ae4ff3f84e5fe8dd1d3d51c266a28c8b27c8b87f137518a30bf28cdc9f928a342e12610c68575a3c09b92ce40ef44d1e970951bfc1851624a7f0be615193f1b36a8443d261030f07b75a1e46e02a38b889a4c7308f97d464fc6e1222430c94496a6095c3cc325405d70d4d92d08936bac7988ec052544cfe044c749e497588b4947142546489170e2f344c9ea449c912a39a8519094295c891160a71d424a23493e6136c6d420de6303dcad2779a270908f9dde68b08996e1211593a36f31cd169f212488397583fc6e6aa110a1034b24ef33ac40c3e7a43c3acc640a140de9143e2f159582049b090918bc54eb38a4d72af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x100881000000000000000000000000, 0x5506b178404444000000000000000000) :=
  checkBlock 9 10 15 0x24ceb5ca840df253186f1728326c9375abc16eeb9b896bfe36a301073d5c88349912eb578eb049bac43cc71b92abd36106af47c22d7e44a0e26d5f1b01ee6e8920d5eeb51a0408b57bcc30cee1e6714055e9b08b1254dabd02a38d839a4c22526a32e4b10224c33940845a0d461e6419bc389068112b5ba2d36af75c342bc122af2522535d29e9195a4d72f3458930759aae586080a2d2557a6cb9073c966a0d28b06945b9caf40a8c4484349a5d5cb0e360af5ca4d23236479b48f89326ca357a0461823d47134991342d031715e0e2af24c0e31b57a0424e2a3aae5e60a395c4e5a112102449b636a30939473746ca2112af2e502f373cd612126a308340926af083578a320d0205f448e2a32e52717049a6d5e12349a8d1e284af8d9170933acd5730922e1e6435065cabc859a84bd2b46de651abd021e6b949a2dd69f02857251bcd160a15c947356180e6e7284da8f09f458ff518a389b0c26ee7519364f9425b8a15c9fef342e1227c086c5cb66d9188b4f92351cb40a330adcda5ca85d6ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x904a03000000000000000000000000, 0x550691f8000000000000000000000000) :=
  checkBlock 7 8 12 0x4ed4e812768fac4518a34488fc554e47d62047cd6a740cd42d6328aac606f34244f43b90d53826cef0d5dcee4e8a81ccee8929c15a51a24b13bcd429c95a2947154263e0da48aed1508953848a9d770d11e0ea9153ae60705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x200104a03000000000000000000000000, 0x558691f8000000000000000000000000) :=
  checkBlock 8 8 16 0xb908ba4cbb1d6428cab48d91f27c1a4de2b4d65d9268f85826cdf4f27de6a710b498256170956a348c96a09aa44b5a7c34de45c4a89579a5c26b1b436161226b79a9e3eb108f5697258886ac4b929c9f2d8262bb47ab40de899ea3e1a61a1128721a91aec055424eb279ea4a86c2d1ea723e4c52a4685d9bd3649ac4da04e4a2bb47a3e49ab49f08f9b4de42c449b61a11213d1d48937c9e166d47972a7024cdb358684ecdb4f0939b6168fc34deb148c145a89f10526a4c2427524698c15194781d613374f884cdcb9485270b5681bd360beb94989ac8505214524ee215029110b2173144e0a6d47ab5761158fc840ea42aed0b47a4420490a3d5a4da5410a4aa2b3709142c3616435369f5389522a20b3f4da3e4bc6c8590b065256a31f48c3562e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x104a03000000000000000000000000, 0x2558691f8000000000000000000000000) :=
  checkBlock 9 9 18 0x51a7e2b3b0b11631b86a2f1f08fc1450c853e4b416f2782c7e1a23e9f2862f0111b15a8510995a1a934a88f08f56a2421a913490a8ba9c2574549c5424e57094f8b508bc7d129508ea84893692a4240ea8b1ce3e1cd43275b96a9f80c2c22b0b56936126a326cbb09b454b5a485f4984b9272b20abb8fac424d464548bc7c9358a061a0ad5da047501d526ad286430b11f448ad49b85050484e65f49817d7293509371745824e0a27e7758849cbe52731478ea0a4163f1b043a3e4928e3a1cd2642a0424d02049ca55abb12607724e52bb4555a5b817d7685a3d42758e88922a39a4dc32113609b90ab4b11c2b59485f8dc5c47c2f91e935191b4ccbb1372d11b2ed2f1f0738aa4d625ac352b0711f539360fe9b2844a63e2b4a18587380c85164a422a4bd167eb111542c2c224b13bc1426d6229c53a851f8585b9fd1f80c5c102a38f840c1cee50c852a0a394c54a71214494e08945cd63e243298bc04948404ea73508509d6568b844a14a18a8e108108993ade3f2990c2d3e47c4a845a55464d96a7f1164b42dd1b1f5196a891124549aa2b1f4092a1338ab850542a9c3f88ea3f1b408224eea31c21178a9fcee955bac61af3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x100a03040000000000000000000000, 0x5506d1f8000000000000000000000000) :=
  checkBlock 9 8 18 0x172136a586c5c46dc227c1068b8fa961af30734fa2e13e7323ddf051155188aa86061465bc34478791cd2a3bc551a06937a6c2de1a8da8c46873bbc95518ef0849d6068f2555b1582a2400c63b144539ea56a5929d51e0b9829c26f2341bd065c80db259b97303478f33fa94a1458469fd2a1424d093c6e7a8312948852a52b74795a38c0c052a16373d9a8109819367a6d2351e11e23e068b9355b051174288fa361a2371f22e73829fd3f0b0a181848bce5a2541366b2d8ee28d130d23ce72e44490d518419fd3f294688fc34ef093a3dde771722361a23491a3cb977a8c4885b254e613546a0cea9f82c0426a15a7581ca42b51b0d4f846a7c2e49194843c0c1a4c29f9a89f52c35e61155ca548a91594a7dc2f71154482350638c1d360e1378247258fcfc11f8d9251b293ba6e0629414b1f5191f1dc47cef053cd034dc35de22a5f103849230d037c0c8510384a032d3689acb5031be1a65039e0b1b12b8bcb437c0cda06b818fc5b1dd1a214770df03869cc20725368819dc6f1fe363bc468f641e46379dd033ce1a9b0773683dc0d079687704164e838f8ee426066d23e2070b37a447f86add2ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x400100a03004000000000000000000000, 0x5506d1f8040000000000000000000000) :=
  checkBlock 9 8 18 0x22a7f07f85a4c159a2cb446c3a916771be8a4507344bcc1fd2645b9e3e07f799ce1267783d142e63e49a8e2a08f37a140db27a2847cdf451fd7210b450164df45939b47f47a4e1612b3fc5411551a4e3e1fe16b98ba542365b8a81c2772dc6e3e016cbf1f8da241fe36a779846c529b47faca1469036a9e4e8aa4e1622af3025526428ff453982264e8504ad14e636a4d1f0b95a2e9f119498b124e3e1727723c955d89acad1f0932fa7c958584593e53cd44254f1b25412b1f4994eb92d82e4ef1f29c1ec6f5d94e8f4888b1164992a7308b39a448f82267b0b4f9761093acf54f1b084cf54e0d31b06f8db842467a98c8d7646c14f09384912967a98c9e168f36c0c2ee5a27ca72ee3e2242268b3528c176898f81a63e8993a066d254244735389514f135d891cd62a176658196e520699ac544a5153488c914debb47847947352542da9c454b222a6f4794e2526f4883a94a8b4aaed72ef13d3b810a8f378ce9385837a140a5429457653bbc93489460539b50aa5037a560e938f853cf408f37a550b0b01454e9f52c7e361ec34a8c7088b46cae9f07794a4c488e11a53e252912e42d9366977a9c214538de9124d2ab10f609591a4e0e048cee4e6f77aee5a2268927ebb29c47cb65889322c6523e7a11ebb42cb124c95708d2949b42e88fbbd625d9265391e0b137a54a708b5d96253bbc348bb0d2a73794a8f36a46070d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x4000100a03004000000000000000000000, 0x45506d1f8040000000000000000000000) :=
  checkBlock 9 8 17 0xbb4a4b109558842a042154b1f0255634da5a4ca22669347c8fa96520ee9327c1b5214a90a5109b9984fa4d468d9dbdc11f4aa6d624581dd2b2b49891ca442a94213138fa24295362da9c1dd464ec91a76774dac5df1740c2ed1609590cac47c6f52a2c8a8734a9223686f45ca517498499bc9d8a2cbd269f7b8a723c5c88b23649d1e514654b21058a32a722cde2528147a46070b04aa6ca314689077459467f4688502f9a62b1708abbe6a4252a89016cc26f1fd362247f0d28ec2c3fa6d3ef71153490aa74081fd2a77a6d031173f8a49dd462f9032154e815889b01a51b1f8a917429fd03077a6cfeb10145026d81842d3e6f42a9d4af304aa6d6223ea911e8515247e1210b37a2e4e954984aa7c2153e13f1f4aa24b1096cd4d2a779827c8b449271f13f47e46bb09d9469224c06fa89951e4d926bb4a4b19a847a4cb14a9b42a54e0a236ca48f49c84254ee12ab12ec9313b93a9cde1bc1be52bb42c8947a4606e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x100a03004000000000000000000000, 0x445506d1f8040000000000000000000000) :=
  checkBlock 8 9 14 0x2142052ab108b42942085a292b2706d42c24236367f4841fd0aa74fc2c177133b80752996d031326c3cd0224e430b4f851ae490875409730942d52f710b499364841727537a3e9317285a52bb45851c7ca2c2cb11094996317023cea94aecee2ec2e6167b9d437ca527214a88d05d96d028511f1bd1642c17e571f2328111a2da427ba16b9499d5530707f9a88d176b1738e70e72dc6cb902a4de8b429421fc234fe852853f0b7988597c498a35c8508932863b4512650ca6428b2521265f126a38ba1647c9390a545c8465ce7996d0b4088d83caec9340d142ecf296ae63aa98380bb28c75027724c284e632842e6e8d464fe235460799dca43ce7624e168190a7c24cb90795ca8e3aa93bdee09f4097277ca422679948795ca960715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x100a03000400000000000000000000, 0x5506d1f8044000000000000000000000) :=
  checkBlock 9 11 18 0x11742a0429c8b3aae44f827d432185bdc1355c8b9499ce8b90828b0b3a8b18dcac0ea3eae5764783c9bc85a3cbb499cf214a8e703ccfa42c9e3e73a0431a2e23e8b39ca3051938f27ba4ceab954c1c95853ae49f4292150851ac4284fa2e45ca4cf31d447b9e3a42e2e8b04863aa15d96207d2f8deb94984bc6ca323dce9523a464fa12ee747e361771f23572a98391d234a3172a903ec7d02216955cc85ee7788120eb94a6071512949a3e4f4b113b5484dced3e9303dd2cbe9d93b276a341e7e2772f4fc7dee09351c544d93b5384dc7c4dac4a78abbe2e81847d06b104acac484be379728b06d45ca48f28a2e93024e7b2f1967683bdc4f92653814e479467b27011f37289f4a79ed4411f3ba8cd4da94812ea747d3d1f04fa9d024592a276a7036a4e9b274794429e9b199088b10a27e32a7094cf4a28f48c0e1612a9b0838a9361444fbdd1b2564fa5c4a895a2d172049f4682d9f633158f90a7f0972988510a4ba2a036d367a818194c40ed29b2889125c40a3a8540e32a70ef4d8974284bd144bc5416dee8a90a8d1ee8a9df198f84654e9181ac5e70d0ef8f926027aa7429266d10a12a6d49cae169f3bd1e08f499769514eef5c822c9f49c2c2ed0a27aa72ecb185a44a310a1b483a548b5d82168a515884bc1d271f86816e1b1f13d8ba3e042c363e833f8949174351985cec09dc2d0a5786c7d4e9f8d87f26a234fe5188d8fa7c2363eef11e12b8eae63e23dce958a88d0a78d92a23e9329e1a11f49a2d725b21a018e3686cf53e575381d67aa747a44136b13289f136a78d8bb162215769b1364ec48c9e7a9aa9c1952b298689ea9c9880de7592c6e7a46814ceb3d27b2905327a93a8c364f0b479b60705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x100a03000000000000000000000000, 0x5506d1f8044400000000000000000000) :=
  checkBlock 9 9 18 0x10b419b40da9385a3c8e9230d06906536a7d1224eef47a8c89a36037c7cca9b3681de3e9b778932064b5034d9b424c46d070ca6f8f926774da44a386ac4b914e2249329e2e8188fa9cf70ff152068ba25e622e28d045b97653a44127173bae65213ef7049a9ca37ba6c24d47078e8449b440d2680842d0e3dd0b49a03353681e677809ac1de6a890777b87783a4e66a926c4487f1ac3f8d6811123fadc4f96e5b8f845cbf0749a8d1a23f07176097a0d14f623e7724d3683bdc5b91b09e9b83891425df17141a488bc1cf74991b8f832a46070b00f754924ee9b9d8a781821cfb492768511b1f40d024250302da0e3ea92440d72b47cee7f5bbcd620ca46aa48d897429232de3eb111e01bd72a999c7c8f1b82168b37aa4a32dc8f93a4c267159d8226171b4550a26b1b2dd158fbcc0db1f485155484d63e85aa49f4989b53824e6537a456303708f34ad0b40c24e168f040e16894a4da3fc344ae0e09f25ccb2d25a27e368d43493a4e3e11f8dc1d1d10749a3e2a0f386c7ce71298fbbc8bc6c1d4ee738e7389272712786c750780a8cbb040e365dcb512a70aec0cda1be5a12621c971267f8e896a1c85a4cdb450938fc0d173990723e23f2b3690946cd51d48c37a3e53c0e3607f42a3f1b40d2d08577885a4c384a2b78f891a033b8d90127f1f0938fc1cf396d141b63e136539073b24e13727819de6d41cde0f71f06d3bcb416e3f035ba461ab1086c760202f9de570749ae60a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x8100803040000000000000000000000, 0x550693f8000000000000000000000000) :=
  checkBlock 9 10 16 0x10327b0b09f216a19e84aacc9744c250104b9fe320fb1970ca42550a9b89f13f0323e2353e3f9c470c4e331b0fe0ee3facc3ba553e26f1944c8cc6c4666e89c2d2e09fa590a50c650923f014dbfc2853e3bd620fe97254a50859ea7d7a2841942469b34a7e6abd048d666b4f92e4dc0e52026cdab1818975e9674f0485064dcf54a4684ba844dcae7f5ea7e3611ab311b035c89713e3fc6c9ec24b90b990810a9f25cff1b48d7a77c2dc211a7f09b46acd210973e825d673546828a5c234ee36a6d63030fe10b194f9191193e8ca509193f9630b4b846e6b23046a5e46b14daf5ff250834f8ef58846a7c2bc0e520fe2b48d4fcd415d3f038d82b60659ca57208ca366a2068d949729f08cc0e52b37989f25409b2bc0cfb2913e2551f27c8d81c6c206953bcfa0fe9546ae5c31514b5288d8a28d1fd3e58830cd4b91414da944ed2ab142846cb68725c4a4c29f046d2a8726cdeb1296062364b9fc87012cfe85234a29f0fa0cf4b4d87f4b834a14712553f350852367f4da957a2142fc0c7f23e47d3e47c4fc0e526f13e056984d29f9d815a69308fe9f8f8b32544d9f49f404439466b080a54be8981cd481ac4107152331f215034f962a50fe2147f1079aa553e5288fcd43893b819bc81c653641c9b08d26cde892c446cfe1131b859362947d8c9952ebd7982674b3ba5c9f07f79a6c1ec691f4948fa894684a52a970a3949e69b58c0c01de275146ca43ec652e0fe9f0fe1fcfa4a8632cd12978582952938a034b4daf5ff0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x100008100803000000000000000000000000, 0x550693f8040000000000000000000000) :=
  checkBlock 9 8 16 0x46a849304b94e679b89f8dc0c2368d4f91b81a42f3102204ea4988523eff24d531d02165e9f858ee0ef1d053cd636106774dbce3e236a304f96ce29b2364ddfe538a779a5e070d07524c24e16a99a80933fcd66e89a15661529a84fcd4ef94c2d1b8a84fa1485a4c27d1b798ff85c0c99bbe1a0c2226f346cd42153ea50730759bacd139a8519d5531d50ab424b4b214b60ff2f8ff358587fcd442c355a0ff0b02161aad85a4d5223a7323a86821a733590b4b24d664496c42c79bfd0d8e9fd3e24ab109392a1536216730a91fd4a40d122424159cdc27dc31309b2edfe08d9bcea7312f859368199a9ca79299793e14532d7c26e12859633370859c8d0b0fa1f64253905ff251662ce16589125d83f976a5085589525da244088597d0a44ace6e26c5290b0b29e9786379ccd4f0d0217292a91281538339d4858ff3aa9c9b52827e6b0902eceb2342e6aff0a585c3424b099f853c36167993f89d14b61670d21a9b42e66113092cc0f35996e964da168113779bfc1665f798b3214a585c34ff1d4b83894f1b075399529f53c4d889234e6ef089858f61524b9d4a78dbcc46a524842da1693234ea0ea5b2ec4bc4ca744bfca2a36948529d41d4e6934f8484f29724c8d7fc9489a1622424cb624d767513f0b39851646bb3cd0b22623489073a590b5d9d66a5b7fc7542bd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x8100803000000000000000000000000, 0x1000550693f8040000000000000000000000) :=
  checkBlock 9 9 16 0x11a9f2544853f1d011a732da7c912a66a0e68d090a7e360de935daa427c933685b46ace3aad24e08993c244a84fc0e372179814b2181aed0b7f805b4fcf4ff9a9de84c2e4a42c97844c050b2953f1b1e626a9f85a02731125145492f358581e52e49c2d76ff8eaf42848d4f88d7789b2373d81849ceea10b94982e60e715093646a7c4ed1a2366a90aa63a1028527621693075429fca39aaa43fd261fe7542acc424499fe6e9484d50a7f599de1094fcdcef818a4cdc4fe6e8daa4b38ec54235de08d39ca449a953e5481cd1a4dcd421e360e6930eea33aaa41fe399b4eab38ea855a0ff131274f9377fa27091660714fbfc8113e931fe1c284ce51b1ff0336ac5372516610ab3216739b89515a16d2a4d90139a729f8d90b056a54feb303acd512061429fd5a9f139a4a7e42a6dff1d20620f2f859fe89814ebb9ba268941e122129b2ee020b39793f0b07f859030fa42aec1950242d1ab127e598ee7f7fa6e4a1dc1dd014aa7c3d893c6e0225616730b13d870aec7b84a0e4da3685a041dd2a46c2ce1626a5b46a24ea9290127e5891a80c9536ff8ea5c495660b7091cd290499b67b254f9de11280a7c112bb9b849e5f1b80824cb67525616738e9130bb56913094a427cb64a4a52ed370108199cbb49c9426a5b468224ea73548a725cb30892da7e161843097701225371d7fa857b23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x280104803010000000000000000000000, 0x5d0693f8000000000000000000000000) :=
  checkBlock 7 8 11 0xeab509125aa325c6dc2d1f3acd45991e4e43bc7d1a4adde8c93612236cb34b9d49b093a89332d66abd85c942347d9292a23e957982a2673ec949512e47ad57b0d24a3b877a454e2f4954b86d135449dd4705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x200104803010000800000000000000000, 0xdd0693f8000000000000000000000000) :=
  checkBlock 8 8 16 0x389d6473504b9a617251415da4b052622168712e759aa0a0db4b9d5c246c541d632135569d4195123e8eb01085902ad3aa77154940632f5367d85c34ce09345d7b0b10b32885c555a49b6ce61c446892a2adb3a92a5ec2ce74bccc4d83dab44155a2ec9b329dc82a56464b816616670ea26c1acca3e8eae15d9dc1552e9537826cca3ac94154cf1543433b9d17408136651f676154ea0ca9b80a1b350e13ba5426f3b328553a9073bc55b69108d2a9220552b9de4649891875829448d709020ea0eaef0c6813289da051a6b03b40c6dce07140c64468319961a04dcecc665234e10e19683ba5d762b871999d633352622a839944fa127194351b2524648c1d51b3512e46b866f156da8c0d6a37386b2364dd1c8b8af157089108a9d4d6a342dde070a164b3aa5d7a0973bb9c41e369db84ef01ccd6e79ac050b4352ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x200104803010000000000000000000000, 0xdd0693f8000000800000000000000000) :=
  checkBlock 9 7 17 0x28e7b190e15182448ab84f32b96c465c3234153612273538952328124a09b53cf60a09b53d3e2b2311a24abb9192340b9d0e4bc6c8a839975c282870a0a6d234815196b0d0bb0f69724e6e1354164e9b04898db682a169786843c640b6e72ed0e16d4e4b84bb85053dcdc2d415d2a5dc5497709b60da9526c4a863539369125e0b1b093c2cdb9a85da6c937084982ed13357099e6612e4dc2d6a06742d362554e4b98c4b936bb48c369e6f1e66d8de0bb518bb4a97a8707b4aa5c29cd627a569b4bd3d812a9721c7f573ce16495b6730a728c974563292a066e4550510544cb637a54244de16c9a9ce1679a9cbb14179a0aa30e196a5e365050514ee104b92735709e61b67d51824d13050ca829dcdb03b9bdc29548d4424ca33ec961b1f06743882843c1646675180eaa329e32e73cc018ceb3533a8dcf1540891a1c33835455224aa9c939054564648cf679a6c04dd462a7d23505709e640a8e1aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x200104803400000000000000000000000, 0x5d0693f8010000000000000000000000) :=
  checkBlock 9 9 16 0x28450a2c90865389c29f1214f96a970ff448890a6ff508117172fa048cbfd5a930fa17cef5984f6121e6428f5688da1cff01b4d33d9086dcf61256a3d4205b91d5cf30731ca3c2352b23e4a8cbfd3e11e4ba6c4784bc248f5a81a66a6d82a845088d438e142484c151ead08b9e7373291e7fa7d1211f27d5a7319c10ae14fc349893147e4a9abfc36919485055693648505495428f49c2c194479d423c47c2c86bcd164352e8910b4ba553e24e46a16752544a8849ec22e8d3992edb42cea8f46d4220e4da5485885a1c8da6a84a3d424f9d442ce64251e26b0b39d2e4a91b06f45a3d36895ac044652539810f0b298f642e367324a8cbfd0d09bc2e1a10b197f91942c9b8d95cb61c28f47c48c1ecea3e9133526b1b399047086b19d1e8584dbcd3e22e79a16738f95e421de4da15011fe27b2385a4e42d3725050a3caa46e168f823d427508f50cf49b9290b10b50a3e0335056a3c89938894d9de3be3e11f27e6e7313749a468f85c14da06744c34ff08f8c87323cff569ac22e6725d1e21b19495de21a92c8dff0b0893384490a677f9029b99a9c8f935414de2b81a64a3a92b0b1120de9b36c151e1bd1f11926d0a255130d09b36a661133370a0425e16778429132170a3d4e1ec47d0e29c9b37c6c3a90a126759092a216128103cc646910b218581450a9ac850970826cd26d82a3d5abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x200114803000000000000000000000000, 0x5d0693f8410000000000000000000000) :=
  checkBlock 9 8 15 0x23c2425ac55055ca7c950b50f295379de204971bd3eb30b91168f5a811b479b67aa0d5c9582ab4436760578d9d66a1026b0cf2351c21c813e91b0d7792d4f86d84b4ba46751ce8d47836ccf3746e0a0e687254811169f27a10f1b03699cde8f82a430b56a241d44dcb63ca553e1074a91a6b040a366e4ab6d1e0f71f13e254858fa04414da8f56885a7c2460a1228d8ac356610a22e0b1f23c1e49d9f51ea32cc4551a11f3996c7928cea9f5ca4c09356c7d2a1bc934f81e69128caf19079c7cd64dc8427de63394626b1f3d8f319e17374084292b15102ad095399ec0813acf52290c2d1e09d96e6689146136a344c54485239d9214649b4089b9cc3996c9b4fa141eca3498799473b4da561a08ac2c8aa8cea811f40b72127cea42ab572a708908f449030d11e23d13050204b6892285f1268f3bc25e6a810934785f23e6a919deb98a9f44088aa05231027925d1e7788104b965b63b90236a3d1211e81137478879aa47154157275518089339f4df0d23c26c51a266a13548c6521051cce6e5cc54ea2772122b1926d0a8153828d1e0b9519b48f9a9d42aa6f478815ca14126811224dcde8f46e6a42c6423eab09022e3e9128e36146752448509acde36091a8cdc545233d91a266d4782d946755cc155abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x600104803000000000000000000000000, 0x5d0793f8410000000000000000000000) :=
  checkBlock 9 9 15 0x77a2c9f122465357fa3627d1aa303acd51a02466e732da355a15b190376d8ad2250d4f92e8d2e5469308f338779a522048cdcea6746d4616656cdc1b6262db47cdd465c9228d26d271508b4f9092ae8724445cda9f084c7c9faba4ce622447cea878d84f4da692129124d1e27b1b24a9303c927373aa456626a26a8d2da7ca1244116ad8f89e89a3cd5d3e47a4d730b1720ef42ae51b3fc824a88512a752b84fae4ef3fc0b6ef4f859bbc5518cea2252a5748875136955192706f9386f4dc6cef22e4dd239390e48dde8f26a26aff77c7c299e61be3e4f801e64691289be7b4f8d9518688ba4c1ce7a0913199e4e8d9bc27a55a78d72347c2cdaa71420ef47937352555a21677ae50d2d844c341de8937a468f13606f48e4e226165524a9b47a8421669478caad3684d8778f8de7786f04dce67a69055449d51ea10379461a0299bd23369551e5ca9c46cde4388cce412a873289b4797315289260ee8f36c6d34ab5220ef4ac7c48a1c93112284369b68947972224c64dcb9779d546bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x200104803000000000000000000000000, 0x45d0793f8410000000000000000000000) :=
  checkBlock 9 10 16 0x53ae4db3d1765994e2ec48a9c9f5c9d4137335387fa4d460bb29c7a754889156c6424cbb0dab930848cda4aa9c79a8d130d0a72a88f88cb9cd6a70ef53aec12aa72b51e1b5730b3a842d26a7029e2e6d229a48f87b2ec9b539f513211265385cd5c27d72910bb539264b9666746c5d8695692e5ca3e1609729caa7508f5194e56a1c478bb5693f12e8f5398c2445da8cb39b94eef7384fae41de7d51a2446cde4b9cea779c54147094a89f09584ab421a95495fea34984084ad24db84d5d1943420444a56122ce1b338589f0714793ea303683191e8b9b53eb99295a04947a36ad08f5086da453eb98a81b68f36873cde2aa3809d40aa678a88144c204ceac823cc6db204fb150db8f90d4f8e747c0546890b3858434b98ab6e7639c8a84ab6d464f8da8f216ff05550816d5a48b6e2ab93a82f93e813fc8f04fc9522b98ba4e6a8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x200100803050000000000000000000000, 0x5d06d3f8000000000000000000000000) :=
  checkBlock 9 7 16 0x27e8f9dcb625616cee6d0ef1f7f8436467b0613291a21ab746cee5b1c248e3e0cb25379cd0e9501de3e779950e1d4db03ec35b6b702d9c4eeff06b869feef44a8c105869c5013b9134057a41c42cbd2364a6f1053da161de4b1f21a11b92c7d1a2f50d85bfd2a970d620a7703b3d9194956e7d21cae4b84a96cde4140de6d3d94628cdb42ccb2503e9dcae1b546b78f82ea6a4929470a3e8582f63e859252e6f28e367780e2a55196f2905296f292dbcd2302da969e53d0b4b9bc5e85e9c4de3b89aca451b6d0b9281c52a3ba35091b636a1216ce280a8d6f1f14a29448e168fc14a35b82350eb779bbe1a22e771173bccc25db63b97a1452d0489dd6f0d4a81b60b3f1b63bd064b2911f4685bce61a051ca4da1dcb67d0da3ba364aa57fa6c22f192de4a25c519c4b73865a0973896f290a594c161a2469b266a31ccfa0d6a5038a6b2d4368e974690d1c50b21a910489de469b13611ae74150d35a8dde0852587095c8d35c8c3188d35b9c8aa1a82885c34ca2672b1acee10ee73860e0b27d06b3ba3499c9c0fa6f3fe570b929cc4261a0c72b12c37c2c7b46a5d2a0d6858379949292742ccb3339a54112634692a10b2b11a9b41d3337883c6c31c2cea3da5d7a8f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x200100803040000000000000000000000, 0x5d06d3f8010000000000000000000000) :=
  checkBlock 9 9 16 0x1de4f2521de7347a8422e2e9f25c2cd1a478b911e0b6b92466a36a353e509210b7a4a3c4587fc8c5ba2d1e6d03189e5ba3d164b9f54a4f42327d46dfe9729443884c8cff5994a9f08ca95165092e29eff27a3d7b251c252a520e11671b9e95a4d4f8a5385de1f49b8b73ea94ad04dd4a5145c39a349a9f14a70bbd1e38422d5a5289e8f06dcd51a08b6dca55a52a7d73152360e71b4a53e23e36cf5422360b750c24a536cf48d47811e594f9433d5c825251398594d5729f06337a46134ef2e5168f56c147981f62af3869370e2e74782730b36a7d7210747a8c5c82e5230b9e8ee83a7c9b9488b2528f26c47b9c235731522a08b4f91f0b11e71246530d52839a3c4a4fa9b1294da0e73a544351611622dce6d47a957a1167d27c1ad468592e8f0f38aa5ab91359e850adc8d03891a5ba3dce7d2e65b291ce2e62a25c459f4b90b749e2e26f594a6168f03ecde6b159ea94739358588d26b0b479662167306b39a3d3e0b242d2e8f22d4a39c52c2cef0f61ec85ca50e12e7b42c85c250747cd52d50af4eb010577f85bc851636811e8b9a9f60212e23d467d03197e6aad8a89b0da21aef4d81b65b1f5195d0b24e1171f77a167302691f51c5e7a022dfeef519b65a10e730ff77a8c11735116ef42e2a8f569d60a21c21dde4aa6c8283ba3cb3569cc23e5f404ee3fd6641437accdb868406122365b36cee491012f9cd2a9701acbf358a81ce6b1f18db6096c166a730e687136b71099aa1b013690d046e126d96e6a730f6ff0be2025f39a5c3fcf6b74aa8d1a21a6f11942cef43884c051e0fb350df1942d16a111b3781a63e6f45a6c42c9b8f93506f2da349b0469f61b0b80a5d7a89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x600100803400000000000000000000000, 0x5d06d3f8040000000000000000000000) :=
  checkBlock 8 8 14 0x4244d8a585826ccf2394a4c84ac414b233c912bb056cddfe11b3544935588a8963255d814b512c66f2508d5891335858a50aa1cd1aa126cad047a4cf2bb07346ac426a26524123e23c4ba949b2b5261273ca8423e16ad22576db037a5c214892ba9e361ff3f4ed7608ba26369f3be1614abb2c4588a55dbfc21d7609391c2ce610e6712673948a742c898d89b089a59369313644aedfe4117685b6eae5b09b4588ba7c9b09f9e89f23cbe11e6777a8616116ff11e4d89b528670e68f5095b292520e227ce6a11e51f0b49846d12631123dbbc44a6c7f90b4790e16d127927a44ddee710b4789496c4793f0b448f6a153837a341bc37c6cef0ceff46a6c4487373a9d6226c0de8f44936a710b479264dab42168b56936a5033a6c93448f61371b4593d2469b47a85766d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x200180803400000000000000000000000, 0x45d06d3f8040000000000000000000000) :=
  checkBlock 8 9 15 0x7b0973da3d1b236ff05b11f1b4867b090224b73d4ccaf1909729d332d91e4f42552e237414654e478873fe667584a52b10a14b91653853ca4ef999373fd1b84829ca59b9bc142894594eff90aec379de2669712aa70da32a944b81cdb73d41cda1b444cc6469951253a851f011de1128b5492e4783fd2aad5d86f2024252a970db3392e8f58814ca3c6c7b2d9761ff334b8569b521479d4236732d8f60f26b4792e8507fc251244dde9553cb42428f528294db36a3c8725d4225c1c47d8c8ca0f2ff46d2ea15d8959cc4ad2a12a47ccd1a975892106d50cf49ebbc3987347899a3d0a4bc654f25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x200100803400100000000000000000000, 0x45d0ed3f8040000000000000000000000) :=
  checkBlock 9 9 15 0x1170349b51e8dc2cbb11f6d88f046a3e2e8f94c479941f4ca84a24db010225e612e8f21db675808712a52646c4fbcc8f3fd4e09729bfd1b23d772111b4f81ed4f1742d1e23dfe09f9bc2e1236ca52ec36e3e4f9de90ca4858aaa0f299989b1c41b7173a94e55908bb0e6155773709b8ba162ee432936a3e032311e11e55948949f54e0cb3d5d85b03ec2cceef44d1254c1be6e4f90b7f96c1cc85c6cff2dc2410b5299d1e398f342e83213ac64202db5d836e02693a9011fe3fe6636aec7f90722e8f3fe660db34c04da2528911b4fa3e73039a2636ff0e28f909d66a05dc6e0e7d0ff5d94e80c252b2d06d9194a12f4f47c4cd1a8f6d88f27c4250e5b1fe0c66711b23479b6161298f93e7313625737858209d4e68f26a4265608d33a6d2b91a3296bfd261531702da7c8f9bc2c8d8479b6173d0296431742caf195391b11f4591e2128f49cdd230de0df1b4b9262327147b6c26b21a788f126a9969364ac9b918acd45298cbfd7725 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x200100803400000000000000000000000, 0x45d0ed3f8040100000000000000000000) :=
  checkBlock 9 9 15 0x8f047a153e54c949a84ac2e1a891295692923eff3790d47824a5385bfc1b51e4a9cd3e931de1290449d6168f9a81ce168f1269b929b53e1de378654fa25530113556886bbc4a64aff4d82532536a6c4a833c250d7fa4cde3bc8da1b3f09b8f8de77ca50e1b70b217250d61126b499b60ec1ff2d22c953612a6b10e7fc2ce73347ac40895491e5995a7585842c8b7fcd49284da7cad8596c2b4be21ae13789ac2d1f3349856a3c21a9b779174d4ef1294dc951e671121fe399bd2659894bfd0d4d96d6319099bfe162ec26eff20a9c95908db0bb6da6665083ac5b68f80811b35a7c2c23cff85a6c85936db1b626a98bfe1608585bfd365b11e126b323d1a29d524dcce4a0897fc2cbb29c29d768582edc26f33a0e47ccc478bb29d2a1febb29d4b2186844ca4ff23cb32ec2cd2644962225216dcdc4a667130bb3cd0247a9c42842acc894994a26d7658817d0ae13cd4f0d11e598b349842d1f332cd621fe9b23d7653c963236c2edc30d3cc4fc6c2c4895dbfc11a8f26d6223f0d26e14e858699dc2202a929de609523e6e8d12a9b0893288929ceaa92cdff3301c31b3a92512405665d85d88f42b841f4854da32ff5380bf1f4494e7554c865a97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x600100803004000000000000000000000, 0x5d06d3f8440000000000000000000000) :=
  checkBlock 9 8 19 0x897799c9512a3851223d7649a2c2edc21d4a58a9620959ce168f11a9f21649a2e6a41011349a35c253c363e589762ec27d265dc7d724a4952c43bcf2b91761269f39824ce735949358d843a9c4fa4d7241ab96c24d1a4d89da9c1650d37aec26a8a964deb12e48d77870a3c5d3fc0f66f8684a51a8b7fa4c778de085a6cde529fe2166f47bbcb333ac40a532ca4ee1ec22ccaef3789511542dde6f3fd1ebbafa442ed1e3d90e24d1609aa4e6e8d4f86b04b5de5f7fc7c0d69f469c29311f77ac43391e1433523cee047bfdde4d9e52abbafa8c2550e0959b9453e47851a3411e8b37b847f86f2351e5199c0879b9ce3e23e171744893c2c45c7c039a3e6a8d9b9cf1506b39889a2a8d5c96c21e3e1168d37a440be0e69547cdc27ce67fc7d1a70a8d26017dcf3f08951922ff9aa4e630329bc8fabc2c4789323d22e15db6c1221a5472d0e6e10e69326e3e13d8d9bc37c9c2461a3991eef09137a6d4e026d4b23a8cec48936651cc29d360a7a8c35df29039a4c917094e4dc7c28c37a1cca7fb9d6249c22d36245deff02961a6f3fce79a877a250d949244d822dde6f0ef37ac52222c86bbc9b5284dcde91709944a61a127919233724f0d0919b9df3d709368f5d8671267094b0d039cdd3f1b17613e5124ce64d49d8e14a8126e12094b511091ccd5399bc9d1e26f358d8479a426d16a594d5c44a520ca87276bb2249329e7a05da3e6e53cee4e910ca176690d291034a44cf2336d1e790a55d8849cd3e498912249394844a7cbb26e360673a98c9b1769147a86166d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x600100803000400000000000000000000, 0x5d06d3f8444000000000000000000000) :=
  checkBlock 8 8 14 0xf69121425c3aae54642922539648a8ea2dc7f84b926b929e7b351fe952d80ea6550cf4ff489744a53e0d28b5c91e3b85b28d2a08f20cd5628d05ca14978f8855393f5d81c50aa72ecb10bb6da5c8d4884aa3426ceeb12ed470d0a60c6779043bd3e8b091c6e7aa14792a09546bfc9b050cf47193828e56ff0ce8f46891bfd372909b868a12351f0b4992709199d1e86c2c2165348885868214829104f9d6163da84e747cf43ca6d4e23eb70f611f7fa1a5b08696e3e499dd1a9b28c0b2912549b37a9d621299c9e437a9c4f4652dcef9b816e771952339949fea14343fcf21fe799183ca4cef37a6d766d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x600100803000000000000000000000000, 0x5d06d3f8444400000000000000000000) :=
  checkBlock 9 10 17 0x399b56608f5bcd5729f13e13e5c915220ef39a7cdaa10731dd424f86d59826b6c988252ff969b6730a139adc26c5b2de5a873685b9b4ff36d3f1f51a242164ad1e7312b948b6ff0b69b3691607150bfc2d86d478ee7322d3e0ff48a2c47922db1b616f3d14cb605b22d5c388e63badc29b6d229f5c87712f0b0b74fae44d9164bbfd6647c436960d61c5fe6da1a5f8f9b4086d2e526d7fa7c2566d08936c7dfea1048e6f3507117d126b02464536cc46935a7e524d5b68f51a4c24c4363e973b96600ca454364b1f24cee1264bbfcef599052251816d12ff1cc21e3e10f1f3885b77a8c91048c34b6498144b7297f9231233b96f1f13194bfce2225230b748ec20652da46530d035a3e5b94bfdde9b36ac45d87f9725d1270d2d84499425d628a82dd62653fc9b5d9732d1630d4891a0972128d96c7c17286ade5a115479ac8946a4c3b8653d926122b71099bbbc424beff0eeb923ceabb518b914e44c342264e1662365b53a2416e6550936bb0bb1dd6e4dac65a22444936b186a440e3270bb3b877045a44f2893aadc9b96a8cae126b902ea457649a849b10d13e8d4987f81e63e655bcb576a36d848cb50d12d449427526cb112616c21cd65bac51a08f469553151810e6526e5abb052dfe89899d45b826cee5b1de8737ac5232903c96d2616e49a85760b66f0f29b2854e4ad1b1eca71269b21ab70ee0f7230b66f4387726d6e49a34bb5887703b9ed6ebb29c1dc897f8772256e750968fce63fd3e5b9290e2248494f96e8949a35471f08d9744dce68dac4de5083a96244cde9a0b128a44e18684da4c8911249acc0b6b71bd0e1cd26b146c2cda95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x200100803000000000000000000000000, 0x45d06d3f8440000000000000000000000) :=
  checkBlock 9 9 15 0x1011295b9c224a5bc25625c844a4c875496c3849fa1d522256608747ccd627313e22ae149a02a32823fcf31296d9fe915884484dbfd7685ca443a528d08d4781ee523ba6d2243ac42456244b86469708d4f9165b848cf422cfa46cd446ca61626c4a51b379721f51f0b02e6429f9e85b9dcfaa1172478a311e4fae52612a8110a8f2171b0ee4a9df2958a364626a9708f58a348f8b10b151a351edb0fa0a723e7a9185a471b3cc0db999467d9193f298c8a120422e668f0919f5dea311e4a8a3498a30656d8d68f2a49558a345491b1b73848a7c670ee1dcda8f28c3391e26e6747dfe06785945b611e67019e1751a686794bfe46931fe07736d1e3fcdb4d99e6645546136ef1c418db640a8ca92163248ac420436cf640aec93058a3451a6ca928c569a42c9b0775da424995485c56520928d06da453347ac44a4fabb1e6a78ca5e1aa51522a53e478ce212953bd1213728d1e0cf175ccd41670b9bca5261028f46c11f3b40cdc33bbc84a5562253330ef94bcc8d96203a97cb6a39bb6c27c27e5293859b611f3758a0479aa63227c3bce647a2447a4c24d1e2ee36a50a548e165d88f13e5b28c11eef4488f49a34911265da966a0ef919d643295091b08951a3c9b821cde8f4de3212a8922d1a81011ea39acde3246a942d976176a37788ca1e360ef23492670d691089996321236d8ed13469dea347ac411e890ca4aac65a1948f03ea24c6818c8255633f0408d733339464aa3d1a08b44a3c225761134789a052377ca5ce4540b68728d5295047c2ce60b947a04a933a4c4786d8ec7708f3bbbcce2149fc546d96737294ef488db51ac423ea39a86da3c872cd621bc5194aff4cc0faa528b6ce14983ecd426c4d99c8f28e66b177c661aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x1000100803600000000000000000000000, 0x25d0693f8000000000000000000000000) :=
  checkBlock 9 7 17 0x9b03aa3e16dd39c4da3285a5c73a1639c1a64a3aa5dfe08cc2d1e8308185b74e777a1440840c2dba950dd31825e5a637f88f42cff828204ea831bc42cea4a9ce82b75de890814d8830ff498fe47a241fe3e95828205de832867f9058d9fd07738232db44bfc0ef2383a2685873c1d0b248b61b62dc6437a6dff451ce83a324d9c28590b7fccc1961673841c6c85a3e0a1369522485c6c8f7f9fd2eb1029d12ff8f88541491883ccc91cb50532a55ce0b71d08fa55ce11f3fa549b2328f85bbc22c939e8934a88e9cc8f44c15baad0a2c1db68583bce67520e06556cb5fe0657fa25b608399cd6368b73aa4778859d5fe44c77a3c9b20a11b7f9be3e85a2c418ee498f69511d8c839a4d5220c8f77873216ff2d9d423e0e4dca73bdfe2324dc7e0a42c859d424e1705a0a268a36c3ba5535054a0ce60cf0b47bbd07054b9cca257354487399477a3c9311e89254e61dea70339cd529325477a3ceaff99826e0325202952241528ca4dfe479d642a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x1000100803400008000000000000000000, 0x25d0693f8200000000000000000000000) :=
  checkBlock 9 8 16 0x1fea108b8982a5c30d46e0e1bb1b13e195525aa2c9b7fa2408d9baccb523c959b6953f81073532cdc5aa3d1b36d1226e5aa261533746d3f3509ba36639a8a94f9028909aa7ca92ce6e26a9f8d9027f7991908d5aa3c8d851e6b193a92725075224e60ff2528427cb3449d6464d6331d2562367f24d664f96a0fe49acc9b22492a56b56db75ff0b21642d1e0754483798ce627b1940cbc599fde60c6204852253659ccc1128cc6d670b7fa9c8d8224b59ac6dce25611e8397cd6162268dcfcb30e78d84dd163e490216330d70ccc46dc246db6b58391d12d86d1c814cc434be0f64dcb4ba39d032f25624f3f399058d93f12b2fd1e1a39d027f79859cac2325ba5b6c4963206da266a5b73c6c416369bc7c2548f958b544839cb69517cee25a1dc899a9cd3704b52a7716adb4496c4ae5a73acd1a1b61b65b3aa255212d92cfc2349592acd373325636e6a07359c8e3b0b7fac47391e23d424cc479fea127c42e46434ff99ac41372d449fcca19412d4dac4ca8d928194b6ff1bb1b1ce7fc9442cca2166dac4a1478485b6e714996891a434b73ccdff353a89f0db4484dc7ceeb129c4d61696885cd51a750ff85a26738a1c750d8d96c11a96a25662164da254e2169abfc8f0ff6db9c235b64d9ff2d58ccc41cea1667344c8446cee3fd0d05b7fa36775894e59846dbaa727c36ccab1449367f4a88f13532936951254d4820f73526b0b509d4858ff42d1e3fc26c39c2c828f4351a137251fe859373526b0d4aac48588f96849e17372161dcb391bfe6a1e73586a256b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x1000100803400000000000000000000000, 0x25d0693f8200008000000000000000000) :=
  checkBlock 9 8 18 0x1428f80882a9de6959b60e78094f4b1ed2b36dde09ec047e1073579a7c113359b92b4dcb582a3e1648c23283284959a815b4991a34b57fa7cb321c1ba5aa84a99ec040deb34a836d0f0b16b01509528910546847bfc23e170511eb539d2a54ac420e0a121919ff0b6e84f98c8f13ef304666a6e9d512ff5087fd0c415124090b192321127550aa5cea78d9cc2164a0dd9ba470b0b585a6d661dc4780e6db3ba3dce08d958ee8f2256a9508f5aa6d6246447b9c4651723aff85b755a224112efa5b9c9b21611f0b45d0d77844937437fb754e089439fe8d29c9b54841a9cb520a3ce024ae4a3cc2252a53c051f3d80ce8324e6b0520add24a1e6b32553eb585cdc5a84d9b71777c364e0ad4d42a66b19468195069f112954956a2cc9b6e82b51e4fcd4db82c2c27a83828952242267b057392310b319668bbfdbaa70b58682ce4673a549b29dfe11e23e17351bcff47e0ab1026dbb1d4aa4a4950d5ac06367f13e549425a9ce8d91b11b4f9fc9b8289f11b73aa51926dfe0ff6ea0aad2a42a5fea149813e838d89f5084d9fc3aa7d6b3504fcd44fa4e6e12a13e8344cd4db8dc144766e8c8496924de57336ebfe160ff54b9c9b27c7f9379387fa34a949a36a1011eff37a25360fe9b06f4da252a50ad6028b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x1000104803000000000000000000000000, 0x25d0693f8400000000000000000000000) :=
  checkBlock 9 8 15 0x56a148683aa8cad44a544088fbfd2b0b11742d1e11ee742d2a8d842e4e732171b28d4224f2324f1b050b6d76b9838b704ba54e222e2e232a36dc7c4a9124cd6f01142097a4a14a15993e28425e66b36dc2dfe051b6e7e93a24739271508f10d8f91e955195abb09b498b708cb6ceaa325e3e03f9d50ab311b59b6e16ff40828e1a890a38d92715056ccc256561d5b6a349850cac8da66db85bfc0a1599b41fedb5196695aa8b30b747b6e2b0146c740a173b6d76024d729f172dbabc4c45895a55426dbbc146ef89a2e36e36e78a8ef36c5da4c468bb4a88da6f2736a86162e409722686a34fbfc0519b6574517651adce6284b728d727fbbd1724e10b8daecb95083ac6c3aae48d12b1cd268dbfd46db8fc1445d5a12ab739c73ace2a5388bab4b385828a8b56c7ca322e4ad4693839760e645ab41fd3659c5456c2ca30869fca399a9c2254623c0de8185a154e0449bd22519cc85a3c858858f9ce8156aeddee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x1000100803040000000000000000000000, 0x25d06d3f8400000000000000000000000) :=
  checkBlock 8 8 15 0x8b825dfe6d97cb786a55131f0ef10d779a4e62b572236754484fc94479fe5697275858455e72d11206d44bbd464ab9e03350a36d851bbcdb3981b68d519cc8525dfe39c1653e3bd5a5992a7312a5691a8f077ab4ea2b46da551ab91de799b60a346b6cad2cc958d849ca33abbd1e898a81168f9a92b3fa7c5cb6cef0db93a371f06323c46d0a479b4e64b8ef11f8d9b512a185c1426cba2551a96827d1e3bd5a7502b4ea7382c7e16e11135188bcb5fe1dc10536a263e08d479adcea37781dea38aa2423ea377838cb5fe9b6d90d10a969ce8f0e64783fe564d9b733968893fd1a8d87708f7f9e65ba4f2d0b7a0c7e1a7f1fe09b1ed057fa0e439e72b96a9a256ff10af386a5d2ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x1000100803000000000000000000000000, 0x25d06d3f8440000000000000000000000) :=
  checkBlock 9 10 16 0x44a7ca10ff23adb3bd12a32c44f893599423bc6d9dea347839e3aa32c6365cc548b9b636e370b1de03facccb133bc36dcf1b09f3fae62a08f4f91b6dd5e173511b598ff01c5fedb44c7fbbd12a31feb18f84ad3f371671b859b441e4e0b799b6c5bbfcfe044d2dff1d0a3013851551858a2a5d9442ed257fc7c872144066a41c0ff2b26ecaff12b2fbcc8758cb4e14b8a323abb0498ff46d2d471739c1fe6d2ee56ef46c3f8739dc1ceff46a25465b83f9d40ee7577a84b75db6c3289ac4c27e263be568f36c1b7131b6ef28ae65a2cc46cb995bcc8fb9e3a1627325c738e78d92624d664f96e0b65b945727f1261ce654766e1b6e747e36a346c54256b127cb913693ab8bb1df37256b946e3e12e5d9d45064f2b50c2e0a9508598c7f42a5a47c11623d27372e6af0b23e47e16952ee5659879c54b147c24e598faedde146b113347ceaff02560f3347d630d45442e6a23eff42e6e1c31f86896bce2b191de22f318f81deb996927150934fc2e6a23e49c550b12b8fa171d4ac151a2368924c44a2a036c6e1642d662171b549cc3fe3ea30677f84cc4de56a32f8ceff4990abb3ac7444d3746d1246e1626f155da5a3fc11e9f399170b24cdb05508a70758d91646c146a13abfd76a92cc46d623be3e5dc1482883c7411345aa4ef9ac65374088b08b89bbd1e41423d125380ba8b9bc14ff3511941d0241e3aa98dc55cead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x40400100803000004000000000000000000, 0x125d0693f8000000000000000000000000) :=
  checkBlock 9 8 17 0xf342cfe2b4b58d81d626dd5195c8589ba37270b93b9128d374fe0772e9fc894ba0c1270b938894b93b046a26525c96d1b51c1c244b9968b11729308d83a8437b9e4e12f216272d285078d85cc4d07236399728509779b9ca19facc4b4fe518e79482867f230feb513b93c2c12eb593b9d1e2ec235267f0bb56c2cf35c8478b923ce72716285a5d1b21673aec0e693859ce16f2f5d91f23c9f176b726c13e7949c2c93451ce2ec1bd5af339ce61772308d49c2ce747849a34b725c2b32749c2d727f09f5b893708529fcb779a8e3a093216a147e8a2c6366f39c39cbe47847e4e6f39e8a0ee894896a8b073acd1211ae71ba9111ab558a5c2e63e4782e94a9716ee7a285d294b748aec98839a24ee2dd420e13b88f5f4992ea383cac5182d5cf271cea347850c2d7226a50cec4ee6a528b15a94707014aad2bd466a4ee0e95b9e371705ba2546142a31731342d76173131e61ed222ccfe5a9361ce7f0b348972f345c9c25aa189aecae112739ac4687f5996e1fcee175128b06eca626bb26d06ef16620e934f96a0ad8f9ce752ce3623a6eca40b337d649a24c7746ae4052a363f134f88559c6cfe0fe8f91f1d047d72653fa347791e0ea8924e8a48ab4b526d1608daccff2d11e1fd6a59b9d2e09f8fa34b711f96bbc11a39cdd1b8f88dc7dce8902d5732d0b977c7c9a11f5b739fc23c11a8f959fd278b846a7d2783a4d4616e3bd727924f1d1ce39cf649b745b87f738e77785bc7e3a23e770a2e724dba7511f8ea9424e161ba73d149109f9ee3e1d4ee529cea30ea8f77ab576db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x400040400100803000000000000000000000000, 0x125d0693f8000004000000000000000000) :=
  checkBlock 9 9 16 0x7f8f9ce22d42045a45067f2ee373d32810193a7c979ecdc14a830db0829f29506599fe7b1b5a9741a53e508b34b834b6d4628493906ef39c47ce75193edb398839ceb320c93946ef16e2456651859c9ca37799652085927574f8ff2720e1271741db677a8d1e13eb509759a24b11fc1471f4488f2cc833fb6e3627c245163491b509d427ce622d2e931de1546510b8b9a5b61d408b24c6cd2654f92e7f5ca341fe3611e4ad1b3fb9e6e1fc935c8429d449a3424cde24d1a5aa2c046a4e16b929e4e8d9fc41d1aa34f91f1731314e16a9b0f6753f94211e7508f4ddce7f45c9c39ca1478ca5ca8c5147f24448b9e568582ea2ca323c528ba9150aedde0ee7f0ca25a49ca4fe3bce72709bad4fe0ff1396a0f1b5985b2d428d1a46e3e7385aa2e2608f73a2ca347dde891721cd1a11e8d51a4c23dde46d1f09145bbdcebb6dab45893e5185d9a4519631f0b34bb9d2209f29d1250d5c0e647b6caa4ece77088f5897211eb950a8c0a37398c9f4494214ee72851e36e3659828483595ca44ea1a439a362ecd20caef4ed629105d5d912a10db11647bbc4f9feae39c4f8b97796ca1519d55a08b4fc9d1b25c42c92db0ef8f877ab5ce7f0fe588755ca4424d3e1131f11b4491e49b9db650a8d1add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x40400100803000000000000000000000000, 0x40000125d0693f8000004000000000000000000) :=
  checkBlock 9 8 14 0x13e1667f42a52692c41727f48844accdb4b942b502e9fc2e4fe53a7c11f45a45065cb6c0ba7f45bbe7a1727f8ea52a502e4e6b73bd3e09345a369f6d81b71b1cd669f3f83f8e72712336d671b142b94889b01ad272b44a7cef12646c1fe2ee70e69344936db5181b69f3991736e3647cb43f8db519361469f479728d5a822c82ef36c448855988b0859bd0abb779b7450b34f859a154e2cd627f1120e7449948d77839d1249a35b6a36e91477848a0c4192e519ce8f1deb911736e365d9e88539c39cea8f2e63a23e9f28c28c9f8f8a3739cc14ae78b8e777a3c3fae41cc399fd3e4b897599365d5a84f946890db519662cd629114e0e78db6cef518ef5897275073a5d662e45cbbc9f53a15ba39c214c6499361cd1b126b93f87346d672b093858499fdcf17047a4c9f85a324db6c47db60bb6dc7c29656e79b8db146e747bbd5a59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x40100100803000000000000000000000000, 0x165d0693f8000000000000000000000000) :=
  checkBlock 8 8 16 0x1336dc8c8b8a37387f20ea347859c5c59946f386b7448cee07d96c35e61de8f73ad41b6a349dce0e793a8ca72851e22f278d849dce2ce367307f5ba3d1b1d0f34b839d0d8ba54478f34d88f43546ef5a88dbcc8d893a36738b9ce95093c6de673acc1cf1347c39d1f1721a47a5e6610747e6ae7518630e74aadd761fe36db6eac48b85cc8414608f86ccd1b3fc5d1adb28405bc35471f2851aef91821a9b3b942ef5a9e62671712791bbc5d819cfaef51b6c8b9175192e13b3ec5c2d4fab74582d62e8b0a39bc8dde0ca9e92e1fd1b3312a1f5de8391aa36da3dcea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x40800100803000000000000000000000000, 0x175d0693f8000000000000000000000000) :=
  checkBlock 9 8 16 0x2c41be3a2273594ab412eb32551a146771464d92edb58ad44b8931265da5cfa42cdb5688b0b18db6ce15a846c2cdb06da351258ad45093594a36ad89808b46cee1a9093f0b0932d886aec9348a1690b6c12e1435785cd4e13a885b6d62b541c641527d5d836d1aa322d1e11ea327ebb8d88b0a34a9668d01b69721d1a734a946b15a86da8c0f31d54a32bb03191b3599847b6d46232db5dca448881054cfd0ebb45843c7d4647c6d5ae70ad24d1611e9327e1611627d4656a25e617646d5a632ddce28436c8db9ca15195a8910d45e669346849ab4a307316ea33ea5425c8b79921859269f10b127212555a5b90b5a81133b2daec39cc68f27d46db05da6c9527c5da8e76176ad27ca349919034a24c6ad2ddce8110b4f845a8422e2ead998e751a36521432709f4582064e8b045a56531b56a24931291cf1b3196e11edb27d1a1b6e747d0223d26a309b4088593f94c851b087569462149339e42814a839d466342cb76daee3a0db4fad423e9f45823c9f9d9dd4689036d1e11e5c9d4954fd5d46937084b8bb4994616ea30e64b89351b85173bc3446c97399761c31711a9716ebb73926950e61cf2f4b936499460b75d9ce8dced1e1768f24cb509347ebe2368f47dcea32289185b6d62dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x40000100803000000000000000000000000, 0x1f5d0693f8000000000000000000000000) :=
  checkBlock 8 9 15 0x52a2d2708b49e6a94b7406e9ee927f93827e52892c42948fac536b551c8c2469b11348d46539f491a140b799a254e4fc7dbae1146708099c7e9aa591a341471f9a84f9472d70b741a57229b23028e4651a6c7d4ab53f80ee8d52c8cdd47c09ba49dcfa0329f4ee9b5a91aa358847d46dd5db6c0ad234eb35172e1052ad66a8b2850a08f2e54edd0956e89ac654aa15dc2c5991b4f84f9cd1b4281cd3e755089725f1b12e14b2f8da86320b94fa2c49d4e45e3629d7212790a9c53ae51b70a1427cef398755ca36a16e8b123e11b97a0c1527f9a851cfe8329e371f52c641069f2566a06951bbcb344820d173b5282de5a9558ad48fa9213ea3166519fd1a5381fd02774b65227c10f2d44a8cb92cc23e7f99946a770848a543852a40c7c5990269020e369b3f84acb52e2447794b5b9f5467758b761af3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x100100803000000000000000000000000, 0x4125d0693f8000000000000000000000000) :=
  checkBlock 9 10 17 0x11d13b24648d76a18ea942432d9496286ad436c255b72da1a1612ab3468a11b62556653890a8c7facd42758e88ec344b4ea4aacc04a9fe5a5b1a686db58b7408f36a961609539a446d0a74aa8d4209f529fca3374799dc5384d8fe539bde72d0f396826de61fc9da2e174552c7e1a096a54eaa32940ea775196611f41ced4a6e9fc28e5a1feb32943fd664597252d0cfe8d086ae53e12e7509ea3dba52aed430b6dc147f8ff42d622255242d3e2168f112a92cc12b497fa1a9f3f8236930b153551532121642e4295042d1e513aa941954b0d0b37fc942c47fa24ca3e83fac422562225668d1b60e65b8e8faa93a836dff314a41ff47248e61fe4f1d4acb52e1b70b0a54f912798df1d1b63690b5384dbfd764cc152a72d8a536d2485b6c858549d4894b977218ec8c5d8799ccea4864a12b21177253e854bfc1cd5297107a1a563b2d508285771d176db0b329d2a4f9421366f2851610b6d93e8929d2e5b08f9bd3e36c4d9a442db67350847912a1539621430b26d766d13e272ff4684a8de9184d8ca691c54a834761a1fe9523e1952e38a95b67f82811f1d166ff0fedb42d6249d0b53847a350b21697509d43f8ff4b89d9a51d5384bac51a1b7290835386dca47fce4d26d475430520a9487725a9b9884d89b3fcb4fa1b67f09b3f8e64bbfc83c9c11edbb4c2e3a956e8ff10b47ac44a4aa3ea842168f46a7c13137a6ca14494a8b0ff469258593112996a1a7d4488fbcd23414ff58a5c226623e8ee1254acc53e4c43fe6295037bfe52479f53611e8d0ff98a54891f52e1ff254140ee8f27e4e71529fd6abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x400100803200000000000000000000000, 0x4135d0693f8000000000000000000000000) :=
  checkBlock 8 7 15 0x9ab9c162877389b83c7c9693f8389194a41d0b48944386272d42858cd4968a7122b19aa546f2b42460e0ba831bc37a1616a58fc348f889738e71fe4acfe754a87f98d0b051c7e4e27a44cdc0da1b5126f41c7e16dd508a301224f43cfdce3798c8f050d151648814e6f5747c2c42dba029c2d0add47946e1568859fc06d418fe5f85c7cff52b6c3184b9dd2a23d5a22d4a26e6f26e85a5c42cd28f5088f9dc6f4d85894a20d4231c9cff089a84ca3fd1f42c6447a6c16252c35070b14a252db0978f9e5420de970ff318de85a849b4487fca447c9d1f23e9b0f30b4a9268a29c8701bd1e555094a53c9c538509a4db47c2c2468f6e906379fe9b3686310f3f031a0d0a37536107353fd2ab10794792a26c8f368791bcff8eab409ba0d173d7384195e167fa94febd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x400100803010000000000000000000000, 0x4135d0693f8200000000000000000000000) :=
  checkBlock 8 8 13 0x1fc2252e51826cde52a5ca3839e71f0fe39c1c48d39a5c9b8f84b522136913866a12707741a5e8a5152c7e1a8ba54468de48c6f11aff96acc4682ccaf452171d4a83fd125b1066d5388d03fd674394a161ff298ea54112dd8e88941a9c2cd1785848c892d45a8df39a1ca5fe9b3f90b3fc8f07f929941a4fe0ca7f47c2ccdeffa183fa14419965a892460921bd6b2942e0e1ff298ea5423f0742c7f2a8289fd0b8ea352ebd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x400100803000000000000000000000000, 0x4135d0693f8210000000000000000000000) :=
  checkBlock 9 10 17 0x2343860ead2d426c8d96870a2d5a51c340ca694686f1c24689593cd425656ff56a7c458085a19bd1370a2d5a0ad7fad40e2916e95a399d42a8d28d51b6c1fe9b1e64d5fe4d9069f36cfe12a9b09bc64dea105741838c1cde0ae831be6a065379c5137fa7d1611a9f26c7f1362560e41ad52ebd06d25c2950647972b528423d0a50a34468b945ab53e13e1068f5295b3b8b822d1ead294970914786d4f8954ba841728d4f95a0854d6869f295171f6d836d7b17026cd26f5a9354344f91e8504fb6e8aa156834831a0d3e8fcd4db5ea2c2350d5a86e89f41cd4db5ea5d121064da945696a16b0d3787113d4364e8352a7c4d95ab30e6294b96d8ad10d3789b20d4a9f0ba37972b39da143685b568939a4972154a04193ca2a52b410a5104d9075128ced3552a7e1a2345c906b517209f2d93d0642a95b71f0598954fc8ca2253439aa2e2534304d95c26e4e13e699ea0ca30d12a27c9c84fcee7a652769b4196b1752848c0ca95374c639a5c8da7a2eb309723d064aa95b6bd3fc2c50825d3656c7e1a0dead026cd3353797247d067f4f92d276dd598e74750b20c20c20e6a9f45e16379fe5b0710e731a26a209f85cf438a168f1ec1bcc6895095a6d047cdd06858733fcb69711d948890899ea171d1128339841ca5170a58b9070b479fd7aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x80100803000000000000000000000000, 0x4175d0693f8000000000000000000000000) :=
  checkBlock 9 9 16 0x15226abb73962047c2e46a139d5b1d12a234909b67585812f294ac9562b505dc1e4612a83aec28512a7738e709f458ff0b136b103aa3d423faec12f4758c4c2d8a950a9e3227c2a6979ac4c9b09f3f9369504fc7ce61667f0c69b2a52ea71360a744aa497255ce08f25e6a7525542bb1364f89b58837a847f5d84baee260c659a2490aed4f19968a8a6c4dac4a70632cc75538db0cab358a5c4d9215d94e242bb2c426a752c61642d215db6d2f1912e8c84da5c2d537353f89f966974654e11e8d26c5a8599fca9095234b69b998b385a5d62136a11fd195dc8c06f8ca85163f82ece2955888f53b9e4a0debb03f952755881479a98d127553a5c17658a6e4a0b1a4a3c2b6927f09aa7ca739a842844aa253e0ea7f59a5e172301e4ea5098d12568a7142539c44ad1653aa576e78eaf41fdb614275075428929d542db0ad3a845ab4b33f8929d41d6320fb196dad48ea32475193facd2ebd8588101fcea972563a8cacc4650b4490b4a91e0b385c741bcb69b4652e25c42a6c18c752d9671d464febd53822f353ba548581ce53190fe2531973a3c8d519224a88cb9d2d1124aca50b4bb6c4d92e26a911353aa5c9596acc11aad47859c2d4e2342b56685a544962e59a9c8b89592ce25984967e5b42c91832a04692d8df2927848cb6951bcc29b3f91908e9fd125383fcfc46902774d96c328e61372546502475254692ab304dc95195983fd0db70b4baf562dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x100803000000000000000000000000, 0x417dd0693f8000000000000000000000000) :=
  checkBlock 9 9 16 0x4d502dd2b4b50831069f3f81bd6a54a0cdd458419949513626cde46ad52ebd0e62945989ec665e20e3ebd4b91d23208924cbd2e1124a924febd6ea9c2cd0a2a54a14a7f418107479699454a54a54b83e92251d1c81096a5e8e515c28fa55ba018d2f513faf56ab1053a94ad4f80fe859aa940a752a5e5e3f898aa53e1fc5391f3fa0c99845cbc45c7d069786af63247c1fcfb192768f845c7d3b9a91f5291f58847d12970b34b9361f4639a93d529fd7b0d5a91f26a8b0a18ec5c2d4a742a3f0d04dc74fe4bacc13c868fa979789ec8445e670d13d908a7254b1869742cd171bcd445d4e4d92e813faf5bb0b1234b827d2e838c827d42ad0a54faf63a11ebd36c11f1d6d97aa108590ab5ba0a98caf422d5a51b748684aa2dbae1054e428b5e84b9c335147196eb9c2855a1528302da54834f89f8ca5d7a47c23d2ebd5a808cc7e866f45a2ead25c25db61b6975ead5bb0b448dd11f3b9ce952a437acc375b6216854a9ce8f24e23dcea312d6e8859d442d1e37ccc1d4cab55e84784d9bc3ac2c92bd2963a11f23374375c31f4b40ee95248630b337b866636d6abd86a5d6226a0eaa952cfc8f085a963291c3408738850c850735738242db41c6429452c8454a1c979ab9e3e07541a84466164da5d1ebd05ea6c5ea842f4a117e8e9714217aa128d2edb0958e850af417b1d50c866a15a51cd632e79f8285b6832a2146db2f632e78f825e6a7108591a6c5085e93c8b4ba470b11d508a35884ba8cad8c8474eaa12c616db47b757707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x600110a01000000000000000000000000, 0x550691fa000000000000000000000000) :=
  checkBlock 9 7 16 0x47c2c53e4ea0c2c51f8d827e171f86aae5b05ba553a12b1f86c3c8582953f0b06f4d82554b434fac63649889ab437a948fadc9326c2553e2329f8584dcb63e910955bc3d3a5cc5c27445d024eab53e10fa0a74a55b8b78a85694b3d09d47893a3d5a48a7c48ace160919f91e9d214a510d4e95a5285ca1aad26c2de1a9d87d05768b042cda9f2ed5a049a7c9185ab4b74784086d85a7c1229f85accbb0971b51f37836a6a4aab53eb18dc245692a114954e92d47d238688aa3e8b5c85ba74a51ba4e95ab92770d13a2751245536274a541a04958789ea3d0d21aa527a22c205169f2de4e9d08152840a953a8348a9c045d4a839e95b1b4f89f216ad08b43ae54e1bc4b422f3d249b5064aa7d620a52dd4e8b2cc20cb12dcc234a7c11e9f3089f2dc5ba9c9a5c95a4521656889ab4712c662106b19e85bc7c4791f4f9665bcc559969b40712d9dd3e4d8ad85a3e09b41984718aa553ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x400110a01000000000000000000000000, 0x2550691fa000000000000000000000000) :=
  checkBlock 9 8 18 0x2dc87820e1bdce9d45c9d095bc7c28c5c883c74a2b9d3ab745873a7473c1d6b1542c25a56ac5158d82b5031f09504ad1e12ad2d5628ac6dce46c2d6771506d8d8b58a8950734aad48b8fb9c514a612695024e8a4d44eae8184a2a14516b09454ea4ea1409da29bca593b9c2545b84a4a9347c2e569f12214f0b84a1e16a13f3fc1d46e7020cff254fc2c20c3fb9c0939b67a832b5cea54fac63642d151ce47d6e52a9c2d4b124cc25290a42ce7538a715ab528c539bcb72284f6770b11d73c6d1f23e2de272d36a7c1cead21ea724e168f84da9cdd0b79d9cf0f053cf5ce49a8e2a8112611d73c9e1687a3e29cb704ecef318ec3c4f90e2dce258ad473a8e2a954e82dcfea515aa715aa3098c3e168f852a8c43dba52a9c9d8aa2c2744ea8e2a85a557317123053ced6e91c3d3d5d822f353d9415bcb51b2370714e04588b5d9ee8253ced264ec276822254ebb5bc3e3e5442944fa9e8a92a14122a74954b1f2a20ad459b44594e56a467a2b4952e41e54a224811169156a9e8a9310249424a914f9773b428042a0d3f4137a963f1b85c342dc4ead4a78a827502914540da9d4fad6162742de7e9ac565a42c1230b4a91a8114e5dae429e2e42c24617172d64e4ad1711ab58aa75ceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x4002110a01000000000000000000000000, 0x4550691fa000000000000000000000000) :=
  checkBlock 9 7 16 0x2dc234b75494689020e7f4693f155197227d6e9326613347cee9dc8d364f845536614988a9f5095bac44089f23f0324d36a709f2a28d8a88aa050a08d54ccc40d2a7d27c3f92e23e975c93e8b4988fc5424d2a32867819f56224c24e668ba5e1171927e3f1504294c8fa6ca21231f41c0d4ea504ecdf1b4f97e1178fa7c13f1f46a551217f2140c4de0699c2c1734f81a6696c7d261dc9f206a522e25e129558834a7c850489164294606a5085a54de254854f9210959494b0322e3e9353ab45b84551abf25c40a7c96a8c47d524fadd1240c22d5285045a264295107948a93796e11aa33e86f08d3fa8c9f459338bc552611a127298b84dccc49a8ca8aa4fb15136127298aa06955890311212640d3d3715047d1654ccd264f8fe8510224d034da554edd0b724cde1baa90b13ba5c96a7c1f65ab732a060938f9629f162539fc21d5213645cfd2e53ccd0a5142de3e2a51f4994f211419482de3f4129e43034a8b716e58a8c3b891ac536205461bd0747c1fd364b9dd261dc3ba567d5bccc4cd525189549834b74652549f5ba2c2c6665b841cb5471713e42a068f8459a49f5ba9e2a0de9b29c53a7c5b93ea925c5163285045a351927e2a93046ae4834589f53c0d4a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x2110a01000000000000000000000000, 0x44550691fa000000000000000000000000) :=
  checkBlock 9 9 18 0x94a3f273dc2067a255620de03a96c8d9bcad269f484a912b3aa05ef090974684ec9d09237172124262e814853e116256129f2131704fa56832149c2c5888715a9f2dc4d93eb1045e529f47d16a781ad4a51038d820e95469fca73dd031f50214f1f090c2d1654a4d035c829e433b12b235194f94ee71212551645d198f93312f4cd172112b99a42a912b1773c1c27d4e54bdc5cc0d3a1fc20d365ba74b910b8b91f81a9c23eb12353651807f94b9e0e9d5ba5414a8d94840d063f106954e858afc8ba068fa0e369f5ac5454890aa54e4f89d13a9f5a82064e8a96a9f2361732b49a3f170958f84aa9c8b17e8fca42fe2ab949c86162b49b1361154eadc2e4ea932d6428b1ee1629d16f1f8a91f2169390a545884ec7c37a4e424ac5ba2e2aa98385cc7c14e954d5022d4a79ba7c4d91f5396208156cd4852c4b516a9d4fc6408b4da1c9f5ac5606dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x8110a01000000000000000000000000, 0x4570691fa000000000000000000000000) :=
  checkBlock 9 8 15 0x46a3c85842a3e6510a8f3691a9f2e45cacc46842d4f214248d4990b21e85a1246a4d525990b08d428234ea42cac46c2d268f8959d50211a7547c253f1d24208554a073723e49a06b93e89527d4e1526523e46606a74e92111e0295074390ced3a46a7cb304ac8d3611b23598a509b47a3412a1627741cee869d4fc0d6b15103206b32a64640cb38582a50337967230bb81c2d6221487a12256424a791a170f42aa4b305da3e7e0835d9bc20ca75da3e170343821ea3848fa812744255a8a88ac754f2121687a2a1732b484de10a8112a8f84823d2b2153aa49084553abb2e4fa0b985937214654e23e810a929e168f84c0d2613b2b24303058cee2a216169a92937c9409b4ac867622b3b81823d27210858ca2b0385a9c48441c2e768fa3206990a0c8f13b1f8a90a2c43d86f53a3c2633b8aa429d81ad40b33a8a9498a624d4681958751531f97a0611295039ab65647a4c9388a96b199ba570385c253edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x200114a01000000000000000000000000, 0x45f0691fa000000000000000000000000) :=
  checkBlock 8 9 15 0x14e8f1bc4596a0e69b23e8b53a7c589210772053a455627d07787a2d761d415e1f152c54e1168f2741028b3a8a3a7563194344f54e23c23e8e9ba756b154fcec1ed6a21a6f43d622c5660eb2101bd6254c351f9a858c3e2a7d123095d847a7e59a1ebb26c47cd64da1e9309586ac54f2312624440a2c45ad53e4d8499ec3da749b5881267b4fd2e3e16653cdc27e9b4e9730f11b4d96611641a424aa753e0834ea7d1b29d62b58ac5c08f27e7a875a84ea045989b89d8bcf53eb52163216b3709f48848a7d6b3d84847a82a91169f24648a32a71665894e958685461b4f45c2e50e4793b4dd4f0f0b1539374fad62b0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x200110a01000000000000000000000000, 0x45f06d1fa000000000000000000000000) :=
  checkBlock 9 9 16 0x5bc64f7170575b846cbe610ea4793b46c7b21cc2389b51f4f856a7c32ade43290e707d4782bc653ab745838a3c90a7439838a756e8b26d3ea70da275294d8236850de752de32834f94eb1053a3dce4f842cf27d5ca52137a79234654e0a74fd562e4f0b93e916974e885ae48d24614aa92049da2d7604aa4d37314de2e04dc5ce743a7691a16612e54e9d87846e7a9f02352b294d94a4fac4052a3cb69f2566e94842d4a8b5ca9c2c53647837adc9b295165983b8f643984258d2529c53e14e8b0379851e9f26c1246126d1ab3228899dc116b722e9f949c459ae6420e7439841dc8330a7c21c9d9be521073b4f89496d6eb14aa756b1513b11fa0a330b0a094ebb91c3d0a12691d3c8ca9c2ee765396f0f8a8bb0244de4994eb1918654fcd50b02e4f6935d93e292a0d5c9185a155a14eb70b79fa6b2309f9090f91a6b1504ec7e4215a9b8785053ab745858a4c871369f2dd4f2909390843acd163e848e92ad53c2d2a2742b61693083a0c9aa909b49a54254de0f69d2342561eb1058a1c9336aee4609d37a5c8723e162c4097249bd3a4396e58aa6827d01ee3f0b4b9210655b93e49ca40be7d4b836a7d1e5c9230b4e8d6172ad1353eadc1066f8fc2d768b1022425913671a0840c2c40c8d2115a55056a2ea258936852884fa3f210a69111f859761233f13d85c7d168793f1926cae27c4556e47e1623f0b22d3f192769b41a9d4b0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x110a01000000000000000000000000, 0x65f0691fa000000000000000000000000) :=
  checkBlock 9 8 15 0x1667f1168b84eaa5178f8256832185a4c4d87559926b101fd16b93e88cc8446c5d3a26c8489d8ba4c22d4a475174eade3e04ac5d471b10b45a3c23d462c52ab52cc598a9458fa5a8650b5979268ea544aace56152175268b1f43ead64225458acc938ba75cf1512a46c43d2b235896e2469704aa5e468bac40deb14a8a5458b15fc2d1542822e1614b150a587c8d36136a55f9bc20d622c54a4544a8a9a9a2d174eade3e0954dccc11ea925477358295530f4253749084cae1f1f16247d2a0a59a9fc8fcce2b171162744ec5447516a94aadc0c66f54817cfa17c6f5ca94854588b5fc2d270d1174384a657215b82370d4dc8cb75881531d5fc2d1542845845aa57e6f040a2d52454a9a2d3ab78f842ab49b13a1467d2671742e2a42c341865222f15589294554622b1d030c3d3ab15ba548784ac85153782556f1f84aa490842afd5a5494613a7523a955ba2d26dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x400980a01000000000000000000000000, 0x550791fa000000000000000000000000) :=
  checkBlock 8 8 14 0x8b11e1ad1222d06a308bae6021bc224de6d2053ab31061154263e8123d1216b1f23d17808a59ccad1168f5384555b1708fcecf32d916b5044e5b3b2d9e6a7029ce71f0b33dc9d033688b419bc147158b94e814ea7c2068d9294e0a384a348486d4f9665194ead4083483baed226f08a96d03172d53ab1022d071f4e84ea2d255d8b108fcee7a56a9c29d3abb87845c6429d02b12e42eaee062b42356a8f0a34192b5a9028b91f53a762aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x600180a01000000000000000000000000, 0x558791fa000000000000000000000000) :=
  checkBlock 9 9 17 0x12646d4a5cc2c4eadcb10a59faec275624991623422ceaa52c4424be4aab44988145a76169f02b452a9e7a9f8d9720a3a7e36a516e8d859764a525052a3d4e092a344ea96168f11b84ab446d135693d4ea9d3e410a55b94e1295bc2cb129c29d4a9d4fa0eae5b10b938b127aa72ec42d4ead8c822d4a08352c654f0b4792d45c538539665bcee165dc94206b210ea723c8b52c653a08f52a9c13b179e823e7a7592842e328308352c5c12b3556c2562204274b60aba3e765b52cf420e3256841a964a8bc2d4e9f8d8b713a10b46adc954fc942329f4f53aa72b6526d08da9d3e1135ba7446837add3a49c942e53a56a9e5214b3f5d84e9bc5284964eb74e95a8f11b08f93a95293691a23c4e69f254653a9f85a4424b294a88b9167b4e885a5445a74256522e450cda6f22d3b255b8a525293a569d2e495172116a50ee1066f5894a5bc9d3b255d8b914a4a5025cab49511e08b369033d5ba754f0f02e6525f0da6f4e92a0ee950949b51a48a3d6e529620b72949a8f2b48dac442d1a25692c2d4a245660ee914a95a9d4f88d93b3d092cf51e8b2e40df2936ac414a9d458e60a587a2d0b47adc8580db0942cf6362373d0849448da967a6d05b37ab51e24a116a59e904ad4ea7d4eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x400180a01000000000000000000000000, 0x2558791fa000000000000000000000000) :=
  checkBlock 9 10 16 0x2c44554a589bc52a2c4751e205625c96a115379fc87a4c454ba45429f2d37c7d0b24e3a3cd228b4eadc58843d269d29516bb1294985a91545bcc2064f3b8f895204ad11216d4e8f24a5396a56ca6262b420cad3a9128b49410136904ad47ad429d071523244d1949d0205ac9519a3a4e6d23289a4ead47c261624b0b112b125a2155aa709516aad2261614756c24b558842d0a5b0755a9ccf329481539b40429b4ff2552912119529b562027a3e7a6d53a0e3609d96a371d216295632504b5129d2956e55d1356a2c0a593a3e1612d989cd621bc1be16732948b11647a26ad115244b6954ead6569f0932951624d728d89d84a9fe37152969dc7d0221e9d2e42767a8f84ea951614c9cc6e16815388fa8c24e8aab4a53d8448ad3489dc55035923ea515a9351a7413b5884ea94fe83008941cecbb594e821c82735a82da754aa79e84554e0a593a2b3b41cf6171b4fc5c5c845d733f43e0206f4aca51210a7721e6f2520df1742e4e879b495837c2e2e814e825683d14e6952b428d5a46a2e53a04858939b50f514de9d5888b01b6173537a129529c43d1643c93a5a8b95a756e16a2dd4f3508129d3b1704a64f350912d64e9d224f609140a549d5bc2d3eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x180a01000000000000000000000000, 0x4550791fa000000000000000000000000) :=
  checkBlock 9 9 16 0x40c2560e81a4c4b66620f21798a781adc22e53c0c59c1cd214eb724e328120642c45e0683c3d661670751a342a54214f172a4234a13acf45167e142759089f28e2e77808a925a242752056e50887acd1a8b0499fd471783c7412a59d6529839de095ca60eb33bcde4045bc0e4a25a9f085a0e6651ace2e20ea940cef206b71fc40a8cfab109ec5d3e242a709595a2e29e3627e42754650224ca75c88ba35194e814185c84ea16f0b13d43aed527d12b29f0b23e428b45e0e47429cde7d1174fc6c2332129e7a95a744182351e8d9f5174a847cac5d906469f4a345d520875d9f43fa3d171173292145d0647a7517073bc0a7479de7d90c0e2aa50bb52887a12a945d265992911b8bc2423e9354a2e04dd028b95c9ca745c102759ac253f0b798a945c95895c5cfe9f13e28c8ba7cb18d84484cd12a327e368d1375d8a305193e7f9bcd636b177c250f037a752e0ff1b09d3fa562e1031d1468d5490b03aa752e51ac5670714e1269d5891a52c0e2aad036a1c96a46060819c46548cb6022430141c448509b4aa0ef2d48c0d6e112951de1fd3f1b018e2b09519014fa3cb9166518d21668906b958ee378698aa76067982e67b03041d3ab348cb603294684e843c6d1e0da4ec6d3e0919d51e46d0e6d3589d4587504396c5347a1e53d16a711b539174ea7e170311e40c3bcfa8f0a3359de0eb3d5391e9d458a714e29d3b034fc554a0f34ec5429480a74faa30226528dc0cda1473d225dea706d4380849b50b3d81c6c2066d92c2ce611b439941dd229d0ee20281c95093298c8a885c960642e02734aa7d62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x4002100a01000400000000000000000000, 0x550f91fa000000000000000000000000) :=
  checkBlock 9 8 21 0x1169d05ac854e4e85ca2c9f29e1629c46a7dee4f0fa26d4e5190b2567f136a7458a34fc544f9191f4bf4e9374654e04e9b60aa78d845a7c22e32a7276b175817f3b3ad064dad441936a77b853cec29cbe951060b175a0c8d5aa2e9f0695393a8b9c8b52660de3ea352a4ad1945919136b545d3e7f09b4680fa4d3fa8c6f2dd165f89da0d3e9d08b9d936a716a0494a9028d11a9f16a16e8b1069f469a4fe53cd41f4b55191703eadd1a9527c51ad4b6b18a92106b4a9022327d45963331361a4817792a2332145a9d2e1f48c8b917e8ba0d1a12e8d27cb722e3a9d16e26c4dafc46506b73eac5531f102034ad50656a7c8ba04fe09b4093e45c753a4648fad423eb54f9023eafc9758806d8dc7e325f4ec1a53611543cd636ef06d2987f205369f0695a9171190d29f27c7d3375a2d4e85162274464dab14d841c2d2b4a44a4cb21414914589b13b22cde22d6e4f8b9242832349b059195069f5fa744385ba0c875f9de06919506bf26d3eb15a82a8ad2148b48a425101acd2ad26e52791721624fa44851f67a27c8b4dad4858485164d9453e9484f5373b46dde22c5369f3d4d63e27d1f27a9b7b9b42c5de2a71f1379da7e32058cf676ef26b1f4da0d4f030b95486f03fc5536953e854ccc0ad51d249228d3e54c562e14f9ec7c206494da5422b3d40cf242a7cb9538a72a412a7f27d4610a5f53c550306b4b83ea5d03568a94a8819ad4e492742666b19d2e085aa91b1513346a0b1f2f847cd71537ae51693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x2100a01000400000000000000000000, 0x40550f91fa000000000000000000000000) :=
  checkBlock 8 7 14 0x4b9f424e66a927c24d724e89f7593390a2c215024f642a7058afc75a9d022e4bf4981fd3f1b50a3f1709b8f8b7051c9d26b90b954a75161430b09fc7d0249bae2f0712b4f85fa2e45d4e810875496ab94288b2a4539525fae52608b9fe369f2e4955085cc7c4ea522851f5c89d09351ae62e8b1020f2935ca5424d72116b9119aca763ea9838a7042a6d021069d5aa7ca97b8bf0a77797eb9058a7ca78d83bd3653a2c0598dcf5069f4e842d16a75cad6071502b63f153f926206935c84f88a9a536ef23e47e06b94e86d0da2151f4e97213645d162aef0589c41363256a530b3684653e8309f9e906914e97303538276571b0a722c9b8f822e4ea75cbbc27cb18d94e4f45fca427d0645964127419667a0a741936526d4ec0d6b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x2100a01050000000000000000000000, 0x550f91fa000400000000000000000000) :=
  checkBlock 8 8 13 0x1744a60241a1c434b62332d20294c8cf75fa3e9b2dc4da9c4163e86886c8e060c7151034d92242c354e51bbc117969fcba45d0d438246f727cfe0610d77c0d4e4342f886cccff2b1153f90d41c7c41c0d6e42a541075914e911230125606848a71034e89d2ca0c9b0a6a6d06958a84a922653bdba4b4136578a94f034342126d4a89b29c9581824495969cc4a94e852529ec0e1b050874a8914dbbe460416167353a44950416070b3aa0d6e9f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x2100a01010000000000000000000000, 0x550f91fa040400000000000000000000) :=
  checkBlock 9 7 17 0x26e0f33083ccd2a4fcacef0a91369528e0e80c5d0308534a3a27c4757e851df158b83bc3bade8a6524c1dd6e2a65a3be33153e83fa6c25a9124d3e5bc5c23a494b88bcb50312b7ba043fc8d3e12b26cee9f4988a9fc915bc243bc7f3ba3e07f8dc8c48a06764991f23481927070319fc7623502775b9f4204e64981aca2934da9d2b0d1de23a854b48dc0cef4a8398934da3b0d3bd4e4ec142041ee8597d028509f9ba1695848fa2044e829e3e5f40a148583fc2d4e4da562e46c13a9799a547d1260bf27eaa5b42d022054e216a726d2b17236ef8aa062049305f429269504c4da814fc0c81bbc1cc1d4e69f3689b77a9e0a09f8a9a47740c2450996a0653a5411a9b27e2a2129f9b87703ec54ee9b22a9f25dde1094b98484a7d2a075a260a691d68553c8c45e3e254ef3ba06194a49dd465f81d685a49a442a07094f90520b0325435a154e810469dcfa84875a7c448be631f50a82811585cbcbe810e642a7c975388e90aa745c31a5a46c252a9386ab442e2a42d07549de1371d1a61a02de3b014650b5485bc7c8fa8c136a9999de1b4540c1271f9d88fa8d52819de4643fc8c26d7e5b946a9136ef99c5440c1b676435de771fe7e05b8aa7422a7f3b9270d5ba54fa3bc86a028a91507b81a167529a7c12303204ea1fc127493fa049f2a62abf04ec548ac3656456160fe9327dd6b78b9054340b73aa7e2e8282064f05779a4456164149526c9f86a4c11b9ea630536886a5440849c2d3e8d9df0548c0d4edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x2100a01080000000000000000000000, 0x550f91fa010400000000000000000000) :=
  checkBlock 9 8 14 0x47d151229f1d6a712622b1f1091f62a935181d71d809ac9354a348c8954b60e2fe0617f3309583cac2a54321051cac5c92a8b83a17178e81a62a4890b1333ba551f8ea044f83bcce2a5c9168d86a740d245c0e5a40d154f845894c54fe44c340d27f4192a9f09f5fa751ab502d67f214581a64f2109593c05154f8a70a73aa84a92563a8682a62a9303ea8c9d958a9275171f23a12b2194a3e09d949a62b0d08b4f93a27c9ac84958f89a9cc27ca99abac9517e53e771549c2d0227c4cca39aa3b01050c5e162750b86886ca52347602eb03eaa449a8c54ae66a09386a749f116a394c551add05cc762a1728b8f87f03b9fc938a83a92e3e24e168b08b8fad53a20414e896e92a5aca40735ac7c935f845a25ba424b54acad3e0a74e9cc4e91a2756a53a4408d48a765a4994eeb8688b42441ad409ec7e17295aa9c122b90aea745a8223447d16a7224955aa760705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x402100a01000000000000000000000000, 0x550f91fa090400000000000000000000) :=
  checkBlock 8 8 14 0x23e122dd44a2c9521a8183496c6ea749da569326e3e4d50d40e161033bcbf4113a135859d440cde933993610b2740e82dd459030c62fe0649c2cef84ab415a819da3e1b48ab742168b93839ca4da75ab52646d0a23e8b15a09a6d2450a8fc6c0854d9b64626e36eb8681ce4edd2741233b93a2a8107f568794292a9b7791f0812767a8b4a48f91f8da1a94a6c8d846c9dabcf64e09d20cf5318fc2c23f0d26dba246732046f4ea4606a702c89ac7e070b4195a46c2b4ea73056cd63e0eb157784dc8c8fc6e1a6f3f92913d8d88b26e3f033bc9484da15de42c8f842cf442cb4eb1b26e06730919350a818ad2532334c354e2073d2b42b4959489a6f1a4468ef568eb538ad4ac8d3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x2100a01000000000000000000000000, 0x4550f91fa090400000000000000000000) :=
  checkBlock 9 9 16 0x81a9c4661681ab43888fc6d4e23690a46025684ec6c45ab62ab50a15a84d4d321456160a734c849780b7421add4294214f150798590b4ea2a854255a4b425ce6dd0a2c9d21075a141bc769339a2c137289ce6aa70a18a84ea4e43178590b28404a96e6e93ab826bdd1550a5a7384ab4eb1d0429269b53840d4f291220eb53a163b0d4e91909385a072942414f1522b3534817f3795a5ef7456130d09d0954ec7d2923ef7868a2c9d21121a4c5c0be932164e75a2a8b075a2d0a3484849a7317d26a7858850754992b8cc2c256758cbdd1584c755a11f90ab490c0d0d08aa14938590b81c5c23ea38695a1292f845526732163aad226168b12642895215158682b66a691158ba143ad0a4195227aad39a4e160ea8b2429b45606a76ea0422d4610422a9d8b916a3868868f78ea2aa928dba1d645e367b895c5e2b0b40c8e91d3ae2e45c341d66a2140ea739ba1b1d7b89ac6c49a8e2b0956826e5284c042171b9ac5403fab5ee4e9a4722b42992a7f17e9d37c356a8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x600100a01080000000000000000000000, 0x570f91fa000000000000000000000000) :=
  checkBlock 9 8 16 0x434125949d61686845ca50d49a7c2570b4f88f21f2524485a2ca794845a44a7869729511220c4892ab14f91e2169f0ea8b085a24da7309f9e94124e9f4590f85a3c13d2c53e5748c354eb50b55897621c1b57627d625aa0c8f08f3690b40a9e7a095929bcb546885afc234ce544da6f06d41ad420d1692aec176459364e27b3f177278ca9e1a22c43516a75ca942e51623e8b08d11e46a7e4a2171f45904b614a4f44792a22d4a9f2168fa3443926b192d5c1bd2a5fc5c2d88922e3e8b894a2f0b05d2da2d3ea7368570755c94a8b1413a845c7d1a8585fcc563250a1a4e2a09536cc52585c5ca089dcc4a52e616a78781725786ca40ae6f3dc9c2b32d4a6bf1f12a4a53e8597212785a3d4a47c2168b8fafc45acd1a49c85afd1f07b4a9bd6325096a54b925a9fa2e961ec3ba54bf58895494b985c5c1bc7502dc5d169f9e9720899eca5172e616a748843a9c9506f46a3c13b5fa453e479dc47e56112479b616730e21c53e234ee44d12122369dd2a7b0754f91a0da5d98829c95939748d488496166d1d44f4daa752a2d6a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x400100a01080000000000000000000000, 0x2570f91fa000000000000000000000000) :=
  checkBlock 9 8 16 0x4342e61a8a886ce5669d080a2a8b45cca95095a542866f8aa2d3a80977070539629f5a832ac50729d2a45c29e4645d66734ebac2fe4e2e49d1b4275165dc2c2e43f9169da0c1d2a2550b11a274a529d16425154aae62e0b94ea2cbb22e1769522d13130a2c4d2baf828a6f4e94e8b02092289458832fd6a14b3d53a7e172712b4eca74589d25444a9d770f8684553b1743c09d2e4c25dcae1e13b2d045d4a7f95c54bb83a549f2dc7c449621630d5a82251a5892c7b0f647ad423d6aeb4f886a24b923b01080c34612d6269f2ec42517408b50b593a44bb4761ab14a90f0b222a7f9da2c2d65a22c2d5625da5422e831f83841e831f45422a8b3face1e75cac2d42d56291116b99692b05aac52a235732d838b92533b24a122b15ac9c12b3ba0aee1e24493cec4ed1b0175c340ff154061e07f95c1c4a9158e94748ac65a1734b48c2e47fa5c4c46c563e75c5d3a77045ca51a6e929216dd11e957584ea2d09112dd252eb23a5c88eae48f84a0e47417275878fe9d45a56560bf4e89f85c9c4a91b0f13e7312aa72ee1a11245a3442e4e951154743fc1d46b921a1163096c879dc2c65a8ac1d2a11f4548a770c28b5ca762e93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x100a01080000000000000000000000, 0x4570f91fa000000000000000000000000) :=
  checkBlock 8 9 15 0x22e7323e3add25208b4eb764207f3eac44a9198aa7417e8b4565212aeb5884aa2b1754b75261178ea9447b74455baa92d4b350c1c23e8d2c64a11b1f4a89489f5888d86c7d6a027d12699a84f966a18e9d44d552047ccd433593a1e84a344984ec9d3e43c53a4d5259ac5bb0102fd068f0419567aa75291a02da1d4a469b4955883686d47a3416d1e4385f9bc7b4f85391f5d45a9427d7e4aac53a22ea524a8b837ca4bb58854a632517f1752c3c2961e2c52a5f91709d468832354a20d63374fad62a14ea52342751a29d4b3b0a7528914496a0a75292a92d5caead6769f048a764a4584fa0c8722d6abf044a356a4a8bf52848a5414f578ca945f9122251ab594c7c5a844a3409f398f6b5494bb9bac42d67a5fa969a052c7d4e08b52c7c4a8419ed3e5fac56b3794c9e1b03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x600100a01000000000000000000000000, 0x570f91fa080000000000000000000000) :=
  checkBlock 9 10 17 0x8fb74274938fa1a8346c4354a126774682fe46770a541a7d3a4ac944695a11a838dc2445dba5692a2548d2b50a12b254249d043a748d4d88553a12410bf49a1621649c94a74fa0eae5b0bf8580bf8fc2d4a834f846d7e9d091afcef43a6c4aa7c2553e2349d5fa4cc24a414b1b4e9299da7c26e9e2fc2a335869574ea6e3f23049a963e21c93a0c935f92a13a4ad3d670b3793d4c408120e621bd4a9f26c9e9d24a17e9b05fc2e4aa59ec6e2e1de9f1361139aab53f1b8485309ea1d4a21c425122564a6f47c09a7556a7ce71b0895681c4ada8a4c85a0c8752c341c427e16ad0859a66a98b767615aa5424ea81539b44d89d5d895498b38588d13137a744dc344a8599bd3a5fc2e4a4f41270b5f8f64da762e052c8ccf0d049ab4ce8153c3c4f89b27c9d10e4fafe463bc9f52842e1a83094c8e3e43a16950419b57e02d904da329df234da344d81374f9ad461add03ba52655f9264f89f528195064d9b443e46939dd769d378bf0f69b07b0a6b34f820e4f0b5f9369d02967b254f82766f4193f0b5fc6e2e20cef25426cbb3788ba468d5f93f1b84836a94ad022f2747ce66d3782da953f1b02da7d4a5692a11b4f894c3c9f49cec13e49d450a438e7232770b36c341070d1b4a6027e770b299b5ba4d92a42d5a8153a440da7110936a564612a96ca4a513b173783be8e9d43448e7e25b2387ca4a543849d3b0b0949c54a8711f8ba469b5f891a166d01133d4b51f399bcdb1b14a2372d918294da6f85c354e1229b20c4a9227309e95c52a44294b2832549a17e424de8321206f26c24691c4e685087aea949536c6c42cd23bc37a9cbf1dd224a80db3d8d95d4b0d1234886f092966324f4ea16436afd0d38a9506257314aa753eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x400100a01000002000000000000000000, 0x2570f91fa080000000000000000000000) :=
  checkBlock 7 8 13 0x43c454eb949bc43d770900daa7569ce6a10297cae124ea2a29497a1709274a775a7c17d1a2561293842cf61e20c2fe2add07b9388ca0dd69f12b7584561e758dc871fd36954ec5c04ea55373b87848a7c91c3e4a7589b13f2704ecee030f216eb8b89504fd5ce6ad0ad215030f05f409274fbad4f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x800400100a01000000000000000000000000, 0x2570f91fa080002000000000000000000) :=
  checkBlock 8 10 15 0x12243d360eeb529c29d2a0a553a54bf2ee370b8688aa6ca78b84ec8c3f902a54a48791740a52a725cbb779bc28d3a092a96370b43c43ceeb545e1a48d17425de7b02d6527b0b54b4da56c6e6a04bd2cf7230ad5290215b4197c6d27868812527324a5a9ec12ea52984a97eb53dc340bf92a94ad29cda4d43696a53906a586c6d2b039a568b0945e162049d8a54ec944da9cb505b1ed3b1505b1ec9b56c25de9f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x400100a01000000000000000000000000, 0x8002570f91fa080002000000000000000000) :=
  checkBlock 9 8 17 0x426169720241c2d57e53c3ceb4381226f4ba54204dea785c34ef02896e56425de0ad8d98c254e72b27414a5336891c056a1051d20c9296a6315a53a95018dc3616216652049d06f4088128f2b2170d8d93a5b056cae12254835a82165f86c6d4e7375a7c3ad7e1d729216ad2954e262eb0895395a4ec2c8dc562e2526f2530f04395e5240a9cbb77891040a462ead28c0de7b2eca3408fe9d29d6611283059a74dd8b94e91106b5129204da4e96aef13a5ac542b54e5a90d496171b0bf4e8ef216dd20c77ab4a58b8892b54e0da832449d5abad3e13e5ac6c123173d8349b4b50f6914f976ef086c9c26cdf014562e0ff235a9770f3b816a5395cda0c66f106a58ba7c254deb30ef0958dc5d3e27c1fd3e4ac5d665d94e81015b1d37a556652852c957642c85c5cb5052a44b585c6c14b0b8b842cde52a0c955abad3e14a6f037bad138d842e3653225069f254812cd4f0d2161770f216eb86885c6e4a2948d9fc4a90652bac4093ebf0813aca60f65537ace2e9d42cec2ee1e10f4d946b52ee468b89b02d67e9d4d9095da1c5d8a70ee3ad4e4b9bd230d2361de8e4354f174a90705fc6e2e53cd41fe2e8494f2313a14f238688575a0e15a4aa6c399361d7478e87f34a74a74362e6f5989792c80a5323048a1295434ad9a895d1d2f13da3c5cde23717136b529e460714e94f470a748906b5404d243486c8c48e8a8b88bce63747053c356b0142bad3f2d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x100a01000000000000000000000000, 0x4570f91fa080000000000000000000000) :=
  checkBlock 9 10 17 0x455baa71bab31ba29cb524a5acac494da2fca75282fd06a55a93a56c35ee9f0a554a2e2a483a55094b90153976176953d84a90d4d56a2d45ac9d176ec053f1f026a659ba366d4f85489d59a349acee2a0a77ba7c9507b9bd7e0f78ca7d5a4aa0415a9f255ee1767559859c1e2e9d8e89707f5d895599334b98c0fabb102bf2f966870a29229f5ac0459841ad4a74953e5d83eaec52a9c53acd0e1414a98c4e90287a48294766f25ebb0f6bf05fc752ba0a4a4d56a9f9dbde1a8508d11742a7e3a0ff1527c29d5229d3ef76e814f174292b1d23454853aa43ecadee8bb750215a3752af72a483c5d3a21c918959490f33505171ba4ac0422abf3e90a4bd4e295520fa53cbc569bc7f4a85f8bf929bc375124655aa74fbde1a9303e94a9d0658da1c4aa9cda0849d50648c6c295064a898a965209598cdce610ea72028ba1245d274dd7e8ca0c958d9b414abf438e63d84a4975904662e6d16471236bfaea62a541a753e2fc94ab40debb3da74a700eb379ea0c1ed2a27b172fc3da36a541a753eb58a83e8fc3e8a75685496d4a4a9bc126ad348254b66f29d4a9f0875d826b5152994126a55fa364a10a7d2324653e8fa9495539b45f84a883529941bcda8d9288c9b48ca7d1f53a440893e94a6f094a9506bf3686510139a9c80a0c5288da95064890abf4fad61a46c8b82051275539b446d4eaea44538912753eb5029d3f379e85753e5d9966b010874f92e09159a7ce614e4b9bc4bafe360dab31669f43c878a68dafc106b324cde4b89120d3e4d12617e6f4383ea1d521ed66bb4ec941770f4ea37152a210e7d9292a14e8f97e7d1a4da24a2554e49cd522254349229f5ac35bb03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x104801850000000000000000000000, 0x550693fa000000000000000000000000) :=
  checkBlock 7 7 11 0xe28326a7fa6cdb032060838fbdc27507037988f1230d10d41c0c81a1a5bbcdd69f2061d6834f8245fe83cb4af21642c7fc6485c551248c0d2e10616ef375c343187d75922af3fc1f46386c0d3607126d070320e42c9b81c549481f61703a6c353adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x80000104801810000000000000000000000, 0x550693fa040000000000000000000000) :=
  checkBlock 8 9 14 0xdb0e7435b64d9661cea92172936c21670a4cbe5bc35e639e4e7f152252e113648848cdd0d46c05b6af09d6d9e61e67fcce5a36dce36c83cb46db9cfe1c2f357c6c49854bfd055989316649bfdb657c3c85a36092a0a6d274e2495058c8299e73723e165b4989f21e4ce329d1231b3fd0b5989d46c5493e8f236f304ed0d021229f47823cdf3d1130b8dc14ff4d84ce773501d5228f9ac0415f434990f13b0b4790b8d9ff25054c3c91ac89141d3a9a82be869310f54a6a8f9b90b8dc55b703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x104801810000004000000000000000, 0x800550693fa040000000000000000000000) :=
  checkBlock 8 8 16 0x1ee938abcc22a9d031aedee938591579a0446c439769d9281773b49c644386323c3790f4391ebb4d8274aa5b23d272509d245362ec9149c5502023d033b21e4a937f84086d43a748a915036a1d024e91f0b92a4dce1031579c0c18c1029d8abcd0610d4388747c0c21e2ae73857622af313b8689acce2a2a6630b6879285b7f886ccde70321a1862aaf4daa45b85b9fc46936af8a89d0d2eb83a1e1270f7f82ee760da932769b868eb3513b4781d4e2834e847ce64351f35276ff13a5dc2d262bc206470d0e6ff0ff99a1f0b4dc948689b93a8f91a164366a13a4dc8d0b92c5606db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x104801810000000000000000000000, 0x800550693fa040000004000000000000000) :=
  checkBlock 9 8 15 0x1e69d081859b670cd43cce78181cd1f036d9d446840d14ca4ec3449898d96067090d09d86aa42761adb1b7291526db85e715047b6e0e5982ce170d82849c2dee08382a1b57818436073504e9a50383b6c8689f1274e93f0b8195f0575854c2ceb0455528f5d823e6b3b4d92609d41926bb739ff0305db9d0b3ae021029b106e724cff81acc08f9ac550b1291d53a57936eb8080558ca3cff9d8eb3515991a6a9dc5606db999bc11f85c363613325a9739b6c20a9d3b870b6d2eb303852e936d813a5b49ca5670f7f81c254c6d2b03dca656937facc4cd360d2610714ea7c0a65f4e906b349c2dee26c1b5369f0919da4d1f2ec408ea21a9b0814ea4e661069f234415029336821d6647a7c1a53a36a4d230b09d23e1646c43c2d660ca814dbfc1b4914f82ed026d49b9c1529f26cca23f234e91a11a9b09b408e63aa3c16d3a939989bc8c41a6f0b10b4f926ff08d4d93e49cd4dadb03a98c194da879a846a046d13154a6c42e763a90eb37f8690da46a4dce13a690d213b0d99a2b3b099cd52e756d883081859ce9d2461b50f859fe9b05b4e82bd1a4ecc4da938298413abb24c26deeff0694e926e713b4e838a74ea46b6eae1029b23493137a68ea9d0514d926468eaff0694eb9c0939b98d1a4085d8ce651d41ccea9d47b6e6613191b6c2053e20d3a499370b10b599264dbfc6d8814f90e18d261b6634dcd411ab320d3a15e8d49834cf4bb4dc14da1dc24e46dce77204aa23e16bb20c0655dc9d0236885c6c4fa3cbb829fe9b489be0725 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x114801800000000000000000000000, 0x550693fa010000000000000000000000) :=
  checkBlock 8 8 17 0xe7041a160e57b6cb322e152872a294a34b78696af31ce2342be2e1467716e46aa49f86c54ff7984cde6af214348117454088d8dc1cff5492257c7db6891fe046abe2f151fe82915579370f6d9330918b8852528d99c35e69321e2a454a6c9f22c49d0d83b6d0a36c4688b20db6a927e3e0a98dbcdce2b4435661b6ff84a5c22f0556c3d270b049ace1673836abcad6daec518849dc097858c28111aff9287fa34ad84a4cb559824dff0910a1213ac548549c2c22552107292e4ff5abcd3ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x106801800000000000000000000000, 0x550793fa010000000000000000000000) :=
  checkBlock 9 8 16 0xb50eb5aa7c13eb5839fead1150694ba4e39e2ab58390f7fa029d022dd6891f66a2b49b099c2e1e931d69f42875a7c10b87bfd1621e938bab4eb1d1338a8e702ddce7d45c5475838972b449c3dfe0934f9531f0eb4f854c6dce4982e613333ac3acfe8745c15b0f7f9d50b0b045aa60ebb039d520b943d0d0b0983c563a810eb2162e6061729d75c3442d261728b4ec250a02a50f1f4ec0e4a0b754c645ca4c152e78d86d0eb47ab4a9436070b09bc5d0d5782be1b3375c042e4fe081abdce918b82bde70d42c85c0e67159a82be12932a439c49c3dfe75844bfe130b10b8d90b2a6129ac042bc22e4d5495f093f854a6b0199a1f158ea341fc5da768111f3fa353a06956c7c464b6bb8182de529d42dd60bb579364fa148784bc3ceb40e168d2162350b5c9660938fae50b8190b047a4c8185aecb32de1e1773b02150f0b5dc0dd69d92849acc87a361267f1cd7243d6e9d11b39846c550b22a87a4e06ad0b33f91b80a3e1231543d26af8b820d1a85ae446ab4972bc5c84eae4af468235729d09348abcad8bc5442d7211785a4d5a24d5e4d96f0f041a767657bac4f8a1ae42451aad49821a8dab922b94e8ad11749a349f8a88f21e8a91e9d047a06629e84fc9dd620522ad26e162b49d5dc0d16046ae526af2dc26cfe57857c0d271502ce1f4540a365cc2c4655ebb04f50f0b5d93e1127f3ac5b9b51a39c48e3eb71ce1072310681a2616bb40a761305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x104801800000000000000000000000, 0x5507b3fa010000000000000000000000) :=
  checkBlock 8 9 15 0xb71f4844148d4e912eb065548ea42bdc1730b26e6b170b98f8d2b50252f38ac2d5a13abb4590b20abb2bd664cc1f4eebb22c488918aab4146818c828d17378aa2e24448ab617058190110991a8c8b08b49845d265b1528b85851a2c28d17190b949837a756645c2e0a80c0d3e1170b15a46d524fbcc22e0a519e609d8ba2ca38495eb30b9368915695210293116a34ce2a06b32a2c51a3e0209d40a4424d16a3045a756656c2e0b0346b9c0fe22b29415169d27d2613a9310951b9c808034c96566194a750187bfc22a8b49884a75cf0b59840a7411aa99996aa379821a599ae4e9d05ac350594854cce02f3093a2d3a79c2dd6b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x100801850000000000000000000000, 0x5506d3fa000000000000000000000000) :=
  checkBlock 9 8 17 0x43c1416c4ee728d2de1af30ca21c4150f0b082c2c7e20b0b43bcd069d06f4ea360de5bca51b4191a43843ade1a06f948a54391b257f919237233fcb7041c8e9280c35e610b52a1c4a4ae42d1a439c424f0b868e64ea0e0a9b36c0c86886816e368696f0b36a0c871fe9181880a6ce122a8d90b46e1a97085936a586bdc2332d295153884e93b86a2aa585834834c354a5b5b9231052da0c874dc0de6123809ec1a50a1b431a146940d4a832120918cca6065b84ad6e9120c8191926d0648a948586bcc24f0d41893cac2dd230d96838cd4295070d4284d9c4434c6434f348e521c6168381c15d69f08da160e1069f0fa9b0f345e6e1f45ba4471949ce060e31b28e9726dfe1364892e3cd3b4512eff84808fa15c29f39c6d0f01acda9d4181b4e20e66d5ba0d3e2748582b95d4e93c7305bc66ba6d948737f9f48d4d87fa144da748d4bc0e4a039a7e368508dd2612f314a488fa0915ba7c973992d03998d36529f6520fa710a53ba36360389f48d27a6c9703ea94e20af3f4a53646a0d3b038a90713e4b92f57bccff13a4889742842a5d1a15e8d2dcee11a91274fa244692353749081add3e57831c0cf310335a352f3721e0c68512e4da3607252462172945c46a760e11b1b08546936eb7987989f5b95d1b12e09e85469ac3cd3a2949f5b91b1f24e49ca68d96f0b81a0e1adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x100801840400000000000000000000, 0x5506d3fa010000000000000000000000) :=
  checkBlock 8 8 18 0x13aeb05193610e46ca6030d798f31cea33a84a4de43843cde0b0b02dc5c87929e610e4196e0a9b0e74791a41a8d3a01c5fe8f2b8c65ba8cef031d623675c3442e1a4d91b0379846a8dce1733d234469068a92e13b85a0c8d81c348fb85ee45441617033dc1070b82bac2dce19ea8cea1c486bdceb04a5ef1585a0a46c0c206e7478369c51aa34ea7c4b846e7a830b68707da1a5e0620c25e8627e365bc0e2a08321c97286364d5733d82805742c14db1b046c7d062365ccd60a0429ad1a32c35e7153f882c3c829e68727c9705b4f90e25cf321d1b0301d72986c1c87a4f058f815e3e3cca0c7e0a13c79a0a9f25e2a710872d81c4af2522a829d49e03a8e3052e93c5721ca64b843cdc21e6e978dc2c8d81a0c494fa41cfe21a6924a87216216710fc9e4ba0c8d81a6d3adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x100801840000000000000000000000, 0x5506d3fa010400000000000000000000) :=
  checkBlock 9 8 17 0x85a8440e1697073839032071520e169d091809032849115ab98a90712780a4b03454455170b738246072d2071522a0ad5cc560675c2db69f28e0eb44917035184560690a2c6d073c560e11538a2e06db4e80f373a762b073fd010db4890622a7198c0d3eb710626cad8a89b0973ac0ce708956a86161432506d34a6ce7050c8e5241850a2c46e3e87ca6062366b73c2d3a3ac8ac0c06f47a2e06e7056c6c2368b81ae48edb0215d735435e70100b93ac0d16db2ce1613b419165d0734188fb6d1622cea1171f349646d38a753e05d9aa7c1171581a243ad121ed3e2070b6da84818164e303459362841c52284935b61d69f1251c51651c0c2866e38b6cea86a756f05037c0e2a41448a144a4b9434859ac0e0209b48ca44189b3789b7fc35ee4345187f97e1a6906135834c14da0c28317cff86c0d3a10b75a2c22d46082bace64d9b40d26d948269c6161de0a8b4ec0c45842e06751de02034c365b2906d81a2c0d26b7986d81a8d3a9f5b842cea0de9106f35c153a8b04ea2e2e01c4da6b22e6b010891a652092ca4966b4f86b45a7606a310380883a243592580a1703949037f885c942164581a0f150489362a1224d08b859b4ff81c153ab37388304b9fe362261a5c825cff1b2e60b15041a261a21b030633aa1444abc22d3ee79a845a7caf25c2255e81c3426a9f3aae60b0b05cc5c30c969220621cee552e423ef326912698682266e5c93444843d1b40c83253ba7e7390308b81b9e166d09a2e493c3c690ffa0c0e3f0d82a75b68d1075984da1c8d6d88fa5c468173058fb6cb38da7c2bd66173056d9fe1622aaf10645546235e659a7deee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x100801904000000000000000000000, 0x5506d3fa040000000000000000000000) :=
  checkBlock 8 7 13 0x10581a4c81aec518974988189351c5c4e88123527094fbcc79909519760af85c5c42e130382b9c06182c3e16126f7798850c3053dd76e113e23494c0d0547d167582360f271021228d79a16af20a42d5e42c1edc21ee170541d170f048cd51a5282451b358a848abc246160918594d1a8b82c0d260ff54c7443d1675c153a2042760a6f1234392643dfe07943a948186a2a7d024dff1d414ea22a8298c7faa50221f0570a2d76db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x100801804000000000800000000000, 0x5506d3fa140000000000000000000000) :=
  checkBlock 9 8 16 0x59827c8bace367ba15e70b0e117649a5258b6cfa09385a151628e2f0716610ebb549332ce162c4153333ea2edb878b37bbfc225c20bb708bb73a24b19a8f711785976e7126e11e6126f33ad3e11b0b45c7ba16f359ac50b090f74688d6d9c23fd0b3acdb2129327d62176e12a893a4c70aecf727475885a05760f70946ceb798971270f42ceb6d884bccdb3fd66b142849c28dfe6dca606932067faec1ede6126db87ac54a01b606932ee5208559a3562ff051bdd1a8589345d4a14a6924c75859a747ba4ca53f8474fe81244eb46a1562f30eb7988dc2c52aee06db0936d8970f651a4d76858b310a5288584ac49379b866f0d045d1a81499660fe499dc11b0d4990b2368692b7bc2566b12165191921a8d216b184a7de613e93011a933fa36818b93ef311b126914089308d3e898a329399845a352281948bb52c0dce0938e89181a04049a04a594cdc9aa34e781ccc46e0e252891029381c5db7150b139870accdb5d85b8189321e24d0385885c3d76db21a21a935db8516010a9140a3526db1fc8da1eb1050ace365782c53740a4c49b6e1e11a911439bb6e070b8b824cba46c5422f2785a365d89d24c2466e8dc2ca1aee06e71ce236e785b841ec934f822f5b959e72d59ac61305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x800000000100801804000000000004000000000, 0x5506d3fa140000000000800000000000) :=
  checkBlock 7 7 13 0xb309345bfceb3dc58846bcce108d59902b142c2412329040c2e52db81c542752620693206b13856616c8fa8d3e2066dc6c8da0717070a8d3f091228b2c831b6c4e616049abe730b87823d26599170b81c5c206e785885b853e0e6931034f926b358c24da40c8d1fc08d39b6e3a8b00936dabe1f0b9c91f2370b818db0fe912962b170e759873acc8dc2e2e0af31a4c9f2168d81c250305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x800000000100801804000000000000000000000, 0x5506d3fa140000000000804000000000) :=
  checkBlock 9 8 16 0x1762c49d598ff6d9542edfe7b8e736e7a216db27c7987f2ca053a0eb40c2cff13e6da3c479f562851d62edfe7ba9442d620b18dbcdc224c5db6c5db843f847b6cfa3ad1a1268d385222ec81b6c1fd2246acccab19a881a4cf709ac0d265db6c2ec3ccfe932981a5270b4790b4f899c2d173fc40e1679a126559810b999a606631228d6dac50a27c2068740aecf321f171031febb3dc7f0feb1959f54b0d09321e06177035980fa6340a4ca50b34391eb17383ea04a514abb2748b92912639c5d1e4bac5b7150b15993e6d8db81848c0d1b087123034552620576db45939024db73985c3c24c59ac522528916dc5410b319a4a51468f4993b038b827d465997679818c5d94d0247a4c9d81b9c22e9385976e12061a481a6a655989f2cd0340ac6130516636dfe759ee384e713e9d1e623487a15664fac6121770305d9666f8187bc2c99accbb7fa128bac4518857b9175286940c8190b8b88d84a14a558bcc0d2b1428234d3033790f8bb6c09724db651cce1e06da14a558c6de6e18684ce324689724d66040cce529309359ac4a508b4994aa37385891b230612533147c2c0e6934683c96e17176dc0e2a0bb85acc2edb7030a381a368b08194d660db9cc3c4e526579170385829636a32062347f42d66b1122db8ac5c07f36acc9f11b7388d81a05620814688158c0e2a708176b39ab9c1266d3ad630385c260a3b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x100801804000000000000000000000, 0x80000005506d3fa140000000000800000000000) :=
  checkBlock 9 7 14 0x498db58977073fc0a579c5c8b8d9d70b3dc4e8f321eb327d63091ee235b670884a0436ceb39884a3606425769158849b848d2a8f710b4091adb176e1081b6e6a2cc2cd26f311748b6d1a45d4185885c6cbb425c2b142857a4c7faec58c5d4b0d0c22050d59846a8c46bdc1027f24e2ea521610b40a4c84acd1ab1799330a346c242bde608d8dc5ca951976046ca4d6812169d59c1c08198ca5262356252c0dce15285c0c83849a3457c2e07176dc541670b8d822f0b799771b3790b07342b6ce71b6ff458b111a2cd0f589c28584811b098e94a9f2121e70945c8bca60e8191752b9c41e8a2070b94b6e2a05b819bc146898d93b09206217034562e1fee74ae12b336c8589d4991a215c23ac916da2c818db3853e2c458c6c85c0e2e1c30b0e185a7c40ceb4f84ec2ce159ac6126d0db818b340c1ce3adb0db85b85162170f40d158b83850b4fcac73c5c2726d8591b0384a060a06dbfd1607358c6e2e752167b8bb3fc8d0ea8bc2db611b79c2cbb3ddc20599ce371711b0958a1442d0f8ba9428c40c263a1468152881a4c4fa0440c379170794a3428e2ea57384a6073310b4993b176dc56924d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x100801800400004000000000000000, 0x5506d3fa044000000000000000000000) :=
  checkBlock 9 8 15 0x3cc41a8c43857a0443aec9b85858a6c1cf1b43946bb7f845e171b0ea5893af779aa40835d927292c44384eaecb187c8c429cf1783879a5c2ee6602e69f499bc2d1949c3dfedb0a38388d2dc1338c96caf5885891b330834ea6ca37985d89d51c6451adc8d73a060610f81c2c73a8c08746e0657ac61646428d028dc0dcebb09d5c8b946e2e163034d8f751bcd520a973c1c2364694937077b2a172987a421369d11ab124e2e1628d233292744e8f246ae667036dc543dc11a8326d62eb15ebb085047abcc6eb4184d90eb15daa410227552bb26c08f9b98c2051ea941936eb58c0e1624c10e8554aec16cc60da9323e9d51854a74b14d836a1c930a340a6c0ce9d43946a95dc0dfe24c518fe8d10351927370a34993ab908fac5154184dca43b9fc42e06933c8791067f0feb124d1a1039b9ac3ba4c9b057a055281a0e333307f5893a1028d20cb98ac5de62ec214fe5da0c5884da750a4992e085919fd770f09da151f41bac42c5c274b19989312e25d26e15dbfc1493f973338a88110aeb46d624ebcc216831acc64d92e032a0d37414e8429ac3ca4d76085a146747a3263033c94eb41a6c8d58c0db70d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x100801800400000080000000000000, 0x5506d3fa044000004000000000000000) :=
  checkBlock 8 8 16 0x1367f85bcc284215fe93162eb859e69f05cc0480c5de60eb80a1d764daa4485260ce9b13ae72de062670313a1533781b9ce15d8af046a6d3b031fc931361cf1b5482453a4f8189357c5de715095ceca14f827d62eb032c94da49416ce2814ea6c08f369373d2da4c135027582049a5518c1631b2049da74ff9c83bac6460cab131824c82b14d9b64abb81c143dcd249526578810ceb111f58c1419c8d5893aff09b2d8478ee46bdc9b7f95e9381840dee9d1fc20d3a3fa6c09b236166d81a4c1fe3717799031363dc8fc0d061374196f0399ac48184fa068358c144d84755223606834e8fef3758247258188726c40d363fa0440d364390aa9859c2b106b058a064a9b819265cbfd770d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x100801800400000000000000000000, 0x5506d3fa044000004080000000000000) :=
  checkBlock 9 9 17 0xb154c2c9191f8d894c361e04d50b8ea14bb86ccc2a66e8d88586c8dd6db0a31630d2ee3675839cff0b11f2bc47d2685aeea610d8fa16470f04693542c8e0250d7685badb7050a34f84e9262930b4050a17d335db6e1e90bfc24449a356246c49a35ce1033702bd6249d366e8d2e52913610b54a4283216873288746a75b62041268d99922b13acbb051ced260dab1275361e44cd2e19536815dbfc4390a1e40daeba8cd51a1725b498b709b439948d4e883504a0a14810da1b50665083368491b4ce57a356242c3c8ee935db6e1a08f27cdadb00b73b4fbfe6a4d82355edb8f89b9b50d25e16930814d89b5b93e4985ba6e3e859432dc4193e49c7ceb0409ad3e41848ea26d4e61e53d0f49dd70b6da744f92957847a7e1613a8104fa0cb6499b536b123e106db859fe102db39c39cffa8849cde16126db39e7a6d0ee162773690a42d029d9c826d02ff24edb0936dc2e1abb82c0c26c7f9e69d40636136f328c202856dc3d2786a060389fdcea324cdb13610f4796f333184790d57a34b949c0426d1a23526518519dd3b030af409018d89b5892628c1268d3b9fc36cfe4993701869720eea326d3af38a8215c27f0a98389b4ea02a324c1dd064d850a6ce71ee3611b419270d57bcc99882c2ce145526143013cc80846c050a8291d73a0c2dc10d9cced1b052a50b80c3c2a60e21a8f2dc216465496f0f1531b8091b2e50f2060b153f84362a8dc050508dc35e6b102361f0147a4d5edb027e173d4194611a8f2e52607748a35622e43cce29b24c0b932c2d0649b6ca34e8830b98590b4d91f51a7416cdab1137479fe5c9469382c0ca717 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x400102801800040000000000000000000, 0x5506d3fa044400000000000000000000) :=
  checkBlock 9 7 16 0x8d172419fc4de16bb041aecb716e5b8fa370304da1c81adc8194903107274751b85bac23e8d399763f8509667f2ee162e41bd26bb26c204e25b0e61cd264781029f8f9cd6e0349bd27275d9b60611a499033947c93a168508fc2d2659aec42d724d893a4d765bc0c24d765b8b740a1a5c9861e0da7516e40e168d10b5d96e4da042850e4196e40d1a40881c2d0142836a85366107f42e36819031cc832ccbb9b85b9770b939bdd72508d5c81665748a3410a831159d942b34690e7f8d8b710b9ca4e172538a9fe1e1274308f49c2c39ae447ce6b781c5c24b032286d07134c0d261fc913ad011264fe0639881b9e161ce026d46893127252050120d764f83990f499c47f085c0c7324c3f90f49c5cb275122758359a61a8d5c83acee8fd0c4a66e2364a45c42e827108d369032598847d1b3708d9bc5d2227c48a1a8d5cc0d6e8b06d3897621d062dc3f90f10f3fa4c9f858735b965722ec07f36a4aa12eeb638a4c75a7cd2116b9142929fc913ac8582ce171b929066d46873acd2547c8792585aed0309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x400100801800040000000000000000000, 0x5506f3fa044400000000000000000000) :=
  checkBlock 9 8 17 0x1033ac28d021ad1b4689bc0e1709040a8e2e10749a2ca3217095985dc9c45656146755dc643cd230b10b599460df2511b84c5459c2ce29f06f59926458932cc0cf0b50a2d2249422d261171940c55468d81b9c08b1362e5170f49c5d0d8590b24f171e639e17091093588bc565645c8b85c3d66045c9e7eb30459ccef0d75849e16eb0b385885a84da13f0b06f26cb348c34308b337a1649a3e037a4652a14d9b51a0deb324ca3055299c5032513608f4996e1651a3f17039914811b526495361029326e1675c241b6621298f9b47fc5d221948d45c2170f8bcc48fa1709037a3481ae82051b1542e2e919b813e918fa1a8d2042192603899522770ca9f26e3e13681236166d92848a3459435728b81adc21e933f81dd071b21f2545e1a12e1cf275dc9446a0c0df0b4381950e4896d3620c379cc49cee4daed264ec5ba6e2e0de830939ace69326e126d06d398e24b8775d9d6252714d84dc942164d38c24912350681818810204e24256e5b0184b709389b45ba460693084adce6eb4f842e1a81c6c1fcd22170d4292720e06eb1fe0de932345dcc4690552dcee1ccca9181a1f251ce49c4b4de7f8d84556e7f87824ca685a46071708b97e8685846a4c7f9ba4a21e75cb41ce6f2de9a20e1703368bb176e7048cf4bb3ac9b0340c2566b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x4000100801800040000000000000000000, 0x45506d3fa044400000000000000000000) :=
  checkBlock 8 8 14 0x54a0494884a0c7342a2a8d2822443cd231510992c75020eb40cd32902cc8b9bca606085ca63f03425fe8bc9406f81c2d225cc551ab71271d6b7aa82dd235510993842bae164956f1d4090b24ab7047a14d2b910e3492621717429e71d46b6c176870a0ced0aeba2a4a8a820d0a4ec8d498fdee26f5106f19d228d504204fa4a459a3523152160611e102b712e8d92c0c4a6069b206216236072543e528bacc2a50a217259482a64b2b09b2a64b0343aedfe07d92c0c809038a94d92a6c40e16b720210f34c0e4a16f038aca48501dd6f150a4a160f1b3fa4e1fe1f176d90907d548fe1b67d759ee2a6134503bccd26206a91dc49a070945d0606da4d1b0980c54204b336cfe4742cc8ea04bf09468439f50954a15e6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x100801800040000000000000000000, 0x445506d3fa044400000000000000000000) :=
  checkBlock 9 9 14 0x2068d42c126459d4a591a2352224c8b26e1e8ba06062171710385a048d79adc8d85ba43330a345837a2d668d051c5c8b46a3281838293254fa447d24c4cc9f9f422d6e918ca043389298546458859145ba2d228d81b9c46e0e1730b27c22e9139ade061369140b6c11b0928c0b32060e451f546b779879c050b1e68108b9fde65983cd670922d468d73896c05070425668583a0439c8dbce12204a91ce116b754c050b99a1e8d6dc7449894d25668b8971ee87a6c2de1e23522b327c21d528f1521ee912a440c3e32bb818253192dc0c24419cb6818c83ec0c378813ea1d52bb1095d8235072505b96cc216e772a8e73322e9181acdce0fa10794c650333061091c0cc28399aa49f2cc10a73cfd6611b7390a5bcfd5248c2a6668da46e781c2420d529492d8d85496c80a4607177989b83b9c44dadc23cc2a9968399d4f346c0c15255245cf011ce48c9da353342d0f4a6072509183816e54ccd1a7f46e0212930a6c39aa420c9b27a36071708539d038b92d0429c51a810b79690aa979c25b6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x100801800000000000000000000000, 0x5506d3fa044440000000000000000000) :=
  checkBlock 9 10 16 0x45822c2466d38a8e6b2581adcf31b636e063f8db8b946137030a18db6e122bc5095f0f027e570945ce60e69f4585794cb96dc0cf349c7c878812e6068d80e29f5ca4db636c39c3fb6e36f316e236e72dd466d84588b73cdc15e8148ae527038480968b3fb9c73accb708124d461169328d6f0302061e93070c3c3da4526b957b6e2f1509bc0e1208b48c0c339163fa84123154087991e938183ce069359abdce01231543d0286c5d26af2121fc3fabe36b37082453e8b1430f3ac1728b20d3e0a1849b5122e527035b8081a4d728b4892775a7c73acc1d6752780e7a194cb392c6c84ae4fea106f042c96367f59a0610939cbe7b08139cf61ece2b943440c9bc3cae8f49abdb70b04361eb33cc50bad6e7382ccfea125caf0af4d859a8449abd0a4bc3c26d665c8859b54257bac07f48a16a18d88689bc2d26af87c5c4183ad069f358fe1730f49a2db701048804f37c6d061850949abe2f0b3ad02048838c94db2b23ce61842990b419e6449b49157a4ceb0e20c70b1e69357809e834892e3f2122450941885c6c8f92abd029b81845e1e869fc733ac4b61281a5d66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x306801010000000000000000000000, 0x550693fa800000000000000000000000) :=
  checkBlock 8 7 16 0x9d3291d4ac340758caed1e4d55f0309f8f97a0ca9f10d5e9269b8390d81819d365b9770d03aa3d764dc0c49842d6e9d24d1e4a82a5268957893598af4dc06666f1035188fc1c253074995f190bb4995e0b6898ec0421ab74e90f5e9461370d14701579968a05ec7683072763ac0c5d849c1c47c0d3611aaf24c91a3d4618c2bdde81a6c4786357a52a332c342472d9d8692bd6e10b49aecaf26e67019a810f499fc8f5dc1c1cc4a60e7f4984ce1a399fc6f43d7a21a8795d5e9b4a9f42de0e20e4de07358c817aef4d92735049c1e3a2bc57a1e5ba6cfa9586c5c41d035193e2bd362bc16ef33bd0344a8c0ca5b4aa7c798638187303eccdde8799d7a22eef07ba3bcd2957a6e1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x306801000000000000000000000000, 0x550693fa810000000000000000000000) :=
  checkBlock 9 9 15 0x495424fc2c1275b93e5dd3e4227d6b0712d5b93e59c041e6af2dc9f44849accbb2bc42e1a9f42942126ad090a1d6e49a8484a8c9f0aa425464f95a1cc84909809095da856e8f3ac7403ec1d471f146932768a9292a10d84a8ca9084a8c2b546a98f936930934d96e24c4da1426e1e4faccb784c2c54846506a308f42aa612bb8ea042cd0a43440e6ab914243c1fcfa2252b0d4993aa310d9a917089254def310d9aae526af8f82ce2f091730d0b981c9449847a7e073513e167094984951f0950a3f1d85881c4d1f0af818af9cc345492a41d23043aa6ab1b436131d80a34117274f9662056e2dd42117131470709d92c3d2627c27d5a21f251369d2e566932dc10992a4e8d2289f252b30614e917424e6b73692aa113a49c91a4eb94fc0e160b7878a18da8c89a36af80849e169d2bc9388309340e1f0b166ef2dd3a57827b51369d54325095508b757a0627492a84ef40e17095dc14206799bd163d832a243bd0e1df052d512a125445c8dc24fe0473f9065a9cd4256acc3988699cc61de82adcb59480caa99e8c2810614087b50ca4fe9b85865087224eaa12542544ac2542b306545845a127f10f31863359dc4a4de894aabc10742e6a655b843d16b72bd2a508b72bc91c3e1a9b8082172fa5929379cd0d07f54a040c27f4a95a07f4d92507f4dc250b0b40acc9a879a548d2160225443d130594952af49821512a910d318319dcfa49a124044bd0b32c2566950216613e956128081be4e7f0f6ef2de0aa12b576bd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x302801040000000000000000000000, 0x5506d3fa800000000000000000000000) :=
  checkBlock 9 9 17 0x15e42451d172693c87518ee28d139a820e529b5ec3420a87508ef20aa15b8b9172a54a45685691ab9818419b543054f80c669a0a6c15f0d598818677796e57c353650af41c448e1aef5e91a13177af5660ef4daf5035b84da3421f294daf55f0544c2c45d1347c5bc0d7a08d21d3659af442ca5a6c23536b739c240e2b98f80ef1f94a948fa1ebd4d826d0b94c3d6e0b985a949fca53f039281c4ee22d0b5b90b599bc41de69f11f7784da1c46a169f2de06a5103948a0c5d0342d2312d81ca63e12d81ca61e11f37c8d1777849e52779bd0f5984d09581ca42169b39bbd0f5baf61a0e606986c9d074daf415e4686adc206bd295365984492a570bd2b89b2252d818d67b5bc3c0de7704aa44b983cb493c0ce29f07b1cd6e21e9b17256a7e06598870a533bbc8187311330a1ddeb72cd7b0b82a744d8a308fc1d3e832069b13e5b936136b713f034ec265a25487c0c389de0be4f46817ce25b9de8934a06a311f40cf6428232a536927858fc08f99606711a54b2914af341a7c04de06639e91a9128cf640c7984f3d9dea34493e4aabc949298793e3cc41a963e11a7123e83041c9e530f1069f2542553e1c61eb7818206631f9f437947469e6449c440cc6949e6950a38ba3eef5792906391a2eef47c1f4e24184e9c4d648d1f45dde6f10f9c88d206799f4c2af5ea6e1ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x400302801200000000000000000000000, 0x5506d3fa840000000000000000000000) :=
  checkBlock 7 8 14 0x8921ea109596693206838781960643e3b371061733d49c9e160879bc0d6e9d10f5082170f949de86a0cb95282864e5bc3c2f4f685bbd3a077a04eea32841cd42bd21608141954b787841af48177a74c23bc093206173d206b74ae1e50cb377a74af37c94598b7508255de5ba84af5e81266fa5c3c12b0f23d42b710b50887cb489cad255ebbd3b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x500302801000000000000000000000000, 0x5506d3faa40000000000000000000000) :=
  checkBlock 8 9 12 0x6f07f5287f46877a741fd428d30a8c1732d4e4e6b712d4e92a5290a07f9cca50d5ea6c4f89d29457af4a795e1bd3f433f829a8c9f2bc0c6afa79bc579668546c6c166930fea109b49abd1a52811b0d4d9a4a55e81bd429f166af8dc2c24d465984da4d5e21a4ea6c4eacd7a4b44995ea515315f1b3697286a3426e4629526bd9c84eacca9a6d0b0f0b79d89b2de7e476160b946a7c4dd1aaf8988d07f46a8cbd17a46abe36172af28cb70a19265ece6162173987ca4468bd1428d57a16142f328d3f1ba787f0a3a7a7c37abca18af8d9370b0935193626d0a5bc3e4a8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x400302801000000000000000000000000, 0x15506d3faa40000000000000000000000) :=
  checkBlock 9 8 16 0x6f2ac351d0579e5468b2065790345a941bd6609b449bd5e50af43f881c3d36041d7a714991239c9d662e56e09b30d44ef11e23d6e3f9dea10b32dea2779be4a07134ae4255e681adc529034f9365ea0c818378febd4da85169d021d17293f9de3bc2530f49877a0d3b2508342887a0d7a81a2d4a3bd5a1d489ab449d5a06192d1c1be0f275ca4c93847a34496129d2b57252c0c4a8935289356a853e08d93a7ca508b4f88b9cd1e4d894a3c8927cde9d0e603acdce66d479721fd4a1bd2a24a939ec11f033d881c5d09399b45ca553aa1043d369d46842512734a4438f6226733fa7542bd5b88d03f94d1a21f254ea1a5ca148787309ca3636939727f8b81b6728d256120224cb1b2e49e4504a4dab73990a9d0469fc9d32a54dea11de2967f24e1e0e6a126c87a4c33a74468b74e8a687a367f8b8234fe9507f8da8493041cc5de3fa7612bd5988da34bd04a9868f1305ca36120c68d13e6f2e50ab30284c3173d8a145817b299ba2d0905e9ec7923e6f17818469fc46d1a429bd668910945cce47845a257a5295a226892b49b09b3da1503026cde7b02f9ee2e45a06730d05f3dae426e4a89810aad26c8922ce44969e119b9ce66e6140e2e8f46a4d5f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x302801000000000000000000000000, 0x45506d3fa840000000000000000000000) :=
  checkBlock 9 8 15 0x47c5c8b1361767d41c3e0e80843d168bc1c21553014681fe0249a3d4210b46d1a1765f14a8b13b1750c1d5b1d0934d881a8c43946bb45cfa45822e9394a54233039489cca60220210e499b6528e9f5768ba9445e521df095884dc74778ef429364aac53a13b4145c8b08540cfa24c9d928b18ba6c0fe7da0aed4a8387823e0645d3aa52c41fc9d5c94a9f162295254263e27452c04d2a3058a765a9388f27d0b81adc47d4624d5e15e89215de2bc42e2e45a4c22ea38f87d57a0642ac54b1909d5293b21d465788ba1509294294fa84c7d624b52580c3d1b0d077c348f8d66f5883fc2c226029b040503aaccc80bbd0b4da756e0b349ca4126af2ce4b0b11d1263bd4a56c34fa10b77a549392aec499620ca7f12ab194845d0a930e21fd2ab18684f50a19e065321242e4aa910d84a2e43430c252ab14e842cca83a5424e7799cc210793ca4b137a7566274a91dea51de06554a067b2502ce169306554a169da2a1b095da0c49841a4d664d886a6e3e47c24d5e4e84e995664dc96162132d16e46c9d2cc9b85a5f2580a361e216085c94cb0141e527f24c84845c0509328389fc6f24648e028798448e1285a06879964a9d08dc3e4a4942367f969ce024492612749c3c21f2910f92c04c2404e66f046e0273969fd3ab30779d64a0f729075968799d66e738082068734c8407f39ccceb0910e41d01203093a87b4ac740ff2384a1e85a064250b77c953ab71094a81f52a21677cde4b0108377a165bc24e61df0142492841c960208941aa6126f12ab74eaed42bd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x2304801400000000000000000000000, 0x5506b3fa800000000000000000000000) :=
  checkBlock 8 8 15 0x40445acc14e9f47ca0c861614f85a9cb18290513581a031f1fc2260220a7f5087f53ade6e732161170b5996e145859e54e0f74dc1c539168b9458fc2e3a1370b03fc2e4e81a3aa782a042c6161f48b2d41f56a549be021fc82a842d60285a6d664142426f4d91a4ac055e1171f07f2be7b053dc51cfe57859abcde91c054f1b101459260f7329629559845a24f72c44588ecd6027b9625ba5414cc245d664a8612348b44a4d5e123a7c0446d2da7832aa5ee499bcb112a4283e995520fa65255627f1338d837c8437831d1cc2449272b13926aa937c6dee0fe5b20c8ba4d62af4d87ba24a92144b5398fc5c4991280a2c254d6b54f87f2a4b711f4090a9326a09ac0cc31f135239067f27e160de3c95d522164b5ba241ef219986f8d837a24b18ba4629e6f0a3c5d1baaabd0b30a6d4f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x2304801000000000000000000000000, 0x5506b3fac00000000000000000000000) :=
  checkBlock 9 10 16 0x75129126b983849abcb986c7c475525c82151aaf2e61af713610a9d1fd663a9420eb215cc2c8692740c81a7493ae61705073499292e42e4bf0d8f89aa042e66b2124e10a81accb9909be171710a173293a90109d549726f15a5ca4d1a24c2a5124755a1d5731f23a0eb3528b1d568755cc2d0224c86c05031260815cc9e0686c2e0a8b10a14224f2185a2e8cca4ea254850891d66a4a845ea73d42c2c86c0d0204dc0e330b207230b926e072782a9c80ad42560e4861642c44a2d01050c9e16a72d53e1540ee951cca1949d63a0954e94f3b0fe1fc9f2a66a4aa4d024e40953e956730d21a9d04ac5d264f9430b135549664e84aa73294761b0146886a7427d2621b0157a2c2469f49a9e0ab7041a555e41c2555e49c35034d821aaf54d14868935784355eb74da54fa10b4995e9502dcfa9347c0fb474d926af4ac35198ba0a09f85a368bacc2566f031032389312657a6d2a41c354e15f19091a6cb786a542565226c8189b869ae465ba7d6ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x402300801000000000000000000000000, 0x5506f3fa800000000000000000000000) :=
  checkBlock 9 8 18 0x12b40c50894c0c23a939dc353f0b038c0c8521ab949896c344fc0d6e9d2f4206af081c35729f2cd1a4354a0deb740c21a6f5c90681a7d3a1065ccecad093ae51a930934695aaf02e6733b46d3e5b841ced1b2949357c34b309889320d73274f96e57c0c1398693b078ea5e1fc2f8feb32dc4ea7e4e14b0d4de36bd858b9136575728d04e9dc9346acc05794a6f9dd3e520af9fade260af9ca96370d16623b3f27d3a23b3f8d89d06f50869142a54f86f57c6e9ebd80a2c4d9198190317a59c4d1b12613749c757a81cf51a2369f0b79bc0c26a8d9889acf6368eaf617092064a96614b0714a8d464b74f822d4a9b2dc26d7aaf0832e67608393ae60624f034ea1a9f8585b95f0d1360899ae5a732bcb99a93a0b326ca26b86a7c4a846c6c854d8414494a09fac94b3d4eaf602136b70529c61aaf10d5b8449069b57a542369b57af4254e212a6b4d841e1a83528735ba7d62b509b172a5136832b4214e65cad53e0b5899c416a890de9b80c9c46d5e4fc2c8d94a13e7315e814184f9cd6b355e813b2996a7c0febd4667652c6c27c42ace7627d2657c2c48d5a13e8524c49916af5296e13eb708b8ec2d7a7908b528589fcaf5e93e8308b4f9622c426e463794a9f42826d3f2313f1b42d7a06f8daf445a955eb58689d2044daf41bc52c349d8c859a749e89116a116b55ba74a58cca410241ca4b9aba9e0df4f98c2e4e9f0a58cabe06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x2300801000000000000000000000000, 0x45506f3fa800000000000000000000000) :=
  checkBlock 9 9 16 0x9f91884a7d0ab11520af40c2e2e09d8f88b3f9633308b206932c666af28c9f2662a33357c5c8f9032bd024581650a49cf5034fa9e1aa513e528b11018da7c127019badd7a037cce06a517ab107d52a8c0d69584903588276069b3792617a731265eaa4feb712d8f94b0a5a8c7e2e8085bcfc5ecd6129f8682c50a8105bc5d627b88fc5d3aa51621094ec74096c5cbe7f59ac50a9a80d67d8fa8c09d37ccd367109d37854a4d5e2bc3793e9d4593315199abe2e8352c36328d21609f45c0403fadcd3019ba128d9d4329094ea369507f5b841a7e361fc80a167bacc2ccfe49add3a3dc5b9dd074ac757a52a842369f2be165382263ea72ce02244195230127426e521b53a8d13e45880a2c9f2551ab701bd3653a76660b79b9f50927602bd11f4d8755396e16f195782de2f4711f94c052a24493a549392913b038ca0c8487348a6c84c8c4dadd3e13a9b137015eac65a4d4106693085063e9b37bdc83894a0e469d051a55122069b4eadc2dd162331f253034f820d3e4d96f294e8419366f2bc1ed5e8b1198f9232331f8190a9f53a9408d225467321d6e8f842e8e8326cb75790b2529b12d46add2a26c9121416d3623e94c649b4190aa514eb74fac4458de162835794a25442bdc48d3a7ba34b12830b4f81ea2426a52cf66e083a3a255e4fc2d4e07d53846c0441a9e5b3508d7b88fa0d3a2754e4049d29e5a6f2944f8404de53926068f90b234d822647011034d93e9d0894d916a75baf61ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x400300801600000000000000000000000, 0x5706b3fa800000000000000000000000) :=
  checkBlock 8 7 13 0x95a4c136a581c340834ea4c435267f3be7613aa126d6f0f020566af1dd26216834e895abd2a12a4ad267312a2dd269d508599bc2072337a74246b79f9de9784ecbcb7083ab96f2387ca4274812563a1bd4b0d4dc9421cc21fd422b41bb2344a6c10e8385a544de46859de41a84e615e830fe77830a241df4556b76165ba541bd0e8581bb3d8ec3c2ddba41c8e8a9b40897893879de9b1de3bd121dc9ea25424aadc87892a0cb777c2d3b0910f020e7e9b1fa1c3f9ee460b3438f6136571024ea1e070f0f6af0736e89b4180899ea0d13afca5253dbbe162063bd3a6e8f250cf44e877a066f42d029b1de08a792846f39a063bc1ee064a5dea14ea256ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x500300801400000000000000000000000, 0x5706b3faa00000000000000000000000) :=
  checkBlock 9 8 14 0x49a8413b4348e7a8315386886cb64654e366f12647542b7027cfe6541abc2743fa851a27485284de24c9f08d5b93e9d3bacc07f9f8509a5df39918919fe1e06f4fa34919fe3624c20a3a8d254a586877a94932dc5b984939478692343dde6f4ea6c949298d857c2c24f0b949538da7cd20a149a7d3f42cb78e84d4a54dc2c24f0b14337c6cc69f09da1adc85850a7e4e14b0d87a4e9e474a509d4fa0ca104e9a67ab316e2de1e8d897a0d0f2de169b92a2c0e283529ba58859c9d0b44c8344841a7d0b8d84dc744fa4c8910a44acc24c92a6d0a3888544a0c4753624d12dd8683be4a852249192344a372908991a168313e9186f4a9620b727c8d0b44b74112b79f93e77a84e613e77d0c2253e43d2777c8c24f1b4facc27e779ee463be1624b3d4fa0c0ff3f9190f8596e77a853aa704da0e1e09b9ca949522616284112b79fa9c4d85550885a6d2a44ca4e60a7929048795e1053f3f13642c8353a96360aa8d09b4189b1139ca9d0aa5254b12261a1235b9274f89b2de521df232469f2de4b59166116712353e4d8de44d0f9f88596f0f0874d93e5bc8ddf310494e28393a953ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x2400300801400800000000000000000000, 0x15706b3faa00000000000000000000000) :=
  checkBlock 8 7 15 0xb73cad438883106715a824e9693d4d033ca942a7453c90620e6a081abea679375265a84c606792d56e8913d4188b5793f1b09b4189f0a54f95eb52b4dd42881b752a13f232064193ea53c81e4895ba7c1133994881a6e4aef14a24cf62cd6a8dabcaf0d22e094a856e42904ad12a2156a41a6d3e2249ea62284b7a7c8c9aa470d14f4492b29779cc0819667b0f499164a83bce695057c748e8b56844cdc1134b29937030671cd120f66d4dbbc40d261ed36af418436462dd667f24a49e62a2a530f08340d1207b36a0d36ef6ea040ff1787844d1ca54f9314a5252762164687a128ba4b3d77844bbc5f1fc3be0639a1c879deb75085bc9c294b79ea7c27d0643bbd6a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x2400300801400000000000000000000000, 0x15706b3faa00800000000000000000000) :=
  checkBlock 9 8 17 0x49881a4d3ab31661265094b53878a513d52a74b777a6c4754212941cf4654f849a0d5e204476522be1a9316e9d4d984127899ed3e0ba734d8870779cc399fc8f475984ac341ce3a89044d063a98a756e057ce63b0d11d509369d4983bd628324c4f506a540c1fd360fea1438409fd0f49acc475424d88149898c0d3ab72987b04e9ed1b25a0d3510a41d3a93032a7d06089256728d20c106858ec3526af11d5092a2853ab7057c6d0609d4349f46a4d031264355e4fa0c6e9b30c5c0fe9559841cc4286a7234744991211a894d444a856737398b7106af05687f46a156618410b132fab4b325430a0d5e931de12a935786ec8e8a9b408b122e7f21e374fe50acc2cd3626d06af24641a4a9f8d81cd12b727c4993e3facc77a1e43cef59844a353e831415b936a14ec2441883a0d3e5b88d2856621a41d3e832dc254aeb3938af1094a88d56cd4812dcc22dcaf1ba9b08196c4a4ba46d2932a0e6a9f2851224eb3294b71fc41a7d3a20e5b95c42abc10a5757a54102af46ab4a1057a1e814290f2be06b349a2c0e6874a8875b95e236870ef4395f354a41de7333c8c40e52869deb74d8578236639aabc87868e69b094a6d2a9f588419ec77a1e87081a6e1e13191a069b778f6b72cc48ca541893a0cb383a7d3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x400300801410000000000000000000000, 0x215706b3faa00000000000000000000000) :=
  checkBlock 9 8 15 0x8d8491786a4c3787311d8d9be2e49c49e767f4e83748d3fc5c81a4e6f49acc2367f2bc3be63518b83bd0f1748d6a37886a4c1fdba578df1711b4ac2410da29c51246877a1d2ab524a6c4751209d93c74be13a93083348834e93626e0e166714749b8d9be2e2364e9be122740e66395a54ef061439069b5aa7c20d0a4d861214f609f418de7126e3609b4f90eb51bce60e68924e37b7446d128340a9c235063bc3bcca7f0854e8dd0269553a6f8ba12935981665f37a141bc37a15067f2d49d08b9ed0a085599bcb54ebbd3e0878d9b42d6368d0de3f8499850387a7442436c5d025a859c5c24f173790f234ebbc8d893c6e2edd4d877a7c45dde0de7f39a2443d364989b418de8153cf443d3626c1c5664750f4da34234ce39a25260e2830b33fa253e03d9c52a9f087cbcde09d359bd0f21e9527c8391a6d6a21a8da7d230b320c6f9d8369c5260879fc8ce68906d9181266d38a249b41843c8c936ea054f29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x400300801400000000000000000000000, 0x215706b3faa10000000000000000000000) :=
  checkBlock 9 9 16 0x9f93a1e8195c8181855e55468f244c3444d0f4767209b5bc3e07250713796e6e86eadc1e4ae952055e15f035994a50a2c0ee714981cd4281d440a53dd2d0391bbe4a4583da0c35c8d6a11b0308d81a2d255988d11b40d1a3fa4e20751929de6f07141a2c1dd2a4581bc92b346ad53e0a581c350f0ef4d843e067b475421de87c0cdf251361cd0337a2c2566f27e4624f0d8989292b234d91613f23434e60a5869bc224864dc3c9f81ad56e9d043a0d3620d03116439e44750e294ad3d821cf7232cd3e85024d06852b440d065aa253649c22567177783c96a892956e57868106ef4fad443926850873f9264f84fa4d6ea11de3bcde4386f11b378f67f3be2e49891a3b3722e6d5ba24e649d170db2307b3f83ca4d035bcdc2071748e7e0daef418de0b2b73bcf2871124989395d1d5bacd021666f09f59a4627d067f0b53d8de1fc529be2e9b08126873448811278b9ed2311748c829f4182ba0c20e0639a1d6aef0818e6812682f8ef39a064d44843c741fe7e819ed421ec36a248b5aadd3a4fc59c3c27a44bbe1b0311211273106449029b348ef13a9b1ac27eef1fce60db394d9a50e09b819bc7f06d20d0215122a249b254e61b449d12a120d3aef3dc8c3794f08937c3e4e21f034da4c4989d07952bbca19e88dacd1324d234487124d0348c5d11b2ba94894da7c225660898eace1a08127682b3878154c2ef09d9fa6a86a7e4607b779e49f286260a59f849cee1e570449bc9b8789dc3c2267a79285de7b1364583795d129f81ade52a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x2000304801400000000000000000000000, 0x45706b3fa800000000000000000000000) :=
  checkBlock 9 7 16 0x212bb2cc4d4931fcbb21e77add3624c1d5128b12ab54f812b5d4496b01538b3090c8e1e2ccfe43d6e77a6c12734a25164056a9f32ca41f4a790a3a4f843addde25e8f84d4fc8c4bcc64594e27a852553e933bc0faa12a877a256ab7848870c693084ab52ab31032072324e3ea7125849de24b093bc891deb55094eb79b87f09b27cb529cb79ac9c29d132112f5d9255994e26d3ef705ba6d42ef949cc91854c8e1e495de2c458ca4fe04266ead2ba549b084cbe8e9a93577a1e875987313545c7c572470f042a6e4aef53c6c448855696207f18612ad4a8895b821d0aad08e98612955988dc2525042a4e4a2cca9849770f1662261294bbc8b092acca6779093da0e2467b8d832ace520a677c25075d9fc1265dc3e12495deb74d80f73d90c3d1f04a9ecfe1372507b5d9532187bdc46d06ef11b92887a4d0a0ea153251547349cf4ad2249a0b7a2a6d764ac254e8100fabb58a541f56ea9042acd263d92794849c1d769b04f91a66598877ba9cfe24c4988b08b24cfb0344a9e3e08958a540838d87320e47451f512a716e14f338d9330b75dd2c5d87d53a0e4a0a2d04f6370ce4cd626391831cce529b778839ac2152a0f29521512a745c29c588e695a28d242ad53f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x2000300801400000000000000000000000, 0x45706f3fa800000000000000000000000) :=
  checkBlock 9 8 15 0x4a66ab1086bbd628710d3f89287d86a529b2a5deb701cdef1b435364a826e4b1b40d3584a7c578a74588149823640a9d0ea524e7a29c53a4c4a50277a942ecca9d13a13a91bbd4a4990310357aec9d14aa740a6d060b73f926af274274cab302135357a05264a53a9b468930bb9ea8281089a0a4a79056a1456a549b09d4dc9424cb39bc5e128d8ec3c47ce64e830a751f4988bc7c46d4e9f0a70935dc3d1f9ea74ea24e7f5292a24c49acca70fe77adc1cd6e2353e49977230a7529265bc3c97a3e5151b918a587cf48d84a4e6329853e4e89d14b1b87a6e4aa109b29c4da7ce63bc42abca70b14da7e3614a296469f2bc10695579662bd4f378084592ab712aaf057a54b332a7c9193716f0f4592aa702068b529f56e46c48e528d91b3199446ceaa14f841a7c9d5988b08722ca643cef41c6c5094b073232dd3e731de27d163d881c7d0f24652bbd069d53cf45288fca4ef91852a466b24687c6dee1de7329410b0f2b8e71b53840cf72310387adca5039add1a43d0eef4ea6e4a2074148c4589bcd5232947b81a9c0ce9559848d0f3d02b9ccd20b727d050e895386746c9198c236632968233a1c2969614b4b1ce46b74dbbc1ed4e4d88307b44a9c1ee969b9a881a6d6e29d4aaf0b3469133989b3d89dc7c9dcd52509b3da0ea5419250692c50b3514eb7020e069b5393aa5a087304ebbe7a8325452830a0c73539629b91a7e1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x300801400000000000000000000000, 0x245706b3fa800000000000000000000000) :=
  checkBlock 8 9 13 0x9f26c25269468a51a56a9d11b5a86eca5364e86ea1e46d6a9b3eac43494a1a56609b42cf4894188706f2dcd289085224d23e891a0d4a9b5a82d6724a4fa890b799899ce6529b6ea9c12a614ea3626c2c53e274b14da0cb72cd6a10d57a0c16a9f2bca941ac4b713e09558a6e1a4a5025ba4dbb070b7043d3a695ba865a26ea76e8103234dca491850d463e9d02d53e40ade7a4a44a56eb537536a792c0c04aadceb2d5086f0ef4d916b72cd6a077a1512dd2d40e6ef5aa7407b24e6e896eabc50a6e3e2144b44aa74eaa111b4296e2dd2add26a21b1b7789ea243bd130d10d44827e7e739ea756eb5538599270f0a727dde15e7b27d0f4dad56309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x4003008010c0000000000000000000000, 0x5706b3fac00000000000000000000000) :=
  checkBlock 8 7 14 0x7309f4784aa742352ab14d8730f243a6d4f23089a361a0e68d12396bbc0295473b93c8caf0d809dc2562e2741d51e7328ddea10ef1130d808225470d23d62af14a08b27cae8d8688f28428d124da349f3692b26d2a1360ea8f3bd0f4595c14d1e879b422d4a079244b6512951e0ea7322d3a9f07943c4da54ae13da5a3d0f368294f645c6439a6d3f295384da744e54a0e73948c347790d4d8ef47886a7c869b54f3d0579c5361cc9b4484349a8f4f88913191a1a9b4aca56224e9ba748929c26e8f4e94eef1178ca7c43c13e6f194795e23d3e4492a7b26e232a54e887cf54e4a9128b10f3692a5794749caf86a6e1703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x400304801080000000000000000000000, 0x5706b3fac40000000000000000000000) :=
  checkBlock 7 7 14 0xa32cc59c0451aec43e1a43517479724a406d2761e819e898c26171730853c348b25e42646217098ba7ce6435769312a1094fc2e2e0a7369cc93095938949b51a9d59811a9d929b4950369ccb3209370b0a794a2692aeddea111643602127175886d25576af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x400300801080000000000000000000000, 0x5706f3fac40000000000000000000000) :=
  checkBlock 9 7 17 0x77c0426c7796c8c41d16b3059936574489b21a898585524494acc9b435630321a43602436164344dc2c77a1b0123abb9290321a36a4e2e21a9b539e40ea65858ef809095d94ea12562e49b1367391873599762ec9397723202b33b8409341353e6d10da084892a5b53859a54ea24f311549140ca414c9b2d84d96d020ca4aca4ea0ca7347c2c0f677225de12785a9cda1dea721c7726d02bb0b3206622168f2cc9b8b89542d3d84ac6063bc109489ee066d14e1bd123b926b310b8494e952064056611e48c3c0e73d47c2c53a1681acc5d8f685bbcda45ca74250b0bb95c75074a9d5429d049e469d22cde519761bd5e0b93ac2c27cf645936a712a13e869ec1c6529b4e89d21a9b2556212736a3c9f2542750e40a6d4e1de810819e848c35dea71dd766f81845cfe05336a3d4e7b0ef37aed42a520614b0386877a84122b38c93703928869dd034582ce6f0309b81a6a6108195d2a5ca2d2612745a129f1170d09b4092a173394f96605b4fa3cb92545cace771705ca7d2639873598b313659847c24e66d77a844590900be899ba04c25cc5c8b499deaf08f3689eae53e4a89b059a866f1708b97d1f0944847a6cb30b98ba4e91a7caf4989b073479729f09ab308f37a4b0d08b5993681038cc48ccde2e77893232a12cc9b9288f849b53b03858b923ab312d2b95eef09b5983baccdf0d0579957208796e7f2d24d662730f778899dcaf24e1a8b8084793703206b33bc12a7f598137318792b0b8183fa249b2555e0e61851e8126c40cdab3047c76169549c5c77881acc3be0628c9357a2424d02127035991f3d126819670b9bc25628d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x300801080000000000000000000000, 0x45706b3fac00000000000000000000000) :=
  checkBlock 8 9 14 0x50c851712a0a3a6e66ef4949f81822ddea58c95f0d08b27e0609b4ec0caf4684dbbc11ea72329d368275de8f29d16059479de9d4dc0d4a08b89abc4d8ef4e93e1de8709f3d843bbd36a75288f15e4f9ecef043c8dde93a6d630386ad41de90ca4b113a253217796aa729846a7c92a756605f1fd02730434b7358b916a927c22ce612a8d54c04bb04ac844ac5c8d8ec2526090ca53e1df295992a7504dbbe4a4aa3542dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x400300801040000000000000000000000, 0x5706b3fac80000000000000000000000) :=
  checkBlock 8 10 14 0x20d0f9fa1d12a310d578af41a6c21f234386f39843a948986a9c08f9190e532261a10b47c8d3629d4628e081a96324da0e166357bbc50cde7790d10b42a067306f96a6d4e47837a6c44831c35370b57a54464e60613980da7b2dd1caf389df2b4a81d49a4ac0c851234291910d8cc2e06713bd1e08d9b54a6327423e1a4ebbc9aa1a11f3b8584ecc44e9d6065782c9d46d11e4e9c54b19057c2e1a4e86d0de216af2154b0d274e3074181a5230d06d5292b0306141abd369f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x400300801000800000000000000000000, 0x5706b3facc0000000000000000000000) :=
  checkBlock 7 8 12 0x8195c40acc930fe7315e49a069b1034f92a4295e4353609b36c0c9f10a8f49a9409b46606ef2c842c718c937032bd0213d4790481a6d3e832b42a82261a409b4ad778952169f0959cc5cb3498955784dc5c2726d93c3408b91d23199b856bbd1f3d09aa626d4088c9b61a1d48347c2e06dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x400300801000000000000000000000000, 0x5706b3facc0800000000000000000000) :=
  checkBlock 9 9 16 0x579370b0a51069b10f4dabe170310f4dbbc8681c61a85419360e6656e885a4c14a938391981a0d3a9f081a7dba4990a21441c0c1fe5a81a7c2167142a4e26c6981a4d3ab307f4080a54ac34fe930df034d9de106969265f11a4084ea1527499fc23b1b4a92611d96a344b6372740cef4e9bd662363bd3a83096cad3a4ed2d8680feb39dc363626c6e93a599fe0e6f4f840a4c49b74778a52361a8d88d40a0c7791b6ea6c0de9320e1a20e36955781268f81820493429fd668d2bc57bbc206b324d224e91e4db743bd3e4d857bbc2b5464d93a8146811e818195e9b6e9840854998d1e1b424cfe77a7506103419273757881a049f3bd361ba9b24c1fcd20ef34994814293181846935269d599be7a06d0ef4793a8537a0c4f64e08552c349d419ba9304fa74932b4d20319fd2643a344752a1353a499bd0ab309d8781cd3a499bd664784e9bc122dd274de275068f4fc0c40d3609dc1e3a6141840e7a835289b1370344c2052a2061a09a951030337a0c4781064d9ca1a61215029346abe171707f39903599265793611b3fa248da6cef4182364b449362369b3084299503379b6161de9b1264291740acc1c65610a6559936950b39686f2329f8189ec0d021debb2629b4aa0d3a5690324c81a8c8183fa05268dacc1124acdd1b8b89b49abc49847c5dde1038b9266d5981473757c5c17c2255f3720e2e87a4d033d045d666f23e0608949cdc23d26951363dbbd0357c2d1b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x300801000000000000000000000000, 0x45706b3fac80000000000000000000000) :=
  checkBlock 9 9 16 0x11ea929d179ac642be2e43d668d14142854934af11e852049d08577ccc266635790e499367d0efa8c5c2bc857791f4ee06a75283ea54a5048acd5a40c3e8a9103319bd0649abd4b1946c3410e8377848cde7791e498189d9bc1ccde9523c479122250e10337c7d36ef5389b08540d4a207354dbbc0c68337a555e4e41ce4f350d21368352a07292062951e1a4a540d1f2528da3f0741937410515073b9a8850ef9da0d0352c641a60642c8d3eb51de16a834f89f5997608986bbc434ef3eaec1d5061cd4e49c44e4f0d3bd6a9f45e3e27414e6d548549673329c9f408a927d1f350873993e275660a744a0f1d07f4d9f61a9545d262ec29e7626ca777a3e4fa042ee663bcea4f9068f11e0733a9228f4f936b509f9e8a7098d3e468f47e6b01026cfa6512a29f230875dc7cfb519a8ef23c4789d9f4913788f43a9c349229f5ac3606dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x8114801020000000000000000000000, 0x552693fa800000000000000000000000) :=
  checkBlock 8 7 15 0x7f8ec2d033fc11a7f27c4bbfd151d5260fe1fd2e8107f4b9264fa3425d021364f1cc9746bfd7a57825d6277040a34fe2568d7f972578ea9312611b1b24dfe0ea32a5c3289746a6e16bd30c949183aa557a4f95e1761de5e3fc8ce649891a1c9f11585c0c0fe4fd1e561d43aa7c5f85a46930bb4d92f28a908ff0b4b80eb498e9852abd40848e067b04d81a7c27c5f85a4d3a095c0ceb555142f68b1905493723a486110b4fa34975ec95ff0904ba444f89f409724e9197fc0cea4a95e25c7f83aa4b0b4ba04955ea9c2164f12377c6c123358cbfcb98180979accb2b8aabc1199b9215cd1e167984e8eb197fc0d3e3fc0fe6590a557ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x8114801200000000000000000000000, 0x552693fa820000000000000000000000) :=
  checkBlock 7 7 13 0x10b028e83358ca2a14e9128e1208ac253a5694e8185a1c0b147cd44dd1f153e89d11f4e9468184a4c40e16ef047c950b37890c548da1e4245cc96467706387a150e12b42c9423a85a164251c2526a9042aa642206931219aaa4fa2a424d2344d524b95e8f11b91848c933eac6169b92893089049a261691a168aad24a4961ea98482168a13644a061e81c8c0f68f9184652e5524a7521e8540c2d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x8114801000000000000000000000000, 0x552693faa20000000000000000000000) :=
  checkBlock 9 9 17 0x39ab4215724aaa425e1e2a51e39919495febd172548b911546cae4a5e82555b2b4944a84a9448d4292ebd8487308e96ce6bd53a7c276bd908951d51523eff8486f4255e05cc7e4623e8cc25ff4b09f04fcd5159ba3c8aae64291cec4292a27c914862a7fc2d4f0317a5c839af4b91730b90a3215a9d26a832e4ff5a80b98ecad266f243034542c506b557894c541ed2a2767b24d3e0814fa144fa4e172109310a4a9268185af43d8399ec931730b4f95e0f64fd2c16b374fc2e322169f10b41ae62b0353bcc236ef4864a8a8ef18c1ff4325a7c8d428a707353a7ca90733789d589fe15a5b4f892bfd532b4984ac742367b918ff3992610a54c8c2055214e814bc3cc616d3f250e6919260e6a72a4c610a934fc8427ce643c9f94818e134514591a1f257fcac28e6399811e855a96254c9646ef5e8ff2bc2d62a2be433b0932154e15f295aa7c2161614e9d8a9fea90fe4f853a24b17fa0ebd7984a96b5509347857cd44ead6364fc841849d5ac6442c13a9548ac5093e95e4d4277358d90b4eac49f5a94f1581a6c46d52043c94daa958816e4b134f892c3c84a7c0f2773ea4a4fcec4acfe7f93ef349816b154abcd5e023e828943cd448c939a92aa727c3be4626e8f2753eb5008f22a1c8144816dfe75589f44da9e6a06d7f97c5683ecd4ee7508dbfcea4eac495a7d6b1909347857cdc47ac54e1de873cc0ea9d12141ae67679a7d6b1509b12b4a86d5abfd1591c2606a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x8110801000000000000000000000000, 0x5526d3fa800000000000000000000000) :=
  checkBlock 9 8 17 0x40d7610359a344de0640c42e06bb27c2268d20e06b340c66122060ea9f8ca0d4e0af469df0b090c2cf381849c2e1e24c49a8c10aa987a32bb929f42e606136ef8790b04f5030b5dbbc4ea7e32a752c540ea935493e59857ace322332b09591acd1aad0465031d53a561f448d1ea71234794e49c95762124655e9324687a6c25612b3047abc1cc36c8d6257849abe1e9b8589f256ff24c24e6f0912a21d372359c951a0a79bc0d0744c0ea6b598f63fd360599955b3744d77090b32ee6a23d0a23d2a04ac2566611f49085da261285a9ceb1d04a5de8159976023562ff59c243fe8a2c421e66611f4a71fddf0b4dc944f87f429022ec206bb3ce1337176ef37889aecfa3ccbb0af79c0d133fd4e3cd0b079cd6133744c42d023e84997d0a1455d9e70911f0b3aa9e3a0fa14b3d14a53bbcb14dc2c1fd1a5890b53acc8591b90aee4b19014aff92a9c10212a42984b131d242950e18c2c6928791bbe4a9b85854e6f0b13b2344c1df4385a260fb3f0c68591c95770f4baf427e360ff79c85194d826cf63fc856611aaf0ff95a7c14a852be36ef0b18d9fe0ef8da94ff99821ddf1b07d4b90a3fa3cff91af4898ef2269f3b95ea311a046ae6169f579fe0978da7c2566e11a9791c2d0921648cc22352eff5eace4a162af10640c81a0d3a46a7c11aaf4a8af77842a55e608cc8cee13e9195d2a53ca44a52a4ed3e11b0b27e323be471b121919234aa76069b09ac6cf34f9de07777c8cf308da76524ae7679a7e06a311b8589710ef34a523468256964b0834e91a274eb0b3cd354f8910ef254ae8d57ace2ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block298 : Impossible (0xa104801400000000000000000000000, 0x552793fa800000000000000000000000) :=
  checkBlock 8 6 14 0xfe4356a9f1f425e068092a2370306d81c651d1278dc04e607f4b8894ac2d021014b94c2be3640a261aa70898682566144816cc246a77412c4fb0d579212064f9ac7b0be06d8ecdd3f0b53a4c3f93e232b183853c0c3f85aa6aaf81c651d24229cb59e9218ec06361422866653c744d54e112635ac65fe15e5b2a40ee63579fe97032aa49530849abca9448930ca8910349a54204aaa9999bc06f999566a2141852663578466722bd2b45589f42383e95444a54de8d84498c254c72f4ba9c1be560d2892427d818378d2891f52e0694b8fe30d1d0ab586a6c3fd422bc3fa7d0a4a87b42c85a5c7f255020349fd0a4a9940fe6542c648dc0425cff429014ac356ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block299 : Impossible (0xa100801400000000000000000000000, 0x5527d3fa800000000000000000000000) :=
  checkBlock 9 9 15 0x40d66256b30b331a6dff09095bfe1210184bfd3626aff59c744355e4d844abcfa042a7e6a9300be6d2153f3744e6ab326e1319053cde0683a26136a7808851664f9d43d89f95cdc4ac46a6cc6ff8487d2033304aa7e6ea29ff0929c256122b4de3e83facc7b539d63a13e5f086a4d5e7d042a7cb349844cd431acc7d9ba2709089578753984dccc89409fe1f4205373309b408faaf0b33ca1442d363da961a1ec99a6d0b2cc2ccea7f8ea9e329724212e630933a8614a9ce12254555386725c7f5981fd673714e5993689c663620333166024cc65580c8d370929dfe424237233a92aa7294425133a92a16dfe4ea4c2553a9a8ff53acc2022930184c8dfe4ea6e3aa109f2bc9714e57c663647c50c6411280a5e12908529c632ff4d89ba271b136ff0753f83f9950a44c7fa9d1246c644b8ea4489b7fc2501598294faaf085254899a9195293aa70fe5792b47e6a224424930306353a5cde40c4b8973e8e242a9e329b09d3f95e465361fc289a41fd3a8d4b87b061388fe8d1133492e12e652fa144b94e4aa02899a83fa332b7face1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block300 : Impossible (0xa100801000000000000000000000000, 0x552793fac00000000000000000000000) :=
  checkBlock 9 9 16 0x1424d84761a8d578909d572dd0216828d86895a329d0a926e5c8858ca4d1a5781b5267507b3abfd42ad8ec240ea9d8c83f936852b43989d0d6569ce161430b3f9d410757398853f839a4d522430324c854da05baa70509fd5a4e8a12462862a7f9a42172141ae5ba0d691149488253032bd674b48e6b1b166b9274206b326cd21ae1213b30a6cde0b6a30b69b7fc351ab508caa536106930ee1529341a6e1a1361432180c8c09d40c75521fc93252256a326d2e15f032a5073386c64fa42c4d5218a88540c9386a7c8104dc363240d2a971354f88ca7e3aa15383fe329d106a72bc9b046448d192ecd67a838d88d5c8a310181a0d3a232a722a9a84d6027f42cca2bd1f8ca0e8310a9b86a7d6aa513a07f4997c2f89f2054ea586851aa449acc2ce131510a0a354a2aa53e8599369d84c351a15b0d0b340d5a0b349a761b0904dc354a56a9d2e23e9b2bc0e2834ea7c4654e15f195193611a831098195e9b4a919038a2a428ed0141a949b4fc356a0ff4ac7411d4abfd36579270d0ff10d8190d7fa55159d8136ff3b9948ac0ca9518a91069509b4aa4d5e7d21620426d269586826e1a9521b153fe06a709484b86a6d5e1470d26caf4f81f6830d21b1581ad5bab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block301 : Impossible (0x88100801600000000000000000000000, 0x572793fa800000000000000000000000) :=
  checkBlock 8 8 15 0x9307d54967252362250e47a9ca286525409ba4cbe565b485019a8569014dcd54e14530c2c1bcca09fc74c32f23cb63ea6e4a21b0904094e1658c94a709fc8d4e89a4a5281f5272b26e53c8d132dc76322c51d12b4fe4a2048759a6c2ce6e236b3929270b87a5c24e6e23c89538918a2c8d19979f48923e12216930c61d5124a91ea70a2c64a99b89a9f4951d6162029b25c3aa2413a7533a4c8f91c263a2469b0c29323c185261270b3c8fa4da5e4aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block302 : Impossible (0x88100801420000000000000000000000, 0x572793faa00000000000000000000000) :=
  checkBlock 9 10 17 0x9590109b80a86471d4349f89b86a030f26a4ac8792f2986856a5485a4c1fd429b22646e0242d26978eb7427c1fd2e5093b1d8c81a52f0fa183987f43a8491a7c1fdba46a468ca5e3610a9f2849d09d8e82048599b751943c969709d4b93e10e4bd3d2b8ea36160656ea0432a84850399ad3e1633343c9d4ba35364ac42d1d4690b28b1d24d434b86d11d369354e6369f07340d3e43a844282dc74c6438fe8da5d372304a9fd1a26c56692878d88dac434a351d12995c2c4050e31a6d2f0f23a42c43d0f1b50821f2ba19a421685298ef1d4b8a110f9ca6a576526906d5091a4e50b1d4db74c32510b9b84993f379284049531ce45250a9cc74217499582d994734d8499fc9b40c964646403f986865b95937254361e03a984c7351352d9433f897ccc3196c7f4dc942b2534692515b9fd0d360a7cae872585c3c10b2f9fe3b194b8878938cc944acd403f9860335496468ca6c1fd2e266979a83fce40c27f289cc28b2b28a5e3b0b50827c87a468d9284fa148123a758ccac1263f94e562160281843d2392d0d1d30a6c02152f0fb2cad19a283acdc25e8b2b8e895a34308fe42a6c932841fc8d26865214c23aa5e4b0b6ec244d52524b0f24b190fe8cb76360c210f370893193f2339a8407f509cd0e4292a49b7442850caa811e4852984292e324488698c6b49a5e16a72162560ff014da36979181d50a9f26ca105393e6d43c0c2168d9d482978c80ee3aa352e4b21c0fe532d8754ba7d2f0ae46890c3cd31b24611a754b94e4acfe1a5090694286384d0d0f0b0774b897878974e90b2469f15cfe9b928464a72b12e253518cc2e1a40c81891c2d0a9f0809c50e4fa54424d20eb0b1a50a4aa5c237014390a284853fa6dbab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block303 : Impossible (0x88100801400000000000000000000000, 0x572793faa20000000000000000000000) :=
  checkBlock 9 9 17 0x47cac48d1f4684d51a8f95c24509196e8dd9da9c479426e82472547c64ad15a9712e3f8e6a10894a94d3aa4add8486307931a064351d8ca5c908529563223e3a92a8423e3a0b6419283acd5038c897d1410a8f29cce1add53c2c24e4a1253693e469992587853c9414c638782968a3f84396e1f25476472b4b884cd5190970c70fa19260438fe614fc6e47255094b04fc6697234cc8784be569791a67254356a2522d66b2311e9304ba84204c2a9928a925e6a4ce1a6310e2468798443e66979482d6464961e285264499c548855aa5cc72b094d2e86113090fea72d6469f6e9090389b4073309c4da6b4f93a038a7cda61509024fd2f25050e1697091a4c4bd0eb20da9f2c4de0dab1276123ea364a53c6490a322328f8682c6471b27e9792ad48685a926322142153e5b2d43ed4442d4e5a81a6727d9a9841bd1b2d51e4b902b192b76069b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block304 : Impossible (0x88100801000000000000000000000000, 0x572793fac00000000000000000000000) :=
  checkBlock 9 9 16 0x48c368439dd3a46c0c1f44687d3b93e9d81a8c28412e949bd3e4aa4e1624d46024d432b4a9f4a75dc744d8519f4978197653854cec49a26bb8781dd3b0304d9f606a35ac3412642acca98e829547032cc1f6270f86824cde27c1d612b329d5b1d056c4c599769387a3e81c352e11b253192369508f2891948d0e773e88710e772551a27f234642550e5b25d3a23f4114b4a94f294951986c0c0fe778687d0b648d3a9b1c43b93513f91a6c71439b48d27c0974dd04e246a330d81a8d6a2330d09794a7c2561a0daa792c0d1313e21b2b27ca94991907743a762365109d2d89d5aa1d1f2581a6c1399dcd48d16a9f89821e367724d520758d9361369d9f4a72d61b350469533b33926071408ee54cfd0e0ef3b4651e2371953821d1f2325d372581a8c4342561b2949a063a8a9054a1cc32b21e4b9531b10b4b88d09b4688c96d3b2921cc29304891a7725cea136a3244499364b8919dd466143c0e4a097928439d6330353acdbab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block305 : Impossible (0x8100801600000000000000000000000, 0xd72793fa800000000000000000000000) :=
  checkBlock 8 9 14 0x294fb5348cb310e4ae46598b349c94514a4c95219788f3bc23cefa2840a4d5e4d85f2bcef529f411b52abd024488f3bc31abcf6a78c84de1253d4d232cc0af4d94e63408538fb4991842429d5f4331a05660a6b349c961e97031a6c938c9195391e48c24661224e647d15218481d6128f04ac252691c3e3a0e64b98c8f052c852e479ec0fb192f84547a1e9392a8424e1e77840bbd36284a924d1e09387a5c49a84a90654090a9b308ef24a9325c4790ea90b63bd0f4d95224a5f4982da1c9347ac4fa21c2ea5ca90919272f3be8a73043c3d2a48497c3d2e0612da549b5689b54a043a849a1497bbc9540d5a1270f54a3e1212e890fb0d0952265e730a2a55364489517c1a65f2112584a8a90a3b0f4ba041d51240d2a12aef398ef47825e325511295409ec12a6323c73a9a0659a1d4edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block306 : Impossible (0x8100801420000000000000000000000, 0xd72793faa00000000000000000000000) :=
  checkBlock 9 9 16 0x959fc0ce8149c3caf05f4984924d2e3fc3424d0a12332cf5423c87921c8104098c96854b81b53e4bc8cdd13b0f3482153621d2e5086ea142fa5d267f04e9c4da515ba0e67f24d422152e9f12627421e369740c3e3a2bc91902ef43424c81879426eca426e461ac86a529b6e81d66b2913f1b275426908da7c255030f4684fa1f234b893123399fc9b43d4209b40842c3529499fd0f6ec74c3251195783fc3c224759a90326a929ce469f10a2555e92a4e6e08144e3291c94934e83287f3bd0244cd44f4b19b93b252141032f9aa3a4761e614b844cdc1866a06d308fe9f39c8c9d03fd063a9350881c8ca2a549703aab53e7324c2350a1fd3607f8ea46879852a0c67f1433f91d43926614ba05bb09057a4d022541cd2a8908ca1e532a8ea4a9128102bc971911992c3d02934b84e89f9292b2312e3f823337a1a1c89254e73524d4225c3f8242551d686731fd0ea124c24e1a8525487821f45299547521e932152e4aa05baa704ba84951de4aa261225c1fd4225e8b198d84f95f199491b09d4d89f9584bc6c9d77c8c4ba4e09f50cd652129a5a6f3548e362427f1ed3a690a19e8ea50c40cf7234ec264a1194252e852540c2a1439274a92f2920643c429fd365392a0d63aa1c7f4bc6dba25c26cfe12a7f4b94446844abc7f3d93e07f2aa54428fe9f2be6e0c29506131a147f0ce894bcd61ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block307 : Impossible (0x8100801400000000000000000000000, 0xd72793faa20000000000000000000000) :=
  checkBlock 9 9 17 0x1ba8f03aa3ca6a10369d4854795a15a73092904ad39a3e462b52e0733aa3c95508a12b41d50a548ad39a3dbb0924a1627316325081496825281ee6e552161a973e811aad1dd4c185032587abc10aaf4084365e21a7d26a81102850f6a557c64484c6a9c3d2e27c4f6460399b67a558c84f96c738ea4a8f5092f27c1ac35c64ad4f9cd0f09787a5e8104fc850d428c61099bcf60615a9fa9a3dbaa713e21c4ea3c06536984738da7e4a84894bbc27e3a4a4fb2542632042abd0249c961e86847cbc46e664bca5a28feef09d5495e52892ccc14b29439f5de0af3ea0440a948553c649985798c31ccc53a9423cc61fc8f95a361625398d1b03eca6be8777c8e4b0f4b848e93450ef3ea12252ef8ccd4043a7e471b319239491e52839d1d2651d234ec95424644f9df232869e877ccc4ba85038cc6c4f827e96819c633290af8d9199984b8af8193f4b12e258fe47881d2cd31b9a825d0e10b1931ccc10a9f8d91e23d3b035292b2c41950e9d01f6930f4ba064fca4818294874b40d3e8783fd2ddf1b91c94318fa08f77d2d199a92529c10a634bbbd4a12125853cf49d52d051981c356a3bd2324c9f1cc48c933f8779ec932469f3982b9fe364cc95a4d030e69f868dc2a9237792e24a970ef4aa9d0214e4bc3c2c50291891a1c36a9e32ef8d8818206669740d4e207355abbc83a7e1a6321a0c26511d30a849f2364a24f4524649c941df23339073fac4fa1cc26a554ba04ad2244ce1a77926955384ccff3512732c8d6b2911d4690a549421028908ccd4a2c96464092681ac4fa1234f9434584825e8e6312113f352d92f0307f3d8639384393f4542a07235aa3dba9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block308 : Impossible (0x8100801000000000000000000000000, 0xd72793fac00000000000000000000000) :=
  checkBlock 9 10 15 0xef027cb7158190a053a7e1a933bc2a526af04dccca786c0d4b1907d868928818cc550d10d37a4d0f2bd362b44a55a86a4d0359a3487846c755a29d5e869251294d6670d81a5c77852bbe1a8a836a7c26b2531bbc8f1060de7d3193f0d57815e7bae9b48f04fa3243d74da0c6af4691f1b0873791e9d0878d891ca52a4fc5425e5214b2946e828cc3606b500c67d40c352b24aef4d88d9351355aa670d7793e630204fa5b92a2a4889d9f56a13531c36668f0244cf253d80da6525e4a534facc8684795186923350919ac54fa11b31a6c831061bd364b922ef041a04de439528f92aee062743f91e10627e5240d0f578c82ecfb4586cd439829a0d0204794e1a813e9030813facd1a09b95c3495a7c38843cce6125e52b306d379194f923034ec94818137495995286a7503030ca5668d9284fab54f15040ace3a1cc3993a9b3788f08d37a6cfa09f3991f3540c27d370d53a5526dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block309 : Impossible (0x200104801600000000000000000000000, 0x5d2693fa800000000000000000000000) :=
  checkBlock 9 7 18 0x5398c19e7e9b09b4795e8fa4d0f0694d9621368123d4e84c8c2c487848682879bd1e4cc4b5212ba161b3b498810b186a369b10f4183da161aa702c61aa93ea1253a3e46e110e4591f4d52e54815245a0c979082fa4c45a9cdb1f099a9d064cd2eef13d9087d92a0b0f07b988fa0faa92b492a5c25e1e8fa9e32262779b50f82877cce133740840a9c11c835392a4ba1c089419b54eef8d829e4258c7c1f52a1ed2e1199998c7b53bbe1a0eaa12549b2a420e6690a4e87892c243ec34e15492a4da0477909569620ad9a9b4e13bc9743d4e7b09b3e891c3d4e41a1c4d85099ca9848fa9347c2c2bc1f66aa9458b11ec7d26645ab52e24c22d26ad03ea2e4a42aa4974082a4de8b0de971166d2bc13554a2c973782252f3557c863649495065449354aabe1a0fab128413358cd4ab191168487d5895b0b0855684d64285ab5163ea12e113924701036cf501379966a101aac8c90c2d0a08132d4d512c42431b3ec653d92aa51edb0ad3785f3bcaf4a8465254bac48caa448d1208941bbd0f8588927b0f90a9c378874a845cfd4e77cdd0208736a9c970a136bbd2111613554a2c70a5e424aabe36e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block310 : Impossible (0x200104801400800000000000000000000, 0x5d2693faa00000000000000000000000) :=
  checkBlock 9 8 19 0x4d444abe364fc8416a578da1a12f1b0b544c35057791f4fc2c4f870a7c4d55f1b0be8190a1a2545525c4d63e0fa9757c6c42cc30d5a9ec10f2c666e186887906a913d8cc149eb851e45d2508954a32b127dfe2bc09d9b66f3d82a3e23e6d7fc644f836c65fe92aa45890d26f1999813e759bcf479c7e42e1359050e620b372acf405b399d67a87b84f647c3d9e6aba7c25c3ccde3e2326787a042fa3f0d0858c912082955426d2a48906d848792aa167a1238290686954cea992308c9acda99cdd1739a3c4ce1a0eb358c89716c36c664aff85a4c12184c5ce7408af8d81b5031707b8d93e49bcc26f5336bfe3e03ccda81434bf1f0fb0f27c053a6cde329a843cae411031992bfe1643ca790d4fbcc4f6421d63280b9cff0750ea814787326e932d53e0fa82a061e102508fb25465ff0b3189ea0443d33a7bfc1cd3e225fe1e6733fd2640a153554813d4d6435342cea8123e47e32ff0894292b0d70a2c8590b8d88dc25fe0792428170ccd011de7f890ad48541421e1325a7c2c435257fa1e435c2809de612982153e87c2c20642e10af1be4e77c6e7a45ce71fe24cff428754091b3fd630b267270975889f4284bccd0225d0b8dcf632b3036a1e8721f219ea66125a18829b4977798e1627e87041cfc9e1bd5f17135101a3c855e77bcc1b5029ac2e36058c8d2a42ccc1ce664cc25642236495ad1d5e4f80953799e473377bcd051c22053326692a4646d6a6377c2e1a02c5e72386a2e0613e90a4095c692c64b3321a8c8459026192c2dfe9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block311 : Impossible (0x200104801400000000000000000000000, 0x5d2693faa00800000000000000000000) :=
  checkBlock 9 9 16 0x105868da26a6d7fa428b20c828a98b82426f8da2c7b7988da2c46a55b6af1173cc7f8a9569b4e686815a7b8b9b415a6d3db6c08d2accde682c355e930848a19299dfe10f8bab484a851e1197f9de0ffa1a1d6a6306d8290a27b094356a8f4484788cab5fe8b04d4b691a3cff4d8434d3350daff485168909b26f17989c21c289121569cd1620aad2541b686ff09b829254292a10a4a8dce68f84a4d3e1cc919a4811172d53f1912392839c8c8173c2425e131b0b54d63204694cda5aa7c196669792bfc15a8ccc61e4f81d6328b425257fa4d670b1ce25ca96d825d16894f849a8408d3da4e2e08990a2f356dabc4d62e9185acd616b339812d799bd129b04dad51779abe3610a4a96c5489a9aca9738449a6168b0f61adce0a944cd49301b4a644a1e938ba368d6dabca38852d67a9087d1a66a8d887a15262148b07d9aaa4a113544ad61645c45cae85926a9285b69b4787d112b50d29f2cc46b6c4f95e13546abe6609b3ecd56af386c0412ab53d88ba4a5b498972368322e256e186a1e22f0f47a4c1cd2607d9accd1e4496a50d351130d2d52adb5790b057c6e2e92c1501049666db42cfa70c342d5c21071b8b8b54f82bcfa12f475ac3505799b621ab51254d479a5e1b337fcfc43e4a0d325828f320a6f3bcaf12e25de670ad63609ab84db3387d79ccc2247d79a16b58698c2727d99845e73338084396c999bc1525b9d9f4ca0e21deff36cfb3307107d2d8e2ff99a2e1a44cc867d859964a22e8599c972be0a009f3b7fa164b2d851399f56a8f4d8a0a544a89ac35c23fdce6f4141267fc666a4a826d024693e6d1ce0b170e79b84f92f0b1fe9b988ff2169712e9b34c9566b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block312 : Impossible (0x200104801050000000000000000000000, 0x5d2693fac00000000000000000000000) :=
  checkBlock 8 8 15 0x9510d4aa7c2470d778715790d4fa0c29f1b31824448c9e7d31bbd1e03ea1e2a48e1a4348357a544e8af22b2386bbc9f7989a87d4793b3b0fa07d3ba444ed239c93b98a563606522a3c3cd0e954ec55c2232871dc7309107d99c35253ba3d0b7fa6c13b19368276b2650874ec54224fb0d77827cea7313e8f079cb4da9d10e4793e23cfa23d3b157087d0919de668f0e24f84c4ea8f1f5c20af35a3c43a7448e9257c6ddf15027ceb35479124ec05ce1b415ceee127c9b0fa11e0e28f70da4eb3509dcd4fb0d04da3e4b3303aa24e22368727ddf1f7fa8c0c66f869fe23e833fc868fa8904d62a7544a5d4643424b0b49d0d3853a8304edc285a750d8aa553e1178ca249522a22a63385224b8891dd2b1b112115489467d254c629b1979c355edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block313 : Impossible (0x200104801010800000000000000000000, 0x5d2693fac40000000000000000000000) :=
  checkBlock 9 8 18 0x1d62a11226281859b60a83254095709861a1c2952a51e24a829b4957f8531c2ad081308415fe6d2ac64d6102414db19254f61f40246bb4f9d9b64a4abfc8f043d5a47408954799c2055a0f7250de4fc14ff369054a9cc9785a4c24616465fe122ff12240b9e6a27c0678591d02499fe918287316c40a5c27d0270879bbe3625dfe913a92ab3021cb73b9a8409ff1927643c95ce7988313b2da248d8ff24ca621c73206321192b96d12918289dc648cb84081a3cee32e7043bfe9f250634386b05b47aa4ef7381cc8f2dc8c9370c54fa08936c6c39cef8d86b47c8c25e368123e0a8a24912d9b4b382a4a2332514b8fc15de465c2ff3a80daff2a92223dc335043bbdcf150399029136c155aa313e2469570881798932060a1b41064f8ba050d13ee108bcd5053692a28d0e4fbfe7e4943bc9336c14f32541471579a6a0733696c369bcaf82c6c4e60a488910a38ab84f33e849d230b12ef303dc3e46e14ac34c69b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block314 : Impossible (0x200104801010000004000000000000000, 0x5d2693fac40800000000000000000000) :=
  checkBlock 9 8 18 0x10b48d3c36d1e7fccc47823cb7177f9b645e1619e662448cc2c8383fcb66547cce1a22edb80cec4e8ef3fc0ef9a9b41b4ee91a7819cde7fc8e673b06d9fe6799c3e1a952464ae160e18ba443182326370d3e1a4e9bc54886a45c2435b68f9d8868a8c35c32313347c2c47c5e1f1509ccec21f238690f7fb6e660df0d10d46e9e1231b1230d77a1e6312216d0210e9d54839ccdb68f85c944789988349c35e609579c347382251a55499368f1cc435264d9b41199ba3e2f0f11e08f319373b3289b4a846c5e2a916dabc1b64096632384479ff3b091b6d1f3347c0dba3cb69e36e667503b89b439c351047c8e673b7f84ee8e6311ba39268f6dc3489873c8db7019a88713a931237795e8f90249bcc23c9bcec932db9c21aef2bde60ee9d23d3b7382be770d2749d8ea4ea3db7338a848e766724c772371f21c8788f8c9fe2048cc8e2ae724621aaf086d3e6a436768f13586bfe661de3edb92a8c13a837784d44366648c950f16cc69b24c9d3786f0de13a499be4a6d125a6c3d0e0874da042250ea92551e053ea30d47e4649cd44389d87926123869dd2224c8751843d366f24e671570827c64a90713a91554a3c519258d81bd22af24ca38682a8713ac64a947cd424c9d37895232754951f0b10d24e6a2762ae16d8870a392c6c48926438939283bd47378aa0496877cec3790f439270b9292a808911bcef43c43e76a38aa75cebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block315 : Impossible (0x80200104801010000000000000000000000, 0x5d2693fac40800004000000000000000) :=
  checkBlock 8 8 15 0x3da2a750112e11c4838292a6d13b25244b693047a4cf6244454e69524c388e60e13898c7b879228f6dabc1253690520b0b4895e6f8d93e8789f36cff0ff48c94a1c3e7e048c2cde4f07320a92c2cde20d5f1b318ff3842bc142762a13b156d9ff330db206460e6652049d37a442761623410b32d66c2db152e18a9fe2060b0f47a6c4a926092a6cdb058da664e8204f70b1ce10b37c14464b6e733a761e0ea730204e136c64b64da453e07b9a89f26c9182d1dfeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block316 : Impossible (0x200104801010000000000000000000000, 0x8005d2693fac40800004000000000000000) :=
  checkBlock 9 9 17 0x8107504ba8ceadb47cd41fe1df2343d36282f324d0757a55c234c3408f86cedb609b4ebbcaf79857c366a0f342d3b314e446c35c315027e172747e0a4d447caf05464b6102e73841ce6d9551e09785a3cea7090b809fe1ff3b08d9db6c0bb4da249132b861b3504eb9d0ba6a6a0db31a6c4ed5e10731c8d36e186a541768fb090d9a8bb1769a9d53b7383aaec2761f0b4d486cedb609359c2c36e5b0d0ef0ce77b9d664ed769d70c56666f08f1029f24e7a8f81a4da1666713e9348cf64623c25dde1027b47aec54831c348f4f91a4e841a44a913e6d06348a3443a75de9b10e0da7325c3992e914face1628c12f0b408da9b08d9d848ce69f25e16b37f90b2ec245771b04ecce8106b778aa75049955028d51a3c2edde0d66d4f9260814f92e48c2dfeb37381dd471f06d8590b4ea1a9f09d1d6160eb0b5d91a1cd5e236554c5468f2162761a7fa6db60d25b09721dde1a51f3526a20410ea94e90246a3d361267721d66ff0754b9464e84ee62a347843cdc9343c4b89aa5e16ff59b9c879311a4988d275478869ff3b18d36db0933481550277aec1273d2aa8d1e46c4c6a323123435de87c2cff4dc14c20389d5b69f1260ef738939960a914eaec16db648c21a9d7784ecc5530b216154eadb5da3c1238d9b4819e8349943bcda46c6d0d0d22a855548da9d04f1ad028690d0b681468554e882c34812746536a461612f53275b642c2a6169d0ce4b995fe9b034cee7a25c9b24c1d505248da9d03d9949992687a749ba7a3731087a5c9b1052aa7502698589325c9b11a1552e4993643c2dfe1334bbfc9321682882a04d29d73accdf25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block317 : Impossible (0x200114801000002000000000000000000, 0x5d2693fac10000000000000000000000) :=
  checkBlock 9 9 17 0x15aa714e3d8ad08f5d94e892fc640f6a33ec343781cd3e409173d53837b9d7629c4fa0429d5a8f0ad5d8409554eb99a8a31468123e27d0208353cf51e7fcd6321024ecf43fd6611f212054e11f235dd561275045abd4e116e75d854916a7246bb8487f92154a9c44d5a44845a9ca97f93a5cc7c484d215a8b4e88b5caee5a10922d3ea9282af08ca433b48cce26c8b79890a048934845899a2dff658f9234652185a9c15f3343e5a9084da3e462bcf620445aa49b85aee1a8523e225028591e09b599c4a94e87fc5d2305190257146e7aaa7445c7c8fa430b8487fa9c21e9b53844a8cf390a0e8995c8d2662ce4253a470b07322d4e3cd5f1f86a5420cea26e5c9170b6812129d36ab422e1a5cabc215fe1d4854f89f22d224aa1ea78f91f1416d80df099ea629f3692287ab4274de4facc465314295a47d2a15b3d4881e50a56a049587a9e1611f37d042752251c25770508bc7c7b5394645d5e28c2f89da2f3187a9cb303acf61253a7d0221ea92bca71ce48e1248d4ea311a08d6dc3d5e5d80a998d3d19879854e39c919770904a96dcea751cdd1e21447a6c1ce5b3783796d3eb31664095223e8184916bb08b828409f44ee0e952d91aa34e92b0af2fccc5188795d0a4f93a0a33ed3e562674753c9d8c853a7c7b0a74fd46433b0b329ca33d95146c8c4594e151a7cee4299c2c116895385195d2a4fcd61a43caf0831b68d5793f171467d23e20a8d12116ce2754f84b87146ccca35789d11746a0aaf28e1e8b10643c4c61e5784bc3d0254d3d0a3ea9d7315 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block318 : Impossible (0x200114801000080000000000000000000, 0x5d2693fac10002000000000000000000) :=
  checkBlock 8 8 13 0x109037accdb9b8db5cad4244b559816d028b2d57315102245665c898ae5b7050db5495e3fe128b836d5f0d2b42465a9abfd1611aa314737051ced170d8a882a2c8ba3cff1218aaa6168905a9ecde8b84855a6f212b56d890a14b90a0b6d5b050ad799fe5cad5161128136c6dae4a912b51c240d35d11641c84959dad4408206424a9225b59820d6a6f20517178a890acca909ec862a82c5cdb0829b49ba452159c2441686415155c895a155211754c564248a2c3683ad1c9eb6e4222c599b73d8489bcc5212e62ab585a745aa3e103212d6162e45cad5273d8409fe9105ca0cea245029d05ca75063fd22b52556620486a54ad2d4ff4d82b4ea8f2e43a83ad2ce720e422327548a0415ab98fbfd16a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block319 : Impossible (0x200114801000000000000000000000000, 0x5d2693fac10082000000000000000000) :=
  checkBlock 9 7 18 0x10b06f4ec5490ab427e574e8f6a310b4b820b3d8fc250608585a0a8b568852131554848d1f091f47b51aec1b673c143d9f5462544c5214b8914aace168f80b70b47c544c60aad03b9a47b42e2ab5084c15232b8409165773a8d3a2b44aa1e7b0b98787b7f9e60779d5033d73a2c0f7238688296b3d4e9fe9b0409e536738b95991e18cb60798fbccff3981730f98a3e813fd170b538a4c851f0a928e6a26ca38a828e1a8fcd6827d20a0ea85414a9478de8d8a38aa3f09040d4cb9ab92115aa92451e8786116d463da9c4788fc153a5488aa741de6aa33e821eb94ec14a945882a4411522a3e46a325ca984b6c2127510a9143eca4242366f9e9734f0a929d730f8a85b1230922c8490956c7d0f1224c61e47a9e0b0b10914e1030929e0b1907d29c9248840a9c7d51c567e29c3692390a128aa74de4548ac2d0587b9d768706d4a92220adb086ccd5e11e7d27b0951c550b44836c48db673c244d88182a2e2aa30526ab093a8918290b2168b2125b0308fdce37ccc1165f40a44a38aacd3a8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block320 : Impossible (0x200106801000000000000000000000000, 0x5d2793fac10000000000000000000000) :=
  checkBlock 8 9 16 0x21e3f094a886bcc5ca1aaf1e6a313f0b49884885c95729f24aa34e835c9428e7e2b6169983ea8e1a10d51937338aa242bd727f8af869468c8494ea9f85848ae48c88f232af26e1a5cccc2455f178aa4c2633711f86ccc915793321b1f02be8f0d99c5547019aa340e69346879a341d486a35169d5c89e8878d9ff09135448ee212898c8205228b12a44c251a9324a077a08834fa064e224a146a75461419b9c4399468d1462828986838a3572935784993a9104ea4502a309311aaf48c5c08146a7d7211b1b48d1f2e547098a843e2e931162740ea4ed3eae55e3e93a2a8b24420447d167511a9d2d88148c25729f8582852785d5c2bcd2a0a2c4e885a4c42d267513a819ea332504c6169d2bd2220c3a83ac7c91a3d031951c257705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block321 : Impossible (0x200104801000000000000000000000000, 0x5d27b3fac10000000000000000000000) :=
  checkBlock 9 8 16 0x1228b8f8459b49143617194845387529d729fc5413585c5e328aa0228c8fc34404ea05b5cc5519405273545a3447cb612eb93fc11a935c95a9d0935180e29128e9e935cc541152da042b898c5522a0a4d730b4589d20421731409fe4ec650d48c1028b23c7c5988102067b1947e6e6d275160df0b4da454f0508b1722a51259c2c0f641c2ce61224745952a708b9088b8c82454e14e6d8cbfc8f0893692a3aa7e160f651a7c5194e8f8aa4cbb0911229f25c4ba4d662b43a92299ace3211748acc28e999f546890734f94657885ccd1747a4e2a28c13f0b938b38aa2c2cd231715e1527d51a3e028d9a898a3709256b325caf0919b81ccda6f22c914ec2c8b9174e845a2a6313aef53884a2c26e738c8ef079d5cdb3745d16a72e41ce6e0da4f172a727522b385a7cbb1378c8a343c8ca741028d488ad464af51cde2a15f195d84e9bc1b4b68f11e11f575c95a08dabcdc56a747336840a9c4eae5229f0274b9a1a57599288bae6630f85a4e0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block322 : Impossible (0x600100801440000000000000000000000, 0x5d26d3fa800000000000000000000000) :=
  checkBlock 9 8 17 0x7b16e20d1aaf25c1e669868954c46994a6c47c57c6c5b8b7579de73a1857a549b8bc2c4781bd13310734c5124ab6d6e4b844c9c7fc642872b269121064d224de8d5990f25b0d08b37a0c348879ec57234e235c942aa62954d845a0c3d837a2516b70f648d0e6d96e25cb746e521a47b52a6e3e1b71f10ea513d3690f8ba3c34acc0aea5388879c48f4589b11a8f3bce62248494a43d368f47cf6b7038a3d164a88d20ce748d669f85a742767613ea18d88fa4f3d23e5793f1985842d3e0d2a18f9cc44abcf61ec4ea7c2be6a3cce73989f4798c2624d3c86d4493ab70e293a322956f290f61e53e7989f7f83fd3e4d4a4890ff4fa74e20ae4ea7cff5bc7c46d298f8415783486d50cf66a1313ccf56e2bc236392de7a0d23ccf652570a136a3c9d529130b4587b06f8da1a4e93f1909f348894ebbc27e4e3fe332924e0f6af8d826b39a79a61a4a41ed16af3bce608322e7a5d48d3b0b5988722c30a541c56e85a242563e5793e73085252a506952a2d3e3794b1bd5e13e851168939c6c25a6942a524a9130d087034cb4ae8994bfc0d24f22d0e21d6e3d8458f67103fcde571eeb234a265204f38a0c8722d4a9d4da9c29e4613e57ced062730b0ae4351215d06f313a8d91e870389255e7791e4f84f90e5b0ef27cae839d92c4a88b853a1cb657cec9fa39bc15f1b36823e168bcc5094688d955094acd4424de1a61a9482552f2d4a46f4e82aa62713bd1f2302da1ca725c0aa5b38a3e8e0714aa1c308e28d25a8994bfd36b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block323 : Impossible (0x8600100801400000000000000000000000, 0x5d26d3fa840000000000000000000000) :=
  checkBlock 9 7 17 0x42b6c12b46abc9b94a4c4c4a59d9b65b8b78fa7426c12a9b2aa4e76b108994a6e275364a5de11ea12bc226629d1064da956ebb09b2ddb60af34a0457b6cb785820663410a594c2d2620c1273185acca508d98add3a26e949374a616631069b1375793a12a7952add768b09ca36562040cf23469b536142b706d94a6e3e1664dcc447a961623e934c4a536c4c46922e5241acc970a19c891a84a5a886f2356e4e5312952677824e46a52de3e2632904599d2ea585a6d3a09d34acc13a69919267fa6d621948127413ae777acc85a848f0815293a11e6f50adc3bcb74794a27a6f509672b08f37841a4d4385a1a217295b82b842d44d25896f397fa6d7725057a352624d36127251260b732d46633709b14b514e64a0ceb32de629d85c5c5b8478e28bc9c47adcf622420d5e8109ec9e6e9495a8f25e16034bbd3b3d13a0ef57a0441a767a7b112226521ecb74ec2d6601e4e752cf56f4b2151f14f92a6215194cc4978f852cdc52a748f42c2d162521a53a52bbc54d0294a470b03ca3d420da8b21d0214a6f4eadc4a5de11e4e9ece75ba1689216439ce7fab57622421ea6810893395f0d0b79494a5da7419e52ff16e069298f6156175340923276b721e1a0e2571ed3a8306f7fa5d36a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block324 : Impossible (0x600100801400800000040000000000000, 0x805d26d3fa840000000000000000000000) :=
  checkBlock 8 8 14 0xa1224b70f61ed429304fa0d424dc6c26c87349663d83da4cf226c85adc44bbc42d122c536af4188973a0426e3e09b3499d76ff1760e75da049b1361366939d76891ecde0695d9bd4228424e673d90e495ceef07359a7d069d058a1e3e089579de831e61627c0f6af8ba4a9382da243395e8349c2c42d0a56912bb478872cc22d4a409127911e23d3e44891c25621031f23c458814d912af85a0c11e5b4597645e16e78d827d0f1f126b11195db9dff69116499365884d9bce724d1256827e16831261c53e8b5089b0834da1cf311f459262dc9322c4dbbd070b09b24d06b1041a257645b9d0221c5ba2c22844bbd766f0349bd12a11de14aef738de1c53e834e816f3d2da7c3984ee5292cf4b70b0a54f84f6769f42d6e8b16e43aed1f57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block325 : Impossible (0x600100801400000000040000000000000, 0x805d26d3fa840800000000000000000000) :=
  checkBlock 9 9 18 0x16ea126c03787133bfd37231cd1a0f23896c26c1151a8f1ccb6a111ea54fca426e6227d4b0b16e235664d88f838a3d3e9894a9306905b94c5ba4e4639a34a5948a585a6eae9d04e9a5665788109340a0c0cf2942e628d4dac42bd26294294df194e83bcde9d5990b4787f96e9323d420937fa7477a045286f21cb7408b14ea0ca14daec39d6e52838a0cb72253e12589a7d2627d311a4b70399c53e5ba4c0e2832dc8d4f9369d8f847cc427536690834ea96161cea144c4e9a42055ea51310af41942a59cc95768b0b74593608b57a044fbfc9b4983dadc9b4e8479373123226e8123e6252a4c4fa7616041abcb398a4c578de1a6364e9fe9b58c5c2dd3e3bd360a15b91b3716eff49823516831b645adc9b4e8136835795a812845084fa0ca19ea3c478651268d4f95a4d84d1169f26d0611e9f50a243bd665091e4d88c91e8316ee74fa76162168908379a7c7f86f4ea1606f9b9fe474facc42c42d1b1b9293a7fa6d6309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block326 : Impossible (0x600100801400000000000000000000000, 0x805d26d3fa840000000040000000000000) :=
  checkBlock 9 9 18 0x97092a4c893786f4ba6c1365b9be3e2754a8b0b79b837a964a45aec1e5420a537a85761c4508614ea1c4e9268d4d839a7c4993a1fe89275de9b8480bb594fc7c0ffacc7c52ca53e930894f9425ba748ca4abb459042848f9bd2611612329a1c8f9be4aa14e850c7c84837ca51f45a756e4dc348ad52a2d255db6c4282b8854f9cf1909f42a6e36868b713645842c2422d4b0d49a7c0a54dc6d3e53c9188ba150693479dea7858378552554e46a4c23caa09746acc4aa4a9b20e131b01be62718b9de1268553bfd6248c91a9cb113f9290b48d4f0d13614a53c65ce49562ff5d90b077c2d2e9b14a25e168484dc25629309ec650ba096273aec0e22dd1e9f4e85f27c2de7a8f53884a3c2741e54238c9652588429ccff276129f13e2173d47a9d261df0b2c416e8d4e93e0b724d1e9d858870ff84a3563250dea74d837a1c4ea3c79284214874ea9d764116e27d261265bcf5762ec77a6cc20a54fa751602c6373548c934f96f0b8489d1ce5bbbc4ea7c2c52608ca15264fc2cef18cb79ea3d4e8310b459255db6eae5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block327 : Impossible (0x4200100801440000000000000000000000, 0x45d26d3fa800000000000000000000000) :=
  checkBlock 9 8 17 0x7b44abc464fa44a9c47adc4e827cd23c94c3ec654e5ba9446e820fa714051e0b13ea3c928ef8d8b147d04234fb199a87b106ef0d29f11a0927d448779f5624ea3e464a494a9c8f0ef47a756e4a44053e25ddea70f61951e77a754a9b11246d0e4b880d1d5e13a694facc5387d2320c27d94ac49d0378e27d13938a34469cc975893a8f29c246ef4492d4eadd3609b96a741a4a6a759bfc2cd3e4a94a13e46c8d362166918c8d1067796e084cd51b2380a169b2551221680a0c85acc3494a4052e45a6c10139a349522d36b74e89bc2cb73bc42d3a1cd0a20c854b9352dd16530459a66a5ba163ea2422c7d27489a9826a24a5214849f67b192460d29d25489406aa11639cf47f98480a541cc97779fe89318970d24ea0d4a9b53847d2e9b0f64652d4dabc47c9f4da3277c8cff58bcc1f5364b837bcc3790e1c4d296ca44ba94458712553644add3a24a732742167b92906970734a81f4e24b9ec954dabd62db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block328 : Impossible (0xc200100801400000000000000000000000, 0x45d26d3fa840000000000000000000000) :=
  checkBlock 8 7 13 0x9d08192ac44953ab72662756ebb13a24c2b4f3331367d4a8408834ea2d4a12e9d2c64b2925a8c8af6d852a9d6e16ea9294a725a90a32835d8296829b09da0c7c3d852a0d36a72c41be6614e7b2c50a0a74ed054abb9181369da089b96aec13a67448db588579552620eb110749abc3cade661e54e950bb2a838d053a2b49b53a9652e105993645a751a116a726d2e25c8d2c6722dc2b49b468e158a54a516e25d3725058b852ea79484654e12547aa495232a72b9e576ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block329 : Impossible (0x4200100801400000000000000000000000, 0x845d26d3fa840000000000000000000000) :=
  checkBlock 9 10 16 0x22c2c6125389d9525542429d0258b8667354840b2a72a447ac4fa29c1e54e589f431c25e66d8f327d0b13e4988b53a248488f246bb90a74b170a144f9231170b9081764ed0642e105d964fb0b99849a7c26dde57ccc47ce23ec8415f338593ef3071909214293ae153a943988393d662b4b124a7324a9d4d81cc9d47a3e9b6d8db0b72c5367d09d7fa172505b89f9abce03092d86f21224a8f3984abfc37ab470bbcceb100a6937f96cdeb30329cd364a885aa433a6d261df254eade66116708fa4d6135702ccbe932c66a7084ec24e108357ac50b338ca344853e1629b04acce52af6d82529d29cd3210e14e88553849acd1a5d8215c35149563337f880cd420265274b1998809949d90a14538b148612957983bd3ae10949f6160deb3468859f42be16bb424b132cd45889f2c5fe0f31f274b17985b07b226827d85845c7d332c50b70a140b2ad20d0a3fc28a2c7d5d89b09f419368b4e8799ec4cdde8f9fe3cc3593d8fc855f0b53a963236c529f5012540b185a6cbb2085da174f6dc9426e3e36e030929c4f892c2cdb8090b53823db67b42cff5d841cdba79f41fe9b859764190b6dc9447a9c36e0309ab96c15adb4787990e9b77859a34216a72aa129513da0a95352488d0de9d224255c2b112d24dfe11b3537acc0fa958591e37842b8562bb1e62cc70a6cd25d8855881e5fe7798e16a7a8846936348b326c8f85d3e4b3309fa0a020ff5da94a93e88097695848136697f91f3353c864697 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block330 : Impossible (0x4000200180801400000000000000000000000, 0x445d26d3fa800000000000000000000000) :=
  checkBlock 9 8 17 0x810a53282331b3fc82850da5a96ea547a7c9525c358b5065369ad1e2955e5bc048c86f08352c2d1e0ca8f5b92e9d11e0c68f8084ba3e160faa120415f1b07d5a9428f2066a11e8d94d4b0b0f2b79e89a90a8494b5310a10a411f4ea10a7d047d3c9f2096ea504bcd4ea3ec26a70b0ea1f5025b8a796f3552cf632a70959b847a556206547a75195bb6c212952d5de2465b9cd3e4ac1acda2da7c8d588810a184c654e80825d1a8cac4a12d5010975091a5882866b0b5a84bac656694c65214c25d0a5091a690464e66d4f92a4592f09085d3ca65ba9c42ce60ca854f91a21695ccd2eb17f90f21e99cac2672b1ecde53c642d4b25088796f291173311b0b958999bcb50f65ba2cca692167f840a9b0b8ca7b094eacc3bcaf4a9424dc1d54a4252a5994f0b4090f12f0b0a585bbd3a267350ce14a674394202999cf3334bc2dfe0794088152a2c12140a366541887ca51b77a5c43e528da844b5de0deef5994e508a15ba767a0eaa503fd2f0b34acc2bcfa0ea7d52a5446d160ceff46d2ea1958ff0fa8106dbfd0a14e6315e2154e59c247d40a5c0ca6f1f52e84906a101c4f6b320c1c50aa722eb20bf0b3fe129d0d6778712dc7516f3d0973e92341c2c1b4e22dd1737408af3be360daa71f5fe1de6f04f418de20440ade7aa74ea9632bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block331 : Impossible (0x4000200102801400000000000000000000000, 0x445d2ed3fa800000000000000000000000) :=
  checkBlock 8 8 17 0x2052987810a97234fb0b8ca4c87842c3c734792a216954b8955aac42941ed429d9eadc2055e2055210b8795e9523d2e46c405528f24c3da5d0b508549940cb0f4191e9711e141549be364ba16a19e847a5c23cfa048d1e7d9ba7f3d42d0f5492e2530f52a0c4f6369492ea0a1684a8632bb1620a591c050f12343c37a5c7346ac51e08d35a3c4cd2f0f05a9ae7f1f05aa5e1e43d1f0b4e850a67230694b832a5c6d275195892650c3c9f834a2c7b8fa1615f42cf6978784ba544ba0c2335d579f562b5948a111f5a8b525e1e50a7410b47c3d19468975aac5fe9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block332 : Impossible (0x4000280100801400000000000000000000000, 0x445d2ef3fa800000000000000000000000) :=
  checkBlock 9 10 15 0x40adc0e2b5479429d13743e6611f378582066e4bc2e32a724608d47c8e1620485a5ca1538217235ba34a125e5643c05b4fa3d1a29d2e50c2e329305ba2cd21170904bc3eb284cad1a24687a35625392343c43d1a5ac66521265309f8492723053a1c9329c3c5093e2bf0f4b92384cac4d4db1985acc5294e1028f548a595a3213aef4644ad2a3e94e598931f48f878a723e330b4b877a5c3be6656633531de4652e49c2d42bb21619c739489989387a33292160ca7107399bbc8191842c9e45885994e33187add3a0db2901b4d64e4de43d5e522750b06f3981ae124533ccd1f2306d23c6798c3d621630f4648d1570a5a1c652120898a1d391767d87c2d2e42d2905b439332668596c7346bbc9704b4df1b4586d0deef25cfabb24d4243c45c2d1f08795d0b3e92b292521b5163990f439292528b25d1f34821e870f85823e85cc4d230a1c1a65225331479c4ef46a7411b4392e3ec8d0f948989c44cd0b2d9f40a25b388e68d47ac56a9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block333 : Impossible (0x4002200100801400000000000000000000000, 0x44dd2ef3fa800000000000000000000000) :=
  checkBlock 9 8 17 0x25247a9c2baec3694f47d76a508f5d88f77adc14a84a3d1f08f52a129faea4c8f8849cd314f8ce27426e7336a7d6609f809b458877ccd3a674d84da7c53bbc9d50823d364f97641041a7e6e21dde5b09b77ccd2f230176a909342a9d064d92e8f029e6e814192e5b81b66e8111e8549abc4b84e502835881d56e40a0c975dbbcfa09d4f95e8da348d95e99a5c4593d234b62041269f359d449a34a13681d53e57a2c4982353e509b4ea58a3cbb9acdc3a976234975889b1366d4cc2bd368d15e99a5d02136811668d0eaa15bbbe122468f4ec27516538a72768b36a7c908af40c5c09d919b536ef11e053d3d1663579364f85dccdde970a724d3e29c934789b77a854b190bb918bb7792619425cca46a6c25cca29cb10cabb1628d25d367d4640fa8b53895087a1a5c9b2324da0d76a5408458dabb29c98adc930a7a781274f3eda55e418a712ebb0f6b324e620af4b906a58c84a9f449916465064ba9c538da1a4a542aec1f682b19ca066e1373d4c42ed4a4d94e49d4414f639e85b9942c4ca971628d28537230add04a14dce6520874d9762356e409a424d2e2ec4ce47294dcc48c822e62674d9195381166543a6ca74ba953b0f0137209a506754f823e7d9eca40fa639e8f64ba3d4e0653a93a0a59b4d651479429f21e478834f81d67b37464c6a752827c8f4ed756e46d29133a78989b63694c8c57a1e20c9748e36a707d779199487d4787d036d3ddf1b1cc3bcfa8f91ac421d1e43c1b5424c4e28f5b88312936a1c7b087368f612c7b16ce28f52a75361d408d34a7e6f291de109ab9cc55ce71b4a49d4fc8d66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block334 : Impossible (0x4000200100801400000000000000000000000, 0x64dd2ef3fa800000000000000000000000) :=
  checkBlock 8 10 13 0x41c6d3eb508f5a88f5ba74af04650681878a55091b5aa9c405428784fadc11a7d87a067a0814194221ea714eb73e94b3d8ca4c46d0f9ea524056a0a78796b3d34a62b309d4a44a51b58847a5331498b18ca34da9091f4054214f4a6029d0a553849c8d3994a061e2dd3102ba9491c05294f8949bd5f1b08ccd5239487b073479bc53c8e36b107b4791b91887ca439a3cde0d26f1ed4a23e870de7b23c8fa3480a3f315ba756a9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block335 : Impossible (0x40000200100801440000000000000000000000, 0x400445d26d3fa800000000000000000000000) :=
  checkBlock 9 9 17 0x25de6af01a5064ac5e529b0951bc1d4968f459190ff90a1e571a48d22e3be133f08d38a3d3645c12f3f84bfc28677c252ee7598465e68307fa2d124aadc08b8ba1cb784a6e3e1fe4d9b406545a6c9f38889b6c12cca9b5b9a41fe8b598b72cc8fa6ce2027d1e8b899948f84fa0c8d5991e5b84795c23dfe8d4d9c632e194a741cf350459cc9d3fcd298a24e213d1fe73a24d23ea2d6e4f4634a427662ff4d8ff47c23cf24e9173d0b623e714e90a9b708949ec0fa5d3d844cc56e8b03da756e9b01e6a68b8fbfc13b3301f4ba3795c9f8d93b3dacbcc22e52479fe0ff8f9d50a09dca4ff4593d4d95cfa27c20c8b3a8f6714eb863202be8e7b39cf43867ab30e14ea6a23d315b8977fa2c246691ed3a31a6e12a713e13e635386f08f3e96c2749e57a0c949fea708f8b9ff0f4d841a6db609d4f95ef30f30e6ff47d2a5391e9b84ac42dc51d371b3ea124e84ec24948539f49bc266a4c56e8b2524eacdcf01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block336 : Impossible (0x40000200100801400004000000000000000000, 0x400445d26d3fa840000000000000000000000) :=
  checkBlock 6 7 11 0x4ba6c29dceb7142136ff5d94e7d02c6669779890cddce39c58a3d1b1b69b3ec049b88fbfc275b6136b17fa5ca08934693aa11fe0ff59ac51a15f135b9dee79985db9cff0897393ab726e4309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block337 : Impossible (0x40000200100801400000040000000000000000, 0x400445d26d3fa840004000000000000000000) :=
  checkBlock 8 7 16 0xf339d3b33036a7c7b13ef34185da244ea373d73a9c46e7622e7f8fb3b58853bfd760bb3794e9d2bc39d3af309b8f95e116a726d1f1799853a3c116a747826d1f314ec5c2627129e9eff87d9410653ac4fa0bb9ba0e3e36c8d14ee799cd439c8b94eb11ce6da3a1e3cc73897539629d4d666e11ce1fe755881d66b195d8599feb136a3e053a3e2e9ac644793a47dfe970a7479190beb30f370a9cef4e9fee799c243ce3639e1e25c898db47b9e6b01070aed1e7f847a9c8fa7c7b14e8d93af336c13b1f5395e4fb84709318bc3d060ff5d9a49f13f19057bcc8f3fcd29b14e4e84cd5aff1337fc4c8329d7614e9d3d83fd16892753ee14b86f15222d3e5993b012362cc8b29f013887fa2d5222dc2a71fe1ff315488dbfd4e153091a420c8b44887d0d4ee14eaedcf21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block338 : Impossible (0x40000200100801400000000000000000000000, 0x400445d26d3fa840004040000000000000000) :=
  checkBlock 9 8 16 0x2dc5bc5c73b8642045b9d6e4b9a40ff37acdcee10f3aca5273877acdc319998f336d2914243c5bca5ce46de68b80821db6465c238443dc29d739bc948284d270ca5b643c43d3b2973836a74ad2849b7fa2d7622e3e9c26d13626dfe7991370c8422d52054a5d16e744c0484873a7c4251a9b3682027d4251a9b2cc9799ac42c5c21fe891ecb14b88b23c25e4269109478fa0d32940516db508106e13bd129773aee6a6513e25d7616257538a780a12274538a78bb9c2a6469706da5e5222cbb25d1e1653a04bac652bb0e7949e6a71b8948709c53a539bc39cb7709e6ef2dc66660735393af3029dc2893cc5c4f89f549b628ef336c42422de6a734bfdc29709f08b7f845bfce647a9d1227c3fd4e80a2cdb0834e916bb54b9e422dc5b8a0b84b737aed1f03fd76e12dcdea713a1ce9d3fd6639c39ce137ca438bfd7616f3b15b1704eaecde5bb9cff53c6423d4f0187873c04ff08b4e942046c653ae10e112e8b2353ae759919070c64ae15a97275ce6f5dccc2b5c2142b71192de42b34ec5c07b36a0e328782ee32a125dfe0694eaccbb7384bccc479ff2143dc246454e32ff262e709d598875db84de00e6a1276b24136c648b88b7fa372179a9eaa04fa0d622ed4f19056b84b18b94e39e0215ab1849b48b9173784bb9dde15a8b36cbb4792b7fccc29c9f4484053e630a73491f4fb848487faeca73191f06d9a4ca7faec479fea770ab44253ea94b89f0732d9168da9cbb08b5da02a9738236f30895dbfd4e692025d8db176ff4b95b0907b499fe6d8a925d767d50c866a75 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block339 : Impossible (0x200100801440000000000000000000000, 0x4400445d26d3fa800000000000000000000000) :=
  checkBlock 9 9 17 0x1431f3fc8f0617f88cbbd2eb30949c47359916104849cc8f0b7459948da6e4de2f1941a7c11350ade6e0836da841c6529b8c857d0c57a0c9502bd0677a6e63191f42bd2a236a12dddf0985a249387170a1673847e168ba7c599364a42168520cf48945abe360637988b739c33d026d0a419e89ec5d5e8fc6c0a669508fa2bd13293994f22e44cfa89216b323e9b7f844ca50b0a21f43eadca573825d4a3e94489859c33d47870c7c51e36479ff0b11f4a5c207d389d52922616216894a5360fa0fb0b2963f1b3fde753116858891f65290852a7c3ebbc47d16af09f5088b52912484faf38d82dcfa528eb0b0fae147cf6323fc0fa8f3fc47c64ea39c8f44c2c4b88bb9d6627de60b793cdc9bb9ce145d1e26c2bd161123947c2c25dde57bcc5784498c50a7d3f2bd1677b9e373d84a9c13e7fc6c1f47f9c2ef2da3c7083fe8e85964713ece53626e1294ac40973aa0d3e1429f22444add16262e745c112e73da4642616b304267a832553e53bcce60af449ec98a2c2dcf64683dd2d4e58a6c988b79192352c19536a54f93757c2c2bd1216eaf3e93d41c1ed5e8959b9e524c48b9319b9130b0975293e0ea9f242a73193138844cc56ee703ea4729449290b7449632385a6d1f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block340 : Impossible (0x200180801400000000000000000000000, 0x4400445d26d3fa840000000000000000000000) :=
  checkBlock 9 10 21 0x45c4c5161525092e5f3ea249988ba7d66b103bd2e8199841a84708af419293fd1b77a5cfa0bf07070cf54a6d06f0835babd033345aec14b4d1feb32ee169993303a9b53385a528b07536825dde8199aeea603ea3c2951e4fc6ed25b02eddf5751e368b8205168528441a96ba6d4ce7aa714222c23283255e673116055de71936cf48c995071b3fc8f4f9b614229a324095a6d1378cbfd33598a111620c54a2e36479fe9f36c116818ca6e8dabc27cda465feb3448112818cc2c7b039cdc11941a7ce657c2cdb1b22e09f368579b50b192a636466662bc0a2754f9fe57c6ca983ea3eae09fab9126d42a671985a2c8c82153e4655e6d8588cc2dfeb35389e839a7e160a78cc2dfeb3589330b7858a77fa6f1949d1b5dc24116a5478955992e116710a649c2a4e632cf447c6516832553e27ca108b4f9c4b308b8d845d166557a0c2bd16954482167a731178dabc898a194a3645c528753ec6616212152853994a9f0f646d4aaf1121071713ea942816e9f384a241529428f9ea2c224f62bd024f65204aced16b77facd4e14254852cdc14d124ba9d026f081041add028daa516045a04c6654b853b842051b41d064654e8b5282dd166541d2aaf14a54889538a7a528b29e6e236a70714594e4bc2e32ff5dc8485877c2e4689a2e07550a7caf908459766d0bb84c8d1345c4588b578a512a54abca15d96f21328225169f06544842d2eb34686f3bd4333045a853e5792b21948a126e0d66d4ce172724f1345c29ea5254d642d2e06d4f9953798a0f210755095222c234a932a255e58b6d1f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block341 : Impossible (0x100200100801400000000000000000000000, 0x4400445d2ed3fa840000000000000000000000) :=
  checkBlock 9 9 17 0x36c47849a15c26dac4599095d822e2e8f5386dac6373d13f290b15d824d0a52cf54e08dc2512651d42966e22d1e854f884a6c23eaea777c2c3bdc2136ef8590e2c40ea7da3a2f0b47877b84b142e533313b2de7a3a91702a51f179ea9d294f97614ab709352a7c4a5267d044a7e623e8bb52a2c448ea528fa0fa4482953e8f9d852a2d314ee37699ea9c22cca27ca77784f9955e09f45cf51f0985808199a6ccb3b073539d5626d0bb29c23e164fa2d0a14abb29d0242c0db84a147d28845c7c36b8502bb09da3d4a5482aa04faa79e84790945d3f0b042d031f5292647aec1168152838c6d3e042a2e7a411167d47a9cea19442e12424e14d92653a049f21642d3e0eb0b53857c25531b44c842253e8383daeca7013ee141c24eab113627d064594e6dc2cb61628f4a411f47579df0b9992336c0839eb6d7608157bcd4e7b27c09f45c7d067f852c7c2374747e7a44abcff53c2e4297047adcb3298949bc8b07b26d6e7d083849293e9170b448ff0a51d51e3fcfa45c2c42e672949823cda458650de89a08899f509212751233ea94f6db26e4189ca95161164ba37373fd293ec2d76073859293ecf48d90b4ccaa16cfa3fc3fd1f0b0832a9f64208f8bcf4bb0ef8d9fe0da9347c2e127513e15c8f3a88b09f8d87547c2cf39ea954ea12660284b6834fc6cff23e124dc949bc999f44f85797c4f966779d6123bcfb0b44815e810eaff31937036d5e6e41c243a9f51f0b22f29498b31b620d378b84d9f6733b1d5628d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block342 : Impossible (0x200100801400000000000000000000000, 0x4410445d2ed3fa840000000000000000000000) :=
  checkBlock 8 9 13 0x8fb6c22e4e8fc2c4fc5c11eb75388da9de67f8ff065368891d6369f14e07393a9d268f8597709109799b6226b70b78b9b70144852a7c7b23ef3252ff36d264ec339ed1b1528b116ff09e9cd3e7fbcd4e0449a54f534242a4973e8389a4a91fea545b6d77211378b83e847a4d6e9b2ce6601cd269f9ba9e255ff0b2160ea9f26eb747c06120bb6da3c36d1f3310a0839b88d80d5c83ccceb092821b6bb1768f3fcfa1070b11f0184870a3c9bbfd4f214b89f025cfadb37aec8942c3fe520e69f05d9d4a585a3e7aa700db57499773785c2436caa1b697328a709f90c5e5277814caaa705dd3e12db45cef47c054323 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block343 : Impossible (0x600100801050000000000000000000000, 0x5d26d3fac00000000000000000000000) :=
  checkBlock 9 8 16 0x1fe9f3995ea722448dde14a6d2555e232a54f852ca415e6d529230d5ba0c112551a4a523e20c6f57815f479cb852d4a94b1b1252d84fd4e7796d124c498ca52aff36892cd44267a1ac8fbfdde41814b295b88dc7e4b35389dc47dfe15ce61fe4116e949c4833bcb61c43790b41c6d5e6d15d2a88f9bc95abe3645c574ab297fa551a0b29109ca34e234885ce52936a941257794e910714f92529cda4ba94959c94429cd2235224acb61a08fc94ef20cb22532520e1a771de082773882dcf50b16eef43877419b40e6573b92e1b43096c97438a1a45314b652954ea6c075224b33d2692d00a29f47934e2a586852894bfcae43852a1a714f9de8f038a94ee077389de594353e834e91a1c421eaf38a341e6a50f6b716e52a7c9b8f8d68329c2364b7389eca56e139aed1d297f826e3eff0a74d9a41371f7f8d7099691b11f26e5aff8ba24daa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block344 : Impossible (0x600100801040800000000000000000000, 0x5d26d3fac10000000000000000000000) :=
  checkBlock 8 8 16 0x26c2b53a7fa2c1fe912eacc4ea5427a739a93a779fe22aef04e9c4e70b5984a9bcff1722b5fe4ea2dc24d8834645c89d2e4ea2333727b2759c2c48e1a9b10b7783a9b4f64d9cc26ce6137294d4284e27793639c48ca5152b66a7308c9c49a9d2e97215b297fa2de69f01de4fcf6169d2e4974195e2740da70d4d3a8d97286c2d1515e11f2546dce39dde318b9275c33d09d8593e4a5fe1fe5970c65160db0d3fc21cda1a5169d4da944f821cf66d25546244488f23ac7d150479b50d3c9224e9471910b36a2449e6e085cdd4a8f1cc9d36836a961a0799495c082794f8c63da3c48a74b60274eb252c95c2133792a526d73cf51615c9d28c20c8b2b81be531f858122733892b2923eff4f96d36b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block345 : Impossible (0x600100801040000000000000000000000, 0x5d26d3fac10800000000000000000000) :=
  checkBlock 9 8 16 0x8fcf4031b9c826f1c2a536a3c3bdcead2e40af1b1cc4de8719418ef56841cd445ab48d5cbcc11b1b418e650822a345924e22e52ad5cb6c08d9b9cd3e13e369cd4213d529b51eb712e25dc212779ca424e46cddce730599eae53eb308592d949fe955982bd665751815a758fa8c9721a1cc9b5781432bcfcbf1b057418849150d1092da54f60452f96d0e57c7d468d6d839b6c968daa302166d94a1aaf4d89510d6d8831fe849ed2b1f51a356e8904ac54262952eca53612322a959fa6dc22240de892449a1c4da85acc97043c7cda04d8a915664b946e1136db4687b21c21edb389dc8aa3c1b71f938e7779c2b90ef4590610b479c477cf436e5285c94da05937bce1a9b52845a34ef052a3dde468e2286713bd4645448c2cef10ba1a3566e707b4891614a4d4192a232830ad2ea2c8ab9c41a95de0869a65285acca521ab946bcc23e833b92a12a41c7e4e1d41c4b286ae4950b945ab6162166d12d86ae51adb0e234834cf52b466161a46f22cff36c8a14a8309a11343cb55adb1de0db294833d418835991756c2cda1b6611c52ae14f85089ea45090e689254f64fb6c07752ca4da2961a2167107136a364a47d0b7783b8f72923ee14aa6c528718a81067a6d12539c82751c6161b4234eeef129469c53623e770718ab852a44a2c2251a528a122426ce2958a81b5128d1d49f8fa8d6e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block346 : Impossible (0x600100801000c00000000000000000000, 0x5d26d3fac40000000000000000000000) :=
  checkBlock 9 8 19 0x831c2e70b9419d420e1a790b785834a3dcf5721a11941c350a568738f2e110d3cadd16214794da7c9509ac361626c21d26ff5886f1259ca4c8b1421ce9d19c9f2bd060f6ff10d58abd2608babdce31c2d161427b42d77190579ae1624cbb378f2ad12624cde205064ea6ea6252f311ea10b1498934d9766f1e646d3e5888127536839383cabc4195a811362ba5941a741e4b65086f106ef2848f8580512da3d068b26d3eb704dc352640824c9b0d41ac41debb24c8f11717859372b49b8b74fa3c45a74bb8c82bd765522e36e79e9b442cda0974ec2d154581de9d23cb992b9c1750d2d9ce1029d4a50d5dade7a3fce70859b51e5ca4c17297709cebb568811232dc3494bfc4b9069d4dc3c0b740ac425dde18d5e20c2e7a08358c34ff0ae9f4989f0837998ce710647e165693e73b840ef41c2e7ab745823e530869be3e77ade173d1ce70ab57691 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block347 : Impossible (0x600100801000400000000000000000000, 0x5d26d3fac40800000000000000000000) :=
  checkBlock 9 10 17 0x20cdab721e1370d09596d3e0b66d4da35fe06d4dc3413e5b4dbfe3e23d0f046a3cb92da7e16930499c53647c16e7136a6e1a4089b4b824d1a9f1269b41a742160db1938a0d3e11b739264f88d4e88727c9394a3d1f51840a5c40a7447ddea3098c7d260b69f2dc93419b536b10a19b9fe5c86da0d3a102832364fe527fa1649c93c3c21542af9e9b443d069d9c81de9d419dc25dfe19d6e49a6e1abb17208d51cdc51936ff146b94981ff1f4d9b423edb51936834e8275069f04fa367fc94da9b23e2355a47d3a479fe106578d9254da8d631710605738a04834361e164da15a5908d2da542555a92a5c418419650d87a743b859254b611a5b3389d24b1b25416d2aff8b9b56223411ab1929b49d020c82b19283695d2a670a606d4694cb17f8f64e842cf4436168a93a8d478ad4ba7c11941ac61aaf499e61de83284ad0ad4096c77813b299d9de1a21a9b136ad40c3c86846482244ca6d31827672557382161656291329b50d5b82169194a367f9b5420a15b88321c81195626d0da2166d43cb29d4dc95766f032d05179e902077945ce0c725419b51e5c8b95682453e949733d5b8a1129518369252956c34254ad4682526d5095a8d8fbfc0ea4d2b48d4fae52606d194928d13e3cd1a70a8c9712206548c2dc2385460cb0b08b924ca2c9bd6e8f0832353e51ae412edb34a1611a6d2050d8794647c28db70f1bd063fcf32ddde9b4e841b84136832ea541955e4a44da0ca139d2a1bcaf3fc9d0de41c364a6d0e15c9fe4e8ad4092a2dd2b8684dd293689b4ea1b3992c3c106db319ce04f66e6557c2c1961673a556e70a45768b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block348 : Impossible (0x600100801004000000000000000000000, 0x5d26d3fac40400000000000000000000) :=
  checkBlock 9 10 16 0xd25b0a0cde6211fa0d5ca35ca2c4ea3605ccd4a1a05175708ccdc46ae6ae9385c241d4e61a4f24ea9c3fcaf408af11e57c5408b9bcd4d6a721e3fe125caecc61bc8ca3c1228145a2e0db3153c3c172952061e22a8148abe1622b09109040a4e128bab95f0b17242ca745946464214b68f0eab94998c4581d5471584884a2d4eef4f8af08b5995f0b1021230b0a38aa3cb98b851a0448c2e129346b9c27cb65181fe6f4494e9f13e9b2344355e5387522e1b5fe4d4f889a7ca74b822d0b410f6812551a938f83bcea9f23427a9c9b53e53a0425d4e9b0893693ab32ae2544d9b51e0694f9666d4e829e4e91d461a21e8127cb32551a0c69f29caf4b815e5f9bce53114e29e1e8f0464b69f3692a9d14eb973a4e1622c435170f16ca313d2252251c2440a9c5985ca1b0f4595e23eff2748184a4d76e110f087a3d76ef26ebe1cc4aa6c3fc7fa3c9b77aecb370a621ec708954793a5b0de9b1fe4f812b1b36b8424e164dc3cdeb311aa38b81cc9724833bbd3757095205760bb3b92a40d7c92910ee49823cca759a8bb408ff4b91aa3024a4d3e09524c9a77d1c0f73733c2d661264f86b42d3a7facc4f8d6498349de9f9ea8dce6d84839a7c879b44a4734a9029b095498da40b9c4da5d4eb10730e134aee6e2631f04d8fb8447e6ebb2d8e10e149abc11e818588fc35c2bb878a31c246a5416d1ab90af9b849abd2a2729f5cc2c8584fa051a046a7e1a9312a9d23e87a4f0b10e23f0d87aedc206b4fc7c40aec9d5cd051611a11e5cc2c2048aa466e4544d433a04be915ca346f49abc9d00534795f3798a352608aaa33122a939ba349b8fa8e2edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block349 : Impossible (0x600100801000240000000000000000000, 0x5d26d3fac44400000000000000000000) :=
  checkBlock 8 8 17 0x2043884248b449c43ba6d02db01349bc248b4f8f6818a94ee113648848cee8727c45662818b80eb19a3a469f84ac447d3626db621c1226536a6c8f2cd62224225c2b311edb26c15d12419368107fa25b64d93f1f10e0712b9b53647966b18b8224112b73867eb32bc54b124adb27a09b589945ba263e6d1121131f4f9620ef8aa24715ba061236ce107f95d6eb3036adcca70a6d168d0e20ca8d4391e5d88f8212913b8ca4512aa7919ec731090c2db3d824d1f26ca7290bf17424da8d5ba842251a24c3bceebb4b42565a0b796a251924e6f158487708d2aac51905c9d4b258aec4988136c938ac5c2050624ab73845bbbd273fd760e19cc6c9b8b24acb62b093088d3bc16e46c4d19aea442328d11948adc89c3c8f2b89f49c55160953d916b72054ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block350 : Impossible (0x600100801000041000000000000000000, 0x5d26d3fac44600000000000000000000) :=
  checkBlock 9 7 16 0x126bb0ff59a348585b11f42c7fa4cda9b2e42c5261424f85acd1a5dadc1dd4206732cec3ba3c114ae369061366d1ce919dccabb5893e42c1956246ca40532c9dd622053650aed6e6f041cfe7610b36a847fa6c6f08f8588fa844a91e6f3d936db5b93e0651dcb126d1a5cc5417ce70b040a344fc2d6e5894d67170b76d92622a5b5985ca1cb724d761665da4c1b47512a77acadd4224c8a836a4d42b72aa9b0ee0752badc932062a17c4d8ca7385acd1a0db40aec3bd6e15c3bd626d205665ca3416f136d9660938fadcdaa12989b03ba55b623d36b70b2409b60b2589dcdb2064ebb37c24868770933b84997de68d02062b0946b85664d850a4c41b6d762162730b4a9132710921e752b9dc24a654a895c55254a4eee72e4216b347cca1fe654d87796c494ef94accda4a40ee6594accb9869028d5ba2c1bd3e0939b5760debb50c2c9f2e4e75b906a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block351 : Impossible (0x8600100801000040000000000000000000, 0x5d26d3fac44601000000000000000000) :=
  checkBlock 8 8 13 0x22e459ec42e2e4590b0ce6f037c2cd28b3da4c0de5593aeca7041a6d4e09386a2c40a9d76e10418869de4a9309393a6208f499a48192c2c4b61ae15db6c24729988970934dcc5761dc1028d30a6e2e085c94aa6d09726877369a4858479a64abb3842cd267f92a24e4a8ba6cdeb102266e4ab6e620895db6c957084692c9b10d2563ee121ab939d160b28f284859772b26c368508c2459b51a4123e94848e528d4dcc42554223f0d46ae64a26e4092a4d84c4de7b6d88d49c5414237b6c37a2c9326858ce48926c8b47c2e2e089339ec284f614cde43aec8b26d4eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block352 : Impossible (0x600100801000040000000000000000000, 0x805d26d3fac44601000000000000000000) :=
  checkBlock 9 9 17 0x2129310941b6c8690d469068b071498830ee41c9448cff9fc2536b1023e9baf99cdb8488726c1c26525b9c435728d45adc1c2774183851e44cdc21dc240a0db63fc3b9064092ab105cc2e7adb928950b943b843791e10f4170b6c1dee137add16bb09584884ac536087709365cadd165d823562771c2212735b81c51b255ca7c235267f94e7383ba356e8b20853a1c1d449b85729f23424cbb30916e713607140a7e12b1418930ea1d61245c2c496122170d45a3447d1ae102c9032585aec2e63e23d761cf29494435731f45addb65b027cde4d7082ac641bc679bc25ce24c19d427b26c9f2564ad66262db8b84f5b71f27c44b9e130b5b86f0ef79a0c49adc217510b2694c4de0df2713d8d8830733d9bce793d1d230953796e24d3f0b84acc9b588ff049c7e4edb093509ceb70ef4181a6767fa62b326cdeb15d87b07541bcc1133d598859bce75d936b75383850693094cc51a254de0ff2da36129b11e11f46a84e7498b104094c6f94a1a8d4d81dd1a413851628422cde9f26c4dac4e711e13ee74988923d164dc2e12b70db3483be166f708ff085c7e4edb0479427585adc0932c9bd364aac64abb0399c5061bc45b9c9f5ba9eae6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block353 : Impossible (0x600100801000004000000000000000000, 0x5d26d3fac44440000000000000000000) :=
  checkBlock 9 9 16 0x7fadc2455e7fa243fd12a71422856e7394ebb026d23094b88488948a1f279bc2d1504fc6e1646c5784fc2dce5ba266a2dc39d12a79488f708a7424426172514f29049a249ac6e128309b3d8ee498e60ee5b4884dc6d377081949b85c94b7849bd621bc2c54e57a24a30339bd625d99412b5b93f278594e8f1b622ca75b853add76709ceffa69b41fe895195e4a4e2136a7424126a38a94ee74f8142a32e4ee936d828d228b11729116ff0775083ccac84c557247a529309144845a25fe47a9c252914594e84884a84a74790908b3295c5392b739b5febb5b845e6e7fc3c538de6d0712dc9b36c2406d37c6cff4d87fc246f29d6e9158cb426db611f70a4cb706a43dc2b137814576b724c24e3ee14582cdc26f25c16cde4a42dac5224b92370a6d4f0d0ca1b5661b65bc3c4c5462624c56ea32bc9f8f9c226eaf2de171707fcc54604d51bfd6e70826adb39ce18d9025ba8e2a39c73abcb785c25120aa37c9443d728b0b60db339b55e05f8bb6d461294d91261057ae6563b93709086a8e568b5bc7c59845adcda2526d57a122cc424daaf4485bca50d4dc2c5b82e65b17878e102dd0270a266f0922d47154988d95c11ee185a1a96c3c15c499b50f378771292da6e632511f4d96687839accaf26e620ff4d9b5c31711b4d845d364bc6cff2d95e0deb32dc9ca6a57c6c59a3eff36c25628d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block354 : Impossible (0x600100801010000000000000000000000, 0x5d26d3fac44444000000000000000000) :=
  checkBlock 8 9 16 0x134ef0b79a89b40cc412e774d966e1024506b7408ee0b78f94c0ca5540a3d460af3b87fbbcda24d02551fe2a32394a173107fa4c41abcda24d020932a9dc42cca16f1f42c7303dc34ff1da4c826d204de914d835bbc35824ebaff0aeef48ca50b0329b5364b9bd6725036a248f0419130b40abc7facd263fc3fcdae1085a450210b37a45238d9ff250af48848abe36834d91f0872da242be369b065479394f47b9888fa0d22811feb351c5c23c2168936abcff4992e0977fa4d6603ccda713bc9211e9392a0423f3d4d4920af48c2e4b1b016cda4b9c68eff2dd360b79b8577f9deb305bc7caf39822a1e360c3477f9b424cf64d89392844cdc9b5ba054709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block355 : Impossible (0x600100801000000000000000000000000, 0x5d26d3fac54444000000000000000000) :=
  checkBlock 9 10 17 0x43c91059a466a12539a3d2936adc2dd661b64196c39d665ca466a084a848283094adce68dacc8f36a7c9711f6d89b5b96620446d3e5788125a1069b40b844f636102e14c66edb2ba8c5b8b74d89b040936b24c4a8cddfedb27d471f1376d83db6d5e43d670b8b89b136b70811b5fe27a6d2ba451069f6da8c26ce61b65f1020653dcd481738ef256815bcdc1c2572bd3e143a3cd5b640c6d471504d9ceae4dc73acc0ca9f418e66d936af36c2e128902bd66e72e42bd72b74589ed2c2ccaf48a1f2b13d36a1a464c213e309fe6d22c1c53e27d5e2bd169128e6a0a66d0ce910ee59c3d36b79284f4b68b10d0f68122d5ee128c3cd16434811e439a85464d889a050d01e64b0d38a6c38ae55edb2525c84f6466d0e28112948c34184b627c6d3cbfd363b82bd027b0899b542245364fbfcb98b895a7c7f9b42e55e959468126e122bd16b78f84ddcf290a34f9b68f2e42dd42166e79484ddb6a34784a5169f1b62dc38a7c7545a12915ccd487814d3e9143d7209157838a628951cdc2bd22b98b81ed66518a32bdce1669128d6f3704ad5e915b9b6b984a062a4f50d0229ce124d48145a1a5b1021b6818aa444352eb326c4593713723cbf0922dc223c891c5b61129ba052923dce12b94c95172e422d02e1047a6ea69b972db8788125286acc40a1a9b2121165f6d9ceb948abc43e528684251e5b1cd421cc9bc5c47c255e1cc4dcb98b848cdcb984abd022e49111f1713d479730904de132b4794221a714d9cc10725424daaf4f91659ade1693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block356 : Impossible (0x200102801050000000000000000000000, 0x45d26d3fac00000000000000000000000) :=
  checkBlock 9 7 16 0x13748abc4b92901656e7336b853e8312938a6c419360f34fa0c9b3689b2dd2a26c4da55ff090236af39a8d1a23ea3129a1846c24ca54a651ccda9681cc2d3a9f4180a27b85a7c16f295793e774a93b0e22bd2a04a9ee1e9720d3a4fc4fcd6aec7c28d3b0f14b8fa2e1b61eaf3eca415d949dcfa4690b4bbfd372509ea7cba28cfa4492a12a9f0af468faa3057a35464fadce60a54184d95ee14a9225d0e60e69b2556e5184d92277254a3579f65209596a7c1cd120f6911c4a5254faaf8d82549bc2e862769570a7c1dd2ab7123398f34b8263173bc3d4a0834bcfc1c2954bc3e529b4ec541f4c61069112787a4a7d948928fce61c432a0c7f9ccee0ee5143c94894a461e7f94a7b093c3e53073cd2e0fa89094a75069b0ff529129751894c9c9aa54a51070b4644a9229b4f844c4c5188d9473b494fa4a98c2444dcfa633dc2c43c0fb2787a6c9f294973d843d367d51ca426c9799a368fbcd5e1293d80fa7794a6ce60734d9f48d20d0951c7c1274d9063f94c3c4a8a541a7c2548d4d877449471474d9b449cf615cde328ee9106f4d91a733eabd6f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block357 : Impossible (0x200100801050200000000000000000000, 0x45d26f3fac00000000000000000000000) :=
  checkBlock 8 9 16 0x13a7111f438ea46a6a3e88b9c49b09b8bccc5bc7e12949b49f01c4ee87234da4f83b91f2b21e9b9983b9ec9b8fc9489896cee322347d092a6cef3b07d36a1e6626c4d9235ba1e3e07d53a6c8d053cfd6e51d3638a1c0f6875ba320289b54a711f5367727e530d252252ff8c8ff1fe9b49d4e113295782be8f095b8b74f84689f4ebbe2a07d7f95f1909fc8d19278a77f88357a6c48e7e8f857276af47c4494e4dbfe52b716e9f05b93e5ba59190224c69799c8d368dbbe1af3047cd48d359fe0479f677352dc9d0873696f298083fd1b439f446c4e8e26b938424ea29cfb3d7791a8f9285b9dc11e6b9b835c8d3a0fb490a49f4eb35274af8dbbe2ae713a468fa09d439f413a6b4f95e8336827d066d13e8f0b74f89b28e9f36a741374736bfe1207d47bbc9f07547a762ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block358 : Impossible (0x200100801050000000000000000000000, 0x45d26f3fac00200000000000000000000) :=
  checkBlock 9 8 20 0x12aa70ca0eb1b53a7c2555e53880c9c4ec64e10e6b74f891c6c19414a5b9ec6cba0529667aef1c4e14ea7c578e1839122bd6e958a846e4652bbc8d93b858f60826d52abc7790152a7c2029f254b612aaf11f57bbc9f85ade1a8311f2d95e39838a963614a871bcb7037a563e73073379de0de39cd55e52c6c3789193cc657a3cfa48c57a3c39a546d4690f1bc13e1e37a5411f2d93cdaa523d3a43c4a93e14f31bbc9f9189f8cc6c12f0f4aa762a1473ed052946409737bbd1e2be82244779f633350de4f9273d8319f51e08f99a6b494a62b2307b3686f10141a7c8f2d8694ba941c51e2544f9ccaf8f85064a6f48c27d1e5b2bdde93ade1a02dc651f4747d290730f72936a9c8ba544a8aeca443cdb0b11e1239aca51f3b93b09fca63677c8d2d36891ca52a5b0951de52733e81c6472947c10ea52da520512b9dce26d3bc0b65742e52954686f23e949dc2948d949b41238d95e52954ec949583bade663993304ccee5b3ebbc9f478929de7727d4a23d2324a970de918a5077ce4a28f2dcec2dcb613f7796d1e5292e879a84e54a7727c4bc940ee7b2dcfa9529e530d7f891a542553b090914f91b579ff3b05b368914a88fa553a277297fadc27e5a8c89501cd233d4f92f2346636030a1c95a3f232de7e954ec547784ad0494bfc25e3e4a5fe2453e505df23294922469f3fcef077c8e7e255fe528912953e5b252af9d82d9f47f95f1948c0af3f27a3e2455e950e69f046c7e824fe46ef5bc35e611a3e9b410f2dcc26d94a0ca704e9c51e7f81dce29d36c249f08d1f425cde5788d87a469527e521f48d07d91a329abbc9f13ba5a563620cef24639a1e12e6f12f0f48e52954ec55c29b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block359 : Impossible (0x200110801040000000000000000000000, 0x45d26d3fac10000000000000000000000) :=
  checkBlock 9 11 16 0x27f170714d889a1cb74596602d114be614fca4778799ff295183088f38a6c1fe7194acd1a10e9b23c174e226e3e9e9ed6e0d6f32363d8d6a306b4195a8b11e5988d1d5066108d799c43d87fab5171f4f9b445e7e7784f96f178f8a30ef4d8ff48d668d0693eadc3d8ff4f96f1f36c2421f291361e64dbfe66a3349224b87108b34a8e6f24489bfc21d5a0ea8338922db04acad5ca2dfe4a43fd7256a2db71f4f88f87fca51f45936519f41cf3311f4dca51626d1e710753e87d0d2710d2ef4da456f2109b7787d2b456a74b9136ff45831a6c94817523192680d29b90ca48f136ef3e83e8e31903ea6ce3214ea2d6e1ec48acc9491f7fa2c3fc1265247dfe8b3aab43d8915991f0e2b745a753ea708bc853e46842d3eb30a31f6320fa9527d37291468f07d4381ed164fcf54ab9538459b69b0fa1c536a502d9dd3629c38a3c6f3bd16b72cc4181ca0d6641db65b845904d2488419164b2e4949a479a94e29f09b8f842d169b29c37acc768b80f6b346a440deb326d1a5b8f628c9b36cb94398414eb72e51626294d550e69ae9141233da9423ce2b74d81d572a5117989de94add161dc0ef0f52a6c8fa1e21f294daddb6598751669114e5ca6e6904bacc8b3782e4ea836d96e36c2d9e68328d4a7107996d46245663d917174fc842170f4d8439074188397c8a610db3d9c53e28c26cf647826db67b2e9c426cee915ba553b15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block360 : Impossible (0x200100801040400000000000000000000, 0x45d27d3fac10000000000000000000000) :=
  checkBlock 9 10 15 0x8d4fae44681b66ab94f9370d11611aa347972e707d908053a69b5ce8f172db20c4187fbbd16b71f61605ba3e16022ef341cd6169f8d9733d0b773a166d9f62a751de1d51e11e5b22e8b3bc874d885ae43bcfab725c22e662e63ea308785a3e10f348879ec57389b6529b7f82029f3aa3c49e767f8ef80a8dce0e27708338943032c7d0e94ae6169f23eb723e1b6160d71f08736c3e52216977fa6db61de3bd3647a2c5b88dbbcb751b9c5181a56e7d2e49b4588dbbc8c9c48d10794ae53ef311a26e21679a0ce3430875ca353e23e8b5b82de97291318b92594c3d36db8a845a1c4d8870f643a8c1c6529b3ebfc0e25bd34fa2dc5b9f50e10eb703d9f4ca3684b9f4d20f6831fe9738a6c9f94b6c3bd195183dc653616e4d9a4fa1367fc650b0459a4fab707180a7e52f386a742170d7786b4f81f61a4ec2e322bcf60fa4ec2cef13b0d07792f0b92c642763211f859de530b23ec661af313a1e60af3b21c21e6b158dcf4ff77b9c86a6277877c35e60754ec55ce1ff250fb0d08ba3f3d8596e32b745822cef4ec9421dde4f9170d08b8d88348c85a5c9f22e1af308b1b445c353a94bfd36a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block361 : Impossible (0x200100801040000000000000000000000, 0x45d27d3fac10400000000000000000000) :=
  checkBlock 8 7 14 0x711662324d1c4ad5393a2762a85896a44ad0b34ea6a539c52705ccf64a56c2dce24a8aae45c84d55a98cde2a48c2db69f09ea8c285b69d2a851a750129c1a5e66dd1e5a274911e6275b7471b7318aadc94826e5a91084a526b39848e124896e1a22a6b5ccd6021225cca49690b94c353a08b85a7c21aaf42c0df0d57a5536106af1063da5546890714593e26c1c64a6d3cc3fd364589b79c36529d5b82dd2a47a8cb304b9c56622eb315f1b23e2b0b1461ad664a8a3448494da4a9ac894780ee6d4f92a4b4eab35cc045192a2bc8789d83acd2248c3acd57215e7d03b9ae02071358de6d4eacca392816f31519350e69559a2407748912b328c8a9d8aca5ce035b9d7256a7c505e61471f3e84ac5c0579ba333f2f84de2e7997d5f1b0693ec362a8908fc5c5cc96921732d09f26cb78fbcd0b86a75b68d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block362 : Impossible (0x4200100801000008000000000000000000, 0x45d26d3fac40000000000000000000000) :=
  checkBlock 9 8 16 0x34a1d3a0de9b2ed4b2514152a9c2951a2969e0a531a6d1e0a547a6ddf33046cccde106ef53a44102a75295b190fa116ad4f807b234de711f8ef43a6d3a1372310b4d927335384acfa53937234657612a9b2949306f56acc2353a26d2a087a6cee469bca752ca41766f5685dc252a09d4d9bd4a8758bfc4e85ca2c224938ac251a15b0929ca082bcc69b1ed4e952156209326cd27d15a2c5363da9c2b5160ef4da2d3a58845a0c99bbc3d916af3fd4f1952bcc2169d5d95e1e6a304aa2616ad4684e9a422a9d3489b136952148d489bc3fcf34a84793e9591a330958845632930874a63283aec49a349d0486830f4ea6c798ff5d826e52632361e8b52b6c0ff99a35665d821e8b3d90258aec9f29d0a252f30939bc2c8494f23045bccdb9485dc2cb18c88d91ccc3290b24e324fc842ee6653c3e2a0933e91253c8c09f34a750b4391a42562650bb11a61998933e94e09d4fa4cbb2f8909ec8d0ef8593e46c6516172bb29c2c48d96bfe1e855681ff4137acc56a9c107999bc7d29d362934113651ccdfe27419e66b16dc3d2a102548ef1df0f255629b13e930ef8587fbbd5abb0ee4641064b91c2d3a1fedb0839184a6830f6d9ec3fe663fdb677c2d767d0ef8593e15f0b3fd764987b07b5dbfe1e8b09b3181ed370b4092a5044cd5a4dbfe1e1df0b2c43cd0277a0c1766785926af8ca9d4ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block363 : Impossible (0x4200100801000000400000000000000000, 0x45d26d3fac40008000000000000000000) :=
  checkBlock 9 8 17 0x1bc40612f309aa96024e922db0e14a86d266db0928ff4a9e4de3cd3e0714a9bcce931b60cee13ccde9d5284e8cf090ff848ff39ccc256126d08fb6ce18aa4a910f32563e7f91e10936bfc8f10924ab4ce9306721cfa37a4a294957f89106f22aef33ccd41425c20e18493c3ebbc1de7d9da54a57996d629b212245093cd6201074da4d2a5b999bd0970acc09b33c24798ff3ea4d2a0ee7d26c3eaa46d0db26e2aa558825aef4dbfcdb0b3799416d9bc3ce2b094eadc3e84a537254e83ea4d4a2949294b3b24a52ca48758816267528955b9f4126b79a8b758c25e615b35052c7e829d1092d8f35b840a944cd4a7d4251eb16d91508aa5526252a5589f416647a762b0970a8c6d8550e185a15268a896b6d150deb3588e10914d9155190ab177894838a6dc3333fc1c3156d9f41c2492f84fbccdb56a2c19d3608accce2672a46d82de3e57bccdb8aa8cfab15282054a9b0b34889b52adc5888b52bfc8484fc56524256213341a2d4af308b092105169b529331260e29342e662125f27d231559879a049f22c40a9546e14ec6445840a6d3a26c4da74895b85b85ba552533a6c52a8cb306b4a89d52ca5625043eac413a87a0a4ab709b4e8569f562a30a558892ac546ff6d83e9ac20f338aa744aab43388fa568209336cff4552a77a0e6799ac40ad52a4e5212b23094ced264edb7338a8a558a8c2c4256820e2952b666939dabdc30f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block364 : Impossible (0x4200100801000000000000000000000000, 0x45d26d3fac40008400000000000000000) :=
  checkBlock 9 9 14 0x2ce2a455e684ac44f885aecb3166b10b3799630927c8b29e2a27cb142b84276bb2be6623c2edde5791f333e82bcda935384da9c2be52116af9d90ebb5b82bd26146ef2bd633326a4cd294d6a62429f242ef9da9de605dc86827d6d813a775d927211de24d5e5b93b12236add232770b5dccc215765893a26c40c7c4d90a4ebbe667d0ef8581be7aef242b736d764fa2c2de3e5785bc7d1610a5b22c9d4f90b0489549b3d11538cd5dea770a9416e2e652a70a726ea22dc9b94aed4a176b715e9b2829d2b49284d9f52ab108b3b88c9372949929253190fab75d89b2dc4ea2c273294dc9506a56d81528b1bd12b708b5195e5384da9cf606f5794f2947e829308aa2d464d81ed728b25228cd677a827d5d8a0d45152528ac649b53a942ed261531558858a16821264e9464dd63290af4990e24c32ac48b5bccd2a539291369d07d4eac41f5b65ba46bb10e26d265b84556e5195d7620f4146563332763bd36a752a0dc30f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block365 : Impossible (0x40200100801000400000000000000000000, 0x445d26d3fac40000000000000000000000) :=
  checkBlock 9 9 15 0x4953733378b909b47b6ce1099cf5c30b3e82e5def309d5cb854e2e44f87b53926f3508b71335bb6c930db92849562ef99a6c8d88d9336d9c2b124cfa23c2046da3cb6b108a26d024fa762ea346c8c253333e89f2453a129999bca74b89346808b3ea04a99ba0c26d3a8d5b8589033329c5884f88148a0d4e51c6c23490946ef4d86f4a428d1a50d3e8b418246368353a75e629b374a42ed464a6667d13e1ed0b5d91a49a2db61028d0814da744088d42d2e0975da045192e46ca406f4bc2d029d999f41df0b3e885aed064684fa172105193e4d41936814ea2c216bb9ba9dc3191294da7a0bb9e9bd2e1269b468107292e9d4b92349d252bb099aec8d2748194a6d6e4dc2ecf32909b3c9194f4b913a8d85a2c0b75ccf49b8589bc647948c22eaa9d94c94263294d96e498569d4f25894d058a3d46175369d2e51b176d87722e10b40a9b3345e5242d727d026caf294a826e533345d625ca342a6165881526598a6e2e5385cc2d234b89b06f4da04a946a75c30f02cccd1e11f335481527d90d3c27d6ea745e6a0fa9370811f252d9ac49abcb746845a3c36c8ba3d62459268d0938bab4458db588d65d816e8d2795eb1409c209da05625b36d1e7d51870c5c9e840a9e333b04fa362e234b707d8c96ea39dc941dea723d166d9260ef8c9f48f51ccc54a660a93bcdebb70845a7d1a48847a2c5b9de709f547374e82a53a8b041b8516bb08377a9c2ed3a2bd1a53a440872b33b58c64ef92836cca8f11e9d8ba8e36e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block366 : Impossible (0x40200100801004000000000000000000000, 0x445d26d3fac40400000000000000000000) :=
  checkBlock 8 9 15 0xa38da3491a3253ca410b29d16a90754795e93246322cc0ef84c6c8f51966890be28d5e07535a8caf47a4d1a4d4951469f02ee8e938c89f859de8100d23ea05468907d4781861645a055e59a4e6613598a2487842d033798a4e2e8d94b9c39e2e23289ccd1e226365c825e1622735255cf331764fc51e6e89ccc2ee668cc2d17739368194b6c43e664a6325392d465e611e9b10b9b92a6f6d90f12343c8131bbc43e5295039cccde87acc3be52f311b0938bcdd46db468255765984fc4d473509ca751399a12ef11e4883e995472d1264786da3d464f847cce2612eb30849dd464a52ebb77840ccd4f1911b0ea8f6d90f3bc2665b0b66524cfa8f40837a05664aa35ceb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block367 : Impossible (0x40200110801000000000000000000000000, 0x445d26d3fac44400000000000000000000) :=
  checkBlock 9 9 15 0x12d49ced0b04ddb68151a5b17102a712629d3e1dc9f22e424ec24d7659c2c7b0a73aa7d0258c64798db5193e1def342c8bc8d665c89f10f1de6133a249b1090df2345cb645946b34084ccdeb354a348593e424a79190b0b391c248b29cb620440c2c8d2c41b76191aa42c6466d9e613d40c66165b9985d90b9994f239086d97733162205770b29e1e9716e53891c256616ea75d93b11b294f5162370912b45adc2529345accbb2468c9064fa9cb6212b32ec53adc4984599d075992e539bc469195d9e65381192d986528b2ed6eef9983bd764f96e6f077cce528ba2c5d92345e7aa71764596622d6e65049accbb998b7458799d54f1990825440a2e66b703e8a794a76818caee1e2dcb329c20d02bb1161ec4a9de8b5b93e0834396e84963195d9dc0812f93e4559a35222ec4a5168b93e53d2c45d3e77bcc91c242de6f2d08b40a122048da66ef799631913e17687409624aa0c2248f89a4608930c5c4fc248b40a3546e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block368 : Impossible (0x40200100801000000000000000000000000, 0x445d27d3fac44400000000000000000000) :=
  checkBlock 9 10 16 0x2328b29c12b4abbe1622c4d88b59845c65e68146adc8590b4bb6c4652624ca3126b30ee89a2c4b516284fa955b84a9943ba851992a2e53845869244de53adc20d3e14e9109296cea7d5bc65022048b087c5c3bd122a9bc8b3cc41cf38ba448a0489348a5b25c48a2d02b31174f916116831c48ba2502a346b9c599255d929147176d81bd664fca43bcb64961ebb102f38c86f27d3306f92c3c23d363bd764961f19133949331334dc3cde84b6c46612f34b89192587a2e9b04bc3cef94acc8f038a04ef2a6468cbcc13d1de9254a3c9b91828e468f0655188f4dc5d2587b6d1a07347a342ecca3bc32a7c775983bb6c8d22ea347c244682cd1a4f8cb592d92324a9190b8c96e1224c41bbe6604194a2eb31a61e0ca55084c6e325b86546d64233254790329519845990612eb346859a34b603f41d674f11959bbe66065599a61e1b69f2ed226f0ea2552610e6f3bc49a444a60f0f5d8932524a61e8121e40adc8f16e2ee32ef519f5ceb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block369 : Impossible (0x200100801000000000000000000000000, 0x4445d26d3fac40000000000000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block370 : Impossible (0x1400100801600000000000000000000000, 0x25d2693fa800000000000000000000000) :=
  checkBlock 9 9 19 0xa1bbc29d121272f20c49506ef39d3b0b0ef95bfc232ff9582849d8cb9e369188713a9309d47942579ecb10286567b6dbbc126770e6309ed4241ade2615f1b9e93729c13a8b28636e71b6275ce7fadc9b07b1024ec4d6e7f9ce13ab72bdb6ef8f8308b373a549d23c599269725e4651fa9840abc89a3e9d2dcc2830ef4188308c97d0644936811268f58819ccadd25d5a24c77a3e97a0ce74ed8c36e7a47c32abd025891f4ac6c4d8579952a24c8fa2cef23d421ce9d2c48905d4e8614486128a84f613695018cc32b4a91e5986e99c9544a5d024904987b50b6d2ba3820cc335979ce12a831ec898e76da56815782de7a8309798502374f7137796e174505ba54970f649a84c21b6690db509ed1225d621434373889841a3d4259b6dde1671b4ac937f8102a72b49ba8636e79e82de7f45142ef39c285b71b11d24e566dbfe3e14251286ef1ce1ed425bc7c779b623e9573814cbf1d4ba040efa196e9525c0ef6ed152a4bab449a84c2107310f62bbbd1da585bcae4f37083050cf5b677a56510a16da4e8e9ba4e8f08347873a0d5e0dda3a8aa12bdb71b859fc6e8934bd6e14ee78d8153419ed3a47bbcb76d80deb7439b7451b71b4dc9e8e77793648c3bc6f3d8eea139d6e9d8f81edde49d0c77d1498a3e4953d8d9232cc934e81ecb78fd0cb377d2c48cc6589b61073910f2312e50b6cd246c225069d1439cc8c23d425793adb0972853a933d8650569967add0935794e15c874d89b458aa4ea0c46e9614e8b9c82fa54b39584990e31d0d122366310f43145369740d4e170f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block371 : Impossible (0x1000180801600000000000000000000000, 0x65d2693fa800000000000000000000000) :=
  checkBlock 9 8 16 0x4cc9982be6b3348e323fa5c0ff239a96e95057c64a9a0821cff438e88309550832a550e7f08b41abe6b1b23a05f3a90243a0d525ba7423a9aa24509964623a954942a4ca50cd6162671d0955bc953b0108cc9537408734e82866edd0895b824a9d378dc814192f2f8f820d431f0838f9452ce4a9d6da1e11fa2818d2e53d165edd018d5a9729c25db6a199cd636112a125c15e652b52a233331fd2e112a71fd431b28a12a4ba042868a738f897284a78db74070cf566dd106599951946d0207b32acc20632834e92a50c9616ef24a2931b14325858233212754f4713a22552508fedb16e14f19526360a1459964a8ec2ce627416f25a793544a9cad11b4966a4e994568709dead4b93a21ead2c4b74a811263a795b2f14d4f2d095809078d83f9d5352563a1166392a866625a41d425696e950859952a87085ab4a11d9019f841cfea13850b31a5c808892855247dc2496368c8952256ea791889080a4a9729e5e50ccc1032599b85193bc08999cd5194bb6c4966687c2d66ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block372 : Impossible (0x1000104801600000000000000000000000, 0x65d2e93fa800000000000000000000000) :=
  checkBlock 8 9 17 0x8dd1453936b710d5b95223a7f2468f11d08949a048fa2aa60e0b68108130a5489aa40734a98489a288947a85dedb054b6c939e847d352a046666895394207f40a5c8f26ca942d944de3e9510221552099a366359a052e041aa4ca3ea04b74d9432504bc6cba095569425d3d830a5495912a12a5b6030954fa735b83188cb85663ea5c9b0e1070cf50644a26db548599fd364b994598ad1953647a14224962cc9b2b4c29540d15df0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block373 : Impossible (0x1000100801600100000000000000000000, 0x65d2ed3fa800000000000000000000000) :=
  checkBlock 8 8 16 0x5bc942dd279bcd413b0f5b91b07f4cceb199abbc13532c2e4610b8dc961e27f3543c3481a66a8e9fcea8f0755b8a92de3a9d838398379cd1e1f51335113a289512a41a748f97cb50f77b6c47dde0ef8cb6c0db2fa4c97a28ff1f097a4ca7549df333a895add2a34880ccd1b0449166f3292a24661031cce466dc04fa2cc93247333acbc04dcbe029bcb64211e26c7f32c06466903ec06921b6758ca6f0b9a89507f22cde65054cad1926a027d26a5487f8c9d442d16478fe2168b23cb71fe5607f77a424bccc22e661fd670f48d36699282470742cb73fa5411516083984ab353f9a424caa2dd2a24a9b1fc8b1072a92a931a4c24d44d6470724a9b809f48923618d2e2dd1e13356a0ea9464b74982254e7d10754a328596e932d84991e5125a46507288ad3492c2b52e4aa0e613f9d63aff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block374 : Impossible (0x1000100801600000000000000000000000, 0x65d2ed3fa800100000000000000000000) :=
  checkBlock 9 9 15 0x28aa9089adcdb7081d5028f0af40a6cb110a15d521f4854d819c752ba053b2585bbc23a3bd2ab111d45846e5f3d47aa40caa9839de9d6d813681152db3281b68f5495e4d9c2812de332585c3c8984d4ca2551e4ec8c2866306357966653851987899cbe6aef8590b08f9684ce1f2585bbc10f42bbcca0cb0b4a887a148ea561a21e8cc7497bbd02b30869fe0e1258da1b01919de19459a147525e25eb323e661ec479d48185bbe32233073be1eb111377a0e8590b202ef3861e9d6d8850893acd4958214b69d4dc9425492105073a9444cd019a837ac4b39299442a4a4e9623282c4cb2580858c35c223c3a8a7acc9d1f4cb2585c3c0b383cd68e1252bf0f4d53701386462c495acdb612a751073aab4a70ea166b1839fc8b125328599358094e69428214c72f166b14aa6c2164a2ce5eef1665693a23e75494859792505342966ad26c8958b86672d125959b626e92acd6221b238f8b30934e90258c9449824cea8ba28fe8791f1d85c65fe97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block375 : Impossible (0x1100100801420000000000000000000000, 0x25d2693faa00000000000000000000000) :=
  checkBlock 8 8 14 0x57b9e6b1302153ee7284b59e89395f3544c2c2469b36e1648e3a42c42b6c85c75bb1b09ec3d1a255ba113135a891a5c07f28cd51a42ad5e64949189b879ba8521e48c4bc3d366ea55b70d073a0e6eb6d234b93513685a6ea1216b50ee4db744766e8b04498d361cf35494dd8584d9cc2263a92b9c4ab75b6979984fd2e4fe4a5a9bb238d91b2dd0b1421bd2a2256a42a6e1eff044b9e3a42d1d39c48dce7f9dc4a8695091a9b92891a17254356a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block376 : Impossible (0x3000100801420000000000000000000000, 0x35d2693faa00000000000000000000000) :=
  checkBlock 9 9 18 0xa793f4504eb6cfeb54bc4691703da2d133536ce6089539266d1fd02af12f0f62756e9f398a70ce8957844adc22e8d3d96e9d374fe1133522e919b69d5ac9c16b3539816273a9c8d3e4584ba049528e15d0289579b64f44dc4f5424bb6e9edd3fc6c22492b6e3612a89112a71360f637499ce116e75388d58a1406757a24a72c6a66da5d0205ab6cb7a59ec931265ba2c7f07f3d9b65bc9c19db69724e92b9d3b0f09d4fa5e13e27c813fcdc12e7f2d60a9d9384d65e9703aa7e6a829fe36106539173510a12aa77389708936a9c931fe0a8157bcc4de4a26edd40a6a375b6040b9c9f92a3249089cd4e64ead48c83fa1c0449631929d4e6ae7375020ce97d149d6dccd2e22492844ad4a79a8896d9cc4151220c466ae9753a055e073b6e4a9d07f10a3ac65ba13a670afa99842bea685030b9c8736ccea1a5e4a818788d0fe448ea9729c1191c9129731ad4a10955787f46812f9995f358c98d2e26c3fa5ca76ea0414289a085aa5d2f8c89d25c4e92f0f464a1928494ea97285badb8dbbc4ae4a16e9391842b74b526e4dd6ee745895c948e897d3e4a50c8c8ea4a91b9c3593626f531272b8eb752e1256da5c0da8d4f90e5a9393f80fe611d68735143a78634dc952f23095262929fc4664a754ba46dd8d88ca568d2844e52b269ce8b10e4ccca1164b18ca4cbe568ca5c9b13a3a9493f89c9fd427386122426e4a692547f15a754bc7449826d94fe18ce742846502a712b4691b309fc29cfe5356a754bb761eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block377 : Impossible (0x1000100801420000000000000000000000, 0x235d2693faa00000000000000000000000) :=
  checkBlock 9 7 15 0x434952d491b8445b9c25dce29696a5c8792d3fc5db65bbbc2161e0459867242c3c7392848cff3922c918349fe5a735092343c91836e7e7f969cd6a22dce1fc069a1cfe4a9b39c1372d6dbbc36e5ae14bbfc16aef8b82d62eaf29727025caa638c8459b47f8290512f355ac6de61fe6b0495dedd48dff1b22e66a7016dff1b8291b21a255258da341be562268d20d258dc14fe73870c947f8ff9aa4a2268dcd43a912e1a292473886b8496cbde63cc6dc6dfe5b12313a8da1adb83896a0a6dcfde63cc496331b7f9fd2e22f0f097bbdc282c6ce71ce87887a5c931fd061ce9d04bcdf1b8ca1e9777b6c20c29e4f053f84661a651c26d9027511949cbe539de851064982fc750253c152ef39e84ebbd0f0937f88739837c5c9313adb043c6e46ff3fa3436e1ee710d7092f2329ab9dde27e9b08d92b8495c3c11adb92b9c23686096954d9c208d70994194fe4da55b72d7fa5e66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block378 : Impossible (0x1000102801400000000000000000000000, 0x25d2693faa20000000000000000000000) :=
  checkBlock 9 8 16 0x3fc318897f86ea249347c2c49824e5b257fc0447cca266ef1a64a47c1ce3eef4960a9d1260479fdba810938783f92f3307f49c3dbaff85832a5c7fb74a180842cb46524a32a5c19525a2a853aa91fe21aef4fc31843e32dd7fc2d12133299e60de834ccf345847e0b273981ed070b3cd2f6b046bfc77bcd2e0e693c15238fcfd3ab503fe4a2470d3cc734964e7f5a91a0ff4aa4c809de47d3a8308fa7506319feb51de1953a85886bbd6a7f9fe1e1028d26a5522443d024650f858ef0739688387c953a65079a760e7f8869fe4602e8ca373be1b013fc31c2e1e9503bcc68d2261a7f81252a5d1ec8d24a694ead52eb1082a0cef4d9521368110587a3e1643c92aa4a180889c1424a8d919ce5a839d2a6f10539a8442e0a79ad64e7f0399bdce46844e0b1f4cd6a8b08d4589b406461171f406270f4eadc8989b8288149846e4a9526c39d1e8da240c31346d2a0851cd1e8d498952d423d1a9306d5150247c4d13058592521b0f4d411f2585a5c216634a82333331cd61ab5044a5444a5e3609731ccc46c4d1ee7016d2b2d4b9130ef4a9334dc356af358810b8ea1666e712d89b74255bb1b22612546cbe1e11799a6cb76ec3602af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block379 : Impossible (0x1102100801400000000000000000000000, 0x25d26b3faa20000000000000000000000) :=
  checkBlock 7 8 14 0x1fe369f2dc4fd4b7f93a8d89b13e4dcd4858689a92a9f04ac865e9aa270d0a74dbfc9d96a5c9f8957f93a1169596a6e22c970859567a32921449cc27f234d92145bfe6aa104847f9aa2c4f66a4a9ce4e22d6e42d4e2253ae708ba4f3d2553e5389fa6dfe04bc8d36ff2765a4dc4cd365bc8c1ad1644d5e44c8922c9b4bcd61ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block380 : Impossible (0x1002100801400000000000000000000000, 0x35d26b3faa20000000000000000000000) :=
  checkBlock 9 9 17 0x6f1fca10a196bbc950953f85aa5516b705ac5d5e09b82a764e0ea8304b9d66aa10509b53b0520a7787f2bc22e6e7307350a5cc6b512f08c9ccda5a8399ecff372bc142734f92e1168557c866a77b9e36236459d477a141198d9d50612d4a98d3612aaf0c6ff45a5c117358da84116892750622c45a5d271cc3e92125d129b31ad41199a9d63615e852d42373d90cd4b745b9e66a71054a8fe07f86c6d4e4994b0a986c6cff1fc538b507f9192b8292796a54929b4b812b8cc4e8a1192d94637050858c92b45c7d4b56b0d57824ce69f26c0fe834d93f1b04ec9d1b418854992726f1b5391914e40c144e9de2e91ab54da5c8c89742895a365b829ce29c891172da0c14e49a38ba3ea6d6aaf9e88da0c22e832da36af018c3bcb4a724a54ef4b90604192eaf3bc7fa39ff0d5aa6e66b10754f81b4e69f0a94fc6cc68988103f9953e20666971120be20d168940abc12e41a2e6e2bc1f5129b778289529f2bc20caa1d52ea731c6e3212e752544b95e892262dc3a81fd425139a7e4f370fe232895781a4ea50a0c9b4f809f3acf64f414649731c6d6a2840818ca5c225060fe834bc6ddea704f4e64595a752264e25c34a0c1a4ca8b0751065aa9d0a50842cf423506539d632738da7c8c84580cd524aa0d13534084494e7b14e0a9aba24a741a2e36af7391b02de2e9acccfe4f94557c640eb19a2829c892867a56a7c41abe361fc2b50aaf40827d17272bd6ee78e8778779fc4ead5071947424cb59b89f16e24d3f2b4ec9c0a139d4f3d2266b1b0ca257134a95a1ec934488b0835391a6d053d1e3289832c65134b845a9c9573d150208b41cd44d54e58913198dabe0b0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block381 : Impossible (0x1000100801400000000000000000000000, 0x25f26b3faa20000000000000000000000) :=
  checkBlock 9 11 19 0x12e11227d1e4ec8d1a0539d67a8f2249d50829d0a8f255ba16ea124a2a44954e8b5bb7411e558e867125a9a2dba11ea923aa114e12b369134554b756f0f012f909d61e6310f3a90a8b53a5dfe5784ea7c0da8f2b53e1b542538509b481275164b82b4a139a7cff27018dba8b19c83a98272858b99d1e2849bc5d6f0f08ca151e22c2684d44906812b4854b8610da892541848544d5a4a84a98512811124292b39a3d1aaf828af1194b892ac5066e8418972bd635382a042c4a28b9ba12e87a1c0fab12244bad4a19aa0cdd77891c96031b05bbbc20ddf0f48e4a287253be0a9d025d3b0f07f4b9398da67231ce4a16a896ebfc0b741abca9c3c3fb74971535782c52e7b24c24e574587c15020735395e811533bd2e21e610a992ccaaf419011fe467b0838ca0a24b0191a7e3604692e812ddde91c9424e3e3f9178d89320e1e77c153a37058ad55e09729ea70f049d4eae1175387abc2c44cd62af8c9ba4cc2c656970975894f4587bbd0229c43a5c2c6469f14540892d1d62af08b41845a0e32162734f8a74954357cd421f259190f6ec044bd2e2d425e6ab1226322c61e29dbaef8d81ba81539129714e29c5391d44a5e4614e1128b4ba4745495bb1b0a14992e06750a4ca78e8b5089428a72268aa91254090a976ec3dfe6311a01f56ab1276372312611a4b99c934e8a925d630f24621e8d2d56240839a3526274b18dc164a24b1b26aa10f631a5c16297a9c3c234d64e9623fc99a4f239aad6022369712f0f09f2de963fd2e730af4692e1628187842abc7f1ccb743c973fd6b337783fd033348c82a4c43d0b010b79991724e0a10aa92dc4cddeb58c887a1602896ea3d370b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block382 : Impossible (0x1000100801050000000000000000000000, 0x25d2693fac00000000000000000000000) :=
  checkBlock 8 7 17 0x8dbbc9511b4a91511b46a3ddeaf08dc355e16f0d4d810d4ba6cb72d0892da168391b025ce28da0c3495a2ab74dabce74a91b24e9525a8696e8326ce723620d6eaf4fbcc13b0546c1dd1e03fa3c0933d47a362a3b8db358db9cff236455cef37787fa3c1ad1b399b448e0a1c32d11b77b9d1e79a753ea31c225427c9b3692b2d798369d47381fdce8d8aa8c0e7489467d319c20fa4ad2de6af8d825ceb0b1178fa4616e9573c548b88326c5ba55e72d4e8a326c1c32525536070c95366d51cb5fe28c8dc5d1513e5193621e9b2762eef1e6850634d852e8ea34cd6e0a383d1d339acb443d6e273175193e13351c5e9b1f23689816e774a9366308a9f51a44a8d138b88ccbc448734a92e1de899e93612a4d12a4d98e674179abe1adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block383 : Impossible (0x1000100801014000000000000000000000, 0x25d2693fac40000000000000000000000) :=
  checkBlock 8 7 14 0x9a9cd269f45cef21eb31debb21e20a799cd2a8690f7783be0a79a054611548c8c3ce2a850f321eff3fa4d05039a560a3ce1a257337fcb5668d10a8980ef2d79a6c86aed2a1ff0d3cc8fc15de4144565a21526f3096cd4eaa34f886a2b230378bb43c75fe0eb2379a1443dfe1e68586a4d0513f09acacbb43ccdfe89a0e3fc9d2330d79cb5669722e1e7171e623418d1a8c93f358dbbd4612a46d2e46d47335d90b03bd7719a2a041d52a40a756612e9f0194db354f826e53cf503178d9dea33cc4baec27cd61dea37997624f0f25e167face0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block384 : Impossible (0x1000100801010000000000000000000000, 0x25d2693fac44000000000000000000000) :=
  checkBlock 9 9 16 0x23a112b726e0259b6c8d8935987724d6e2cc5b863202b723c933388badcfe136ef57b6e1e8d0e15997610b0715e15f4d80c3c87923839ff2d6d812536770932d1fc4da9de6970464899babc57a6e160b716f1f9bc4d460898fa8c16ea325c9b40bccff7784b946e70b71dee751927371e6ff46d6609a99506b326c1ff2b4b9cebb04d9671b11b79abe8e2cc08937a4cf345d5e7309b9ac6e166d0ff2d8ff5d823e4e933788da6e95a3eaf8b8ff1fe9359c743f840a255e236af79849c2c8bc6cff4d84566f2d0e64bb9d668d4ac14205de3cc3cd021def338566166f354c651a10796cbd2342c2564d8ef8ca0495ab8652669596bcd2e246bb0f38da1717049d3e832dde60e18d840cf6168328d76ef24679923146f33584cdde9785841c2d235dacc051bbccb4d4f5073a89ea8e2edb738b30b328cbef32ec51976404ef6dc3c47c9351849bcc1c30f3bb6d3601fdb70f42a2b170b751bcc1e7152fb85668d0957f84ce5a49acd1309587a5adb7082ccbe8516613695216822326570cb5e69786810b5d9852e49a5421f0b4982063f1351c5c13e205768326e3e20c40aedceef05dc7656079c9cca8d051bce8e879b44ace224e4e24d365ba565a46444d46f32ec1768392a4f0b73ace0a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block385 : Impossible (0x1000110801200000000000000000000000, 0x25d2693fac10000000000000000000000) :=
  checkBlock 6 8 12 0xf649bfe1a9739c1ceef5b83bc42e7a836dc7c77b9d03050899ff2d8287b0ff9ac1526ad09d49827a16d0f44a063e9d28caf6d87524a0de3ba0d3b1f21428cea4555223e5b0db40c14e74eadddedd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block386 : Impossible (0x1000110801000000000000000000000000, 0x25d2693fae10000000000000000000000) :=
  checkBlock 9 9 17 0xe701ddb69b07136acd1a09b1ce8b77bcc0ee8b77b6d6e4852eb514659842a1c934b80977facccb554696f0d03fd4677a48aab9c8546812aa32cdb691bfd2601a4b72b7facc16a8b8bb6d6edd05bc362613ae708b4bc343fd6e1ce9d3fdde5993eb579a9c2bc43d3a1268d46d5f0524e10545a7c3a89196d2a21f4582a756e49846e0a8957b74235de43e0a07182a0d3e12add4141de9b459cd275bad5b71f10512a82a7c548890834e91b3d1394ec1e2e09d9ec5ddee7049ade0a04ecb60aef73c4d235185bcdc27d6b0721a3755eef04bd025bbbe26e75984ecb407f46a563649abd1f09d5a9671304ec7d6a046a7e3aa92dca34bdbb0713e25486a36dd8b851cac2355e8f8289509f8f846cf55edd448a90b74aad416a974f8975996e16f2d8bb742556a59947054ebbdb62342361a959b608d20e1a938c821aa38c9528d0db4684fc4d0d54a6653a5e5a25e4be0eb308d519664bd3383a371711711740acca94694e45d3e5bbbdce9d27a27c2551aaf48c9eb9e361074ab9d3ab579c5457899c5dce1df19059ccd1b77b9e2a92846a14e727a3e86d2551aef11a04ea35664fbbdce12a8d57c556a019d26a987a6c2572549acc08592aa53659b6c14e4ea049f13f151333fc953607f9d64a8ca429773a3eef6e88510f8fbbc9f45c878634fabc2353e26e8d05d30a4e26e4797c8b43d1a95579ba13753c3c21e819b843d1a815688ea048f2b52aaf8ba4c27b277384ae4a9f040b9d3ead2d44966e1bd1222d268d57acc041c9d3f1f5a8448b34f9269524a2cd12478448929b49547d4d268d57b6e0b0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block387 : Impossible (0x1400102801200000000000000000000000, 0x25d2793fac10000000000000000000000) :=
  checkBlock 8 8 14 0x102af2dc2dd42142932dcee32cb48902de8aa185851b9c73adcee23e8339d131d1ce07b87887a24b973a0423a8146e3e2244f5125ca05ce7551859a155e50847a4cb716e2574577a360e73146dce498e759a052add0a99de1e08151c7c9ec3dce05b49a3c16d0209140a0ca12e4de0b92548324d149143c7c8f84ab9c73a05065987b14cb323d270f8586f0893ba0ca193d92a2a0e677116898fb9dde040a55bb1f08151b9c44c952ea856e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block388 : Impossible (0x3400102801000000000000000000000000, 0x25d2793fae10000000000000000000000) :=
  checkBlock 8 9 17 0xa68d2741ee3e50a2c107134989d739427f0830fee72851a07f9eb9c954ec6c468e7095469cf1b1354691612b1f284feb901ce3e595c92a9d4fad412b6ea04978781b4b537d3c6e84e52522d3d354693e7f24a959730f49c4aa5d4213ab50b513a9f39c9c1ba4ea04cf0f73acc0469fd3a7347d4223e894f426a9f4692a4eae5ce12ae726c419664aa861eb701bd26732e4b7204ba0de7f1269b0499664d40a263a142175728da7d6a22a950a1929254aa2ab30654093e508654aae48f05a99ce646c7359a242264a9851221ea592b5344d1e27b3512b8aa04955ca4d1aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block389 : Impossible (0x1400102801000000000000000000000000, 0x225d2793fae10000000000000000000000) :=
  checkBlock 9 9 15 0x2356a9b27c398b52628d37626af16e408ff02ddce2dd0cc2816e87fa3639d744f63605fa5cadfe610738dad51a1848d8e77fa3424ee740b753ea31ce938e7464736e88912a44bfd1a09b87a055e0519dcfe9502462e4d44d5e8d5ca4c10f3b9b51a25411a7509524cea7f938499d516b94f8ff10208922cfd1ae70693f8e74f9734b12a10e87a24a14689fc5d0f4d984730891128dae90221c8d0ee43a2420eae9f308ff0fc41a7c1d4ce172752850f3f0b626d1a39d3f4b39bbc12b41a99720dda9a044949a9f2e5de8d88123483092a04ee44d4c24a833b91246c6cb91021952a1074344883195729f73c9d4644c12d73d862727019cc27b91c3c4a830a55425a81cd12dd4091aa35ba744292a16e4755e952cd0211aa3046cfe2695abd1e4f420c9573a8cb312b4a9ba0be6eacc45dba0b6513b85b17e569546abe3604aa362644e3e9f0774aa8c5a831bbc2d4b627c954596f130914092ab3469baaf5c91f08eabd2a811462268d57a3c0dd9ea3ee75196628681059a54fe2556a50d1f39cbe8d57c6d1247d132268f00a68b79a353e13d9a893cad028d2555e51ae5263bc4681d506592553e73ad41a67e778378b27f2d495226e793a36b308f9dd068d9724984acb5e60dd8d86ec6e3f277381a56a9f2342ce4ee70813d8894693e4f52d73822cf68139e8a5cc7ddea30b54a81df3fa1a2c27dba46a8e3e23f4b73add3b15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block390 : Impossible (0x1000102801000000000000000000000000, 0x65d2793fac10000000000000000000000) :=
  checkBlock 8 9 15 0x4381078ba8c9b5aa242cd0a16e44d0f1f3cd6a9d868b315e3fd0d4a93b1f0a124d2b0b6e9011015c9dcaf24c1a56628cfa41d2a3bc27f4b799ceaf44828cfa4a89727cee2cd0a0fa6944d5e7f868289dc12b4d28abcb35c839d3e57a3244c6c73bfe16b59aa34878975da0241c42bcc176754284ad524abce5a9711f4d96f0f16e29ab791a2e22e8daa60ee72853a0ea43adc931122e4ea4aa8c08540aa41d53eb9a192621c1fe368d04fae6865b9d5471511543873c6c4b4fab92dcea22a2e50a8754942bb08921c4b495a59d5460854daa44292b08792e934091b333f8284fe1852e73ccd0f3aace16ff0af26c9f428a304bcb546ff1ff0b142b73a95200e6b3429b66755434a90a9978972a6669510e8b8a32be371546c05bb1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block391 : Impossible (0x1000100801080000000000000000000000, 0x25d27b3fac10000000000000000000000) :=
  checkBlock 8 9 15 0xf342d6a01cd3b3359bfdba049a8e2af304f92b579fc4551657c05e626e16b59aa347984ac12aa359952a109691b0745b9de65da17154e82a602ff09590aec45e660a987acdfe5dc2dbb1d08d4e9723986e9cc11a893da74b97785c9ec4481cd1aaf2d6569f1ba39d3a46bbe2a0b9276261dea373c556611d4a9ce0254b6af95a3572284e705aa7e26146a12d52b2b0a39594273bbd3b15799130758ebfc9d0af89b7409d51a55421129d12aa12bdba06ea068a951429d89bbd760da9309e9cde65cb9c044a273749a34b573abc1228d73acc1134f9668d4997624c9ba7cb309d59c3c3faed42038a4d728d0b97988acdcb949a555f2b13a21eb327d428f84d84a9128108940a3c8aae51a9357c5c39d662549d04ed0d4ee72857609b4696a8957bbe1705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block392 : Impossible (0x1000100801000000000000000000000000, 0x25d27b3fac90000000000000000000000) :=
  checkBlock 9 8 19 0x2032d24d1a077c6424e470d4b4b946c555a091d24ea4655e1a61a5cc5483936166754295f015acd449846e7f1501fe5a46acca98aa5d194e88cc2c1728d286471556c74215de2863620415ead11ab949c0875aa0e7b1babcd40fe49a555e12aaf8d812a7f9391b2d0ad4b91a934e83889a8735792f5746a4d732b044c41c9cbb2d2053a5c8959fd5eef8a82d5162b66a2b5de26e4dc11a733792eb995c9d2757049cad353982d66b275c81d56a56cf5378da841168995a6a12b2b09ecad1a08146cad5ab949abe170507554851c5c0a17faecea15e8179887a66ff1e68159828d3a5cbce2ead1fe21647c06428bb763a11340ab412759a625cc3c4084796d5aaf85c5e0a1468708dabe8af3054bce5a42d1b0a18a88b849cfe2255e810eab99ad04a185bcd5a093c2e02b36ec749a824a9d40bbc51857a8d5a8d8af13a4195ea377c56260feb5093bbd3a2b6371579889029cbaa19ead449cfe1fd5e26f1b20516ad232ef0b905f40abc8b5683fae42e55aaf23e2e4ba4c4e856bbd2e22444ab4b557ace17054f8123372e42b627272f93d87839a252a45c1407357a043aae48f8282e55f058ba7c40426b0b8dab4b98e96a02e52645903271071b85cd60a0a5a173545c548924c45ad427b1b2e6170557bcc8a8a9bbca5835a3ddf1582841c54b5415e6099a25de4a93e27c8ba5489bbc27d0e10f172a5e622e8112c8727dde7f5680fea983ab63a4e8103373f844a0d3f3582c551f8da8c0a344c4c8388112d77bce0a9d8a82bd468912535ae4ff08b548ff6ec760208b25cea44ad439856c3dfe5c93b1d172274194da8b25c79a7e4e778b50ad48a4cb957821572af09d92bbe1f0585acd1ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block393 : Impossible (0x8400902801000000000000000000000000, 0x125d2693fa800000000000000000000000) :=
  checkBlock 8 9 14 0x15a2857696acc15a52aee260e74eca51515b1f51a2c4a56e4b859af4dd3f8af28c2cd7b2903fc8d36579468f12a2727f26d1a52c360220c91a9486add130e79489b8fa4ea3029a7a6f3484a4febd4b536b34e82750652d4c2563f1302f4f69d5994652cf42854689cad7725015e8d3fcad4659a464ec9dacca30b32de764f57b23809372622be6eb385c5c136bd234ce10b599467f5c923226b70e743834cc51a5288d93a8c294d25b852a8cb37391b15041af54a19d665bc2d3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block394 : Impossible (0xc000902801000000000000000000000000, 0x165d2693fa800000000000000000000000) :=
  checkBlock 9 8 16 0x2dc275365bc7c8984db7666b1099a75ba52906bb092c7c04dcce2a7d3bc04b508fad48d25cee9d5281fd371f051a34972de669d7089b09724ab33fc040349bd1a4daccb7998b711ab35aa757a1338ad344ccb58a846ad4a54b98c4bb8456a143b8349bd66479335bcec2d4ce267155b89151c7c20cde12f41494f625d1e4cc19e66494d26f59af56323056abe2a03ea54eea32bc5cab57625c1f62add4e9150af8a8b75db74ad16e4cd2a8aa75c20fa45aed152828304ea6cfa2ed5e975281667f4bc042cd2e9d04e9ed2e5687d4a94abb5e892b740dd4da5666e112e2ce4a8a9251364bccdc2489bc9284eaeca7a5489c55ba7d58ca44d9275793370a524a5120694d95e42a945988d4d94abd80810a5346a94b5266b716a46a8cb30832d5362d566bd4e9331067f2d40fa52a6d6aa32dc56a14418a52d418e662d4fe774d848a15673b08f1396e9fcb54daf404152a3d1b046a6e2a5352add12a48936b53184509b46912b551abd6317 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block395 : Impossible (0x8000902801000000000000000000000000, 0x565d2693fa800000000000000000000000) :=
  checkBlock 8 9 16 0x12eb10b157c6c8d0a54da724b9669d0429fc8f318152832d9d56e284b520c3f8814b91e4696ab11425a92e12ea54a64625c40a952941a753619473c6414cfe47ccd761a4870b12ec7fa78438ea972c49b2868a650194ce9726cc28103f99672285369d59af4495c227441ac5290b799aec8b84bac53a5aacdce079569620633f99c8f52ccd5f1509773925454955b822a892b53a25c9d59b9d0209b92a328aa15c246892adc41899a5c4ea0d7645c37a5d66e758826e6745136b545c04f4a68147aed520b533acc7d4b8408ca2b90f450974092347ac537255eb740833ba34e728e2e494919234e89d7395f175285bc8c3e89594ccc0974dccd3a276361671b8b88d9f4a10af4692e2ed0659cf4234974ea6e164e44c6461369d9c9944cd762167f4d966a194c957b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block396 : Impossible (0x8080102801000000000000000000000000, 0x125da693fa800000000000000000000000) :=
  checkBlock 9 9 17 0x5496a52cae4a097c357ab52042f52ea524a6e8a13f916534e84356a3e8c26703faf56a975883eac49492ea507f50885255ba13aa518d2ebd80ccc17b019289dc062e0a6a511e2030d5295a8d08a234c24a8615490a56b766609558984a9030ac5ba528589851f333fa4c5284dc3481469c211ae1474c21527509b6eb849c8c25a92f0d475622942956a50a6c5ab84375c2464e108e9d505a7a4a0ea4ad95c2dd308409f486ab4a54ba4c12d3a9f5256e92e1370d022677196ea4a7739d6ab19487710d5293a1318ba4a5346c14dd11a12e7f529629b2a602a30a98e87706f4da5c7f5e806f99af52e51a6c0929edba5e984fe24b194ba4e52051a6e72dd026cc3253fa32970bd4d9520972a5bb258d8468fe6151ccd624a425c89468954daf4414bd468b1262bd415372509dce449636bda895317808468a7c6d7a54c94236a99295199b748e88dc7494ac426e5e8daf49d9282c6af4123a1ce6526e4add3784688d9fc875ec956a9785acc54cfa012e7b23cfb37499670b8e812ea594d4404b9f526a594b861a02966f5356c2c232a5a88930973ea94ad70c3470c16822a417a8f9b851cdc23cf250a245e875508de73ab5531d0a3528b15e84a4faa514a225629770c36663841f50e0fa8749822d267d4b91973942a504ba8442d424e94e6614c8f49829c2d660b33fa549d2849323c5889798616979584ba4c23ca1a8c4c25d1b37ace32bd4164abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block397 : Impossible (0x8100102801000000000000000000000000, 0x12dda693fa800000000000000000000000) :=
  checkBlock 9 8 18 0x2dc5d88d3b936146b73e826e9b2f92848a0c1569a8d8b9150d2970914ba543ea3411a6b4aade1a25c579294ba2a9b2ec4c52aa2aa4479159789d4364643652b712973c2c1772d919265184aaec5bc552942ca9999f43a8275368682a9dd6f3909b98aa52a26e8f2629d4362b176eac44e8b92765e1728d051aa4ca23cb946d34fa1524dcbe4a2628f16eb913b4d8a6d24a9469ce9d8b85dadc9b0469ad6e4da2c4dc940f333026cd7152ecf22752e773ec8c23446ade764cd5e4cc99a771549c5c234fa08ba0e2a7d5bac43c822e72795b92f2986a942e4954984a8f613aa126d1a73d4486add4642cb74349b0598b34dd44d2172599a6165ba744d90b11e4ea6caf39cda15f3986847d375339d16a502754a9b2cc53d4659cdc2973d5189d59c6cda28c5b9dc9b4a92d2a73986a364a46c52c34285469d02474b9ecece72982465334cee1a4a90d11b4e9427f28d6611b435667f137a5a4d5e8d13d47846c8e1a9b04aae55e09357cdd670b1395095eb78bc1412e8f46c58c34a59190b498143292b8a14ea4d1612f291293ea5485057a151e9ba524dd1b4a52d1f52add294a6846a144d96626cfa9712a52d36460254de97aa94a9b94c36662769b2dc4cd5e215665ba3424c9557a1607d86a54854d821a7f4ace4a95bb7403fa7672b38d853e1691ce663058b90b042a3d1a4ba4c0fa972861654aec4a662b70970a18ba0b1b349ce0feb3469055b9dc2ecb75090a10b5d9b54a06f34accb74e823e1654cdd290469dd669d4b852c8d0504b93a6959a3491aa420ca15d9670b8dcf44f42961699a5d3a588859539cc142c4ca0ca614e53a3ea5e524e4528a54e9629786a6e4abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block398 : Impossible (0x8400102801040000000000000000000000, 0x13dda693fa800000000000000000000000) :=
  checkBlock 7 9 12 0x46c3419d365788d15a1a61a675195c0af46ae4ff150ad0339fd06bd4d95e12eb38d8af5cc2c9488d2943f92ebd92842c3392e7b94af52a0fe7712e338573f89299d1785a3ebd4184a9dc4a85ea84953f9ec39e520772e9ee2b1326d6e42c1ed3624e7b2a244c7b939a4fe044d2cf63f99c33a5e16bd5989b21aa514ab7086a251a26c2249a73a344694ab7a58349ce8d06d434cea593c7c39cb24ac55469d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block399 : Impossible (0x8400102801000000000000000000000000, 0x13dda693fa840000000000000000000000) :=
  checkBlock 9 9 18 0x10f0b4eaec2b49513611256a163f0d0854aae55e056c2cb29d4341069d93af4e15da4c4ed7226c41ea62e697272dd3a127294ac2250249abc205124ea56e785840c2c3d83da4e169d05093b273da36bd5dacc1ba810b77394228443b74952e4ad8fa7546056c9e5253252388ad5ca167b14215f4b939ce6e857a34434aea9c9e3ea3498939fc295069b25c4a87952ca1938de4ba4cb71135e9465681a49a4a9729395aa344d3a1021ed7327056c351a11b5393a8c8549c7c05ea754a5ba6d0649c2c46c775297a06f56b84284be28572534985ea8494a94498855690d52b844a54a4eade26bba0a2c254a53769606157a54284dabd295364b89eae446829d4e4ea3086c9c8557a6e3e28c167391fc1fe4659d457a49a6c5e9ceb708d26d4621b235b852a6c0b9a09dea6a39390b1f4e895c8c2548f1394a9732b49abc9708f57824ca6a54e8a12bc9324620d3a28526bd94a6c4e85ec6cb93f85792765085a5a565cb9c9b37ace160a54e8275ce93a590d898529fe3751095899c31f047a84ea4084191d2cd2640c2c51add3a2a65313a42d72935282ce367f126599430b2dd7b3d05cda44ece6160e7599425cc2e4e899c32b5dc9491814a7f46a54e1958951021268d5194ae12ccb79b82de5a9b16e16e4326c4da4cce23a6725a7b25ab73facc4c5069b8959692624f5b73a8d3a2744aacc3863a2565aa30955191a931664ac4ab8526af5c81727f50adc3f88d0c22366e8f042a051a0c28f4aae55e9312a2f452e7a95b9d3a28446d425ea74b93f812737a59ec494ff1b57ace1717 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block400 : Impossible (0x8000102801000000000000000000000000, 0x17dda693fa800000000000000000000000) :=
  checkBlock 9 12 15 0x253232460e75193a2857a46d634525652dd05daf42ecc63754670ac6460799da549794c3409d4dc7c284c6bb91837632bb49824f296ea04176e7234764a5ba4e9d40815b926bb6e93a9509749962464795da95471d00b74093a750a93aa1e3aa38f83a83a902dd39d3a52a8c3fa4cbb94a2c4e8bb42820576589c2854a426d2651849d666f94a544e82cd066f9495346c275371f4282dcde9d04ed4ca9ace4e274bb5b89b70ca52abd09b94841c7d3a13a8358854ae49d1722a53b1f0b751a27295d82f5064ba269d2ed16a58e852ce49713b9c8294d29b4ba7422d4a2756e49846a54a551c7c0e14a9c49d4d834a1495598205069b14aa3214fab101e49791a941073b49c644188151adcfabb86d049489b5e85ec340459d64eb725dba5e88324ea325c0fe5525d365baf61b294e84ecec0fe9b419ce2768751967298a821a6b4aca49d0254ee5eca52e17a710fe17a694bc3421b292f4e13ba75069b1c222425e1a6909786a2a0aa8926c7d6e9de5273a8d62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block401 : Impossible (0x8400100801600000000000000000000000, 0x125d26b3fa800000000000000000000000) :=
  checkBlock 8 7 15 0x1534ea6c9bcacef2dc095439262961b3b3f93650c25494a94f3135b8a289b408569131d4984aab4a120c9b52d4e168b12f899230a59cc2cb714aef9e8b328439d6f29162037cf4ca85205663bd3a1de6f3fd426906d50a96561398dbfcb70a5a99664984994b533be730b0a1318fe2849d49836a042552e9d37485438ff5b847966a12c4a511e41a3a9d09394cad0d37c8d372515a08b31a042732529a9448c8fa051b4768647a241eca6102dd31ab61625e7fa1c274de0c66f0d28343c8c4085721d064bc2d3608791a04ff1231024ea0d0e9b02da3c9b2049d91ade7e1ec476472711d91a6c1128391ade1a5044081ed07538fa6213980a0cb394c2ddea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block402 : Impossible (0x8000100801600000000000000000000000, 0x165d26b3fa800000000000000000000000) :=
  checkBlock 9 8 16 0x232142b794a3a0a98ed06367d094cb66659a2c4d93a1528f276260b799d1410b4540a9c25d363e8950fa53a5e8626c8f25ce79993907d4b94e4ec642ba6d0612e539a5660c641a9c4daa4509334b93614c6526d067d5283c9528f0a2a3e320c3534da0d6f2585bbc0ef98a6cca0fa0f669529952e3bc41adc7b14a8dc854214f230fa956e816eef50c946ea5a9512334829616ef92a75cf0121612b011630d4764605550adc8f4988ed4c2532d8dacd0d4593f0fa952145b8974495a08b3c942a926e7f1d032a3c8923a85295524a966568a509b52b843f86f70ac51d4bc36660b38cc6d134cc5989b4ac0418cb385844d4c9b99a271d052cce9e448a9568295c32f09b97c8d134bc354e07f59a544591347926a904794e6623e46599138ca9c236875287f22d2a2dd1946d4ee711e1ce632ccde2467d2cc859667f23d36a11622851b2cc8f958a646c23ca73348c9309643926b312f4a8a55096647cae1611ea72c5c24bcb14751b126475670b8c8429a48106f34a1621681214c643ccc4050e3f8873e94e294de2048531c8c204c619516214aaa044b6367f308b111d40a74deb34da5e4aff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block403 : Impossible (0x8000100801200000000000000000000000, 0x125d26b3fac00000000000000000000000) :=
  checkBlock 9 9 15 0x1270b90c75050a89e66682a020b9549167925d270d057c548fb75de21a9512a21a6f56acdfe4342cd5aef0939be1a25a9d599df2582ac408357a9429ca14191f58b75de14b0d7f815f1324cf28b047d4a4ec4d160ef234ae4a09b91c7d4f0d04354b13458a1cad139284ea240de9d8fc2d4eef82adc4ad5a257076e885bfe3a2744ea2c0a70b92916b382845cac26707948ef82a7448428506ef40652050a0e16ef82b756e3fd0520e22b076eaa46e8205ba970dd80a0a9d37acc10659c2e2a13b258284a8194de9d255062666f46d2f0b6ebbd6245422c45c1e3b2111b3e9197f89dcce2a80aa50509d8a84e9730b82bbd4ae7053d4529126215169786813b2d495171348c458a791858a94a714e9d5bc7e0a20a9d23edd10620a9d2b50a29cad57a9426715495ba56a0a1314960a8ac2d4ae71192260794d9164ecce76772bd4a0af5884d916659dccdba136a529c9d82adddee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block404 : Impossible (0x8000100801420000000000000000000000, 0x125d26b3faa00000000000000000000000) :=
  checkBlock 9 8 17 0x1fcb54e89d539a499c1c2784f2147f4e88ec94e74b88509726a752612e0f65b4ed150d10d91844a162f1b5383f9ece7246ef226b71235a8df2705ac4dce971232791b48d2eb1095a5e4a4bcb712f2b45a4c4a8b70b71ee97234e9028da9e53050b795a3609d91d242369d34cae7224c0be8b1dd1a9d29c14f238d9fc9b428a70878dac44ad264ad628d0692583292a6158a6d2e46c4593604b58a6c8b29d2f3f45e3a4bc4eadcb18684be268dd44496369b2dc04ecae4a698d87f25645a4c8eac51a2371709d8dcad0d4d882a2d2b12b4ea6d6f391199581dcfe09d999fd1b518d899c8d1b10e2373337ac5369794bfc15f5992894842a6cd3238687f25c91824e7b238b8895ac34a7829ce23641c9424a9cd662e4996e1366f0b1498853fc5c3d87b3fad494842cf4f65ba9e470508b8287b4949791b9d3a07f8da5c22c7f2de7622e369d08b9f9295a8978688b2371782a241bb330de93105509ba7f2d6722d41bc7797ccd2e0b16eccd1722f050999bcb7258da6dff0102dcd29d928a2a043d842a1c29e6526cc6978d8e74e89d13a4d9844aa9c4e832cc4429a49b3086353a5d022549d26d6f2577a3a08da5d4e12e7504b94e533ca14b726d174f1318e899c750a474474ea8b119a9a9cb54ad2edd12b26e924852b26e7218d0a11ba4d3d2b05aa749b21ce4254f214dce8545810f1ba494d2103cd0e3b1902f92c1fd6a458a669a1cac0d34994a6d2f257f82848ba256e6514b3383f9171721497499ce23aa12356e9d09b2750a1271d4b89b07949a1419d264ea5d1610add25c791ba3c8ef4bcf493a723bd2e8953a060b0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block405 : Impossible (0x8000100801020000000000000000000000, 0x125d26b3fae00000000000000000000000) :=
  checkBlock 9 8 16 0x12eff85b7515015a9785d25ff1d1179385c93b2506f4ea2c2b4ce24e9597c1ed42458de674e9731785a270509d4cc95c1e2a2e41469d3692b254556a4cc0939ccac4bc2e4aff405ba092c2e92ff8e82062a2d6269d0376528b45e56934045c86d4e85f06f57ae52627445d26af25d030b82a3449925011b334592b8394f2973c553a00827545a7495739430b0eb0128a03fa4e932595a2e10d49c94959cbfc538a985c75ba4051510b369fc8b1178aa8c13701918b98582e603231de8bc2cde083ae4f2931fee74588153a541fc939590d1430b9285ca842e62a938b839d02b92554edd039d4e6d4365212573bbe1611b2d21695b9c217413785b2854e2270d1b51a4f9c86d24b0d29c4994317938499024acac6e850c8d0b77a9c4754240a769692b178aa760ab70b7498ad43413b152da168dc14fe5190110b49c14a37384e9dc931363b8814999c22b0542d26969fdba2569d02b5cf1504a92e6773b7616ef0934e90a2151a21b335684ac3486a3b17025ceb659995109b4688c96d3a9309795a16e794c95baff30813a6773c5412e4e99dcedd01dcd285b9d3b014350712b4b9332670d42d5a24c95095236729d09512a93309fc10d9dcccb6a923639e1612b49125a49d50d99a5dbaff12941e5609595cee164ac34cb44ad2a4b93ae79289522a9b10c4ad0a9312a26d3a2183d9369d4985b9273b8599c274d212a9d49856a548d0d29d429fe2f0537839d03050ff4992212673a460a1fe6914625dfee73a92add2154eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block406 : Impossible (0x8000100801000200000000000000000000, 0x125d26b3faa20000000000000000000000) :=
  checkBlock 8 9 17 0x4e9dc91857a062e0876eaa5fe77ac44b50e1baff9488b87d7f96a83ccd62e10a5909622a5fe8b8b1829dee70875a94e14e7b779152561729324f1f225165889d53a021dcaf2c4a55ac345894e13aa7494b50ee29cf7238f850a9e2aef5b84689749ca45ac0411a9d8690516b2114e49c365254822d1b0d2a602b702de567f3b91a13b99b7552b17f896ca42d62a8ec1c77c144ed2d869210954694a495ba4bc3652ff7088ac1c5ac040a758a044e94eb7a5856a9e2a24a9d3742754e8916eb58fbbdcf13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block407 : Impossible (0xa000100801000020000000000000000000, 0x125d26b3faa20200000000000000000000) :=
  checkBlock 9 8 16 0x10ae192b7424d625a94a1269d36849a055f05049c75ff210b55894a14a57b84162af8d96e950a7528835896e2628f1627f4980db3930a4c2371d4aac4b757a060b170538b54ec163e14e52c944c64641c15154295e27452c5450b74948a191c156e1062dc29cb6838fc151508346831a3d6aaf37562ef0429a47d4b894a754a5b92614e4ea9493908a50a1cc54a8324e2e097a9a533d6e88b045a7672a121410a8b8dad4a9029d266619c2153a1a4ff2b91852a74274a616b239494b2b22d0e46cc69701f46392c8e924cc58a5c8b468529c42467fa49272550a431d058a5e4a8e9292521f52e23c7d548a742c9501a4854d14588fe2c52f2595b75fe0a74ba0446d4e588a912ea712e3396a9d52a0cb713a58823d6a852a453a5d4a0ce9c8c29d5bccc25252a5cb5438975386723c2552e469ec23d6a875886701954a534b96a2350a87046d2cceb74ec8c152b10812ba9cb7a284bc6d6a0c6b129c438a95894f232de4add7784ba948eac408340abcc29304e99d064ba9c4051213da2ca53a10e41a754a0833da743da3d2e57ad4438539a5024948312ea752a2c2953a5882752f434592509ca964a9d2556a49cac2c6561298fa62a70a5a9c95060c32908543a025ba7410e834ea9c13a5899c7f4796eb591bbc4752541841abc9d29526139408871fd4a838dc5e0abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block408 : Impossible (0xa000100801000000000000000000000000, 0x125d26b3faa20220000000000000000000) :=
  checkBlock 8 9 14 0x163171ba10add4793abd08b8e8a96e84acc2a124a45aa40c25b22e9e22d4254d2e11685232972864a22c8f2dcad08ea4b432dd17536ea9d7aff1161174d116ad57811256b850267015a856ea05c28b042cac2155ae12944695ab92c52a23447ab41851ab105ccf51a29cb956b9d02af0af5c82c4c3372e4455625cb749d4082351e4e9732b4aade2e0ad40a2c1ed165786ea2c33a5caf2b502106af47a9c275172b0af5382255f53056abea7398ea6202aabea73911a273535391285478a14ec5d7b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block409 : Impossible (0x8000100801000000000000000000000000, 0x325d26b3faa20200000000000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block410 : Impossible (0x40002100801050000000000000000000000, 0x925d2693fa800000000000000000000000) :=
  checkBlock 7 7 13 0x20a0e6632dd5e9b1365b84dc1c80c6d5f17025ca53685823536af5bc342bd1b4d893ca4a3073c2e7a96c6e2e4649b06951a94852bc20c9557ade1a9f21610d4fa142962eaf8d93a25d1b10b8dabd36020d4a598fa74af09b8fc3546ef0451369d348951338fa8d1b25c0894aea27f5192e27d6e690a5a59130fa25d372f45e52af2161adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block411 : Impossible (0x40002100801040000000000000000000000, 0x925d2693fa810000000000000000000000) :=
  checkBlock 9 9 18 0xa32de5adb06e95aa1a5a321cdce09796869569fc9d83a7c3bdce8c822cfa4896c4ec37a0cd228d5a4a82553e5b059905464b9a444cbe4aabdb61b6a327c955b9fc23e692bdb68986822d3e755c80d27d57c349d12d57a5459825cfe51c34d25c89157a7c15f2b459355989f15a4aa2c4eace0ee794a34275664a89b1ce11a51a2d3a57bbd6e08d4e834a751b3f95e5d0af2dcfe1665d22c7504ac9cba839fc8d2dd3b2b028a14af568ad039a54ba2555a7f29e524642551a095d2e5a732e9fc24e8b2ba9e360ea8d29d733511f41848cb789d2d2708b93c7c51b9d3a1471f5c95eef4f85d2b444c48c1e5b2911a09539a7c2cc899a92a8d3fc6cb90939fd3e46804d348e29f599375d2565a16446ae4ad2544aadc9b0b24aa8e3e9d6dc141ce956e80ca9f6eabc11aa34ab9e5213f2909f6ec7c950a34a89f59b9d3a1cf1b15e4d8e74aa3446d0a7388d57a7e16e10a75c8539a4539c2e74e82be171b142b92744053ae78b8107419fd6e53cec12926a0c7d3fabc1e55e4a54e4ec661a0a757c2c2330d53c6c9d097538fe4ea6c579cea30af09aa9e7ae714257c661615e7f10a57a9e1a06942a0aa75c905080ccd4e51b9d3a8b7781de14ee715f192366a70c2d059ec6c51827a83934d238a0cfe53c3414e69234a145946b908d5c841e0ab9232ac9c282a0e3e73a753e23607d9a9a546578a30a34fc7caf32c3427e1a8293305941937058fa75b6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block412 : Impossible (0x40002100801000800000000000000000000, 0x925d2693fa840000000000000000000000) :=
  checkBlock 8 8 14 0x90822d5e8177a943bd0a9d2322bc22dc2ef9e857c5c99840c6417633359ebbe3612624d5e8122e13352a2dde57c6d5a022d4a295c33377c653ae70ef7393e16677adc9f948a7b9c0eab9458fe9f8e84fa149313ee71cf17266ef7083bd2e8db9c9358b742856e46dba45d6212eb9116e752c044091b1164fa149311615502af5281ed0a49822d028523e930aaaf8ca944b52a10a49c8d4ab14b81272999adc1fcd224d5e24d2ab125e08f9a516b711f45a4e660918ba4d5e51b85bb0d0e75b8952b46e9428b083399fc5295b1b4f8910a19787b050a469609d8fd15068b26d3e3756327045ab54aaf0b16e95a4ea8ddf05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block413 : Impossible (0xc0002100801000000000000000000000000, 0x925d2693fa840800000000000000000000) :=
  checkBlock 8 9 14 0x28d3a5ca942c456acc9f8d86916f29166e12c412a9b9fc7c12a7fa5a4d470d11d4e85ca9646a10174f62052644a355e4f84f6967f0459fe9699abe3622d0b83a0242c4fd0656a2d1b0a1909deb313e2551624c3ea948d2c6028da8d3ae70db2c4162e785a7c93216b73988d15221ae14eadc93049d24e79482dc9f3ad24e78e859b9dc32111a4984ebbdc291458e12c494820d3b0b93a1a9f24c1429d9384ab6c58cb4a18dacc143338384f91a58c1d0b4e87d86adcfe09f459361624f91a9b22ce622d73070195b64cd26919a9494a4b75889f2c448a548d02da55624694b498890615893e95234ff2970c355edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block414 : Impossible (0x200040002100801000000200000000000000000, 0x8925d2693fa840800000000000000000000) :=
  checkBlock 7 7 14 0xaf6da5c3bc20d46e14e9211061de41abcb7077a6dc29d24d1b0d1262844a61aaf418a12bddf0b52c64077ca4fe8d5780fab785a054a8083bd4b2106f07d85bbc9535add3ae702be533514657b8423f0d9aa3adb46841cfee120ee705cb6d1a2e44a92f0d70abd2608cc7cef8695e9fa34e715e12b4e9fc49abe0e0e73f9de9d85ca485c744e894a74af3484a4fee74ed1f2be0e8eb856edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block415 : Impossible (0x40002100801000000200000000000000000, 0x20008925d2693fa840800000000000000000000) :=
  checkBlock 9 8 17 0xb74ac1423eb9434912d8b751a3423a1954a9f568e76e840b9c08156a7dbb27052bbc2853e599b727898234caaf0a577cfe5705040d5e4e9d8a5256b7096cd64e95a7c4695a815784ad2b050814f9b6dd09f95b9e7f079482be3214aef0ad77a7dcf0b12a13e690a14f9b6af2cd1a13589a7cdb52c163613d57a9427e8d94b761a7f25e0e6ad08d82ae53e2b48116611a9f5694b2914a12948a7cb346ae64e2050d082a048e86c7c2055a9f5188120a5295a1cd2b2912a375c252c340e29f25291468839228d385bab957a4c2cd1a70852d6e8d10d8f926a512642b863213e8d24c0b79fcae0e27e839165213e8524e16e16e9421fcb712b83a3406f5bacca1349521672b4051b1d0ef5b849e4277a7d06a50ef598a30b74a9673f83b85ce0e75b97424d1a1ba7f1bc244de955b94a2dc8d4fcac2e53e1ce8fcfd6e09f5c9071f39d4aef07791ab94f87702563a6f2364f1f5b841a7d46db82a740a38691b0a557c2dde8d8c91b2e415e935c93ab7050a34e215a0b68146a4c1267137a741a4ea122a11ad2657846a4d5b355ca7c5c92a49acc15aa12164e0409fe6aad57840abca15290b5bbbe0a09149ae42263e49a0420457a4e0e85ca45c885ae66a95c744090742e522168fa4d7209357ca49d12657a8c4e87115aaf49ae6562bc2e5421fd5f2742ddf050b983849c351a049abe570d49e5285824d528142e3a2744e95e11a93275724da7c49accef82adc9d9022be3e8d91d10223e49a053f3509f9a93b94c360e1671b85b85ba4143bd5a6ea0420e95adcad09595a4e0a2cc4a84aa4d5aaf85ca412b07598378b71bd664fc16560a327e0b274bd0b77a75cf4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block416 : Impossible (0x40002100801000000000000000000000000, 0x8925d2693fa840800200000000000000000) :=
  checkBlock 9 8 15 0x1622c4fe1427f8da6c126a58c8937381fd6e8d09305b4dade1a549deb16eabc2c5ba5c85bb74e70e752bbe023bc152b18f9de12b1f3f9262044da54ef5bc8c126578feb746891c7caf05ba58813be46b758b761aa3070a3470ac6460b73992e50a6c77877a051a3bd4273a8d3a0af54a4c4bb6c3f843632ef2552e73ac55a28c519de12986abc86a8dc20af86cd4e16da34252af708af256e15487f296af1dc57c661a11f70abcb9057c366b016da4c4b838cb4fe77824d3a46a521de9d70c35464a4252e146851eaae14ac355eb109d08d9aaa5298391d6da1677addba049b75c2a90fe4ba94a102353adb3f936b704aa6d1200b67370b76565f1baa94991909370870c351add6dabcde26c163194d95ea9058abe320a55095f194dbbc4e857cadba96840ac4a52569d384b954c1cdb0b1549de6d839d3a28d73235286dc6c9d6ec04708b10a56dadc9323e5495a4a8b71015bc7ddea309d4da5e462dc5483b945294684bb6d264ea941c4ef94847d52a508552bbd06b107f25d4a235465bb863223e4655e5c849a8caf5ba3413615e7f4a9de40a356f29022a756e51b843f85f077c8cc6770db2fa4d4613b4d9274705b3194b94b6d5e1294eb6c3ba4c3bd1f2d88149a8c4ecb612a7194abd6eb16ec34fb33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block417 : Impossible (0x40400100801040000000000000000000000, 0x925f2693fa800000000000000000000000) :=
  checkBlock 8 8 16 0x2bc1627357a545b9629f05b9cd5eef095b8458cd44ea6aa54f8af0569a4e19a94b17738b7083cedc25b81fd2a8d2b66a9f05891a52b9c9f4792339d3a5cbbe26a309728d3a57857c4c57c2c41caf85a5729051a249a9d4688dcb43782e4de691c53a4aa6a9f012a798d9fc26a748a8d70acc2355a0ef4bacdce0919fc1c08da1a5b0741846a0d4657841a7c41a349559c6c1224acb53e1de41c4a64e4ac6e5a9f2dcba13596acc57a551a7301eca34acb53e27ca50a20ee51579669546ae4fe0e759ab41a5464b9172555e1ce34a8c1a546254e6af8da35120a51a4294e2830711a4feb34f96e224b915159846ae4914f96e4d22d7473839ae44b4feb34f9648f867738b727e6216ee74889f0e31f70a553adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block418 : Impossible (0x40400100801000800000000000000000000, 0x925f2693fa840000000000000000000000) :=
  checkBlock 6 9 10 0xdd489cc7f93c2c09d7096e8989839d232d0b139e16dd2166ab30b30b949a361732746d669185c5c2de5a24e890e75889d5ba8c13aa35baee261662955f4b12f708e75baee16ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block419 : Impossible (0xc0400100801000000000000000000000000, 0x925f2693fa840800000000000000000000) :=
  checkBlock 9 8 16 0x2c40ad4e9ecb74f82b51e9527c8b04ab851a56ae55e9301be56af083a355f1b7096eb311f0dd93a756e5984aa4c11d9cd0cb34ac6c4ae3a1165f09345a551a6eae55edb15e23457ac63616e4fa7417d72af49842c85ac4b7256e74ec9c42dc2af07f9d840a355e1fd631b5989307f5284da353ab746c39dde08d96a744b53b1b3facc2e48d3741726ec6d1ab33f8ad1ba081a5ce51ab949abdb69113a286467383b95e8304a96c834f8419fd5ee10814e870a747f2350613e4a87f0fe9f2554b510894092ae19b8a5277352729ab860ee78d85ca4c061a5a04fe44857d0d2749881419cf1d081418419fc938ea9411e77a25cead11f408a527e818e8f60ff2714aef73a749692b5781c32b4aa034b4984d05344906b0a053a26ae74b42266a70a4c17e3b1f23eef089739318fcfc5b8a5a3c47696ad22526af9b8e70813493773a3caf0e74aa027f8da35b6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block420 : Impossible (0x40400100801000000000000000000000000, 0x8925f2693fa840800000000000000000000) :=
  checkBlock 9 10 17 0xe76e91a56a8c2bc20ead40b9d270b023572935794615e9328c5c8e16ec4d6e0a55d95e93738385ba46c4c284ad2e52617256a4d5f0b4fcac49849cee2609557c9e162342355f1312b2bd2611aaf48c2dce0b9969fc9308d24cfe73c4c275cf0b5bacc0e739a74952956e2ec468479fc9d51b9c11f3da75462949d5dade2639c59abc12aaf5b9c2bb85bbc2353e216b71ba7392f1320c930de47a3e77aed3a1a48111d8f9cebb13e9352840a0c8986ec4c834eae49312a2e51a52abcb72d824d5e5d17208173926492e576a509570b742e48152847c2cef5d93647c89b9c6f16d6e9da282e50201a66b1332906b946a7c9b046c4c9357a542e446c4ce75ba7418d1a09aa7d728d12ae78982ecd2310e72e91a9541846ae526a53f889abc40b741133f927594f9368d1137391a3bc73adc835d9729d10b39c8d275064aa952227434a249512d3f9131b0b957889738a514a4fa74898fbbc112816e8419fd4a2551a22470b74b9069448e24da04954ec1d46db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block421 : Impossible (0x40100100801000000000000000000000000, 0x965f2693fa800000000000000000000000) :=
  checkBlock 8 10 15 0x23d1add0955aa7c16f1d4d6665396b2114e2d62627f3313f1345c8bac53ab3166043cd4fadd13ab3254ef58854c8c0caa93be669d52aec29412aa38f90a96ccdde03ba75667f04ce1b1f23e76a38b899c74b1052d2667234b933226af2ec468919d4b13ea8c1f43ec8e660ef9ecdc2367aaf8ba3c23406faa9dcea112a946ade668b81d51e548832a4ca46a2c12351965de549f54a16f332ec2eca3329f451c5d629d73845cfa8b12399a3c4ec2768f5796f1799c3424c89579665b854cdc112af89a3dce16e8f46c4693347a36af8bc7423c47ced76031a466a770e68d57889a46b7057c4d1f3573823eb724c9b999fc988435366510d9aa542251e8d8e686a36660869de6a4698c9b24d22af8bac5badb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block422 : Impossible (0x40800100801000000000000000000000000, 0x975f2693fa800000000000000000000000) :=
  checkBlock 9 10 17 0x4f88b9fd26509178eb74598a922d762955f19015ea52a61a59cd66613eaf5a8bb08ba6c2970d4aaee664ba4dbab12424ec22d270b8684fc2c13e9385c3486811a7f99c2d26b34e85793a8b2544d47711aaf4f96ea3057c5cde117379fc2551aaf4f90eb35a824c5aa7e7713045d5285152934dc2dbae108ea344691f529c31945c498939485496e51cec51a4dc20fe47d6f3f8bb751612a7f0d2a313d254fe9f025cd27f59c34077288d27f4fae4173430fa1f4eea30e3193fa941fd461216ea756e4b89db7412e89a367f2de932d4f90d52ca43887312a374e28593a833f84192d39ca56e06ea0c733fca53620c4366a25a8326e52772152e224830714d912419fc09d52d2cfe7751ac41ba9f8585984aa353f1b16651ae48d946b1071374d22c52a9d9d88dd0e3ee15ab6c5d82be1693015f2949b766a1272b5baec5780a58ccd4fe47c6d46040cd632a50a36e93ab15daa437849abc4b9be52129386166f4eace666d8498a346846e16818e842d5a8111b51837a75668d9494a04d5ba7f8d89f89a8cb303fa4d0252aed0e2bc14aa98da42a306f4aacdc35d07f152dd235022bc102dd90aeca3024d1a8c95f0b37ace520bb43aa411b3e91a7f51854c6d77355284d49ac6cfea3256b370ccd1604aa951eaf1022566a58820d02e14e847a749f14b2c6a210e8d9a83c9d5c27f5289c84751e8d4ed2c135479064f2b88d0719c88d9aa94a93fc6db6a309357946b38b8a5a77350ad3f8389fcb10e145a962f1b0589ccad4f80dd3b9fc9f9ac6c9d07f8d9632951b6c42c958af85a365227c28d3e9d70acd6ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block423 : Impossible (0x40000100801000000000000000000000000, 0x9f5f2693fa800000000000000000000000) :=
  checkBlock 9 9 15 0x296372f5dc6414659a365b2304fc4d4613a4fcb56602765f338fadd76dd03865aa32ccb7070cb5465996f1749428f3515ee199c651a4cc2cdc32d0599bc70cb667234b811f17579462bd13332672925209d94cce4626e2e45e3e2be2544de4e7d94ccc1dc9b49cc71757ac45d842a7c28d6e4fa74bb968bb27e3e0b19accd2526a94c5d5ee16e86310e9f2549715ea31138fa2413f1f91846c5c27c9ba4c8c8fc666a27c8d4ea941f66628d178f852ccd5e12246a6c5196e7d09b3f84d945468bc7c8504a8fadd3184d98d4689abe6ab15ab6c232b316626c14a9f8dcdc9989f8dc8d6a8cb6e6a27c2ee1aa523423536b5092a05b64fb75c21bb29508468469f444d2e116e141aed4b190296967f6d82551a529fdc221a47c6425cc689936db58ad55e14a2964a568ad5ac6c1d53a4d54ab7089469135283ead562af11a0274cedd3aca56e05891add06f58a7667574b8812355eb3056ccc45ade5270846c94a36dd99a5c7d2545982326f99cf5069d5884dd1b289c28b236a70814592e3aab4a689bd34ea13a8dccd474ddc28352aedcf0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block424 : Impossible (0x102100801000000000000000000000000, 0x4925d2693fa800000000000000000000000) :=
  checkBlock 8 9 15 0x2163add048abd1b0508d5a83fa84af2a226c26e5ab591a170d029a851adb82a7c48d058693b21aa336c46abc36d5f172cc25d6654a9dba02bcc74585c34ef5aac429c5092f238e85c89d1fd3621442a6caf5a823e8545c2c22d0a4ba6caf53c360aa51664f89b1371d08ea5465aecb52e1b62a64675041912a72cc973a8ef4acb4a55083f85898d4e4b95e7d0a726c97a8848d4e14e9f52d44979e95142e430d5a8938509132742d4e4b9d409b34a255e598b30b33f8579a53654d554e8524647616950fe14f0d0fe1c65a9ca429b3ead5ba2743693936cfe6927e93a6f1d0939bd1213e895784f974ff2944e61a6f4dd3c42d064d841a7d1620cdd474fea724e12e8d2a853936855284f9fcaf04da2cda57a967296ad60abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block425 : Impossible (0x2002100801000000000000000000000000, 0x4935d2693fa800000000000000000000000) :=
  checkBlock 9 9 16 0x14109728e8ba9e7a06541a2c1f67a2a512a78fb9c4488957859cdc4f9d48915e3f96628b414fa0d161452953e4b9d53d2242268a7d5a828a144f95275116a507f3a94aa11424e4fa52ad425e814186377831a2d5e970afa0854cdb1f2bd1614a511f42052f3d224a941b9d4f1908b528a706d538fea52b53e14e24f3d8b8105068b29c29e7aa55e91228b3545d5a9f020d16bd2967aaf73c744d4b14f84bab4b32bdc21fc44abcb128a1f42a506899aa2c215359d91615e77d1440a152ea75e8af07f4d9627d1c25e83bd36e14ea2c0fabd4595e103354ba9d4a0d24889ea0c9b05ccf5194295ea752cd43eac48f841acd173f88bd055e26c3bd1a9729c9ea7c8c84f9fd2e639a845cfe9bd454abd5ac3407f43a15c210225d625a8dc635e82d61b1f39c12e8327825c54a2e6a4f8f91707b9bc3439d171f3f8830e69b08141a5c1fd060f72f4bc35debd53823aa12549b3f92ebd2c566dd02e51a2bd5b410e7568daa7075468244a50eab9b49746d9e8e708539a9c952e55ab54f84592ea714e9f1621168111620506739b40ae8b2e94ab553abc1ba69294fe13734a8a529fd6a15193cf456840a5e3e8c8939a4a59e9454f355e8255368b053d168511622d2f1f288ad57a9c2954eb126e2956a09ea54582fa0c2954e8b02b54b519bced0a4d44588b29d0a1452ea58f85a94a7120ca0a24b157a7c2953e5784d95e5727ca53f841a2c45a5c5291f4195e7f5389720ca72bc0c67f4292a44cd44195ea55aaf61b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block426 : Impossible (0x402100801000000000000000000000000, 0x4b35d2693fa800000000000000000000000) :=
  checkBlock 8 9 15 0x41af4fe9f0ad4f91a1372d5eabc1053e069a0a7c9707f4192a9b5ea2c235b61c4959fc970953892eaf5ead41b69721a6d9fd3e4d844e4edb2cc528836d88308393af41be4e7f2e45ca353e255371f4580e29f6dc9d1911a528294de20d2ebd4d8a0cac86c640db41d44e64acdb939fc5ca353f1f5aa7447c4365aaf4d84d83fa0d4b0d3fd3e3fc41abc2bd2a4ac25e8e6396a6d7ab109b0daa504dc7e5a07398ce63f9767ab50855a9ce3fab53e07f91848a16329acf44588b26c2329f3fced0a22c20d3e20d1685116978f95ea51662945a92e852be320834f9a536b186826cd30d08b4f8fe232b509f419fe1a09b3996a45cbc7f27d3a112af25c4592eb504e93489869fd673d0274ff3b03fced064ba6c9e20c4d5067f26d3e0a586c6413e831ce6d13eb5399c4738974d8fe9d45c7d7aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block427 : Impossible (0x2100801000000000000000000000000, 0x4b75d2693fa800000000000000000000000) :=
  checkBlock 9 10 16 0x2323bc4f88fa7d2f2170a74a71b6b123e2d44a9c29d08b8fa9c538a726c978fc665abd0548a95894f2d99c7414594bbd3a4d5b65397a25c7782a4b6db5197a2f54f450896d9deb558854ac63add0146dd9a83ea8d6adb4684bab4dd70822d5e4fa0c4653626f3545a5c4184ad066a6db744b838cd43e9bd36b55e82952e469bae114a1dea94b91a0fe37d056abd1c236d1a4094aa3034b6d6a5c837ad4a516a52a7c2a6825056a975e8ad29413e83a0a5cdd70c7d3a2d427c40a5d0a57857a5c1f4b99ea156a8ea940f6af9d916117372049d52826d3a8529415f458f9ed1d4b89aa2c3f8429a52e418de9b044a32794292a9ac7dba10b3b48c4b8896ea6c6e83992f3d91bbc57825dde3f9a47b27e462247d1cc47cff3b37d041ed2e2244592f3d9b847ea29b224e259cd56abd538246ef4dccc0e28953af4515522154e70a94599460a557947338ca34103453283be469b4a84dcb48ca948553a5c4e9021fc4388fc64ef2a4eea31224dabcfa0ef17a7f999843f9f41c2614d8fa385b6af2cc15e974da9d2add04bbbc9f9191f1fcef06941a7c0faa34492aaf6d8a746415e97a0a6c09f41a9cfe4d89f3bd2f2312adb5ead5630d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block428 : Impossible (0x100102801000000000000000000000000, 0x4925f2693fa800000000000000000000000) :=
  checkBlock 9 9 16 0x928bb09f85c8ca952c74475120d32545d3a14b3308f5dc9409577ca66645952166ff92cb52e08e9be66750ef2511d4a94a2173748e4abb50af423a754a97a28c45a7d3a14aa32bc52a7c28d2f250a10694e942bd5995e52c5c28d3a2bd7a142a32be9e28e4a0bd42acca508552abe2f433f88fabc2849583a8c08f9b95d421fd665780e6911bc853facc4188986847a966d5088957a8e731714627ab328d5e28cb37fc945c8950fea147d464b95e28e4a2149c94b5092aa30a32b92506fae8b94a97b393fabe2f434684eae439abc14a9fab86f578579857b3d0a15e94a24a9d106a54f8a7d0d5e8b00df433f88959a34bd57c5e170503fa8d0b3a83facca3828a115e2cd0aa911d518244feaf42e2f05468a292a7d45c2562eaf25c12b1d3e839a562ea942d6225407d4a9fc6f45a66a110aa9085c5d424aacc2873345d2a11e8554abd7add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block429 : Impossible (0x400102801000000000000000000000000, 0x4935f2693fa800000000000000000000000) :=
  checkBlock 9 9 15 0x70a2d5a9f2d440873135ac873d64da05b7fd052a34a356aa31461bd3e0695a94a9f1ce2d60e52a8c28dfe2d4b908145a8c1dcb95a8deb39c8b306f5ead52f433f8a501be0e7f5aacc0de693f87f44e5a13d5a9fd1322dce9f9388b0709ccde44c8345ae4ad2262e483458419fc1a4e246c9c4aa5ae139ad420d6a06d44ad5254685a88346a7c1ba7f235164f041a1c6946986862a6b520c204ee12a772256a4595ae793a8e3e9d13a1cd5a119428419b48550d0c13a7f73942b992806d52a84b9a19ce5313a47c235ce8fa748f943839fd4a83458a1142284b94594c2b50a4f5ce0da7f509cc83893b847f1433f91a70c6410a8ba1c1e3e0da7f50a0d6a0b527cea73274a794113a46c1d273789aa362e07336a7d6a7f050b762e5156abd5981728d508be2352a12a50ad517399fc24a0cb255092a8d3784669e93a7cbd5a83892a6f0975e8e6b544acd5f0b07facd2e1030b3853a508a13f82557aaf2169d29411f0b4e8a15292a6d0e74a90b5094a7f012a7f465026173a8e4a0fe571bce742c226975eabc40841a05c25ea749e9c25c88fc4c8f95f0ba1a947f95e14a952e4833748f85857a95c206f85a7439a26ad23ebd17a1cd421427344d5a0bd8fa0d13529452da281a68641a84a288fa0e1643a94ff4101c3438fc2e7a8c841a86a5374953fc9516bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block430 : Impossible (0x80102801000000000000000000000000, 0x4975f2693fa800000000000000000000000) :=
  checkBlock 8 8 15 0x42d16ad0734e91908b5ca74384e6b192ad41f50246808d384b67396ad4dd06eca64a0c3338eb9d3a0e792ad51d05a8f63fc663e4792e11f3ec65253b83ec95cedd58a8c044cb6733f846bbc7f3852ebd07f5e96b29969416e89d092a5d7b1908d08d92a84de2f45e994ad4652edd85801ccde8d386672d4baf48ba4a13a4acb4bd3f84a97a7f3781d5c32d056c7666bd0949fe5a08d8eccd7a6f4bb7562b3021d4a2573354a16e72863a07337a3c59a66929fc99859d3dde908494d3212c5c23fa5c778b392845c4cb34bc6414254a2ce64d495c74ef050d44fe4b9df2599b9d7abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block431 : Impossible (0x102801000000000000000000000000, 0x497df2693fa800000000000000000000000) :=
  checkBlock 9 9 15 0x12f330ea4491ab52bc058a14ea235c33d41942385660e6739fd5e091a756a50a327f08728243ad4ca8ca5c12eb131966af12e0fa97255ce50aed7b2524a23542021cc2654652f255e856b9c23292d150ae124a495ceb115207d40aa4b32864abd5db741bb35579463843751a28a955eacc5e84aa34a55aabc45c25d6a8baf5664fa2616092a36672324623616b51234b84aacdbae14e8528429bd7a9715e12ead708975ec6442d175790645d46b504baf5668f81dcc24bccca357b756213b45a94968599bc3e859c66672f1070b5ea5c274ee428a324a378fa770faaf5887d040c2d6658a5d7add5dc344a63a70842dce9d2170d4587126ab1041c7e1620d630d5a822d024d51add073c74708e140b76529d028f233bb748d3e82b93e709dc26b173f93e8fc356a73ac5461429707358c341fd2e25a9d25652bd0bd50c5c4f812f355e9fc9f85ad566246bd08751a5c408a32863a515620a13fc8c975eb74568232a32a68add4350208f5193a4ab74e758850c8c21e330d5284392e4f15a54a3c1ba9558841cf529528690dd4195c65509fd7b411138e8e715a54b750239d4a13f5291e5712142cfe47a849712a899064b843cf552dd23e2a42ba94fee75ea2d7707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block432 : Impossible (0x80100801600000000000000000000000, 0x4925f26b3fa800000000000000000000000) :=
  checkBlock 8 8 15 0x4741169b3bd3a05334c948b59813b2534bbc59b846f33018d0a8b495354d8929a5c32114e59892acd628e9fc484fe70880ccca78ea6a524162b399b847f085318de0de871f4920deb33fa6e4b2324a83c6414b018e90b0599bcfe3ea6c659280df53368af258c89708b4bc953502b9cd4e23a953f92e75029d127f918194d27f4b9164d98c45826e028b3989b918478fe712560ca734da6a8b0e2ef99819434c95367f0ca5464a80a2c89599be5aa109b4e89759813a6da996319123157a99b4de4b8fe475669b92814237d4cdb1926c8e9fd4f05095a98439cc97143239286b1525295a09590cd44ac95427f13a52854cc63a92a1c2966a42e3a18e4a77a5e6646525082a26a60534594209d92bbcdb538c9cc4fe4a8ec8c09aa25171f90a4a56ccd4ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block433 : Impossible (0x100801600000000000000000000000, 0x492df26b3fa800000000000000000000000) :=
  checkBlock 9 9 16 0x47e8a25ca5286662a5ba0ab450ea142752b4dd4f4a21ce6320cfb3553815e6683038ced06a70573f87f3e9520934510a4aa0426d2b3553b761a14a0fa81294a74192f1907d5083eaa441a6c9740b7407d70a952e052ccd2e832841952e7d8cb9e4b0b03e90e9e494a550891a55bb0108f3e8478c60a53f95d16838c88698c20cae319f426b4320c41a3cae43a2dba23e5793f41a4614252897376327f12e3f8c6af999f48f8a90aea53f89e852cf6426557854c64ad08390a949a81f66a6329632af99a2dcf071ba1198fd4e8a1432b3f81fe268726a5286e94b35a1a0220c43c7c1e52a41abc8f0a13494a2ce1a7fa0c2c6e92a2846f2bce63f885204274de6d1424d54a7f41b9d1626c9fc741366385abc26c4da3c20536af8584653a52a0dce6d0dd9a841a8495295ce899fe4a0fe870734284b9068b40820ca21065147cd413ea71f07b41abcda106af47cff0b057c2ea628434a24ad044cf50e102528de834ec6414a4fa989ba2d5f0b368578a14967f433fb9d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block434 : Impossible (0x100801200000000000000000000000, 0x4925f26b3fac00000000000000000000000) :=
  checkBlock 7 9 14 0x1170b428ff59c1420c09a832750a57c2e1a21c06f4295e8345c2e0a1431d415fe0242753f95f413e851a5428e0ea97fc750573a9408783a96161de06f439c2852be1b0b037acd5aff4b9ce0de095a0a0e3e12e385071973c2c10f3573a1b07405ba25ab325642c37bfd6673c960ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block435 : Impossible (0x80100801420000000000000000000000, 0x4925f26b3faa00000000000000000000000) :=
  checkBlock 9 8 17 0x4b56b0142c509015aa16a70854f89f096ad50544a9cc65b025aef2da254e374b5202a111250a9d0e01b6028d35a172508750a9cb54fc8c247294d889105285129b808495029b3844a5334da356213eef539bc1cd3a16b2d80a163742549b6e9849d08d80936b50b54a91d5398c4054213b80c5ca782882c04a75aa7cb6214829ba8ec044760ab108ea86025889aac48e92558a6ca129dba61039ca4b61ac1560a9558894bbc42c14dd80a34de1014f93a12a6f58a348b93627c69474dea11178084d9bd6253b742029f4690129dba8507750a4a45c45e0f014ccb626c45d2ab1284a76ece6467f0494955096b2d414de1295a84ed0c7f829ba252b511d4ab748bc15366f8094e85a2c4063a0ef94c04b10328b27f18ce13bcea509be5a09594c0407f8eac4ea509bdba08d4dc050b27416287998a4c2c14d0eb10c69b9184dc7496ac5ba6103f93723a4a3a26e0207594a5b491367083bcca3b9374f918a1a048d6eccd626f9284accc255370106ec2cea87458496666f07f4f896ccd1b01031cce46839336ec2d6a3bc348f210ab13794c58839c746942cc6894654e97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block436 : Impossible (0x100801420000000000000000000000, 0x492df26b3faa00000000000000000000000) :=
  checkBlock 9 8 14 0x2256aa72c44b891ccd1758b84097869bdc2086c8c9f37a2ee158c1c1424c56b2577c044185a94f2f1fd0e1fc14e4eca4bab54f81fd6a9f026e2f474a4feb10429fe2e25d6b0183c1421e3228b0d1748690d4ba7caf5a8b51ba5ac34136dd2d68e7f1362471d5092e4c56a9f2be0213553abc9f02853ea74948b3981ed16a727d5e6d14e8b8972e88d25d022bc86a9e8a09b93a2ca7040c76d3176e9fc319453f84d66e4197428a03230834ea5ca29fd3e11b3721a6303da2d4e5d12a2554e45d133557ad60a4944b844cd44d4e657a0c86a5d4f191374f843a854e1255098441a9cfe4341968a10f4f26cc32524a86a9d2f2309553881092ca4ca9b234a1142a73f830c9440a86a70fe874bb744b9191741d53e972bc4dcd207f28a5e1a8c98e6a0dc26f454f9fc870869cca794f869ad3e07532a324dc942348528c34c69791ad5df0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block437 : Impossible (0x100801020000000000000000000000, 0x4925f26b3fae00000000000000000000000) :=
  checkBlock 8 11 15 0x91a34246ef404c69786a1425a4292a6f4b826cc20953fca5172dcb48b826e732545ca99192e234de776ebfc09146a162e2b445d5a46883c353a853794e1ba775180d27f4f86f4d62f0722e0ee12b1d46d1d013794eff96c141215acb5fe86a0a16a6f037a361a20a9f5a9fc11245d5a6f08111604d4f9ccde48c5cfe8d8282551b055aabe1611983c340369fc8d4d899c8d464b52f257fb74274de8b846c5d4607f3792eff96c1562e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block438 : Impossible (0x100801000200000000000000000000, 0x4925f26b3faa20000000000000000000000) :=
  checkBlock 7 8 13 0x246b53ba1c1067743c5c14b17418274e283041e1a369c506a55aa7c5aa0a1368b22f054753a12d5aa7cef2a42051e538fa46827ea736892c7d013e96d0e21c4d6331f77b7562ff24627e0e5a81214f9ce5ab57fa0a1bb2345c5ac143750e11741ad53f07015323929ddba8283ba7d6aff58b8407d58aa5ba8e854ab41c32d90ad413553ac63213511a589b4a794c65dedd7f85aac41fc9aa4e8158c5e0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block439 : Impossible (0x100801000000000000000000000000, 0x4925f26b3faa20200000000000000000000) :=
  checkBlock 9 11 16 0x7f25c9d12f1d09f5a852c342754b058f820d4a5684f94b255a9ba7f08b529529d428b508311d4aa262f0557b8427d6a039c353e25ddeb505a9ccad034a95070d4fc163e091123258b837c3424b1d1069131c5d2b0510d08d8b89186c152a21a386326377ad55eb107d4789f1257f839bfd3e0fb25779fd420a53e82151e6380d3c07d50c7428b494cc9325a9bfc1626310e7d04acbcc6a7868a4d147f4cc3e8a90a55494c10cfe7da7a1c063a4ccd45a7bfe4aef4b845a345885726a2a5129f45a0c1432325e4aff29c27cfe2c41fd06a54b91a25c4a4ae43a94145a0a866a42a240f6af41ac4fa0859d94b0d49420cf6294c69753bbe3225c47a244c646ff15e3f92e286711f5fe2c4894f421c63449627d77c643e84fa0d4a29e73918999fca58954b91eb110621d012752ea502953e7fb388520c80a1d2f237789713e266ef3f877b852f237fc94349233892a13aa54189f0973193f238088f23e226c647e8b410a09f51258c640852898d2e4f8ff2309f9190621d2ea577c356a25c25c8348e52479fc3f91d4aa46479171298b9fc3186391a3d6b010b58c82d9065748c7b5384095c8720cfe18c58925538fe18d6a834cd2eef1163988ca2d23246ef94834c8c5aa5c8b1cd1e4cc25d6b1923aa74950131bfdba1629f11d47a5c0da6327d62af21a20d3e7f0fe57831abd0247c1a5067f9a84ea5c47cfe8352a2c2d8fe1fdba14a8b0db1f14531abc7f057458e69f41a9c22c9747880c8c53a2cb14f808d58a5cc747578419fc27ce61cd4e235625105898d5e52839ca44a4e6a72c53f439a814e853994427d06a548c0b238a154b0186ad40b67f24aaf23c9f39853abc9f2d41fd3ea541c5e0abd (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x100801000000000000000000000000, 0x55069140000000000000000000000000) :=
  (branch 100 (branch 101 (branch 94 (branch 117 block0 (branch 123 block1 (branch 129 block2 block3))) (branch 110 (branch 89 block4 block5) (branch 90 (branch 130 block6 (branch 134 block7 block8)) (branch 82 (branch 134 block9 block10) (branch 78 block11 block12))))) (branch 99 (branch 94 block13 (branch 110 block14 (branch 90 (branch 130 block15 (branch 134 block16 block17)) (branch 86 block18 (branch 78 block19 block20))))) (branch 105 (branch 90 (branch 134 block21 (branch 130 block22 block23)) (branch 86 (branch 130 block24 block25) (branch 82 block26 (branch 78 block27 block28)))) (branch 117 (branch 130 (branch 90 block29 (branch 139 block30 block31)) (branch 110 block32 block33)) (branch 123 (branch 97 block34 (branch 89 block35 block36)) (branch 129 (branch 110 (branch 78 block37 (branch 127 block38 (branch 134 block39 block40))) (branch 130 (branch 133 block41 (branch 88 block42 (branch 138 block43 (branch 143 block44 block45)))) (branch 134 (branch 78 (branch 112 block46 (branch 121 block47 block48)) (branch 88 block49 (branch 83 block50 block51))) (branch 138 (branch 78 block52 block53) (branch 94 block54 block55))))) (branch 135 (branch 109 (branch 119 block56 block57) (branch 89 block58 block59)) (branch 138 (branch 121 (branch 134 block60 block61) (branch 131 block62 block63)) (branch 130 (branch 109 block64 block65) (branch 128 block66 (branch 127 block67 (branch 131 block68 (branch 121 block69 block70))))))))))))) (branch 101 (branch 94 (branch 99 (branch 88 block71 (branch 83 block72 block73)) (branch 117 block74 (branch 123 (branch 110 block75 (branch 90 block76 block77)) (branch 129 (branch 93 block78 (branch 88 block79 (branch 83 block80 (branch 78 block81 block82)))) (branch 132 (branch 128 block83 (branch 119 block84 block85)) (branch 135 (branch 127 block86 (branch 128 block87 block88)) (branch 127 block89 block90))))))) (branch 110 (branch 88 (branch 123 block91 (branch 129 block92 block93)) (branch 112 block94 block95)) (branch 90 (branch 88 (branch 109 block96 (branch 99 block97 (branch 119 block98 block99))) (branch 82 block100 block101)) (branch 82 (branch 130 (branch 97 block102 (branch 83 block103 (branch 69 block104 block105))) (branch 134 (branch 105 block106 block107) block108)) (branch 78 (branch 130 (branch 83 block109 (branch 69 block110 (branch 132 block111 block112))) block113) (branch 74 (branch 130 (branch 77 block114 (branch 68 block115 block116)) block117) (branch 97 block118 block119))))))) (branch 99 (branch 94 (branch 109 (branch 88 block120 block121) (branch 97 (branch 123 block122 (branch 88 block123 block124)) (branch 121 block125 (branch 117 block126 block127)))) (branch 97 (branch 110 block128 (branch 90 block129 (branch 86 block130 block131))) (branch 109 (branch 88 block132 (branch 78 block133 block134)) (branch 112 (branch 110 block135 (branch 90 block136 (branch 78 block137 block138))) (branch 88 (branch 130 (branch 90 block139 (branch 86 block140 block141)) block142) block143))))) (branch 103 (branch 94 (branch 117 (branch 80 block144 (branch 130 block145 block146)) (branch 123 block147 (branch 132 (branch 130 block148 (branch 146 block149 (branch 154 block150 block151))) (branch 135 block152 (branch 130 block153 block154))))) (branch 86 (branch 130 block155 (branch 134 block156 block157)) (branch 82 (branch 138 (branch 97 block158 block159) (branch 130 block160 block161)) (branch 78 (branch 130 (branch 109 block162 block163) block164) (branch 74 (branch 130 block165 block166) (branch 109 block167 block168)))))) (branch 97 (branch 105 (branch 110 (branch 119 block169 (branch 129 block170 block171)) (branch 90 block172 (branch 86 (branch 130 block173 (branch 134 block174 block175)) (branch 82 block176 block177)))) (branch 123 (branch 90 block178 (branch 140 block179 block180)) (branch 129 (branch 110 (branch 88 (branch 127 block181 (branch 71 block182 block183)) (branch 94 block184 (branch 112 block185 (branch 130 block186 block187)))) (branch 90 (branch 88 block188 block189) (branch 94 (branch 130 block190 (branch 115 block191 (branch 80 block192 block193))) (branch 130 (branch 86 block194 (branch 82 block195 block196)) block197)))) (branch 132 (branch 94 (branch 93 block198 (branch 75 block199 block200)) (branch 110 block201 (branch 90 block202 block203))) (branch 138 (branch 130 (branch 74 block204 (branch 154 block205 block206)) (branch 128 block207 (branch 131 block208 block209))) (branch 128 block210 (branch 130 (branch 93 block211 (branch 88 block212 block213)) (branch 127 block214 block215)))))))) (branch 105 (branch 112 (branch 130 (branch 129 block216 block217) (branch 121 (branch 134 block218 block219) (branch 123 block220 (branch 129 (branch 110 block221 block222) block223)))) (branch 115 (branch 130 (branch 119 block224 (branch 129 block225 block226)) block227) (branch 121 (branch 82 (branch 134 block228 block229) (branch 88 (branch 90 block230 block231) (branch 91 block232 (branch 130 block233 block234)))) (branch 91 (branch 130 (branch 129 block235 block236) block237) (branch 130 (branch 129 block238 (branch 73 block239 (branch 143 block240 block241))) block242))))) (branch 95 (branch 110 (branch 88 (branch 90 block243 (branch 139 block244 (branch 62 block245 block246))) (branch 112 block247 (branch 109 block248 block249))) (branch 90 (branch 88 block250 (branch 82 block251 block252)) (branch 86 (branch 92 block253 (branch 47 block254 (branch 155 (branch 38 block255 block256) block257))) (branch 82 (branch 62 block258 (branch 55 block259 block260)) (branch 78 (branch 130 (branch 109 block261 block262) (branch 134 block263 block264)) block265))))) (branch 117 (branch 109 (branch 110 (branch 88 block266 block267) (branch 90 block268 (branch 130 (branch 93 block269 (branch 128 block270 block271)) block272))) (branch 121 (branch 110 (branch 94 block273 block274) (branch 130 block275 block276)) (branch 94 (branch 130 (branch 93 block277 (branch 128 block278 (branch 133 (branch 83 block279 block280) (branch 88 block281 block282)))) (branch 133 (branch 110 block283 block284) block285)) (branch 91 (branch 130 (branch 90 block286 (branch 110 block287 block288)) block289) (branch 130 (branch 90 block290 (branch 83 block291 block292)) block293))))) (branch 123 (branch 112 (branch 110 (branch 89 block294 (branch 93 block295 block296)) block297) (branch 121 (branch 94 (branch 110 block298 block299) block300) (branch 127 (branch 94 (branch 93 block301 (branch 89 block302 block303)) block304) (branch 94 (branch 93 block305 (branch 89 block306 block307)) block308)))) (branch 129 (branch 110 (branch 94 (branch 93 block309 (branch 83 block310 block311)) (branch 88 (branch 90 block312 (branch 83 block313 (branch 62 block314 (branch 139 block315 block316)))) (branch 112 (branch 73 block317 (branch 79 block318 block319)) (branch 109 block320 block321)))) (branch 94 (branch 130 (branch 90 block322 (branch 135 block323 (branch 54 (branch 83 block324 block325) block326))) (branch 134 (branch 90 block327 (branch 135 block328 block329)) (branch 146 (branch 115 block330 (branch 109 block331 (branch 127 block332 (branch 133 block333 block334)))) (branch 150 (branch 90 block335 (branch 74 block336 (branch 66 block337 block338))) (branch 90 block339 (branch 115 block340 (branch 140 block341 block342))))))) (branch 130 (branch 90 (branch 88 block343 (branch 83 block344 block345)) (branch 82 (branch 83 block346 block347) (branch 86 block348 (branch 78 (branch 81 block349 (branch 72 block350 (branch 135 block351 block352))) (branch 74 block353 (branch 88 block354 block355)))))) (branch 90 (branch 88 (branch 109 block356 (branch 81 block357 block358)) (branch 112 block359 (branch 82 block360 block361))) (branch 134 (branch 75 block362 (branch 70 block363 block364)) (branch 138 (branch 82 block365 (branch 86 block366 (branch 112 block367 block368))) block369)))))) (branch 132 (branch 94 (branch 93 (branch 130 block370 (branch 115 block371 (branch 110 block372 (branch 80 block373 block374)))) (branch 89 (branch 128 block375 (branch 133 block376 block377)) (branch 109 block378 (branch 121 (branch 128 block379 block380) block381)))) (branch 88 (branch 90 block382 (branch 86 block383 block384)) (branch 112 (branch 93 block385 block386) (branch 109 (branch 130 (branch 93 block387 (branch 133 block388 block389)) block390) (branch 91 block391 block392))))) (branch 135 (branch 109 (branch 119 (branch 130 block393 (branch 134 block394 block395)) (branch 127 block396 (branch 128 block397 (branch 130 (branch 90 block398 block399) block400)))) (branch 93 (branch 94 (branch 130 block401 block402) block403) (branch 89 (branch 94 block404 block405) (branch 81 block406 (branch 133 (branch 77 block407 block408) block409))))) (branch 138 (branch 121 (branch 90 (branch 88 block410 block411) (branch 83 block412 (branch 139 block413 (branch 69 (branch 153 block414 block415) block416)))) (branch 130 (branch 90 block417 (branch 83 block418 (branch 139 block419 block420))) (branch 128 block421 (branch 131 block422 block423)))) (branch 121 (branch 128 block424 (branch 133 block425 (branch 130 block426 block427))) (branch 109 (branch 128 block428 (branch 130 block429 (branch 127 block430 block431))) (branch 93 (branch 94 (branch 127 block432 block433) block434) (branch 89 (branch 94 (branch 127 block435 block436) block437) (branch 81 block438 block439))))))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = false) (h96 : c 96 = true) (h122 : c 122 = false)
    (h124 : c 124 = false) (h114 : c 114 = false) (h126 : c 126 = false)
    (h116 : c 116 = true) : Goal 202 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x100801000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 96 ∨ i.val = 107 ∨ i.val = 116 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h96
    · exact h107
    · exact h116
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x55069140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 120 ∨ i.val = 122 ∨ i.val = 124 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h108
    · exact h111
    · exact h113
    · exact h114
    · exact h120
    · exact h122
    · exact h124
    · exact h126

end OMA.APred116

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightred116

def c (i : ℕ) : Bool := (0x801010084008282600110a010404800204c2001109002000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = false ∧ c 96 = true ∧
    c 122 = false ∧ c 124 = false ∧ c 114 = false ∧ c 126 = false ∧
    c 116 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 201 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 201 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 201) (d : Fin 101),
      0 < d.val → a.val + 2*d.val < 201 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 201) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 201 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightred116

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9.H3 := by
  intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APred116.forced c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
