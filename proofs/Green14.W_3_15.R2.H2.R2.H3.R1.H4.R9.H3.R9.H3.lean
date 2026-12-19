import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9
import Mathlib

/-! # A sharp bound with red positions 106, 107, 120

We need only positions 0 through 208. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 209-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcase106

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 209 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 209 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 209 c → Valid 209 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 209)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 209 ≤ 218 := by decide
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
    have hvm : ValidM 209 c g j
        (Nat.land (unpack height code s).red (tiles g (low 209)),
         Nat.land (unpack height code s).blue (tiles g (low 209))) :=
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
private theorem block0 : Impossible (0x1000c28014000000000000000000000, 0x84281c4200000000000000000000000) :=
  checkBlock 9 9 15 0x3ec36cda9f2cc3da9c43db60db2312581b6cf699048cf3279ed56911f611f84c4cfb0fb3cb6d4610273539230f6a736c368e62430f6daad3207da8db6650be222a3358998f87353aad221b43c8da3eca7918a788a253e631094fdf68987b7f895798799fe7d0fa37a1c7f9e6438ff37a556647ca9a6707075c4507a98449b48125646fb20e4150941e46f320e416228e882a063e0998f98d0924b290992a8fa7991c0c424f61f6eb4a8a71e6455f6539551220440c24ca3ec1f60e9905591a25420fa99224f3274f9fc0a13fcfc7d9e5092587979875a0440a8c07f954f2b3929f6a14389f03fe5a9f368817abec1e43f9b53f090c655836a7cdb0e6ab2aa9d1210e44844a84fe6d954791477987fc7e1208725cccff8e9b41567b2467f8ffa3a3e79a2c8533191fe1bd2a1fc7f8ff40cf2993d837bfd0e0f287518b323e9921c1be1e10f3f88a44a32462cc94a4b23878fb06f91a44b321e2216699829e556ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x400001000c28010000000000000000000000, 0x84281c4204000000000000000000000) :=
  checkBlock 10 9 20 0x899ea5448dfe7592387a4c40d0f3183a52a51c8cff77929225c27d1017983dc8dfe3861ea710121e79a254e1deeb22542b51de05a9528935bec22afb1f4b544bbe7a2644ad4d4c88f54c8c36952b392813347bac3fe5681a24b3264b5549947da06999b63229c29c9539a24a309559984819f67f9033fd662669375aa5ea026566852d5de0e67d4081fe6553934ab2d55289036a6a3f9f53254c9416a634489290f2154e479350227c79a3c932cc7fa1e16df69995623d6a8954c641fd3e49881538858ca52053c3d669323c0ff32a9c9a55a2552f52a875c7cef1021a52a29d52081919d65ac7c3e96aef44cf4948599b553250a329d121e6b321e819fe895490250c6409559aae1e819fef533d4449e2248c0da40a9e4699c6424c999192320459a4e4ef308faae86156225267d07f49a64b591bbe0211ea724a49444bd4fa1528f4c92523223cc72f3854e19d06465429324a0ee995492570a3220c1b5267777aac4ce325a952db8784a89527dd27f464a90749564624dde7d0fe152654990e418a951cef59a64b528e3a439aa4ea14759c649aa42a14ca9dff3f1fe16675c0cff13f7fa9c51e9afb8c92a0954cc14265664163eff7481d7334fc0c9fbfc22606465d67fbedeb2d048e6e41a78e195848cff4f4ac20aa52a40c155123cd6727093a7c99a787d9fea70879aa7d127f80813f80a666d79947270265ff3f919b63fc4567f27799fc36e1e25737225e609395bce2a14e89246ff126eb8faa5d207fc7d324f9b44988fd4d3323d126b04f9fd0e2466da24599d6878f84f9544fd3e49865539b4b580a0633091e60deab4c8819f51f4f887a650342484a071910f4c829d030f4167a8ca84951322063203da9c99a19fd197991949e0614650aaddf0191829d0934c0426f4f3ea12e98a84167b2313d3f9527aa329f11997bcdd6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x1010c28010000004000000000000000, 0x4000084281c4204000000000000000000000) :=
  checkBlock 7 7 14 0x2ae0e3cca48491f82a0e2667a950156934d83a060993ccf60a2262aa10de4fe4647c49d21544aa9913d9c848dde99599e60a1fe7b0a34c8499dd2b94c8e1e0f3291219eaa29914d415326d83a2a2bb2310617c8f91bccff246456bb2f12979a5e22b5d91c4d0584c944cc94c960e81a1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x1000c28010000004000000000000000, 0x4000084381c4204000000000000000000000) :=
  checkBlock 10 8 19 0x4fc0cfb4242453e27d5684c1c29c93399470f12910750c56a23ec24653071270f9f87aca420e5f91a2a929eb018491c3ec9dc3d564f85591e990fb4890a9f08f5aa9e4623db67b13b11f9284a4999ea9d1f1de03238788789921e8fc06467b3ae0610148c2469125404aa9983abc818991263ed079aca45262af3416021b6a72bc3ae0a2862af324dd21d34709359c15094d64a08994a2a73133a49474ca2a13f3384c942932f99a52f506d9e689538879ed5e21e4799526e9a6841e4af30f3a487dd250a4882cde74980a2448e42990eb41e3e899073acf3a7887a9c87aac226269f7dca43ccdb53882bccdb40d5e1026549ba67a3ed05084c163f25057ad6521e715849234560ae9089aad05a980bf097da0f3541646212579f64520b2316cb379c0422689a490f74884c9429de62be1e82ba62a7ad340f621eab2846dad652891237da0a9921e81ba40739aa262a82933512a8246897dc5448df7131567dc1e7e207293cc4952691d250512549a53213c8a70e9879e682c54799b643d23819ec55a470757cf4c727252166f383a0a7f929094c94ab0927a2074f425073fe4a1379ed249574c16462463fe0f252070906d8189ebfd6624e0f058f83fe3e41e52113290eb74c16474924648dd26d8a845626db24c27e226125551e260dea77dc8d0314f4fe462920ef01aec8d338492581848d5f4712691cfe26f321224cb38a88a9853d8f93f454a7c264affa1820e0e931097d8eb8193b2460e9f2060634fbec4c84494d3f0312609f24e9b5740e53072ac8c808809eb3f84815f4f2ac8e06db21241d154867e8fbfe6a48c4264707141829eaeb2760fb3192d4220e75a4e0a4143a874913295094ca791a7c404508b659c567e83a0a4042dc55075782dc552584844a9c44a849f109929d293a68928e98aa0f3f04fc4df659a0683d2448e0e49603212567af320691a2a89844c55093d40ea53a69ea9f7db6e4e7f246284132b38f9ec09992c7d66ff818449e43a54659aac4d4959e91f15e4995e4a9094f29e5054f3b9474d4945783babd3247946998552152149cf603238792f055a267a1274d748a128df614649d34488ee1a55eab80c8c4fd0eff8a84a96a6908f5a8da4aba42469374a52478499666d1fd32550479be467f99c12180a64a15591e49892c8c4954265126f5598a1759e4454485325092b2355abe0aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x40000001000c28010000000000000000000000, 0x4000084281c4204000004000000000000000) :=
  checkBlock 9 7 16 0x4d6125f0659081f74da399632f524e3d50a2c8f524422a8f48c2444d221533384a64cae9090d0e7a27a99a2859bfdc2a10a71652241d32748e984894c85ea1e61066f55927071ea84acd5295042a4cc66d842a12e93d66a90828d3222543351eb212661ff3f3ad079a875bd4a190a163227f1907959a844660689a12897092a0be47e12e907749865256ab099559e6af4ac1c20d323a50a4249914e37a152ab322244d11538f57d88fba4f584a25524d02ae0e799fe79499220a3bad3e0e9a3aa4e191c0c112e19e849b862aff25299854a332f3fcd7073784a60e75bd447879a3d22e91d226b1924440e52f52285f09f8195679a2ae954a24444de1568941d5294a561215250ca41529591a2adb1195091522552f31156da8c509ea48c41cf54492a50ca45092af3938478f5449e4a32163224e3ce328954a7c152919e885225422466f4a9077aaadf65d13b0154a725499467901468e834f86f29d0949aa41ed4e7090328eff3cd669928e0ab073fd3206f4cbfd4e7d85f84a26322250910932912a72643a956919e61e68fcfcb30b3839ad4792aa52a122419033fcdf250b38c8f33fd238192782a648991f7f9e6a71b6918a779875cbd234163e53491bad0536c195264f912f38ac25d26d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x1000c28010000000000000000000000, 0x404000084281c4204000004000000000000000) :=
  checkBlock 9 8 18 0x3c95229dea20321088aa502f50af4c942e11e81ee4a79112a70e993857a063270a84708539ed5e99029d12db47821e6340a9c6f49932a92a81e51e77a0406f94a9d12a93a81eb844c9c23acea34833ca512a94a8106a93aca1acc6521414ef2022ad52579040f2a1909d282829cf6990eb508a153a04264be44aa43ce662255290d16325520282bd50a088a33354490aa711e2a826a553da3d5e44a6443d121b673938630ff44a42558ca841de6f36d124c956a95a84991ee90a92da241e6eb4793e49912a11267f895709568c885508224c655888a255240dc27fd742668f101256429391bbcde08ca86468f5a99c74a228c90f0914f942e9464a99282255222542db07350bcc318f61d6893fa7c830912f87b4faadf61deab2856b3f090c654224c1c32948a24a13784a6024d049903192a90770a864a0a12aaba45050c9d3e51a044491ea97d9e44892a1293cbd422a8348ba41e50640a849592888a06910634191ea15aabcbb3d01bcff11153091c20e179c4d0f9f8194fea73bce1338a984c952a24aff48c4c83fce49cc2513350ab2644c8f3254564682bbe0247c75966ef0eb88aa44d62292879aa62b51041a7e4a2cd325a8b553cfc4447fc7d353f888c7c41bccff26553097485a82a8554f946657d83ed3f3f4242d4fb9f8f34bd2384a262b1924624c44953238aa32466060999bd460a166650b593a268908ccbd0589824d5265093c4d196da25e71584ba436ce99284f9ee462072541d131139f83bcd613233f8495260ca794fd3323455de4fc13f539464fbecbf233cd2f13f5149f2ac9420d26146a7041e5f254993e7914e993284fcbf2343cf3093a1cbd13098cc069a6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x1002c20050000000000000000000000, 0x84281cc200000000000000000000000) :=
  checkBlock 9 8 16 0x2c9d62a7f084c54feaf2ac12779956127f84fe528f9ec1e75f4d4ab23819de9b084a8d320fe6d1327b4dc640fa7f7d8194fea38784ec0c40c7f9f9294eadca702bcaca6c4c264c640c8e1e23b190fe9d2644dd23aea6e06af3da8440c7f4d94e09d8985987ca4f342426a9127499579065380fcfe41c0cff4dcfcf62746d2a41ce7f92836a763f0944447c4fc9da49fcaa2367f5183fa74a126d6f03919090879e6af2acef3ea4406d79d36129b09ea8cfe558915b89b09b73c8c4dbce129d8aba41034d956538ee5523288a06519a66a13655123a2c644d94711549031354fe1287c541933b889151132a8d709a6ba4da29a1fe81a6d52227230ff53cfcdb194f63a1de6f03264e633fa9c24f1f29c40d0f749fcc611b8aa233d222e977a8c1b6127f86f81a6cfa8909d1278a889a74895b9fc2762aa37d81dd363f8549154dd2cce4e84c9fe36a37f91b0553fa241dcfe9d2a41de261cc509fd322267748abc11d8d9294648ac747d33a24c6018cdb4533a25521d499040a371d445354498c2bd321f53a4491d8dca4fea387823b4d9ecfc9d0fe1fd3aa31130e93ba64fe0ef2148890a447f4dabe06dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x1000c20050000000000000000000000, 0x842a1cc200000000000000000000000) :=
  checkBlock 10 8 18 0x4cc64043dba913bcd4c6af1fc2126d2aa3657a6c232553b86ea441926380c9d1903b9f43fa84c6815789f9fd0509d04264b01a7a0f5b579dd367b0dda384e9dcfe23e465ba9d4254604c93b356ea46774dbfc0652d95408f3dc9e028c81fcf72713a8ec6542af40848e7e7f3fd36f307f96cee23ee9448750879c9f71d50922048ca60e770479227b3bba421dd63da853ab709b2de467990708f264be83bfcb79e8b705bcfcfe81c8c40c2067eb7206f3479464dbae3a40c5ba4679c547590f3fe7e81831c25554d426eb753cfcdb1d10305bca4ae730b7949d4aa27e2de0683ca43acea3fe0711a2cf51208f216460eaff43c23cab114488aa3c1034dc94ab91a2a912ecf43fc26b09a6a9d124c90940cff4d9b5d246c478c641c3c8dc0c48889244e6245f651aac4fc5151d9a98e1e0318e65544c3d1eb70ce27f0344d1e5594ef313209939a3ca78788ea24812651b1032b5191d4944ca6ca381bfdbaa9074c0ce73fd365588f905a49647f956c909b5489ec7e062a61e2927d82ba42a9222453a10ac98e882d244d53d2dba5212741ce7f2bd364eb24fb0100c70f739fd1e5590508f244ea1dcfb01040a749180add5e1d246d0f41887a3cfaab5197c09d80aac3bb9d465b93313319082a763ee90a38f89fbfce73f83395c9aa4ae92acfb014d9b64624609115e3b9367d91aac91b9e0207f7396543492a40eb233fcca508a14ec645585354654b9cb713aab9185184ea8d57234be021430f0e733a8caf051c8ce73ea760ae98a84ccfc40d365586951834a8c993bcd4a2840ca374d1622a908dc05051fe5bc0d36464919fe6711934c6d466d0919b6a249d0f9f821cff3f46e029ec742467fc041ce43919fc4f5ff034d95611eab0a6c8dce4399c0ee63559fe445cf1b519f512153154cc2260a8fa6c22a6347946870635084451954cf44654244c749d4784f6068f23a9ea24874daddd6ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x1004c20018000000000000000000000, 0x84281cc240000000000000000000000) :=
  checkBlock 9 7 16 0x24e9126c32a64e103ecd4c6244245c28cbd5324d9bc4c9452452191890933234668ef31033f887c8503708e13487f4c81224dc84fa4cc1d561332b11f96a3b0329de65ba541d4fe12a5948846606751e42c911748e126cde919285512581a0e910790f38aa46889118f98d23270f392894c1e6a4944964e791e6e9819fc798798392381a6cfa0e12c8489f49d9a92b07404328f58e9e613548848cd4fa4a98c4aa6c274913e92a3a8f27f91c0d329f02cc8490c0cca0b7908fe48c1d2a065274fe790f32e870881a0c7791994de9123e4a103358a3c1d3e79a441e4fe9d087994ee3ccfe954c94ea902667a8c9fcb71322c7234da321218c8914dc8d1f53bce0288847e6a630a38f9fc3b84eadd1926a7d47c9447e6a3a4749dcfe12392a3d5223e658ca661e09b249529112144692143213c91174888ba6827d08c9d49d3f87d8fc941dd3a1230f329013e8a28fb253d41ae6b010cb199181ee8f1f79a6606db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x1200c20018000000000000000000000, 0x842c1cc240000000000000000000000) :=
  checkBlock 8 6 13 0x3d5365091f109819327f1038f9ea9ea6d2a0ea9b27a95081d1e3af55484dbd51912911148b25ea1e4a14cbbcf7231d20c70313253a129b4aa324748ac24a754bcc12947aa612b70838389b8188574891c0c81c1c9191140e6a7f047e427950881a45d29b12919305456468d89ec8e06ef12183a461931d486064d43191f81bbcf526dd3413e8a12543be0a7ac749d08fc0dd2838ef2530341dea7d4c88eaa535222951f426b538d85bd3e4681bd41e72b8aba6129f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x801000c20018000000000000000000000, 0x862c1cc240000000000000000000000) :=
  checkBlock 8 7 15 0x26c48bcc10d1f3193a275c2ab026d574f3e870aacf39281fd433d4cc84358e14ca324d8136913ed350206b94848ca4ff350fe9b132e14a8938e14c93a4d9dcf60ba9125448536489294a83b8ff234ec942752a80c256e0ff232334709d80a324da04a113d70a4e9579c0c9086f4c96e0634c9342650aab2dc2128355a75ea081b8652909742ec9427b292ae832d03d4df233ce5a9942455a752aa9021303919fdea50881c24994a890bd432942409224ac942532340dea0f2f5284912564a2066b84cb4ba13248c944250630932f507f84a553a4948fc9c406468d92381884c8c0c6f59192390923819ac3cd571f93831c8c3ac7d369111b04cca6aea5a37234466a899e60419d525a9ca464895a88a298c999aa4f2309ec8caaf3819fcfa9f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x1000c20018000000000000000000000, 0x80862c1cc240000000000000000000000) :=
  checkBlock 10 9 18 0x243132120b7018985b93b294761edb0a3921939f499828326867d87bbc0c994a44d63f8778fe8ea668e43c49d3729c9493c256e49de621e7d2421fe1e994242464e9b87d2761f293cd1d6dc0c7090610f929dd6e44480bcc9b82ec95063e83b936c9488ff034f8a1c042eaddde1371140449de688c4c4466e1eac9488ff031de1327f4793a26a8c96f0344d430f6dcfc4d5924c877a7c4d89f3fb6d3a0999a95290c0e3223f0314e84c143f8122a9386832981a261331d1f41534190a0a53a149d87cf423f034165a0d27d1034da57094ec952a2429f031a553264831a64a754c3d09093899969fc70c869e4844eaa421f35b4961908429349d54a667a0fa6527e49d3784a452194c0dea09942934485e69a9f4b703fa744f64e193259a9f60690a7c15cc63b93d4d68206b4890a7d275329289d07ac6d22275462074d909f53e5bbbc2650a0ef9aa163a137092653a3bc9b424065a6c3d1da7c849289eca4c91fe1e4841969b0f77a13353eb6e021e7194d4b704c9bdeaa90b72329ecfe029389fc05e68d8194fe54c943fc061edb093d1e22252910f548aac8da7e020ab88a3f6346d051b70f9286dc943ebd487a43054644863611b3b9f5b61ea912755607755d1c2764e9f51c0532ef2f92112182a02f3122245362426524f2916f477aa322644cc3c4ea46020c9489367d13d7a87d50c14244faf3408830854ca84811644d9f449e027aa325bc842c84db24fa910ba47542358ca7f4fc0c8c9192dd1f2329ecfe029381335d31902a100d73d3e98e6a4e8ff0187829e3a486324dc05e626c90c641330f26a3a43c913ec04264ea5b9351367f20291a683fd3d3792bd44d89ac05328c8879e47f2764aa181b6c13e7f4d9220f2f54e9051430f40c1e5ea9d3092704fa3f49a5c142849d2d923010a19092548c0c2763e27a9129e9d809ea50c3cfa09f90c151943c3b88fb863a3e93b034cbbcf723119958426572379879c2409179c24ba4eba55229b09094c3d093f9274d9f40b794a761e2147d2741f64e9595d2a65ef347d1b84ba44850a4253a4f4194772dbcca312f9ea6d353ec05b610191a749589f0b32503fa0e9e4d90f10aab494d2292ab3cc064607f47c941e683016d9f5df15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x1000c20030200000000000000000000, 0x84281cc248000000000000000000000) :=
  checkBlock 9 9 15 0x47c8cc4c8490991a22829098c90970882a4e7d425d62640dadd4c86b3eb847f1292a27d3fc8e0646c3c91d8dc050503cc064e264199f420cfa9d81d1c1f6524c84c8fa7aa0d3a0ad819843d506358633f9f4f32377a7c9d89a9f53e438424af0521e068781e4572f83a4f54197d0a994255204fc8cf30346c1e41ae061ae36834f90e997784cc6490a3303092c65071b13216e2609f4e9f6060793ea0d2308ca7506998dcf4494fa50891bbe366ec55c2ff1237a8998794e848464d72302b647094484067679494fb271054264f1f07d29e6a4cc3cc629a6d07fcb512a71ea99548424ff89a7dc243c8f9f425ccc1f53a27529266469f2668777b9c2a63e47c7d15b27083308dd4cc6421532a913a214c213a448fcfa7f8780794f9f5073b08fa0d3253aa5fe1fc18d021fd072503d6034d418c613a4053f2918cfe7d046cbf1f41a65dedb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x1002c20010200000000000000000000, 0x84281cc268000000000000000000000) :=
  checkBlock 9 7 17 0xf3033ec0453ed16528ec3c0fe77c3cf53e8879fcef324797dc444d5d27aa3b090f5938475293ec6e0207f8d9f4fb8188ebec0f32931a021d31d4a5de7d87846deb3310f8c88cc3d1b3f9370184d345687f152e91dead8788dc644887f3eba44dab60623f1907f8dba61221f3546c84a3b1926c275327d887c841fe373d4951d4d4faef8087f04be9a7d266670107aaa4ef478ef93bec2667a475d280846cfe8f98c53602929d2ef3e83ebbd5b0f2f8a39fc9b23b1909177a324dab41dd0a4c8ef318ef23709445cee9073d0cfe13e97d36321fd3613374d3410f909f69a99494fb77c04da47c74ca47a89f94c0c1e4fe4d9df1107f8d8f3011190db018da6480a9c8c9193cbec1194d6034d36873a6c39d0faecd440ba442bd4fa1d425e6da6c04e98ec25132313a08f91cd44e8750593acccab91899c8c99cbe36ef3e8929254eba448ab44964e3a44ec95013f83c913012b5254a419e66e9779f61e5385499c1fe3725101494fa495368c9533b7f84be6b014648cc6c25e89aea371f2028cbfe1204fa743cbbd274264a7d0ff968ff849de42513191237781f4a23ad1c11f23a4bbd3a8ca13010494fa7777a32ad7dc543f88ec65279288f494930da9384eca66a7f3e846cfa48cd41f65299a36919fd194c9522467f03ca6c9d3f93e4643d51d479fcc3250754d818c7e8d99c9d063919e4fe7d07d3f93e4e8770369e496319fe4699818990793a5199289693b1f3d5194ca0c9aa4b0f1153e86753a064ca6c1ea831cc7f4caa5fe0fb0f09ac3d033bc9c3e932449023682c9d49996887c44ff454f53c894c553a7f07fcb4798aa0687aa5f6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x1800c20010200000000000000000000, 0x842a1cc268000000000000000000000) :=
  checkBlock 9 7 19 0x10f3b9e41e60680a229f22287880c7c7ac44f20ef118daac3d6222530f80a0ae711d4465e21e8dcf51d55bec990ce406364a494a36e7879034c824dc28ec650f09f40c6df74d27a2b6067a9ce2371d06d749ea9d23e16652ad10f2fd064a0d6e701967a35c3dce0e9449ad567711b0e982a23273b90608994c9cd69f2361014e964893a4794f9fc748e9819fe27b1b8082ae3701074985570f3fcbe094a7cab9e90142c6c6721e3d62223749809e5134127a25279819ce0ea94c3c1e5298d8754ea7c9380ccd253e8429dc8789ec04a1909f48c865136909f6026d0770da0da7d3bc04d61adce7f9270793e92736c04ff4f83ca7cff1b07a964be2ac559265f3b880a4c368809b4eeab06d7487f946027aa7cfa9d4c92713e0ab9e93a693851d93c651107d4e9230308910a49c80cbcd6775588e91d09d9ea3a7713d939ae023e95b5b11941ccc18e3a25244994fa3c9fd3f1b7dc8c1b5ce06d2763274c04ad1293a49d919197f9864a22455ba52504869b239ea4ae712b48e9209f55c8ce774c149e882a7e469281e67b4149636ff03ab9e461b5211332f943493c84dccc4784d96477739a42ae46792662674991ba53a1b45269a1ad57233fe37013e894c9d3308cc9e529321c549294e91e3caac9481b69b2707d3f856d364e9d12993a6618c794a4ff1b4f84f06d2a477a393e27e361265f27d3b2755c8c8d87f4392691bfdf71503cc150f07a9e60a9925e9185f4e843a24a13cbed262468dcf44a4f3034543a4ca12b2fd05233cc143d4f23d60a9922244636476320fa7956bed3eeb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x1000c20010200000000000000000000, 0x8c2a1cc268000000000000000000000) :=
  checkBlock 9 8 16 0x4040faf544849cfa632027aca6470908dc45eaeb10e4c9ba22add70bfc1ae5e0f584c8c0f5919ae1327064a266e93c6cc623284a25c21ea851ea6ea744a506890da870b2448809b612237233ad066e9f4fefb08ac164e10593891c647d8493263759fe04cc1509449bb1370cac3d5fe80892c543d60aeb44e4e1fef58c8dd70c841331b7fa120dafb3fe2a879097589909f99a1421f3d32badea12373c242667aff74887b9cff0739b62a0c66d749eb09073499560c655cf52d2e89f36bed12087a4c9f8abec43d263854e0f52699532ff6e896847dd31d75c2453a12265570f11d43e7a1ea77070a249aa7495baff958ff14e236997f8a775bd52521edd90aa40f27d09bd6cc63f9113c880d3d1f41c241f719a883ecf4ad70953470f2227474c8ad7da12eb047e6a999693a1117dcb49d08ca665a3e8f2e1a3b741ba771f6b60da8906d849f4d640446d22fb1125703eba4fb949ea6b93a3e06ea663e831dc0f28935856c263e638c892c2432906751124eca463129424a28289d4c836a651211fa8b24795692c4e89d9293706d929e5092523ca76a27d3f91b0918dbec7911d8c9d27ac2419506245ba9954c8d3e2a427d328907554a0a12d36c1454a6426e0a4095cfe2640fa798281f4d6834c9fd3f1f0495d23ca327521cfe549c2246570ea32a7c244d6a9020dc31b96a3b4704ea7c89474a9464ff1f4cb75ff03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x1200c20011000000000000000000000, 0x84281cc248200000000000000000000) :=
  checkBlock 8 8 14 0x1039983cadc94a4c9f7dcf5090fb778f32dc9f81849a667e27e9789f8f92cfb84c7421ea71032dbeea212f799f7338488dc754510f8d9741272339c9aa709f1bc934890316c77c6e3afb9ea24849094e85b9d439e36a714e13b2918d264743fc6c8ea756efb9ea5488881adc4fe22937d81d46f44c454e1330343c5b9238793ea721e266361129f81bee3a0ea94ccc4191e0752ca0d3efb1661de794993e994ebd42267a27e364cc87c753216f1143d4e09d91d3416f3f4ac971d4444fe3b1f04de5f2b4d49688c5612e911b4ce0e08fc76a33381a1e13e49c1d1301953f3f81a1f1d049bd4f2398d61e4da8d869252f54ec6532133234a54e27c24e1e27e071d09d8aa1e8d90f9fca5f6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x201000c20011000000000000000000000, 0x86281cc248200000000000000000000) :=
  checkBlock 9 8 16 0x1de831ac4293a267090913b9bd2a5b12a13a99798576d8c67f23a1cdf62150f37843cdf3d475092ea244a93d3381ac4a9fe7a99385257f835cf41ac7f31bec266653993a996d91d79b744f63e46c4849eccd252893336bbcce0892e87936bbc813f91d077c7ca24f5c3231c2dd06d374fe997f81e5027f0449d2811128f99c243fa65e61fc378e93fc8c3f83fa04de890f34093d37932dd6da6c3190974884bcc428eaf511f92a12e99183a9bd090476a3093ee326d4486d041cfd1f29c9444dc2fb6e88ed444ca12e91253684d9d5ea23f250da992750974c8c4948209d91cb5eb071f61944ccfb8c9b6a2890384d66f2665a3ec475f66d27499a88799b49fc749d13a40bd49192b74fe9f0778488310691084bd4b68f2744b5094284a65a4e96cfe12d94cf50695048ba4e1418ee6d9181f6f54182366396a449d4a9fe0e046e532d4892d708e18ecf496ba41e67a48d113865a8eccc1fe9f8c841cb5d27ac2427a9196832bd63afb44adc0ff290fee110970bfcde11f9199c3863a7f5b9e624a7f04ac24feb73fd3a1dd32b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x1000c20011000000000000000000000, 0x2086281cc248200000000000000000000) :=
  checkBlock 10 9 18 0xb399a3e1b72f8a88f25b1f73c2447a7ef302fcbd1f499661dc4497d570722a0369967e5f23d2624c13b2f499dd5624db6fb11125288c4d23849e6102f304ac7c769309527adc848de1bd221069194c6f4da7c1298c9945927a954984ac246f5bace0e4b48a96c4b6128ea2227e0ef5065369ea0da9383a542dd2246612384da4663a7aa24948225b74324af38a93f1069f3ccb783b75f64443853e136dd798934c96e91c1c2dd66225b62269f04ebd66b238383a62b3f24a4563248c27cd71574b6de63cc8173c24454b609d84a3a83c8dea12d89c8c64c1d2a0f228f3f9697413f3536ccb1d44848c5483a26455e69f10791adc29de62de26db6ebee4e7f09b12237448d229537aace7839fe1bc47cde6d055a75064dccc254e936a46123fd4e092d4e3e2431f0dd8f9bc4a9334724653074bc1baf54484497e7efb06f83adc4a912db1098f9070f597a3f095596e27f0953b9c4d85bcfd4e6d89b7096647c6ea9c8313f41acd32ff39870c1c1e532ff077d04de1b532e70fb20a120caff42413b3596c1dea22b130997fa13237486508ebee529da125d1098c9b5129f06f7f837c24ff6dacc41d2a7a8ff7d87aa7c244ba892ccdd1079e9f63749612341cc65d48a54deb71660db3abfcfb8e88c9d2e71128cbec9fa4264966ff3689fbecdb6ea9cff1b0444cf332225393284ba44492327f0914f1574d34da242f50e9539325f0ce19d265b9330702163695379d24cacc4468a7a818c752acfd2b3d54e8912619c8dacd2a0ab8d926911e5127488f2369507f48a25f65d9e836c9459a2453bd40b34ac8cceef08cccc49bed12db07facce61ea670899cc939ebfc5992a08159cf4f544add4f3f031aae46246ab4a5663d43d65eb73fd4e7d9232cd331b0ee167332669fa263222444aacb316f1f0b38c844a563edb74c263a20e48cb341e13250e70859aaae1213583967334cbd42ae462ad660ea834ca2ae94e859adc8f4ac2325b1cd1e59b6c9303ccf477498db47c943c8794e895275fe0ca8f2cdb61b69d041a74b2933fa649287f9cd2607f41adc274fe939a83f88eccd2939a3c8311e1e4fe4493a936dbec4c823695319673d112939188f0630f5399273f32a242373f8ea42955b8598e6195333d27ee17fa9dbb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x1200c20010040000000000000000000, 0x84281cc249200000000000000000000) :=
  checkBlock 8 8 14 0x1fc1d3093fbcc056c8d054094cfeb723c0749f5e7033f81fe121ea8f1fdf7035ba5412347ade66106934c887095948ad1431943cfe931921338ec65420c98e9ec8756addf6ef05696cb21f5924c82d87da073341bd4dd0613ed024c926ad8c9030f54a9d256c242125b4a9ba56bed6e2523cbd4ad04190e4624733819f48aa32fb265de2b43d66a952063bd034a8dd3d506fb106990dd3a50607aa64965115ac9358ea7d3fa7c424fe43dce1092fa1f1902fa0c793e9fcef26526081568f384c64991f420e06ef1e62126d3e9fd3e24c74a0a94c256eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x201000c20010040000000000000000000, 0x86281cc249200000000000000000000) :=
  checkBlock 9 7 16 0x70bcc41b6cef0e930877ba4fa3ec7da12e11fd2a6d9ec465e670890bcc8ca4aff3c83e9fd2a0f2773d5b6dd06d0c940bccfe4381ba793fcf5fe0f29f9ba7f6d81e4fe8115a749fe6d8488f93c1ec48c7e466ebfc7f81b50f3f48e3e3b91e1fe6d41c15cda4ac8cc93fbcc0fe6d9f82b9fc6723e46285badb3ea6c47d921339f9b48f8c8374db351196ebfdc228e7720c0ad84d34a6255f67b1097a95a20c41bd48f3a4ad8c848beddf23079c9e4add2d81b55b3303cab4da992544a4f58388fc251d369ba7d0996e85b1e55a3752a3e86dbece92522c9f506750db3fcf3418324a6ad3d8569b41def52894c7b106990a20da533d4ef419927d9183db248319247e520da7d264f3230ad91902f383816d5a750fa831dc488369acfa7944dbb253fa7c4764a9981fe269bd351f1fe949843f83fa3e919fc248783ab6d424a55afb3d8289fc1fc12a85348f28f2b4a25b0ea9b0ad3f86d204c21fc30c7e120254a25b47d5c913bdf67b9188f93e8783f9dc957dca44f85094cfe4dc8e0eb721e0e1349f509339093f93249448532e10790f27d9e9fdfe2327b10620ceee10284a655928486461e5fe573e9fde60fa79036bfdc2831290ad8c9c309a883092e4a5b016e4a552983c9b448cf241c94fa7f4f80e982a04792992b2503da54773fcb699820a812992a5b3fc256eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x1000c20010040000000000000000000, 0x2086281cc249200000000000000000000) :=
  checkBlock 9 9 17 0x2133f34aac8f3744bd1f39cfa9b20e44d6e0bf1f73acc1dc59ba4953d6127db6c0fa9f91820536db798465675309e9f5b60da994a5262cc1e62a7d4fc8dde092bcdb659c8e121b6991b70989829883125649acfa1adba1e72590a7c3867a06b3ea0d3e2856eb383841cdd41a2b292aa9f9b42471923b154984062a8c95b234fbbc1094fc8c9ec54fa48d2a509136e9eadb7d883b248484cc8c937d877266dd838899e7250f592ab4dd25491a0e6e9f6429f12373820ac929c8d3e08acce027d2648c8f62862afb49bbc0dd9ec942667b290f36ec55f61153ec944a646f51eae984b6c1012dbcd023c9250f235a7c1a542a0a4cdb3e827e4615b3f7996e5b84ace4e7f0db55864a0d2310e08741bfcfaef4253603ea0dc2ab3bcb7598839ba69226db0e72acfa9b2dc41c25626e1559b65bacce64f8c9015cfa837fbbc255b6b7113838b60fac90fa569e45696e461133bc540a32935b24a626a593a47a8953d61283870a5491bbdf64106b77a6a1ace91662a4d60e4d4da7d41a7c1f5099181e55a4ac249186b419f53e48d6e0f53ebbcff6daccff1b1ba1652626684a42697096e2544189ecce464cb9c918204bf2399836b9c246672306d99a64fb3fa4c0244f54796e4b232669330adcab778671159eaacdd2463d9ba3b837652fb2641f47fb7696939dd267f1232d8fe9987b0da3d9fd2655bbc13339a3e4a202778488ec4df6b76d8949335f0429cd5642442526ab3bb9c265fe49a762533326b09265cf191233d894a0c36d2339e669311f3d9f4ce4cbbc15b33498ee102772549384adc1dd6e3a5b67f8770772c8be933e9fd670f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x1000c20010000000000000000000000, 0x84281cc249240000000000000000000) :=
  checkBlock 8 8 15 0x42414ee748e2223f233ce129b07d3f9334d96e16f0f21cf353c84087ca4c7234a84c9fc4f5113a9bc484fa84bcd364393d3d41372d9992984a547d87da1e22ad5bc0c2365d44849c1d033e891c56124c821323a7a5e4f7d883ccc4a60e1eb099198c9da4d033f813d3eca60e88bd41ecfa4454edd079358359e51ba08dd40df64c98c206897d9325383c9ac933e888a9c996e9fe4e4cd291261fc753e8dd4cc1c1f43ec452d3a88fc8d330323e47dd225a3eccdeb094d87dc0c83831c6df684a5484ba43ee0684881bed092ebd56e9f22a13f030319153efb11143cdef504fc6df6953a67a10337837c0d372309ebd6221ea7f87a4c07dcecfe631f69388a069f3e824cb790c8c21d6e49c455aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x1100c10090000000000000000000000, 0x84281e4200000000000000000000000) :=
  checkBlock 6 7 10 0x225022268959a8c9b04fa8e46599250ff91a8c96ace760a37ac944ead4b33d82eabc1ecde9d07b4ead5370313a06f489de3fc0e660ba9b2063bd364aa74af040e6e6d44936a38b847a7c88bbd6aeb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x1900c10010000000000000000000000, 0x84281e4280000000000000000000000) :=
  checkBlock 8 8 15 0x446569312613a49baca53eb6c166228e82c8ad4ac44274979f95f1d8f92311d4aa5d1324c899269d0a7bacfaaf94aac4a51139cde92895539114ed8eb304da749712f11475b6222870a789b1d66ff14d4b89326d5e18f0f99a6a129579f6225a82467b3ecac14ab53e891c7d3a9b2ce4b03013eaf2464a5369d3d92f252d60609791c3c12e4895b4914e9591b1caf5582226d53a2f23215035984ea6caf0c791aac274a7170834f93a111216932343e7ab575c1414f3f4b91f6384da744b95f3d4763623b1b29c53b1d6611b4b95e4eca49d94d2764673c96061571b43c9991d8d8e753a5c29e7da1abdb701 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x1100c10010000000000000000000000, 0x8c281e4280000000000000000000000) :=
  checkBlock 10 8 18 0x10a3eb9c2671d8fa2e126af22e8da7c953ebac5191f0af51c5db7010fa4b58e4a81be669759831d573311b4f98e7d0c799c5dd707036d1728dea4d4285aa7c27e768922ebf254da092c7d26c72d4123297592549abcfb0309729d8e2b5d60af9dafc44844e8a4ce9b2941525474fa53b1d262b48902d522799f4f65292eaf12ea711f44e0687844606879351399888a1ebf9294e79a4db610a37a4c378934495a14f0540a5d660829f58f3b14e15f3b49bcc5688bc4d3e44d8e4b48bab4af81a8c0dee73ce565388bc3c89a7d4614e7b24d8eb30ad8186f1f4b522e5ac4c8ba553e1e697096c4ce69f1053ea5a936393313f1759bac25c9556a3a18e932665aa4a970773096aa307d40abc95879e607d4485aa252ec711f56a8c1f54a4babe06db31c9c2b4891ce9f8b8a30b503dcfd1e53927059192724f010af5ac1e2a1ae2ec779911041d5e834f882a7d47170de8b891c5e0a0933ecec27caf4150679c5e0ec77592506d4e92ebf0a541abc9691708bcb49d83a0d3e03ea6b074fa0d5eeb09d5684ea9488bacfa096a0dd6c79985fa764a930529b4774184ec5d5aa3818f31254f837d0dfe29de71b266eb03d4858dc5e3a087214899bc5c44a9d01368409131756a8c1b526448895395a10e6f1e6a74ab1d6612e5792a5d093579f45a8fa09d40c9e4a4ac3cf313a222af3e813b1746e87290da3e93b1f4184e9f41f51794b1d2a14a7d2549714f5292e0faa55fa764b030fa1f64a9691d1e645d06a711d52a8c8d92d51a3ab3a1bfc10aa329e366387d5782ca8d3a47c57c0c2bd47179ac05b67f25a568db4e8910b69d2bd060a56da74af8082cd2e5d03fb6d03408b29d9283a84ce225d4acb4246924452a2555a9709297522af082bad2a03aa5523292960640d17454ff6da74de36c8120c33a5423f034889f1298ba460e27cdb23f0320dd6af20e3ad074a894c150113f3dc9606081c94fea53adb69d3e8ad08156a8caf5381fe7e247258f8838f73f8095e7d252123a4c7c5992906166029d04949194c0c1fc731fc6c20c80c1e0675abcfa9f047e927d2740ab3f2bcfa14a35c7d3b258189a9f6228ab6d6a9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x5000c10014000000000000000000000, 0x85281e4200000000000000000000000) :=
  checkBlock 7 8 12 0x46c37c0ceb06188a06db05d599e4a5088b6d4e8904dcad0384a5436cea23d0244846d665291275c5c9b8752043cacca592913033f8db021dfe3f94d663edb67903face4a7da0a84a0536a30894b8f213f0313eeb2cc13eeb44aac3c9034bb6cc64a84ac5c8708f8b93e4abacfe2ac475fe55acddec7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x5000c10010000004000000000000000, 0x85281e4204000000000000000000000) :=
  checkBlock 9 9 16 0x8f88a12632128105d2da549a88dcf488a55de06f8da124f4ef4ac45b6ab1119a93d2529ec9d092f8854a89ec450377a7c0632fc8e6a20a2028f24cb627b1148831a3c9387c8dde26c4f42373d31c45099a8834da7c48d2614948cf60a9484f6932345c918754d9265923e9188348e369f88bbdd63bc0c283a8a7c244f6758759227b11d92c7d0191848c1ceb8ba6c7786323e81918184f6911fc91a3eeb4fa4e064444a52303053c45de3f87f4f82a8b27f1ed362933d08153c250348c8c127033fa948e85597c24e7e8d8a0cf51f91bbd178887f26e12eb6dabc1372b4a8ef0814762e4f5de9b758931d6af3bc2468bc96027f86f24c47dfe91a2e5b9988bc75d69b8191b204758fe9323619e1e05988cf5d618c930ff42c6ceb3f887c8c48e027f215de950ff8d8670e65b1e60624c3790f1b3f844d45d69b59b044767609187a12ab7d96647423e3b17425d6075abe3f03424309f7176d8af1293da448522484a1e9310a1b6af40c748289f245f659893122ab27dd608149c0d096d98e4e2949d926b3182fb23e23f038e893a6b4d13e4ac762eeb14e15d31c5c12abf819fe7dc754a2871d22f0975b6cfe1fe3fd4a0798ea252703047d271d81baddec7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x5000c10010000000000000000000000, 0x85281e4204000004000000000000000) :=
  checkBlock 9 8 18 0x54897016f1b75bee52a94a880a0436cc7479014084ce229b549d410537accfb60888a1d52951e875a66549bc638c15496efb237014150a0ef8d8db08d9832b36e669b156ef88a526f06d96677c6dfe2ccab8787fa6c2ae1eef8885192ab309588b6e8b2504ab04a34d927639b6fb2ecf411f270db34a94a92091707f8baa41278ba12917584d9fc55c1d522dd827503fd6655c5d0928a152a24b1f11226707117a4c9c42546b742acc4d6127f842c255e10b091493aa6d46db22e40c28e071729d0993b1c08937a14c610344a6cb706f4d9175bbad8263a5453899d262e0c7a4c95178387fc942cd8e51899d25ff1781885257030b3518999472347dce81b6e12a9268b706da8d371712506f4d96eff1b7298f9291669524e2bd469b09b57844c7d46488c14aade2f030eb40e821de2e2065998f2545e9213359a067598e8b9bd2b0709120824f236d95697304eb4ac24bb2d08f103609669b0f6165463bd8e650fb0fb45d825d2ca243bc8244a96ba006d9f6c747904fe3d25cc134a945781dec73788da8df68922f0126a166a3eca71f6eb224b31254994e1e546c70a718c81c14f613f1775abc25db606f4b9464d5991e850613ee823ec81adcdb404c603ed36c12be87418b9750207f8b9f653053d36b281099a3c83208933ca94758ef5990614703103759962e236830ca8dbaca5305f68554877aac6d86746dde3facc4b54a215dec710311b319fcc75992e4b48539aa4639051ff171763609331964215524d96e4d1365d81895c5dd6c103794a5bc6d523ac24c9f99c0cc70a98198f3b05bd05071760bec5586d9fd8e051599fc87548890b72a49ab360a9d2b1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x1000c10014000000000000000000000, 0xc5281e4200000000000000000000000) :=
  checkBlock 9 8 17 0x53b6cea7b212524559666dc96427922422566819b61d4891e6662ce1236c2acf336e42799294e0f353a126d4a98c758eb24e061dc84a5489599fc1b66f8194e07facc81b6cdf213c840ceb094aa6c5988ecf61e1ce9b24e0610eff39c930eb599370399a0a2ac1ff0336cb3909e4959283681ec2ac44c649c8e1eab53bbc4f8e70971f64adb0eb3088ebacfa9f4983692f0302ca56060f69575a7cfe1f6eb20a4947da4a551d67d81a4c7591324e1e7daadde06d2aa3a84827cc3253ecf70320640e2e043bbd271d7da12eb5b81f69292c847f105759050f72581a043ae0a7f894a0a7d3ec1fcf64bc9606ef12e25c92c860675b6c1d681c75f61037d90612954da741d4424be7929d2e23a6d23afb29d12478890830f4248f408425ce4953f170eeb309f2043cacc90a949d92c0cfe3ec10eff1fca6b30a5222fb47b6c3fc7f599d639d4e40df64ac59c0e12814da8c3d8e61670f40c1b70337d24908a53cc952e09f1b67da9cda14a4fc4cf289111758fb51a3c425e6818b33acab838eb8fa5cc64a892c0c40e0e23f09254f6eb111818eb4b912206f324a6f4aaccfe246fb0f23fd0e3ad2e4aacc0f6a74a81ed4f2314f054baaddec7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x101000c10010000000000000000000000, 0xc5281e4204000000000000000000000) :=
  checkBlock 10 8 17 0x1dec7216661dec110ac77da4a12eef5a87da8c9707d9a4f213669255823bd6a770951124a9a5f65aa1410f4bb6cde26d6ae72ecf451881a5c43ea6c730436d82a344855a5d2a0cb152372114625ca722ec144848d178494edb2ccfb4acd4fe0832cd828924c48d26c725c2cd8263863aacdb3054e7da55de42484c0cab09f81beca78e753a8c28cca4494e10b092266a7f14e11b3fa7ca760894c8d8eefa69b424b0f5584d47a633bdb6206ef36d2640c36d1b40e42ef49c499fd3e0fe3d1544953e0ee5590c1c24677909ed36077a7df68315e16ddeab09ac960e529353d892c0cfb4251b093cd44d60e91c9606af4f857cf52511b40cb289295de9b5a8931dea71ce1fd2610f7390b3d4aacc8d83be373d1176d91781cd67622edb2cd0302d606778b9ff5d0af6d9174a4db81cd4073818fe41aea564a9b60821e9327d5723156fb0a74795640d26db07b79a26819f610a9f22693558415567dc8c7dbce7b27092bcd031ae9640df622e8f254932068bcd5b67f0224f6b323e57aae467dbbd8e7d16a16eff599de28df66d851bed1349809b3cb6e2e286db7da8c779f6b526a28ca1b6df68da26c19d814ec72d67eef0c7060a24fe2134b4d94ea38b9dedb44e3e20c10a7b3e8f32322f1303fa3c9b5189704dcfcfa53c8c9377a26db5793b22edb3eca3044b053e528608af3e9f73b4984bcec7da8d1b1ecc7271096395e08932c6d092bd461b7252433b9a88da247d25427e36224f6b3939fc3783da4d8e5a95eef0814b8ca579825a87db052a2bcc10909ecc1579f451bec3bc4f8f6af1fc57c84fab59d881212a30faaf25422e9196cfa52b047dad4255824bafc21cf20fa7b579355a82d4fa4ada52960d2c409094b94a9f83e9ec97578951f582db92a6c225f60f25d2153e8f89b5788926d6a2d48506f33a5582b781c740af3ec0d2609a9b5070301f9dc9aa3d461b57edb27c6d849bec0538f9054a91b6d3e7d03dc0d262067b6d881a4cdb5fa54fe276fb05b3796a304529fc304b2b5069528f7213e87d07d799ec0df4d92a5d030303dbcd1b3e87d9fd1b8b92e09773c942c3258384f608f67d81a542060625c52c9517077579f6421261bd5f1530499a069503bc0d4a609f4fe1f67b294c10af0eefb8a9825951b6d3628c1ec3da04c14dc0c47a7c81847583034da556e20c2d52e3e85aa0c7d09f3e9ed5f230ee23a73a4690c941ee467d12339cfab54dc0c3d88dbfc7b3f90f5b89dc751b252247258ec0d3655bec27b1b2469b23c933f91b4ba1e09b8ba3c26c90a1e7b919267d57b6dde9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x1000c10010004000000000000000000, 0x10c5281e4204000000000000000000000) :=
  checkBlock 9 8 17 0x60a0a18f0520b1153c7cfb20a415364d5056383f9440db352cc45827d22e2447591b22f033ad367d8383f9f42de06917d8eb01ee071f3ea6cb782a74819d63f8db3ba4e1b659bfceb1339085bca62612e7f3acb32a49b06d9d6914d9d448ade3f030821665d5284dbfce72de668bc1cde31c448b35496e2471f4dbfd2753cb48e823a8531c3c157118eace360e610b1d59aa49d898475661de97152b355c3db636c5591b4ad67111116d854c3d66ff3ac2cdfe97a6a156691d69788c1e662361df2155a0a8520e82842acceb77b1c20aeb4f95646c0ee739d67590c1d054da74252bf6d89499c85598599060e059878feb326e22c13e8349024d033acd1324ddec71b61118e9fd66a90319ec47e3ab712ee716e3f9df05598c779b054e44c60c3c1cd523f889a1e7d4ea4c2144da74c77592b6084e8b760c3e771d156156ef1f4b78d8174d33f46d522a4246a9214d33f6382529b399f51d16e852a583117dcf46da0607fd1db6559e65d9683fe5a4d5382066f4d9e72d488529225d1f42455649966ef639090919d6122cd4b2d4f42ad22a296646c81c263a2ac9593683c24b322e44d566d903206a5599be5a5d5483acb41f62d2cc743bd664d84a53703514c73989339cfe7d608ab033c0c733e9f63fa6cb707b3f81de1ea9559035b8969cf1b1297787b3e8ff034dc8c8791b43ce620c798e78d9cc1f6423cc6f0dee748c0d365b8205273545c5fbcce7048945365f96e498f7033fc1c5b877a7cb77d8424fe9f6d83ec99c0cb31d4241fedb3fa3624c48e673f45c8ba4729819f536c10e6819038e81ec82db10f3baa42066f2d8fe9b84a5d3b25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x1000c10010000000000000000000000, 0x10c5281e4204004000000000000000000) :=
  checkBlock 9 9 17 0x126551f681a4452848d3f07558936dabc0db39c0d2659b0427c63aaca57d9b6b506dabd3a47c1ed8eab489661b679abc9fb1c3ed3f072cc39a76c14982ad3e6dc7c27c912ab1c0e68149b0423e9f18ef33d9b6b531c9c2bd8e0af81a0ec727c4fbed2615e8f15e9d0c73c96a027a7e9e5fc0d0f3fd3aa5043d3abf2bd1e43d26c16d820723639b69327d667f05b1fc3da421fc5b52c7c1ee7e73a06061fc0d3031dcfea51edb60b33f1fc0df078ba471f0ee7382373f39e0e528fc7781a7c1fea53f83f9ac166527b0349fd3aa581b6d6a2464cdfeb322e4cc593fb6c2fce6049c8d66591233fe66812d820f178f9dd6b036081ae469f0b583a220d707059919ecee608f31e6106910373bad6467b1225a93e40a43073063f031e63cc524595aa427b0518fb0606db57a6c048cfe26ab13f0336d5e2bd0f40c3fd366d9573f4e8478f69b2ac23d364f956b5126c703bc151e0f69d6d9264d81654928a6e06af13555929818ab24d8e11eab5ad06461e566274266ff444fe57847e725b0ff8fad6069b60840e42790db26ebac11f6a4a42b515e0eeaf6d9f6121819dd369d52bbc4b4558c77da14414d2b526834a141a50ac70eb4f8a4bad8e1114bc6db691136c118e1116da8d828e8851360ab26dd74977c4522fb2e889888c3d057798c3be2282a7c9b01e526919490ac711175816c8531bad562229b1fe88a9db629d8eb50c73990a3cc1fe1eb3538165f7114db04fa89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x1000c08014000000000000000000000, 0x84281f4200000000000000000000000) :=
  checkBlock 10 8 17 0x84c968e12f0335a3c81a7ca720614f492069925d3e0f335a3c88a7c3d5f6a73dbac4483dc0c3ecf2894f9222243d8e674c3ceb3cc0d7333ec9a1e64b034bb6c23e993d8f34bacc7d8531f4e6226794f8889cd4e10712944c4d2539a853229c24707a4925849e499123849f62647553a252e0be1be66f548aac1e64a4c9177d94e11f170799da7c13f0335bcd1322e226794fa1287bed460f7230bef3598446667311f3da5c0fb89a3c9739a7cb37581e5427d0b65087aa9c899e46d3782ce930711550a5b1329e462265b3d62289111758f57da5c3c8eb7aa455644c7d9ea7303ca84fa991ea911f67aa9c0be791f8fb40d1729d12a312587921132bf1be0653844c54396530f29df6976d98c7d81e4c24ca1325256060ba42491c0c25a85e68f29c870a125e0e226a140de69f084a5e0640dea45cbe4c92a082a54759196cf5539edd63ac819e445c6f93a243cc295118ba1dd6a103cc95e67f8de971d62d9d21e6eb848f3308f6223130672d9093dc0cde95599fc3c9033ccf607935c95461b62ad465f06f55946a70a53d884c8ca55196679448790daab29c3dacc5395659c85320799566d97d12529b484840de66b47c59a64da2cc99bcceb36e42794b8eb266db059a1cb2a110e1ed1e444ff53a245986f899071133ec854253a642243da7ceb43848de67b0de3db6d1e07f9cd66a129422e7b7987b3adb68f0a3a3f458194299909e42d87d10335a253e5283d86f24aff59c0d326d0599570929d124c8f2206990f35596675c24fb1321ec99aacb33cc94264f6a73687a90328e52bcc99b6e4a7914792a64a790a5caa13f031e61e435a473381a8c21e2679acc8b889a2e91c0d46fb1494790e8987a897a49f689ccd1f4f87dcf484a2f1f3d847d428759bac759f61f4509bd234c86d07d83c8c7ac4512ab29217c879f4fb5194a28d4e07d7daad32243233ac890cea347881c941128f1123cafe0687cccfb13f7da9d2edb31848c77033eca722e4453e53840a85037988fc24fb22e79a9c993dbac4cd121e614a88a1e2eeb50879ced2eb33fc643e93202560aa725cb71111f4bc0e46079819ec4391f3d8877dbfd46206990792069528c206798fa64f72304963f03394f6ff598eb06f8984bc7c16d4e12a4b96e3e3b9eca10faa391c3c2462a5984bc9dd69587b07b3b9429928c2663e53a5c9191c1491a2622443a8d420f2891b491055a3a1c9588bed56ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x400001010c08010000000000000000000000, 0x84281f4204000000000000000000000) :=
  checkBlock 7 8 13 0x4967612aaf47d561de1f23232247254655609f9b527390c14c8b39ea3e9502ce77479ca860b130938cbcc778499bcf24c9820972abbe6a48d521672b44d422643d89907b77c8d667999caf09354932c14a8879ac45cb624d673b04fd1d8259c4d2b16649bbe320fa9f2d22427d166959487d27697077d1ea2b323254b06669318214337a54a159c5deb03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x400001800c08010000000000000000000000, 0x84381f4204000000000000000000000) :=
  checkBlock 9 8 16 0x12b0553da64a50950fa4ca267a1532b9287fa5c3ea25eb512027a82c86d359f51214c7b4b85d2567d1ac891ed4a0966723c809127b919e41f465a69ea1f52352abc24705499fe0b6791214c889083579f4f72323e23f2311f919e656ff81a8c1ed2e1ee467f83dc8cf24edca0893c9ec8739546fb1057f82029949505bda1f1f2a21e5fe21e7d49436892dacce194f29991c0cf644c46419e329399c0c4a881c3d0e07981a27431ed267d2660838ca4c466a23c9ee06999dacc8182856a8f07d26606b34384aa5c12e53bed059e9d3233d8a70af9e9321332b4f5d24a5eb050793e80f33b3ecf51f7a88cc8c0ceb38c9eb51998b34cc0d26eb12512b3b47c8fba447dd21cae9152892bc9f9ca57a54266762ce3e579eca39ec3c1ec3bc7e7e93c06461b5232cc2773d2471fa18af51c3e2629c2567b052d5d624e89d3450923a6ced1104561f5188a1df6ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x400001000c08011000000000000000000000, 0x8c381f4204000000000000000000000) :=
  checkBlock 9 8 17 0x14a9f12e4b503a3a66db3cc930fb9ebac8b896b6e121ff233adf618c47a129f11e975a85ab6d2344cf39ba0c48df61f66345db67988fc251175a9c28e2e28dfe0fe8fc0d0f3fceb499e6b311381a22146ff538db2ac55851a7cab42cec3ac832d90f03445f65a88fc242d5b6799d73708496ceb3ec9a0de7dd1d0a5a836d03093ec871026f2d4da83088cccde1833d4cd294b5f62ad6b130eb498899f65b968ff43ceb8fa22a78ca24043a4cffa0c0e56167034c86dbfd4e20625db6c17d84b9d459055c8d5e1034bcae125997449a228186b33881a4cb360836e3e36e0641849b64a950295b675c5e0612a36dff3345d0f093448479ad0612b59bfc94b6d2a0d6b33ae2e1feb311edb92c0cde1461073f146976dbfd0f3ad4e10651a9c9f2ac4393e3fd4621e9555881a0c0ffadd44ea8923c3fd03a8a55b697044a8c9596a9423e2e5593e2ac9f22e8f3cbac53883164894f9fec17dbd45382ae7f1336e1e79812a9995accf327e44b6dfe47c1332b7facc4ae2af30834f8f3919334ba2a12353c7c55c4512db12b57a3e02ec7e828988bae12e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x400001000c08010000008000000000000000, 0x8c381f4205000000000000000000000) :=
  checkBlock 9 8 16 0x101494232a53ea4a25d333b2022952a7b20a22f434ee2612b1709ed1d3ba0a12933fc4a825cc33b439fe6b02ca4e4a2952a7b81acc818b38b92530830526af22f033e96a49c92c0e761ff191fe2254a5392ab335903040c0e7b190b382a2e7fba44fcc129d0a0b28f2fd5e0a58bd2e07013dbcc4667696860c5c379fe79a9c2254729a7c3d5fe1fe5b4dcf54fa5d06fb20a1338fc0d050a79184a9ed3efb9e89ec144468709748fb45c45cf353a6e7b1e6b308bcd54a206f34f9ac47e127da06970f34b91789a6e4454e818c87d147819034aa4ca73ec53a7c8c881d1df6829d3177abac1f6899e8794264a0fa8f14a4ba4e8622653a24a124c9713d8192657a7688942818c82be86e946427b4357c044b859204e55090afb226284a3c4c818c8a1079529f64a14aaf4243ea8b1980c0e9a12e7521424cb27287db952ea1226952524a53d3ed4227b438083aa7c8523c952fdd214a102a550c5d098c8f44791210ae92250613f1f294449be020c19e985092252a5d0a3a4c892c8466073b109309f629607179a9093a52a7d2d88183eca6034349e4214f1f0a799c5c4666623e2efb0973abfc4954a44906758952bc83106eb3084abac255d644974de4049511741bac893ec0deadb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x400001000c08010000000000000000000000, 0x8c381f4205000008000000000000000) :=
  checkBlock 10 9 18 0x8fc94849254de1e7ab6c4de12eb0897a83da65099288bc260303043e76e54484ccf54210f44d45ea84a02fb09bced037d814e4da8983357a8819f6c1808496067d9e682cf5321b70f40c1ed260c1abd2de67dc0427d122030349880c0cdb90bd65240d1f0599ee067dc061209ba4a9325e1edb053cfe0aeb25a4b61257849abe02f37490306dc3e7612edb8194efb206758409ca4d17ca77da843ed039c881c15321b71f8482d4e54bce4b350c9460881cf66a286fb12644c0e52f51ca13d9dc15e60a78abcc24ae54995e4bc3db60939bc15d6e9048d475b8184fc0df6599570131c9c1f679358495260e68724d4214e7b2cd3227e731e52d4499443e3e3fcfb40e8e7d2a88507d4fa242950e28d1228d0a1253c9f46129c4cdb675c25266310341842a9cca0db99a15d22ac14cba9f14edb448791d2bf0eb32acca710f7d9d629db63ad033ed014fa24c69751c1be461952e4393e0f3498f26552875a9c25a597489332acd3202fd0eb3819569910143e664c8599826b4ee4a84a4cfa23f093fc24db6799d737156222ab4f9271312640db67dc044f8933fe5a3fd0f3ae3e88a9d125536881acc18e066db04819f640e3eeb1fe0fb7acce5a80881c06126093d13787b6cb32ac84bac96becc69751c45cff6d96681888b6c26583033acfb9e8ab3ac29c9775956f536c87a06b39986dbfd0f3ad038f88bb6cb33ee02559a86dc0c819f7011333e8db5a9f73b1ea818a76d8a10a37ab6cfb8090314edb28e3f171013ed33a98799d849afcaf0db80a667981bcc3cc50c4d3e3cd4e22f1f1fe8190380bccf61e6970899f69a9f103a394e23e2e495e68f9edb62772542421e7b25cc192a1253b6c9dbac1847d81a1287025e4f0392a2636e0253bcd2611395d5c7fbcc24e4a8b96c29d26529ec2962e79bad6655133899e624aa320c9309347824d0ec135cce0629451c8cf345df6142b522e9fa6e45e273321281a2f1f7582d61e305f73b21e1829392a270329c22f517accc579094994a5194f1f1ea24a99d1607016d98d0319 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x4000000001010c08010000004000000000000000, 0x4000084281f4204000000000000000000000) :=
  checkBlock 7 6 12 0xf7251512a8f290c1c4a82664a4aaac0fe93284ab23838484f33b4fc28532449073c9472b7facc224f26092309391a7705132575213ca7eff5993f11f33acd151059fc1d571309facc89456264ed158c81229327e924a9aca183bcc544e63396a51849c4c24cab194489f089ca5212aa4e0e2647983f955426754424c999d844eba45509e56625424e77193cd8303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x4000000001000c08010000004000000000000000, 0x4000084381f4204000000000000000000000) :=
  checkBlock 10 8 20 0x894fe46fb07dcce462432975c1c1298fa035d5593b7d8a149489123a6ca5b70f13b83a3e878495033b3ec74bae463ac2be471f30447e46405122530160c3db7030858a855c8481c14db4c875cbc47880abd6a55bcc485561224793f2124de6790bf284ab7d816e467dbce0289a48eb081bd4f69103dc06829311e405267910f3d8559e459a0e909cd4299093538db24d4241d0f558934883acfb81914f26083da9c8f5aa265220b3b11e87c8c4994eeb14e57816d0a8f0f6af28526f3094abe1edb748819e67b13f97aac4f915558a779bec7d889bae5e9d91315707027d56897dc5483c847dc0646206eb1ecfb79954db0f30c19aa254653855a2436dd2af4847948844a14819e6759e4af0db5f8f2c1499ac75828df674c547dc064648428d1249c55b629c48a4ca33043d9b6af79a04899e675828d027b81c14c72707b4f8a74982bd069f106a724de613efb55833aac79305323ec36e3ea32bc9f0f6a710f99a4c7e25e79a8c44a7c3acf2252db3cd8293358305b675cbcff2aa224ce126db126eb5782fa2582f340828c93879e6818a72d55e28c9360b6cab0ab94a6a799336d94efb09a9853e0c2c1060bcceb999e52609360c0c79bec7daad466b1d640c49bac53946fb91857a84a30b52bd42eb16a60bede616a99c3c3ed4e15f0351c8c499464794224a9357bcdb68131857afc35a7c57a9c3fd2392894c953315f3b79a4c40e46798429ec1e50ea10ff92a4e76b313e3ce665a891a84f323c9f8194e09f31c8df6eb08524a932849983814d91a7e928511230a85f6ab07daac758eb81a3e9f10197860c0e4a933988f05fa24c14993f332ac24e02a707b4f95653bed0a29c79a7d6a123a7bcc8f9270f3ac18d324f91e06f3da4e4a5ac0d5edb2ac647f93e04fa84871509f35c1c4ab04af7980af8a982439dbcd26284174f21e73f3064a9329c4a9ad661069f24c89c1423d268ca2a899f64fc8c14f2374841a4e0e8c9232428ca0c9581bcdd60f39fa3caf0933489f24e3274c541eafb44d4e4fa2408fa7c652981bac4053249b05b67f0214df234784154e579ec8775831c8c3790534a5408cc7e46853d8f2995982ccce47c2663f036091f57c8c44cce3c966ff5188908509947abe469484296c4ee52919e47b44c0c232449550a0ff3b3cacc9488582a328aa26eb49889874c548aabd214ec9f95e7b15ea391c3c1227b8a8852549120c9357c049d82154648d2646fb057a562695821522531ec1e4afaea643c94957a8c214f69591c1556ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x400000000001000c08010000004000000000000000, 0x40004000084281f4204000000000000000000000) :=
  checkBlock 10 7 18 0x79a4bee2f251d305093928fb40deb09079a4cf5848a1132af23c9f24e0608f53850c8d034fb6c1cd427a90aab7dc6448c57926f33d5b648dd6213271eaeb828af08cc945fc9db675c2626246e91666dc64485d691a0c1d6af8bc4e060a17993e8304ca84f592847a64a527e32db7d9fc0a33d8a355c6414a7b24e330391875a8415ee99cc4c0eea1a492529dd32382bbc4964624de61494260b254662604fcee9e84c64f581b844d52783874c3c3c8934cc1c36e46799d30392883a266dc950f0bf6d875c5d230eadb495d270c0c24edb9a89abac1574944b6e2ef584ccc0e1a4c1d094986d9fcef578990b3359f66d9fcef81807b44c9df649d2444dd644e1eaf07ba8877d450f7d96a2947f24ca2bbe4b038c919055955263cceb57c1c20d3e1073349526041e4e6fa8a4caa518db23277a8cbf3390f0932ac64ef127073ad5f0374828ca793d249f8a70ab27a496b1944c3be5636e32929d30f07995849d25d64ace912595935749555707067449213c95e1fcef9285aa24a39e428e2e7d96b358c841cfe57bac892d5d30350853cfc23e932714620ca1c9d51378a3528489ec5594e51a25b7171b649df62fcaf0a127dd6599bc3ca944795e51b6e2f0326a709358bc1c2ac25eb290fb4483fc1c83ad4d2093a4949579825924f0992892b6d1325e4bdd614ab52772579c1c49893bcdb67582064689bac4fe26939d6db57c249f8c1182a32acee036c8e7eb542851c8cab3cd42fb8c833a8c1b66d519dc92879c961248a4c418932a88324cfe5196aa10ab82a5e49882c4d170b541a2649c1dd649d170938cc3db61ec489dc9328c24cb66dc9de6af74c5487884c1d560f6a38182be4703206a7a4697860c0caf87a8db627f1743d03207097d81431724d6624de74b14e4fbec112a740e2e578ee29d0649823e47031f7179ab6cfe11751c4c9183dace2f0314215e8192bcc29d0989885799eaab0559464097e92204a350850a7ca3a8e06fb2124bde628e2e24e1e4fc29c932a8f2891213ca9542424fb226215f615f3f4862e5f11714efb9fa86920ff4314ea37a92926f2545c292893c95ea10a38b88f28c939ac3e06db8c814649c0cf610a3bd240bea3509e48c8ee49abd57234cc089428858c943491470391beddf01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x1000c08010000004000000000000000, 0x4040004000084281f4204000000000000000000000) :=
  checkBlock 10 8 19 0xaa77a84508eb89ba41fdd30701dcbf2374c2408950ca5b60ab89ca455bce4e77c040db8f97cda0ab59c8d17059c1d033be4640cdb7fc7d514069213b81a0e6321c27ca38f9431712640e6680bcd020a575c1ca11b645e06294932ae0f4994c640e98ba860612775a06e983891b848ba46e94a6120e96dbfc20e7efb0c152c0c2fe760a591d8df684847b060733133558af7593345e067dca413383c8d666d9d60e195c8e071f8c848e32fb3fd0710a15eef5593f425f648c9fc7caf6d97d0303fa25b6598b30b352c64e9156155b6894296aa180cd450891bacf37483ce0e599d64ad043cd138091340c83badd32993859c7c89895dae4729779c305117448d2126b30f3a7bfc75829313a3cad3379a6a839ff09079cad0e0ff43d2535428c1087a8a8cab27e7616a6950bee3242519047becb61434745c55ace661f655c8c7d8ab5abccb393d2414e5aaadde2ac51c25f61f68b97db7358093f2123bd57131de939178389aabc9384bac4d62e48c57c5d1384b6c36e7e41e52998eb0938496cb59390e8cbcdd315083c8d661c30920f2327f053fe263fdb644cff509f6415173ec99c1c7f933839e5150e179836a65660feb320cab5086dc64f34cc94c15150f34197e55c1d273f0ff518a36d8bf08ac64b63cbfd26c19d9150ef9a8598992aab12989b6c22ae92a852a4c84b6cfe8cbcd5e20b073bc4fd233b83be72b37fa120c17f956b34257f131464a61224c5b20dfedb8f86dc24a7ba43c905849d3272521ad5e74882c8cb3849fc36d3e20e9f1e61b507949fe93359233cc296966dc055140c643065247dfe13b4991f1941646ef81c941b611f2381a6448db70992847dd703748893a5097a857aac15f1f3dc0c15f233060621f23454c147c8f84ca44c1579ea50c5d46db0552d54284bee020b58aa8447e0ae93d41ae0613e6b798f57d87d9fe7acfd336dc9422681ced660e98a98477798a77d87dc8ce93d5d64ec8aa03231ea9088f309257dc5c254b67a94283125899151eb257fa4db74313b125a8a12b38187ac25f609dc0e2ee9758424d229d13014948a91f75ba42470157c8415f03424c614e892962ef56dcd4fe25e91bac11f81c064647c3c9830322afb7fa8c87892a027b919ea53c8914a51bd5feb30a143e560f7235983ca24af2cc9294aff4144ae4a80c8e060af94c0c2473b959eb0575a4c2862a23f253a61e7a80f691578f323808494da59c4ceb08fcbc599ee4a53e032382aadde2acb320a8aa842ae0a84859bfe762569dbfc91a527f851d1d29a4a771343c213497fbcd260f30550c948b80f33b59c860687bd5c35d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x40000001000c08010000000040000000000000, 0x4000084281f4204000004000000000000000) :=
  checkBlock 9 7 15 0x7d824cc709182e13c810a9f28df7591e627c9328db7095488ba12790f34b926a9206518ff2fa26995980fb799055359154215fe9906da0d5309126a553851d4653c5c8bc2428e2e6b2aa10949c4e0e88aac29d0949a6a4a622eb222146ff84bed1319084a24de127090935fa64b329e4a226ab07fa2eb32ae56899bc226ff59a9c55bec47e06899f647e0e8883fd6644d56799b65105b5590e79906132554a540b383c45d66d88fa249f2fe0604a4b2b33da649107b758a76d966970894c875a254e931262156622e6b22eeb448db3cc895398e4e22e5390469034a8e2e44e1253845e2335425d6890b38187fa9db675a66321ec3589529cf6f312a53883a54f6b3107aa92a254b312aa793841a7c9325428673378f659a9e22eb041a7cea499321dd2adb3f88fa0f233fc8b891c7e067fa8c0eb094494e0d71729d0941bcc9d8266566f91837c0d098b87f79891a649f8971be672b7facc8a8a6c66128b879a5d2a0838cc24ff53b6d52e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x40000001000c08010000000000400000000000, 0x4000084281f4204000004040000000000000) :=
  checkBlock 9 7 16 0x1c20e14bbfdea79244549032ad22e903cd26a53d47fb84f2a114a10a8328cab4489f2541cdb636d0655a45d22ac81a8d277a8ff09554c7d159282253e479e48c9c2835086dbfd073ac157354893e54ba436dfef50e17a95275074afd2247a2b25047d1d15938851cc838c85b70a84a71701edc28ba472b22adb7f894c8c95c5c8b88cc5e260a9449334aa5e46ab1274665e4662eeb83835ca47ab8441cd73328525092d7e467f919224a1708a18bacc51d3e3a6460957ac9d198bbac2468f4b8f627c8ba551923c8ba85d660b6e066f1521354ba0f0311941badea23c49d1e41836e2f3532a44a9748831d2ab28c55a6a75855a45d240dea451155191355aa5121e6eb0eb7a8f374982db07accdb6759bc30440ce69724db679844c4cf341d56a94ac242128312e6f4a9ea1229508941e52f59a91544c245b626b298ba0ef5494225561b6972466da2f5b31a84950db7a84f8f6eb2264a612db4a9fe4e22450912529e4590b62244ba8e5b509174a5eb49041cecab4288520d4220d13358c88ac4c44de613d3e4f5568949452892c252e10a4555a5552fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x40000001000c08010000000000000000000000, 0x4000084281f4204000004040400000000000) :=
  checkBlock 10 9 17 0x3cc2667703036d8252aa6668ac4c4ee06425e61267f3fe26b31327088b93269206e19093b17c1f685266b2c154a0c1fec14c94a0d2991fe852fa9c0c18bd241fd1ea5154a9052c64e1348819f7190fb36cbf1754a14823acdb1096dafcb31099a84ee6a858c8c1708c122efb2ccdb54a0c232ff6d89ac25d645d197da9ccaf505fc9c166a97aa2a1d6f54554e8520845d0a4ca7ca3041e2a639a875a16323f90754a3c27c996dafc0e66921532b332ba4429c20ff43acd4a036d4b039bc64e932875cdc51a0dea0b372c4cdb08cbaccb030b32ae26419d7074c811ee59ec9cf52931913e0caa56d885419fdf6051a3c7f2f88ca7dd652bec36cbe59bfd4ea10837d9d2424e94a475378eb1ecdb5386dd1532164e91b7090ca2c8ea6f06dc4cf57da0a749232ce12a717e83a1299939493d4889293794ee9424999a820e0e609ac244be2460e7a9bc45d4a1327ab0506650be1460e1bc651ad6611759bd4db24c6b60a1441857c1d567554a5422efba4825cd2a5215ea45c994241331f819177aa15d229cfb24a0f32529c224e6fba4a8411f17a493584bd4759b614e4ca15099a8b241dcae90975294229c25dd6305468f264ea1f6a72ac931113a982a323e539f684a5ca544891bed1f4298c95938891d614e44954a34c8fb36d43350a31e4d27ac8428642a48821fe49a248fa2e999f735484aa22f030972268efb7aa1411e4b9ecd207db6d7e53bd50a0a33ae6a8544a963240cfb04ca3cf2db0399ad0707079266b284b04a514e7d8425471729c83aaca50f384bee32891177f8a56d823d4717256ff11edb818233294bb6cab0838cbfc1828f419b651c5df6f516612d06147174484c884b6d2e8322e53a12893a813253d1646511261eaa38ba2688acc2a91755a250ae92124c8919bc873fdf64a53b12b60a6441d3284bcd260df030ff4ccec970259bd0a3986f43cac8b89da0e0e439e66b59825cde34a3c23c4ca4d8285084995824252e7aa0db644513123378579bcfb95932445d30755a555222450884a2421ce6a1152a57faccab0a324b13508a58c88984bcc4c88bd254242428e2ea53063214951c5c937ac0dc24d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x1000c08010000000040000000000000, 0x404000084281f4204000004000000000000000) :=
  checkBlock 9 8 15 0x23e2263ac255294a0a415c214e4926436d7e3bc242c852926524cbbc21e899644acc30949b8442491888f31070f4450949844e12ab3cceea992a54498bf3060623edb40cfb4481271f6dd14fb4941ee067d9b7353f903089599261e5567dc8ddf0108fbae061d71154882bacb37784109582a2a6908212b05454d26712629c654c91544956a21527703ba66764ae22b3053bbe22eb09ac063e3fe22db9f88bc0c79925819d68984464adb22eeb8f9fc799254552644c8bbac29db71588843e8a92b6c4bd178abae3ea984ba41e6934ec13f09384f2212793bd6652c0c528549c33f42a1238454c24a549c543cd264248bc4c89b6e062aca3103919e7093bdf60c15a9f70324e5214e7dcfc91c24938aa26322ac0ab37a2646fb1221357d9a4912acdb4489a850f336cfe2ac42557133cc425e64261edb8c8e50a734aadde931b645d7e3ed1226a653f852bcd2313e51c5c99084a7ca341bec848f34f9464984b9264d5f87d9325542512db8c8264f67dc8ddf038093b03ba6676b3276f33acdb044994bf4c90f5384cc1d0fa882660e415deb336d0f7284c9947b84a4c127472a8ef808226533313f171b60aa655989744a66a217ef345c265667b10741a32eb13e24f43465134484bccd7edb84c0dd34d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x4000000001000c08010000000000400000000000, 0x404000084281f4204000004040000000000000) :=
  checkBlock 9 8 18 0x88a547946441e4e226791cc838ca8412e818c83cdb655a5c8ca867e565cae908acbdd61ea91182896da4620cea15444843dde54a25264a95e9109581bd65224c15f0754a54890af87ba488a1ef5558255670708949c4cf5246246953fe4303708395666b0ef819ea88888c0cf53abac1d64ba151e10148a4c9744942222ff404a140cf53ab6c3acce25c48a24bf284f244d0f72aae666f1232cdd225d420f34ba0455a44a99f83852679cac3fc83bcd03499ec80a2683aacf2207234541e52655c1d5e405ca055bbe52951e519079939218ca84222f5408ab3cd2250ba4c208c953632be47290f22a52a49acc25cf2095549df0f12b079184aacc9189aac23cea4a84ab952edb37c9427cf2429461e669478971464b8f332a1424b233c92360c0e0217e4bb6c1dcbeab055954c120d2e3054669077aaca37285597cef1de698886d9560652480b94a942a45120c194a235924448b942533f3d9fe55bbc182976d956a94a820cabaccfc4f88f0d294a5c896d844a1556555090f2521b7293fc45eafb040bcd06708ff2443063220e06f32ae020aa9727ca90f3478d28508198e6a202ab7781ee228abad1e1033fb6d7e9174815ef318e3220eaf70a0c2329727d0241b6d42b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x4000000001000c08010000000000000000000000, 0x404000084281f4204000004040400000000000) :=
  checkBlock 10 9 19 0x20299224495eae90c240532225ea7da140ab7d9b729879d611257b6ceb81ad4428fb44a0a10791a8412e7550c943ede701a4889284449eaa73ec5085592e53c8c5392edb44ad65210a99494879071cb0f91acc82bac1ee0ef312987b6dd20dee929c5382aa5ca340a847da241ed4615e7b2aa64538eb4788f5784cabcc151829e4243db63790255102c10fb6db952e751321f7233cc9980a0a8509775843d1394a255606b87a5db6b531c9c07934a04991e9250fb4c942db3ac538a70f6976d829a5caf18526812a88392ea4d6521104919b67995636d323fd4e0976dc05f60db24d033315679a9e8a5542825d066936c4844ba0c877984ba0db655a643fdb655903246eb246ab3fc7fb6caa3cc20f23444ab49a2a24855ac64276837f9d614eeb25d2625ca31fea70c60aa5798263409328f6d8a704bb6caab50a7a28eb12edb5a9f7190ff538870734bb6c832ad6a7dc45120c12cc9420db621c835995683a65110997fa9c208d2fb4a82ae466d8819d68b0f11f839fe7589d9332308f918b575b6e071905184bd4512752168a12549c0c4951e53b6cab2ac45d2097aae0f1140d0f0955982cdfe6f81c941b6eb3fe22a721e10f559b651cad2988bedeaa9048caa7b9291224a7b2253222423e994191292c0d4644410a6f4792f2314e88bfc2067b91a8df60b547a1ca712e4a4215d30522519539ec12a42c154e81a4dd62649710553a4a40c82a65339da4c19d262542560a51cc181a1e9904ca14a382a9cf72303a64a4c986763dbfd660c2951214944ac151915f019190589a641d489919d62232312374c14f542a9c10644c8dd280ad449e5221632879232269588bed56ef1120ab77c8e0a2542664a133054aacc509261829535bce0e2849994e95121599565504ac154e3fe4ae5156b5899190b320d2a306321830595889254f6990a157ad606e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x1000c08010000000000000000000000, 0x40404000084281f4204000004040000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x1006c01010000000000000000000000, 0x84281fc200000000000000000000000) :=
  checkBlock 9 8 18 0x8badd1e2d5334b87d2524c93ab5455173b87d0febf0558c88c9847d8aa5733157368fb2549894a74264fe9312ab7092ca5154e9254983be4a674cacc8e8474ee895a85ad1532092d4d1b3b9fc4c92594a46ef3ea8e3e06d94a8c22a933e88ca4c8aa5d665b8b32568a9f5473304b9d6324d653250aaa05353e8a30835fa052eb545e224644a66a992262227d49afc28cea119319dea33e83ecd53254a2e8f0ef4ca2e9557c3c1f64a112103254b93abf2bc08192a5d7e225466393892a7c4ccf240afc8f2242d50206f5f91f330814f92eb545cb71d2643ad320afa391d465f9f6322644764a4ca7c3cabd5213b25232b5474991250813cc44f345e6e4eccd37030265671b4752e2d60607d8c9dc9340d1d51854c4d1710f4784cc6d0f5997e4dc9496a071d2260979dacd37119984485ac66069f08bcccfeb30994496613319445de54a8e3e1471f3bc494ee4487914737275360eaa34ccb377d243e91f5a927190dea98abfc113333f844aa4ef49d2e23aa9818770738b8939a434aa62a7f4444ec9d2d4799de2a09594cce229704bcf6228ec0d3612a832262264e87899c3e227f5b81234196e2a49a0607f2dd067526c8188d6494844ca6223bc7f16c94818c86ef26c4e9fe92770f2938a9f45b8b7a39364b840ce63ea25020b65d54c7546fb0225467d1399d93391a661e15f0f8b82667a931a428cfa8b92aaf1324cc2fd3a99878579de2f353f8f30fe8f03aa7e060f38aa8cfb3345c8195e10f579263d3ea66320fb8ea2e4902bde6a33e88ea5d237da2e2649ac5d1d81ced362cc13b3b3ba3e579371710f3bbed6f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x1004c01030000000000000000000000, 0x842a1fc200000000000000000000000) :=
  checkBlock 9 8 14 0x5193d8d92a25453a7c9311953a1c2dd3e4ac5dd71111b4c91f8b853a5c7f2371728de701054c7d0e12a7d252a70d2495de992524a52a4c9bc4d53b4acce3da4e4608cc55266125446d463d53b25126152933d52aa75b83196e4392b3b2228c91980bd62f0f05bb84d60a94667f2b4b8456469b4ed130a73e8fe4bccd461019dc8d2b8785bc045b22a809361ea6f7090e7f03ea749991a8d0f1194e90e385364b932bf17e87c4e36ff13a4a8971c23ca4c20ca225dc26f9987fa1c464aa810499a67643827e77338e9b42673b7a93b7fa764a24a9306f4e946ef13a4a926e106f0f2ff99a6cfa3ac4cd0275c64e107d8c8a9418f69d08754a544ee669b8b81ad0f1d13af52662547d399d6518f21ff1d23b014651b36a6c26c2767a7b27e4a23f257fbbc8f8f33fe321ff330db253483b8f265275ea24c1ccb2951e63aa923e2473d9984bbfd461467d113b09b63a03ecce773503dcee6a6d8cb853303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x1004c01010000000000000000000000, 0x842a1fc220000000000000000000000) :=
  checkBlock 10 8 17 0xb70888fb3990689759e6a70f5759f69b08eb85e67588dc1d1d0ff4b837a248775c45361ea7f11b5f95ef30879f6a73f8f55bbac3d5d625afb2bd11948b780a6e2e9514e266634a47aa6457ad60e24e4dbec4652e3fd4657bcc83829e22f593853c46320f24482dbee5243c45194dbae560fefb0773f8a2c8d5e7fbcc20d5e88841bec47e7e04792a59a48f27326e67117abae2e9f01eaa787843a9dff1b51835936991364752d53a2eff798519234a54e8bc3c45d5e4f96e49932265178c9eb077580979696cf54fa0c1ff2583899a7c348eef38aa6c4b89b13a978aa263fe1e75a4c1ff1b12f3fde6973ad360eef322a9f518a309f4bc55073ac3ad470f49cac3d43d4feb73ac9f4191511b969ea7f3ad37177daa410ea727a13553bd56f0f088a6cfa70892a324cc7deaff12591844c55fe48d5e88c4d4625c5b91711b91c553608dc8cfb15519dc112a727cb605b94c6d362dc2de531b43d47117d814f1f03ea64c64aabe530f3d45788ba0d4e2dd4607d4d93e4aca428d12040add46634d92a4f827f233fca4b73d7d89f26ca309b4092a51a9deb1175bbc88a2e8e82265b3d68f1d45dc225418d6a4c9c283798951b436c941b63a05336c75c2fb4987da4c1ccc695123445f6277195a86f065232f5919ce668f0da45c23b3d3aad4998c819533195487ac8dde837584aa4c0f29f4187aa0d2a47bad5e25c25caf9d899bcc0c25b999333b2672b8c9fe935f84cc8c5a9320b6655484cc8dde26b190752d68f1d70a7c16a9f47e3254bcc1d4ff7a8da4b4959b483708a90a98ea229f3bdf606336c756a890ea464153339dc94fb7a8474eab570a3c1031d8fa1e09991927013ccc623f1909ac7e32ff445de0efa6d1c47c75c27d51888cdc27df64753251844a1d6b3b04fe22a6bedd64c834a64895ac8c25532f3222838675343bcce9992854a3c2651f234982051e4ed7e638b8474db1945de612e12a997ac75177f82552539bd5370fb9d8e17fa2e7996a5b4fccc1124ad2646132958ea2e9a88ea4c9c83ea8cb5a48892652a36c8c4995e4f89f5a9618e877119264eeb54ce2f359dc053703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x5000c01030000000000000000000000, 0x842c1fc200000000000000000000000) :=
  checkBlock 9 8 16 0x95c1d2a0994ac8e020a9879df233ac30cee2201d6ef42a554e890ce9982848e226f2ecf445d5228c379fe84aa512106a94c83ca7c7faa414953a256e1fe93265524d4291705bbae2e82c240de6781aa47392b10954b9cff4b84cbfd0545e3645cff8189b10942addd64d4a88fc1c385fe8ca0f33149429122253611f44c0d4624e894ac5cbb2d1194083fa326f448404a78c9041fe87a073349932a92050a0b737a1e4d17419c9a70a6440ca221e2dd17379ff514490f10f41a652545cb2a94ac742fe3647e0622f2303ca6d33258089a889759fc25636225d69b08dd663eef88875c5d2339e1212387c94819d63f892c8d1799c2426a7b8b84d9bc1ee0645d46ef1fd0f91c069a0ef4cc8c4d4e19192673c1c4cca34dc0c26443d327b236a791c0443cef919d61d63fa4e760e751936691e446dde8943c467a2025901be4667878e6519d67fa643fcfe132ff4dd644982fe6725132a70a381c066a14e5526d03198e9f43e83fceceb83873a5b358b87d0fa1fe1fe0f3b929c228c3fcb5258bd24d2214819037f9ce7d081cccc226a7b1648124c77b9cfb3b266e10fa0c23e9066a40887c0ce73ad2b2cc5e322dc254fe25a8e934950eeff8b9c26f54949095958f640e03355043ae563dcb440c161225a8ea143bd065912639c6f77883709f5329d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x5000c01010000000000000000000000, 0x842c1fc220000000000000000000000) :=
  checkBlock 10 8 20 0x13b094744266a12d8b975129f053bfe3a2643a9cea796aa42e843c0511043cf62292d74fa24a8c9f48c89196602834ebbc8e854a564a3e8958487fcac464c33b05b4192ae104fcecff8eafe6626492aa4a0afcff2de1e4745d0ff8ea650907d92a3a14d84c8c3ec5e0216f1f1fe35a3f2511f919257f9f407d254a3014164709ab96c9285fa4c9f9d8990a5a6a0e08f1e49aa92547798c3ea664a6f24a9f9185496c52d4c5063b278b850d258fcb455d2aa18a992c75ff334d823cea4e94c7089298ce13be467d09d4f92615e415de6b24ca913a9f91a642327d3192345d1e475fe45c2054a8f132ff548ff77870a0c4748eb851741ced2b4fccc8c822ea9969343ebbd121531d09f4cc8c54c5c1eceab741826b23294ee409ec3bea22a64aff08184add371f04ea653e3e96e232276125313529aef3d9f49e89d9aa66462bb3546ca50ba4ea7cb78bc05470321e25f3d266974d85b266a326d3e04cc8d3a9f04454f3d268993853a931334b85b0977fccd368793d24d472b5482556e4f9fe2e2671904fa0d6e24aa39e8466be9fa6c41d2584a329f99c8d1707d518b75f8a92464fc664a1c29f26cb71338c96e81070add1e8793ea94188505d4fa24b75645baa52b1d81bec5244dc25193e8fb8e8466a29b2dd3a464474c641a8c47e2e379269b11d9eade0601bcfa73539fc2131f4987da13034448fa65059188ed462e9b25a07d9be8e7b24e06b74a84266a8522e22eb726e12951e43ed361463ca242266a4da0c3ec1ed1317a4845d6f4747e129596974206255f65d448f222f0313588a07338cc741be924244d6127dc6499418b703dcb56f094aa753e04aa4e56fb29c27e5609a89538a387a2e27c57a664fa651781899c44518955b93f03107177dc741192ca0d3e4a8269a4954da755209f99c0c2a54e23e890875193653cf4fb11044646a79ec15deeb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x101000c01010040000000000000000000, 0xc42c1fc200000000000000000000000) :=
  checkBlock 8 7 15 0x42acc848a334d241370336d26419b420e2e159475062ac6447adc06f8da0c8736a6e0607740d3e738fb47a8c5b93b7d8b781a6dde3bc4f4b6b71bc75073a8cfe83045ce68f5b932bf0d21066d819469b6d84ca0c1b66937837bfe2e7f599640696dcccf33fa36087779b5330b2b50ee1b63793cda3d8848b24f1ed6b2581873c3c47a6c10f9eb9cfedb0ee14b1b438529adce0949a4999eb9c776dbbd46081c3e4673a2e6f0932d843cf70346cdf19043cb6931dcb21498a96d07349fc40cde28dce07f8da1f236d8ff0f61fcdf2339e32ef0ff3492622e4a606499fe6dc94de9b599f473a2e43db62dc9b81817e932e9fc9b1f41b6e7aa9461295 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x400101000c01010000000000000000000000, 0xc42c1fc200040000000000000000000) :=
  checkBlock 8 7 14 0x28df6136f38f89b57857bccfb4ac5c1333f91845dfe47d4e7f2de2613b939373f79acc5ba6a0bf999fc9b4996d09b3e9337dca41f5467d92f199d88bc251900eb19a5c5ca61fc4666e9b3ea8e3e164951bc9a8a38c8794d92a7d57b6c3e8db0834fadd192c82fe769fa6ca33689fc244f89310644a7ca3368b0ced179ac648484aa7e4a5a8f38f884cd62e9b0752c842c252ab72d93b14a4946351c64b724c264da5a8a511f3b3e85b9bc994aa6d0e1129f24c97099cfca39a92507d929334b4ecdb191334ca2e1329f0951f4999fc8d1792a6c4490a1bd2a51add6703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x101000c01010000000000000000000000, 0x40000c42c1fc200040000000000000000000) :=
  checkBlock 10 9 16 0x147237da4a1556a12381a6c48dce0755aa256ea3779190898cbec28d32596d9663ec994a826eb3230a33a92b2515987a2609726e9b1b9189726c5ba8c9594bec4b87b39d12b5728255dedb026eb35f91c0ce721e518a31492da7e4605b4f92e831129b77822b4934a24856d84fc6d130fe27dde4ed3644c8c49d123cca5ca10f949252afb02ca0ceab52ecf40db8ba254614682ce5250ff6dcd4fe1e66dc7c1327959a8c08fc960aff59c6c9d836cca791a50909ac8c926da564b034d846db6599fc09991a6c9f2564b030f24c8d20d33551512a377840d26bf2cc3bd4624c3bd06a50499bcf69981a6c07992a0d3e1fd26207254d94e36c15606739bc338febf4c9640fb419fc1defb41c0d3e4c8a75189904fbecf215445d0f094cc0d36650b3081a65b69f11945e769b29c3ee06932a83791b53acc4194ea324c266769b34877c3e8a132db11b59828e6ae76d9fc91a2679851c0e367d828dce81ce5b7192069b84a269a6d136798b50e78795e1f61b4d70f23cc6a32362d55e478b507b5a9461293dc7c1e4992a9bcda133354ac8c26a6d2d4a3aec5e4a9b8189d91b14d1373da3f2536a665ac8e069b0f643892bfe3e07b4dc8d5e1edf67382da248326c21e8935b9c8781a8dde11f1722f03093b9c3c4ce8e8ba3614ae724e6a7f1262670f73a068f873ccc93318a49cf4d3fc6445d1e4d42da263e266671fc494da9920c99a2e45d128f73bbc4c92a21e93049cd495878fe999e8ef232778fe99254ee206631238a9fc21f1531a4c9aa6546af2460f2af4cc19d5e2787fa6b1945c99a2f151f857a3f370d2831e6baa39d877a8c0329fe9a778babc3389a9bd373683bc7caf51c0e4a9b6d87b13587a4c3d92640e329906dc6e7e36c8bcec8b9356d92a35b9e1e630b62152a21d4621f3d21edb499fc06f429ce8953833cf4894c843b9c39d0f190c645cf28951bbc51851bfd033cc1fe463fe2e117a6ce523369e6763787f9233ccec28e4628db71f042529368b63c9bc9391a2f0392a6d667d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x1000c01010004000000000000000000, 0x10c42c1fc200000000000000000000000) :=
  checkBlock 9 9 17 0x1d5524dc252904ce0eb312b9993b8fcd6da4d612949f40a26f7081ceeb8d85f1d6b799c1e129d12b10eff1ff172091346d4e16e9384dbccb21294dc6d1354d65f602d9fc832ebeca70b6136ff44d073f837a6cdaa95291749c7dadc1b6563cdf6a91524be268bccc6d9234da4e1b65f5488bacc99c0c4d8ea8bb6d6f1f84cb4888db036d530f8fc0c112b326e0682b84598152752de3f1d81a1e08759c3d0788cccde057c0c81a6c7fa4c44e13e877c8c54a4c88a52113290df1d5b91173acc091bbcb738566246ef4add64d44c14f35381d72f3ce2683d6413e8981893c4cfe09d4fc0d071f5d602eaa56e411f61f2903fbac3f9641fd3653aa6b21fcfb11136152856d842adc54c3e0646c9d93b5bc3c21ea95b97e4dc0dca0b74ed1285273119b88189b54965294ec75f640c1f5df0f1fc890ca20733548fea2cb5053841fde62a61e17e4912399ace067dc75333d0a0cec368735f95f2b07b84adca925a25282c8cb736840929999343bd526d378164db1d4c87f86f2c89ece49ac25294e96c4fe7217e874ca52849b4fa9b8191d13aef38407554cf4b6b71174183fca4ee1029788848cb72dcf44f96e13b3b408fb3381a6c5489d399ca394fe2529d2a427e467381a4df60a983a0c811326d29216e8317ea49b65a09b40c153b091079e926e10e1269034d83dc0c734c836c0d5294a131d0fe0fe9d83a061fc4dc0d0f9c831a52708a6121ce7343c13606499ce40d7e289b5327d5988189e9034d9f71d51672590fb3689b8eca487887d147f9fc40d365f8fe6d3ea641d68a52a3a0fb41adc3fa6cda04d9bcda3ac753aa922626c48e5a88a3a6399a3e0fe54abc2be9eb73a854c6c40d363f9f51d0da0f6415b8fe54a76524cc25b725 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x1000c01010000100000000000000000, 0x10c42c1fc200004000000000000000000) :=
  checkBlock 10 9 16 0xb70fb42a06a9059a163a2cc8e8ea70c0d0f0a93ac46663bd32049b962616e889ce757585bca51d39d670f051a05de1c2e724dca42c154e21f29051ca5ca6921440ca372828dca81c4e5ae10b721606215b628c42c3c36d4642c0dcb1d7d81a606db136e52dc3adde0de9b72c15115a9348185bc0dc211187d151d13e7511d81b86660db4b97c0a38ad267624ee5949a428d524d81529793b6c49e76e54466f1d09728e060fe40d464bc8c2da4dca28c37a4d52e17d97411d51c9cc670847a8d364a41ec8788a2a9b08db9e068789496c0ee6b81b9c8788a2aa3779271fc888b5819de9b0999f70f77840ebb29454ca2530f3bc4d8fe77c45035aa8db624ca323a41e229b38428e1e5f8fe2fd331302dc8d3639ca2a2b0f51bbc20451b9e1ea7599f4798b33ce3609f8d946e76d828ddee17d83bd32b328c46d062cc8328cca9f8183861e9339c28d0f70c0e5209b81ad4a704095311879e745206e10ea70a0616df65d9e85d135848b728dc26d117a2875cd6127d87fd149a903a3a3f090cae136a7c146e18b9090eb37a0c7fa125ba36a736acc14f1314ef3a282dc0c81bcc40e6b2b1e69b849f6a996907444ff2127fb6cef0e7539fe146ff6d9de4a53381cd426b09519363fcf339d4e212a326db677c541fca3598931cea36d8292db5aa8ca724df60ef4c946b323e0616628db6e705aa8db6fb06d4c93621eb51b5470394873a8c3ce1273acc8787dd25464db6e2b4d043ad5461135aa8c934083d82d50f3b81a6c40e4673a8dde0e6930b5819f677a6c455f6454ca03fc9e92fb3cd035aa8db61499dccc3c81fdb70f5189ac0d32ef21ea759cf4fa36c9f0ff4cd667da2e819f44c909759f63ac2da8c9b8b9170de830ff2daa25ba1ea759841becb511784a6e7fc7d116d89993e5fce413f4743cb0c7e72834a6066d25a22f0f3fc45e1e7fa9d6616b3b6d8b30b7b69b60735051c4df65a8f32123eaccfb12b7db6d260ba36accfb13b8793b99b6e2243cff10941a6edb3ce3e1365d1f66d2d421ea32fc9f7dc4e06810db0db033fcde25b1740d2b7d84d0f326a14fb088a0dd64d8b67d9b54e84aa63b19 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x100001000c01010000000000000000000000, 0x10c42c1fc200004100000000000000000) :=
  checkBlock 9 10 16 0xb3054b6d3e4cb9c27d0afb05bb6d3e5186f146ef59c0c4c87091754a8e831669981ca40b6971e5365389b54829c9b7d932a909daa50a41ac93570cf410975a0d3e5396626d4a36c1b6b342ccc4ce06e14c80f34f96506136794c8974ad4e106fb0f37da9c8359136028e8e414f9b50647827db65997d0a4cc249290346c40ca336a7d064b91ea554cb43ad1e4e88fa1e475191f4d8496528f8399651f5aa6c9308fa1c7b4e87b21d6aa306f94a3e4cd1f093879fe791359ba4a9951839a4c9aa3a2372992a6d7e6d126026ae72dcce56935f873c3caf11e4998d4628c51c8cfb24cf308b9e65b5f91f3347d368181827eeb88bec8babc07b75c45f64a47596a8fa67233fe069b15e4444949935a3f030afa6c5cf640d0e1ec2d54a8726440d1f43a75fe11552c94a7265cea377820c7f9aa64368838783cdf7473fa06930c611540c3c79830afd030949820692cf61e84cd532af0454c263998833bca53f82bcb63f0bef30f23ed0f8a98c7f49857c0cff0ff73a066d3bc2063d32cd532a324a146fb44492c0ec60e6fb02cad6c7039ea3a077a8c7f0fe9393bec1656a5186d94c0e9a3fc16b3b9ea6a2666d2d64b039ba6db61dc819ceef3cc819cee11fc29e266d86f819331e6a7759c20db99a13153fa4c45cb68488b96cf23fc4ee7a9ac0d099b888c1cff24c22ebf2d85f9e4db03928a30879fc0c7977a6c1be0673926455fe10f3da149326c4ce0651b866a26d020f7173cc811173cd029b1fc40ca39ab8612136bf226f31bc1fe4a930932ab9cb29d0eb8387fa8ceb4960636ce720eeb28cff0bf899de4a64b033692909d929dc36e1e819d640d0f77a14939aa65667d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x1000c01010000000000000000000000, 0x10010c42c1fc200004100000000000000000) :=
  checkBlock 9 8 16 0x28c29df69b099bfd3607b57c8c1033d89b9c1e54aff444137173190f88bed46ef04c8af05b95b9cc6bf49843cef290875a9333d0e75ac9c4c91f7f84c9adceef519110bf8eccc5aca44e4b69310623e6551828e7a8f93a775a82dbbc3be666d0af9e98c3bca419cda99378770b68f2bd272304f5aa3a0439b4ca3d8529ed475d8fc5c2645fa1cce51887409de24ca51e41e4ce8d9b4b528e3eff4dc0c1fcb27083fd0f3fa065b49909083c8cde1a5267f0e79ebbd3a0fe46e4649a2f0708f9ce3651bfc2fd0e08d96c4a4f66d289bc93918a38b8097392d946797fc0d361ce730e7338930ff3c8134ab233fcde5fa6c47d36ef36c0c73867778c70f041c8cf6439ce275fea34cacc42546213034a52615f0f45d29425320da4255e51a4c09d87cd67a84a664e109329063ca8cbf1094a62a879fe9303b9a5f67f83bbfd665f8770d2bf84a740eeaf879f626b0f5fa12993f887a74246634cabc4e845df69d3490f948f213b0f3fd32a37784bd26fb0b37f9de3be4e7f07f7d879205fe0a59dcfefb77a8caf0e65a5094a4da11f328f35d2754614647cb34909d99a53095ac0d36db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x1000c00818000000000000000000000, 0x84281fd200000000000000000000000) :=
  checkBlock 9 8 18 0x20dc31b8389372aac17447c64f61f53622e5b0488fe7d8392e9b06ec85254260ee14abcc12b1b3f81952e6ec9414a6ececc68c9e72b0a5729ad2609d72cd51111f40bcc931178088cc95021452ae71029709979a2edd4dc0c1ba84cfe861ba1296ea2a7d2165693879ce19c8f02d4fb25404d21f5d2a5053cef0f478773eb76061ba2d52e5089924a4cba52689c3c1ac934b94b031098b897a4e1e14a93252a1254dd8984a9dc33a5c2563edd8198e4e23a6ec5c931f424cfb092124054a3e8991f5ba24a1f5bb03749098a8374fa552261e68184a4c972dd1445e068091340c8aa4c976ec848f8409ae0689874a56630dd3ea650949c3c1027b509ba3cd034bad6322268094c992d410147a862e8488ba272d308a15a9333f1e60f384ba487909899e67d49a0203cc4cfb254053b1504aa4d13878931ac12af3508299e725498d71f8189d80a9412b118b9018995344e1e1e69d24c951199aa64074a4cc7439a8ea4ca361224a93a4cd05e60d6618bc7c1330f9ac0606dd3f8424f66ed0c2762a24e028fa2ef339c5a875244952644cc05176ec0d36db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x1000c00810008000000000000000000, 0x84281fd208000000000000000000000) :=
  checkBlock 10 8 18 0x99a04294dab511f408da848875abfc7f84fc1c6ec64284ba1dc7e4a5198383cc9c1e64f33405290b67f13e40a021e5ff1929c9441cd624b29404c63f85698c9d1fcee999da4c1ca1018ed5c8892b0781ced0e06b72c6dfe05b319c33508ea2509244e19ac9c42463224405126d2766b3308cca67e0817a98c88d248c89d9384ecd51983c942763b019dc0c4be7e25f018793b2762025b31cbd2993850a1cad3f82b6132743dc2e549bec237072641ac2b6227f929330320e4650701e4ba4e984558c8533fc948092b8ca6606939d82564f2b20a4c8358ab2513535a6633033853e0939dc0c1e50e1e53284c6c2431b43a6c6e8da1dc286d6ad1e53ee17facc1fe694d9c207dcad273304cbfd5a4a9bae14f847d37254252b10e408fe308e14c827cef4984c6d6623a92ced1b040c1cad07949bfe4a24c90bfd325a93306d6ea650923eb39588f8feb38dc6421d6612d4a21c294ff3ca7e4eccd1f4091d46492a3a4951d80a04953fe120c68314a872256a9b81bcc07e97a6509498d62232b406664444551d4291547513331261299e936024ac3df60839ba4d330ee0ee41ca52699d0c226666723e0623a88ba4102a13983da6527252cc9db741ec7accce607ac269a8a8fc84a6526fb1121f677498d60fb448fc369ac9399c0d1b26649884a232597874ccc4953326709ad9432b489498fe062070f4542d9eb1d14256872c76869308ecce132f7d98e4e25b0912650e4e5a88ea24f52b666fb3fc25e73998850897d932794252659c3c1fe6b33a867983f3cd27030fb1121133d8d8375ff3b4cd1f0310a969ba132ff426360999296b3781bccd643c4461e79ccc36c24266f5474ea368a179bec13512205421adbab53991b0998dbfc4ca12f359884c3cff1152d24ee1e81d347efb101358f69911d84856d1df61333781bcd265506ecd52f10311998934ce7625b09798f3056ba6863591f33286798dd3cc36a650974a4e063cc04d2da84f59981a67aa15ad249990f034d24aa3ccccb5508d725133479e697c04ad7d98e320991116e98d1f5f08f9aa029492a08f74c9492b76221d3438ca3b3f0f70f49d1b3ec46612142f305097d2639c9df7473f823b013d47f9f82ebd66703103358fe233012549d2328884098c6b1fc8f9287f1cd2af599bec0fea1225f6225fe0998fcf3318d68920c7f81ad536db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x1000c00850000000000000000000000, 0x84281fd208008000000000000000000) :=
  checkBlock 8 9 17 0x1c29f8d86381bcc1f67fbce3613a8ea85ca1fe691fe2dd131903ecd40bb3f274fe3ea964a0b72193b2947d06e90f39fb7441e2e14d077388dcfc74a95e7010fa418484e7254060e065418fa6d528244752dcfdba9f05ba75d242449602e74460e252e94054a07fc6e7a4d44b96069b0998186ec6c449cb0323e990dd818454dd749331b3ba74fe0f66e81dd02dd29606554f80ff1f6ea24358736ea7444d122262251d39c3cf6a1023ea574a0e069f5b839e4b091094e8fb509ce7f3fc1564a15cfe418419b447d19269cc7f4489d13a831d234a32509fc8952889242911fc9d26e4953b336ec0d36db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x1000c00810000000000000000000000, 0x84281fd248008000000000000000000) :=
  checkBlock 10 8 19 0x26dfe44e0e819bc89a072502cc5602838949fc26e530344bec9785f7d8839bc4d852b6cb6fb4aa4a09b44c0cab74cb424a8bc0e0245c252db5b884a2f3f4a5370374847cde06f4dc0d6e9502dd066549606e9969b4386124a477898529fc83ade0643c0e70f499cee1558e90fb3daddb6ad0e97389f0b32aaacb78984fa4c24dca4faadf61d30944cb710992c5422ef544c953a612b3375b606f559b6b3166b7072b9cf3558799f5669b056a1e321b5b622e36c9d663741172eaae0e6ea5439d56e51057f847cde7d55acd3603d4d717a984d2850ab31175988bacd0a48b6d6e738d829526db2cc132ff2ad1759c641adb6045cb66b22edb409267759ade1e294dd0e952a0e9305b4f899a7e2e19c3ea7c9373acc10f3f369336e879b75073ece6286e7265170dd52bcc8da76204da0e71f9e6812da7c1023ec9676949e6935990719021d5a5b36894a4c06940c952633cec415172d8a14292b1b599f66dadc2d848bfdba838dd6d9ca1ba81244ff2dc2dd2252906e924cda03f2da0566091408da5b93c6d880ba54a83b94202b799c9e2e1e6e90da3cdd3073d416d02b384893202a50e7077d8732a71711b33b9c22e6926a941cd02b3048c6dfe07599c9e2edd3786e86f19d67391ba599cc0699ca95024ecf32764a5ce49a0a8b93d79ce4735996c3788caccdd7f83ce4b337486f1fe739e739339b4739261ce79926738387fc95ba913ea6e0608ba94ee4ac0c254a12b5f62942032536cec1b4a594bee06930839ce2e4981cf1b40c5de609329ccc499251267d79a2e3784ad044a9f5174250173c1c0da537483a4a7253ea94202818b8fa4ab76069b0e92372726e068982b44d9f6073b4981054094e770320e1ea3bab4958482d85b8ba0a591acdf1b5b87d45d0922e848fb0309b3e8ee84a4de6b30f30fb0345cfb0b3014d9064a836a4c7739c45e6b0124a10717848b780ba62a11e691e4830419f606f540423ef381834adc838b849907253eba54a16f090955bc3c216124d602879093d407740966821433374c04955bc5cf359808f99bd4778b933010998fc3c3488323d3246d1f79887cd49b49e2f036eb6cfe9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x1000c00010a00000000000000000000, 0x84281fda00000000000000000000000) :=
  checkBlock 8 9 17 0x1238c840c8dd6ef2cc88b6c59854a25de6d99c438f54490f3fc82a15661a45aa2485054a24ca42bd5de215b71b10550b941b6fb232948fb54bd4ca0db3fbecff11b7facd420d2a11f6a936ce503d5f689549ca751f63ed120f57f9ed661edb672a149b2d08fc6446cd2f51e8414f6ef034accef8d8b372a1d425488a83998c817aa32a9449150ef4384b49aa9449ca6502c815deb1b549251283072a1c7aa13a8a10699aacc0f58d9a4ca8104b62f193280ca898d9f6919d73d7aa12a93950a11f8c994890eb8c8893adde205b672a856b1d077c3c3acfb778a996c748b9de6d8eb1f6db45cef5a906898c83bcf713252eb3943fa3edb749b40daff8d8224da93112f57d8759b5660892061eeb0893688988942fb049c3dd66703aa863a224a9102757ac6dde252236ef3a83fccdf711405b6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x1000c00050200000000000000000000, 0x84281fda00800000000000000000000) :=
  checkBlock 8 8 14 0x22a21cd33d085204f71d07dc6caf4fa942431d23a852064652c040ee396074d0ce72a94dae9047dff1b3ec14b1f8d9f6ef4395edd0f6368e96e83bdd26d52836c7c52b94dd0758c8d23add2ef43a6c779521de6933a363be3a36c77bec77c0c1b68540e8f090fb3acbe899df1d0ef75a1204448267a2a130f6da06e9368295f67711b8f83ad0243c7622ef02963294a3a778791b88b6dba8901a4ee7b3ac206694463610b0357b6c16506e59e915224eb0ff14d3babcf675c0c46ceb91a2a44bbc20c81abd1b3d8ef75912db040df73d3db963a3bc0ee693db94db0ef348693d869465d6814e8445d275204a2a3a8923a0ea89274818795e8db6dbaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x1000c00010200000000000000000000, 0x84281fda40800000000000000000000) :=
  checkBlock 10 9 17 0x3a5033745283cc0e3a275d26eacc3fe3610325cec42c6d66215b6a1105408ef8988307aa96471f3bc1fcff528871fd673b0813683bd066d1e54a0873ca05669b81873c044088fa0d4b036d8e91034163a36a7c74c5447e36dd106237150f58db75de06ec3d033aa0db6a103ca7d0640c3d4a5328da7b079529431b4385b4eaccc3250438a699ce50db529dd0644ba519368eb0db48ba423eff2d9b6465d6a11d23a5d681a3689123819196dbd65a0eea51a41026dacd153b9d640ceb8ca853a1fe13f238fc0c1e6266b12d202b3358ff81cec0af91c7e0677a6c474205369d808419427f2bc0ba833f95ea581b6c448af0ff03749037a82060a4308113b039ba267a9fd42eb2980dae996c8c25a6d1e63a23a9d7490313b293a5eab30e9919d68a88506594a3279051ccab343bad158e83c9dc75a1cdb4ea84c317040a6e460ff4da756608fcb5072306dc7d0f4e906b33adea1344391f4d9066d04f9ff17415669d7483ae332d075aa4db11d549740db3a92cae6d8c9e423f032a4b336c9a1148136cba36a0d1309081bbe36214d248e3a23a439e42a41b62e6d9e53f2d52846c857788dc8e066d80b34991c6d1572cf40f2a58190b1d8089f25281c8c1a552a57a89f08788a36ef36dba02769d3bb96027abfcdb3744762209d359de020f31523635c45336ebbd3623aa923aef1ea5341ad52f58b8466269f81cb427cbe09f81cf66e89a0211d8890b3d405df1b03aaa65a0bf2d428204a93a94a49152858e826e7b03252f51b69104fcb48a852e8da8311d8793e38422a5354c75de36c13703a6b8481a941b69a0db4d7790f1d8c8a6966027923a5288a9dcf543d5221ee1474087a8d7e3b117788e9dcf56db751210f0ee7f34a74449d68ac74f504ebac894088ebac8987c0c464404c6106372c90279099a6e031b8e88ea242063a8a9e444870a24873c9d5ba21c3486e93d0e812524d5298aa46385ba774ebbc8e84e9fe2e87824f2f4297c9d3be461371d3d51209b99c450f275badb0ef9c9c21063fc6d1d1177f91b779ee4606526e461e53a698ab9542fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x1200c00010000000000000000000000, 0x84281fda00200000000000000000000) :=
  checkBlock 10 9 20 0xf69f049c55defb083d1c16df69b36e5a21440d364b5f65d9ea5436cca059a4ca494c252a126890894f8136fb8d9bd2a84ca483a1e25b037dcf4baf502249b8ba7ca71473d8416526f4da565a0f69524c16cde77a6c4f8ef4d8ef49a9cdae905ba48737a87b4a90f0798b9f61339bc8e1281136958181ee465b1f7033d424705539f69377844e067ac5ca76dab41b62053620566597a887b6c6d87f59937037482b4e69f1298992ab3095284ad498954f8398f2934790709b3a90ea109b41e52e937c0e6625a4cc37667154d52d838ad1073facdea82d240914ac1e92143076e81ed2a4fc0cb37aca496a3a284f67ac644de0a8c859cdc59c660612b076e90704dd265224e8f2549b96a0b0312d59826cb3256930394bd4de083d262a8ca0434a5424f1547502b350ba62e292b32044f8691338ba0a8159936e90817a889a049f8184fa04829e566ad045e6b4983859c5c8287b8bcb440cea3f8f621c7b37ca5ea087308b33784d9d48799cb5d2958484aa4c12b2da4821a56528c9298988f4dc5c4255a5087ac252a0fead27c7912aa123d262666f4dc0c4d926137155084da8426d4226d27296e95a0874988150c74a58cbbdf69d023b1732c6448ba4f51097aa74dd47847513190ea8bba409b1b1238ec3e7af53754e08531c4cdd1ea9f1cc206f58b87aba61295088ba4dda08379eb694462e222e9254f584a3c253117aa26a76d888a3c950778f3193289d21e1962aef6e83bcda6509dc0c878e9156e9e51221c7f2529d4252afb069438e6464da0f539ca4ca2530f6ea9d26236950f52ca741131d3754a870f54e84754a6f4a9ba11d529bc7ab750f1724c9488ba75d24488b9b5294752b0910a43894c3c1eb2932c74424de6d4491d1298dc3c224db094aa9d66a910324681a05ea6e889bbc0de9f428fe27502a11037a8429ed420dd888f52330344cc32947b6c1236ec46529b8b854a3c4dba405268f2335bd5b64da5612af13e1039fc74a52bd1e0daa54d90310f330a76d829d0e7354cf5121194ed244663a9f04fc4d02105a3a04f70326c2248799bbc3d84f8af3dc4e06db50807388aa51250894a3caf284bb3d077c0d3626d126d1de1b5366d9429d74888c1c284e68946450850c1d1e9f10e44bbca90a144b6dbab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x1002c00010000000000000000000000, 0x86281fda00200000000000000000000) :=
  checkBlock 10 10 17 0x7dca67a40c8abee025d24e1b61e2127b0958ba126d29606e91177494911e5348fcb62ee981894c0df6ad092b9d138488b94c14d1efb42409174a551384889a846b7dc9cfe0919fcee22ef51dcdf0107f7a83fc8c7aacd2b098d83fa3c2b4a1308de0ff1f286267b1ce1dd4223d5a731298f9428b9174ec42602853b8284d33d0a18b9dcfeb38780f53fa3ca32302b5226f1e495081254de6d9187952a6c7a86f4a95a4240ff49928f525613233a856c7f4792b251257a92b0910fa6a46fb948569bc8f1013bc3c338df1f03ca84a67f8b9ee069d11923a89053c6489374d6fb01b54ee909d7aa5473a3a8984842a249510a6b7dc9cfe474465127ac26361ce1133d0b71d4a9ba631cc3753a094c6cdf1f2952ab31f64f422e65919126e99c1be3a6e9fd2a48a0c20df625489428e61cc8cc25ce88a3e1e08506f4493d1be3695319fc3f8254ba7f2054a44824b3328c8ce68f0958ba12084ba65b4746c47dd28c9b6462126d1eb1d4491f12d9191272c5c13f2da3bed4a8381aa426d1223a89274224d6424e53749d93becfe8d807f8fb754a89232204776e93a448448894193b1d1d21cd3a4085511512dd3fa861e026f1ba39b51d41a7c052ca51f36a7c914193ae903a9a67a2431309b9f9cb254663a2053a2331d52a8402aa367350cf49a143138ea2606b520213a7f8186907387a069d3081fc52ba6066507f81bd5150394a65b4ec040b67780814b2992c8e1edd8b90f13a073d24a3474064681bd481ba61208fcb4ee511bc4b4a27f0d24f5ea092771fe1220284bd4be6b0879ac8096e2ea5080a1f232522367780a1e638bb752a0753da748086107f918ef879d4f6252615289ec3dba8f25480807f47ca6470343d0152874a5421e77809ea8f6e87a98424303a383ad1cfe8f20414d1e408fe9d3dc5c3988ca14813d84753d428814e9ee06b5508276024a9445abbc22b1fa18245cb010918fc26465ac5c909014892a09129c8c809bcf65ac0d36af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x1000c00030000000000000000000000, 0x862a1fda00200000000000000000000) :=
  checkBlock 9 10 15 0x20a8545c4290993845e766b7f9fc6e92a20b094983963e4d374ee0ff179d87908b904b6811092da4c730e58f9ea9d9fcd645d2923a528e97a9bc4a52b094ecf70f13e17cf60d69304a9274b929ec3d9cd09878349e4429bc0d26b379ecff130e580884954a54087747cf60b68112542626252611bc9dc7e1e7b26cce1ea5261250c14425ea50c5c07b848df012694285398405fe13391bfe922b6124506e9a4f5415171d834964ad3592a6f3fc6c1023c96d262430504fc9cb63ca4c0f52ac14b63c9fc1ec13e7b9496d264a9864a26c19cf60953096d3e47dff211013bc3c1d2772b4952d89f94a5b1e4a67f8b813681569e41fcf64993e1024d404ee0c2ad4a8934d96e1210a772b4951292567a7f0fe4a8ee91c6c14273828a14286d087bd4ce2d9a52a0795694cfe7b08fc151739804d8f9a4ce7b4aa6cdf030fe22e12aa79e8ee13a5145deb4b8782148494eff999fc222a79e9ea928f58b81bb298f946969dc3cd609d14e85213273f82752a6ec861e6b89809a813b87f74877cec7ac252606f7a8ca7f212834a96e062743be67170857a8214eef54e8319c24f4f53750e6716c4767a6e8dd7a8899646d3750e1baf541d4a7f4a9126f073328da19c1eb5348e1e7f9fc894aa9e36a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x1000c00010000000000000000000000, 0x862a1fda20200000000000000000000) :=
  checkBlock 9 8 17 0x1065b3680a6ad254b6549b45692723c569427f4e848a0d5e1cb23036a0d222b4a14eca44083ca3ca14ec14c27b928ad01024fab4a65b4e89f579ec8984837ba4951259ec1c9282d9065312547e46839bdd26d047cb70936a0e20f1f37ab44881d2a59993dca23e2b5227916d0247c52ba4da3bc3be465b073c949590907084d7e5247c8d22570953686d7782da054a47a0f330e606d3ca44ce2054a83c7cde9d0833791f8ba1206f2cbd447cde95488791069148413f238fc5c175070909d4887aa463e6f3d9210914f92937c9413a6f8fc5c9686f4ec260eaf07b3a8da0592aca42ac8c57c742ca440ef072ca74a58088720c728694e9ec34a95420553dc8d070b208f9064a87529b42bc94c1ca540692125439a475728b2778a536a75d21d2779b512b54dc0c80877b75193d5521baa9088d0e2a4f470a75baef498ef266ad4044ce4636a0e9d13a225de4fad42b45095a9d4989f5a93305a9ed0649a3c0dab54d83dc9d269f09b93d3649bbe463d43d55272a7c72c3c47836a7d6a9b5296e060a59ba5445c4a46d5293f038da1214aa1729bab5040d4a657a83fe3681c8ca54a89509f7aa242531b7aa95158e889254da1178dcb406f8ba95298dbd5baa90a11027b1b60621ef506583a5427e66dd12a106f50ca9583c0d522744ea5417e3a3d9c2a1084a464aad72a4cfefb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x101000c11000004000000000000000000, 0x84281c4210000000000000000000000) :=
  checkBlock 8 8 15 0x11722e45cdb4c9fc17e8b38845e36f53f844a648b45ddeb311b11b77a6af559865799f6a709b79824e473509ac0c93358fe9b2360f64ccd646f5599f4b70529dc93be9179491f8491708b265460ff071331f2251759d766a40c73acca31453ca941b66b079358ff0759820735849949b51d764a8d011a99a8c3d1b6d98e21eef5b87ac9421ee724e4a7d0f58da268b0859a92346dde085989351226d2699598132f559c3d1353cf47989ac246da2ca7518a74d9de13b77bed13026cde599ac0d6e9d22e09944a8c9381840cfb51a24a793849a941ce7fa2d170daa744acce20f68d946b318efb39c47dce16651c7ce77fa6adb3f898831d33230a38dbd5660c73ec7db6ff13b6da2efb01f66b1f3589d9332345d661331f51c0d3644c22f1b7f899a2ca389accfb0fb9993328d3a49c0d6f1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x400000101000c11000000000000000000000000, 0x84281c4210004000000000000000000) :=
  checkBlock 9 8 15 0x99c1cef09746c3c4c88b96ae746a8c225ea12699049a6676875988bbd58e252c710f59a1e0e22c438877ac3ddec323a475369d84ea6c9307d6189fc744ec5d36b508ba3a99448894f926b3a586d11f41a94931369d2342971d4f83bd2e1e8fa254608ba24e29f11744a8ca50a54f8a573884a149949855d3e265466d44c743791628e3a147174c84da7d1752bf44588b5b93627c1a5164dadd129d5fc0c73829e5ee70caaf5191f0778fa8caf0a53689b8bafe0609b8fa2e870993691f46a8c45cdabf5982962e8728cbf4f4126898aa06fd63bcc3281cf174785387832c5d0f39cfe47432c5c997e9b5120d28f10f4b84c4ca538b831c5d036193289468830698aa3afd12543a6c1863a9888fcc51d3f4da22b1722c43d1ec334a253a136499f517081a1e6b24cfa990fa0f34d9c5268d57893057c8cd67d042533233ea3a8ba143f8579f63e12e7187a2e8d0a3739e61fe2e11b3d1cf171f449b0e1e895981dd330f07f34a340afa7ca61e2974f8bbf409347cccc292845cee7f24d03619c49d079abcc78f8329fe2e187538791f4951d0c78ba1e579fc99a064ba1e9da789726c26d0a7f2061fd369d919f54adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x101000c11000000000000000000000000, 0x4000000084281c4210004000000000000000000) :=
  checkBlock 10 8 19 0x11307d458c377a069d031de72fa892f13a52afc1e54a59d1652fd084a8c51a6c40d364f89b24ab36d9c51a23a1d46594bf44d846e7a8711b9eb6d660c398b6c9f40d465ba348e89f2a9b616e51a2c46b6cd29d44881afc36cde1b6fd40cf54f926b329c3287ea4adb1de44acca73ea64b5081afcdb44a748b5d09b638225668d044b1e5efd2de262dc7788979acc26697798af77b6e361131747c236260b34d9c4890d29d8dd34f598879089d1415f4f27bf54a3f53d5a861a5cf27d2344b93609d9ad3e1371b7798e6d8a78bbf47d52889d5c8ba274510efd469c41e66d9f63e8b85b94399c4d1b1f69a07db1e4e5bc4d1b9e9031661f6066dc6c40d6e518e753c5dfa89948a508d51826cd29d2354adb2cc7906da95fa22c45b6cfb2d517469c4a597e2fca34f8fd174186699ea268d59851bcc28de6fd1758e0fd2ea2c3fcc6c30a38b83fa3586b36da262b4923a0fa1273359a3b3b07dbbcd6b74d8b34f80f6793fa073b06937a2c1f7174584767b333f56681adc1179d974fe0c382acc3d62e8b40d6e9f0226c79396f49136db2e88dbd63a1e6c736c22de71545d1d7ea8c8981e67549cf5fa8ea9d12026d66779b68526cf42373d495b643844b6c87599f40db97c4c4bd5f1b9ebf53231c5d1367d09951c742267d9ea3afd5a9150695187dc956f3b21479b9c4583badcfd519869f09b5187ea8c9d8a32fd3644ade3b031fe11e22e7f619a5362071d026e673b9e917a4a3b157eb6c40d3e61861c3d1b40d6e30d4eef4e96423f174be861cea7051a25668b8c72cd7e8281a53a4d06951a25b63d451acd0531c22546dba19fd270b54f88fa254608fd14e744a8db6099a6a25668d08dcbdf624f1743d86132db41446d05a6bd566ef988a506b44acc89839d4e89a6d0d05022d125face8b271034f903618c353836dcf4d41566ef07d4c91245c3e91299234a75988199447d124e9054640c3ce3e23e9f8194e6524c619f54afd94845a9c0a545b0c46e0a51acdfe7d859986ff63822f3b39d12a313b8ba946388f10e892954659d0db67f0a37dc9c4ee061b61b6638b98449bec07f6da7e769498e8ba2d46127133ed4e31c2367da24a78b88981a8c45e06619ceb34c847ce78b93c27c0c7b1cea74e827e06f518e7d52bf63a6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x101000c18040000000000000000000000, 0x84281c5210000000000000000000000) :=
  checkBlock 7 6 13 0x41586558ab779f7230fd52c4c112a57ea3a06b22566a52ac07d91d26a29b3385593f1312e52bcd168509b3f83be0a9a9f51d5588712f33a12ab89c7c4d89b55a3a45c35aae260a5479f429e26fd79abc4b861ba448e3e9b3e81e68959a948ba6dfa1668784841e2e9b3cd5f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x101800c10040000000000000000000000, 0x84281cd210000000000000000000000) :=
  checkBlock 9 9 16 0x52a7cb723639c8d88b7393aa511b8ec8e4248c9d74a6c8ba1e08eadcd643a6c9f42a06fb21e11f3f05144a752e047c3e7a6b23a4e8fb055781d2893ecf51d012f419ec8ce935abca747e3610e8b23622516857daac43e3e3390f1219da5dce23443cd682cf4264d69b5788e8559ac879e9d28501f67a6b4fabe361369f1d32304ca2c9b2991d44b9e06b3029536673f844a95161d32322e06c3077578af26a6d2461d25992a7a8d089598ab8d88dcc53f0c335a251657c75320774c9fc1033ec7dd282a253612f9982067b2f8da0687048cd6af3ba362471b0e991a0a8959aac448d64384765e8926e3e1332a32335cf426646e987b9d2e23aab099205064750f3b9373104cb9c9b07547adcab2789b7f9054f5d32323647e5e4d83ba647d204877387d55a5c12e813e91f9a874c3c87a7b0546e62043cd67a4f3fd058ea253acb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x101000c10040000000000000000000000, 0x8c281cd210000000000000000000000) :=
  checkBlock 10 8 17 0x2de7713014b157ebccb735a142ae260aa528fafd79abc5b826e8a52c55e6e70977e96e23a991f4fe1ec21e7e98a054e0774c96e5909b439027d4eb2c46d061ce13afb3b91b1508f214da7e99423afb4e83f6265b8f8f373a2546235053f444d565b855a2546fb0a3112b77d95661cec28cd6112a57e85b9366b0fb8e9fa899da1408d98a8e26295e64dabc14f15146891278a93f5295e9b79b9d171702bcd7235584cd278ecedf67387ec6c5b9fb1330e421fc40a8c51a140fe93a754628d0b3b04ec4d471f03e93b0755946af39e2e9f08b03fbcd969727ca39a844b0c32c91cd5257490290a5c61916838c322cfe9f0f607b929125915e2bcfe4591335485d243a6cfa0fa8744c44caa8912f09083a7c9b8ba3e0af91a0c8951825d127714a8b20e52abdd33526a09f91a0d460fa7b25ca574c951a26c6596e4dcfd0704da949a12783a464f1367b3ec8404d46a0c9b2264626c45a254aa302dcee4dc8d463e89ac1c4da96420cb9f94a7726dd3254e8a30909469f3693b352dc0d6af45852a2c91a75867d010e7d3fa5d865bb2c4fe6a0ca855193a116579f49902bd1b9d944fa4c9fc45a76429b09dade264d84086d459fd1f0b706daa9feb691a7546898e8294e29b22425d031d02053b1f4767e1174dcfc3bc1e973508b44c4c08b206b71d4484d5168952a8c739290ef1d4d44f9844ea04fa22c13651ba8459466a7d5289ac5c1accb3bca60f217ec0c99842cf47d879e60fb07389070cb879e68b0718a9078ba7b511d20cb73c3d174590784cd51a0fb2147447e6a2bc94c3d1f9d9dc4561e89cf4878af81a3621f3d47caf9da27077e88b917030909f52e48e0646899235471f10981a7c23a7b4281cd3e3dc84faaf4d8f310243ced091e620a215fe7ea1e0f1b11a4149fbcd0e37887a367d20586cb1213a47b81a2e8d83eca4909d3031053e905939fb1b83a7c1ecb20852ecf4fd408ff11b20cf51aa31fe798e92066b22cee1e690a1ce983a947e85127a8eced0a3cc2369f2cc1487079cfc9e22dfe57892a7cb3213ea6cfe1c41970f9aa343f43cc828d2c891bcc2355e45b9c2470f3cd2ecb3ecf54e0e748e6b312624147fa9c32d02a33f831a8c40e2ee99a9b40ff354384d9ad139e8439fc65a9c0f71f2ca6e0a7d044d973f7f88fcd53f7391328e071d27a29e264b843e272907f74a1f352a8087539f67acb295038da3446cfa14a671fc2acd4810fb3d43847e36f3476263cc89c7ce714b0f51bf512b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x101000c10080040000000000000000000, 0x84281c5250000000000000000000000) :=
  checkBlock 8 8 15 0xcb0953f9460778ececcb93bece703db2dd224683b2ca312344d96e94f829d4683c6d134ac8411345834cd51551bee4e26c44d16ab1134491509f8dcc5f6a342889a2c3a52a3baac256461f69b3a62a2050f21c1dd164fa142266b408512ad166944a8c26d0244b0e760aacc626a38f89b57c5c10983ca474c8d961bc2fd213a60e3da048b4d8fb2669b28c8b4a822c9f21e9a550698b8ad9334d9867dc5d1f5fcd432e2608b61afcfe1024d57e8b32dfa30c8ba6656d137da7ce748d1f1020e71761afd471d44c0c8d865a3c9509eccd05484b24aa6c32d5e8197e46082c3d03929dc21e91c95961372581ba443df6087349de06953d9031037db2cc3065ca63a8ba2c236fb97bf44f5d223eab30c948c3829d2cb98c3d12ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x101000c10000040000000000000000000, 0x84281c52d0000000000000000000000) :=
  checkBlock 10 9 17 0xef44a2c242fd1fc9b3ea2a26a8b44b6c36d073e9369304b91636c3ca7c8b3fd3c45a6cfa043cab29a6a3a8b077d265228e6a9f44c0c7d82867f8dbfd2344db6a70f39a8e730e2e08ea0682c381881a7c49873c753f157e881b0ce7039e128e9362e47c8ec0ce744a04954d88304d5e68328cfe1e6a37e9dc1037da8dfa9f26c3ec749a430e6a992688da0c35a64c3448c34d80ee8322c5c21e819ae6afb265fadb52afc093bee9277215122671322621d0a8f9967d4f89fc4c26a891f50b1709792e8927828df6894fa1f3b2268da1ecb6d89dc6c175e68dc849fb6d3629c7da2f1b0898e844ba636cb04abee4e22e9da16368b11f29d219184ee4acb9392523e6d09d9967d26e7b2129e367ea5c1f64630d121268b3b8a7c8cdb4b81f4ef232263e2860fa99496469730d970f77aac5188da0c7f1cc3794e3e90a9b79826e427b0f61065f294fe26d4645d217ebcc3f4fa0fe7ebcca33b8833f49092179b2e0e1fd7e1e60fb25909bc8bbf4a34da060613591c1c839d30308d22efd2ca0c20ecb3f8cb1971324c50597037e9f53e27c3e84f9f51790a1f2303a5ce919f5370309940a4210587881d3e42773e9031033ec8d3e10f3dc844ee4287c9448cee3d92387a6556cb7783dc8c732470f12e498972424961e7b91cf41e71b43e7a0f38dcf5034b94afd1fc4c8a58b9ce14dde0999e9347d164fe08bd1e6a4d1651a8f0799f4f6358929fc8d1eca609779c6c0b275204a23d88d9adde46c8c7ec4e7aa722e11790c8dde1a4fe1ed1a043e9f4b91bbc87887c8dde79a5c1d30308a34bf4d63d83dc8ddea53e90909924a4cbbe46899fa7b0fd79a061de7ed6e1e97659dc8d8e9529260f38bc54a57eafc0a3539d4b20d63f8fc854083aa9c9fa3e53bcc28e960f3409fca5a8e47178a890c8c14c7d918def339c378fb033d829e47210fb034ba6db6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x101000c18000000000000000000000000, 0x84281c5250040000000000000000000) :=
  checkBlock 9 8 16 0x3ec8f9ea06da9e3f353d4da0933ec1cfb4d812ea71e63f2377aac3cd039a88b3f9237783f9267107f91a6cf53e9461fe0fa93799fcef3d67a0499f5371f09b8ba470344e3ab31e67da0640d361de7b36d4e1121cce2779b4fd0779a8369e41b526953ea3a49cfd22626044c3cdb3526db71f5582a891c7d0a12a854d95645a247e8873692a27af330c8e1b48b09b81a271d3cd1212a82c1d1303c9f5570f1121e53655bbe469359859a1426cea42cc410359a4d0a89c7441e06899e659bf42781e647034d8795590343c4d8fe1fcef236d9f55e99112525b627c23eab2be2e4fd2387b6e6a92929081b0cfe36c359a49b22c5142855a6c81bbcf3210f5289325387913e27d234991743cfb53cd4e2022deadb6197f17247153f887779b69a1f67f3bc03ea2e66ff61bd51f40c0afa1c7c0fec3a585f9875199bd5b6919f645c30d466d8db27c895fd445f9b6af81cd43bd13ab893afc7d26e0721093ace066d9f606dcfe4a458f53604dc8e06b33edde958e88bd241123d5b65794749061d2dea8b8ba1f29474534ca23e7a995031f63a264930c381bd436c8ea79f6526d0af4f821566bf28caf8b98645c81946bf30df6028d126b8195f1749de62071d057cde530f01ad0ebf28e0640c22cc2c328dea57c5db7351b61b6af8b8c308bb6cfe5397c8b88ba155e8b3ec85faa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x101000c10008000000000000000000000, 0x84281cd250040000000000000000000) :=
  checkBlock 10 10 17 0x45a6ca30a33d88ad25094bb6c37841c6ccb748fa46db611736cb222e7a43c6da37177aacc8f519fc77883c4c87a4ae928e061092d9fb07083c4e520e25b26c41e76639183e9a5e67924a41de689ba56645426de67b1f487a5c9284dbcc9f43e3e89acdb693022cb34901ee46e71168dbce7a205eaa30f346e7ae9599de44cab93112e71739df2346c16626071a498c3d964a3919d42367f2fc5c2399628e462266f02ba068e8fc8cf61154dcbd234b88da273d59bcdb6a710f9a83d50a7f26db69082cdb70f1671b1053f8db1ea0d735484eecb2ce1f23778ef07b24c9b2126a40d36a30973591340d7e11f819564f9ce7b4d840d464d59a163a1368107a9ddb63bc8b9cf033ccdb4d88db6c738bf799b69345d668509b83827e6e7b20ebf06d91d26b3429647122617f07819e66d995fa22cb3073acd4ee920659a8c07f31d166210b233d8919ed66db030b6d1e1d2b3091c25e62ce2edb53cd51a010b23358f2774d83fbcd9649c0c8181e6069b909037e874c0cfe9f0d60859a885909ae46028c86469b819232064d48127b21919ac7f65bbc46d139e91a4fc4a4eb0f6593e14e8d0753b8779267b2123e10a6327a42bbcd646c3c29e7a1dc9e88f9aa42632f9fe4621e215df3d21e1cdde772352edb20e226fd46cef48c909e4859e88ba0e9b276fd3b90f485261b723035c3e46f532d4eb33ea6409fa29e48a11745811f87b6d0335a650a7749c619a88bbbc1fcee859081fd47033bc29f2340e76063479fc47a8e2edb091b6dde085459f6062066dd3c1fe06558b34f9f62f218e8454d27f11534a9c0fa7f7988f0c2b351830c5c1ecc238acc7d11f79848cc67f8ba9db735469131ce8baccab090a2e9e242794fc0c8d89989a2e24210a7d9ad3c9f81b6c59851c5c51a7e06166bf485e626b0f48434c6c40d7e51c5db67f0ca3e91336ce22066dcd5214ca4c44d66079cd4ca690fe716da9dfaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x101000c10000200000000000000000000, 0x84281cd258040000000000000000000) :=
  checkBlock 9 7 16 0x23646d36b30932257e27c4593e22536bf02fcf24d4d88b44acd0b1d11632d4e23e87a256611d44c0cf31264497d7e08ba06895fd6cb39387fb2c40c9a30c8ec0d12bf3f9b47a821edb27cda89558891ce9f116116858e879c6d2f035f8f345ce729c20751a2a242fdce7982fd17351b5128559bf4225322fd1607b45afca73f81feb74594f2136c4484d9ad323f94eb39e87dcd42b7031161173b7dcd42662e9b44881c5ce73fafca70db9a88b29cfe1ec44a6536b30bf5991740df60348bb1742a2417512348feb3458598f54eb78ea542fd2645966116b3040e2e7728b0c993f88fc0c22df62fe07350a5906db8b91621c3ca7e061f71739d7e36c9aafc89619fc1e532099429348906b3ca55661e5869b8e8034c3d173b8b836a3db68199430cfe0ca6d484f28d88d8f26d4fafcab2cc3ec8b3c842a2c4fafc30ace6a897ea944d8794486d0898b8f5849433f636db539090f54a87aa047944c5c1ed064d88dca513035b85ba6c425cef51ce9aa2e45d6f0f22e1367ac5d6e4bbfc46e7a48d1b40dea9f084c94b246c8b9e86dc7c27cd71724a5362f1b20614ba09ae2e6dc2421eff40cb28b7a9fc36e120ff8db2e7a36c87c6cff0d236a55eaa70f59e88a984f58b83fd96690daf5538db09f5ba1e1362a7ac5cf24ca25668d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x101000c10000000000000000000000000, 0x84281cd258240000000000000000000) :=
  checkBlock 9 9 15 0x11b23604dc6cfe7d09b3fba6064591b01e5374f3fc0d0f6da943f48e9fa9326c1b4fec38192a21ec30ff1d26c43c8da64e243d86fd6dafc254da7e89f23611b359f53653a56424cc4aa6cfd46c0d68f13d44bf67665c3db61eb1d0a747cda90cfc0f53ea54861b41acfa99254f30f24236b2c246cb87b6c32cf5a1835ceccb8ea5e25ef539832c867d09b7a9962827d429ac4da9e471b77aac1ae360ab77c3d1b7a8938f5225df338e88dd0447682930db99a25fa41c5f90a839eb33424424c6779fa1092f9dc65c1cbf38a4ca723e918553d61e3a6068d845c0c32d1b87b6c91845c75966da36e999822d7e6dcd5868936921196829b671073a7cd653912036ca5130f6dbf41e448646853594e26b3d19693126a77a82161e36b6d0544bbcfa069249aca71ea3d4fe0ba6f448ab0ef55bd54e6d10a069448fe852e94e46c91879216362ad4eef0851e5ea7f3ecf41566b3e94e73853bbc99bfdb61168924e7f8181413ecedde85027e767fccdde9294ef527643c0e371d4a83bdff1b40c0fb078d9967f2364ee0e41eb27aa5418699d24f20c39da7e264f3659e60e458216467922cc38783bd972930c429eaff10af38dcf479844c553643d160c393bcc1032373c3d036588540e36e904fb9e46212f31864ce8679bfe2a1132326acb8788532c215fef58db6d1ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x101002c09000000000000000000000000, 0x84281d4210000000000000000000000) :=
  checkBlock 8 7 15 0x2525d8ca273d0854da6a0f34fa16331d22625497c4d034653221f29475f61163fa662efd13245d1d5087fc643e87d8ca849512987a5efd49830cee5d1432d8ca6d20624cb632929265427d23e3cd3e319094998627c6ea3a5d1f6521ba6d1e67d4cc6443820e2e870873ea654221c3dc7c9981a6c2332f7981f66aa18789b0ea998b847c5d292531d81bf512a304b9f4d20d33323afb043cce3b034d812e511e4fb4926a24a7d9b69a4ce3b038c89510f94a3b037e83c9f43ccd24ca1445c878ec7cfd0e53c9324b82fcc7578e8f3133137ea84fe1134cafc790971e6c247d3621e7fcd4e5176327d06d254f234830e8f038cc748984cc4c97c3d86fd49a94528852560612a25f1345d32fd3a830a947b3946e9332307d4c92a1424aa94998bbcc3f62e849193f533133f913206a52141ecfa4a90344c3fa557e4da6526af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x101000c09000000000000000000000000, 0x842a1d4210000000000000000000000) :=
  checkBlock 10 7 16 0x41c8b9177e88cc8d671312949814a9f7ea8e2e5ac0c184284feb54f850bf54659926f302470377a8cb52cd120f2949f54a06f4394e7513e2527d77a2427e0620735879fe9350b0c7a9fe43c49bf62624ea384264e9f94a4c51a26294a38eb0e062924265f351039ac752944c24e5e81bf5e60464b74753a4cff232252a51faa32d53f0309490377a8d120f2949f44a5fa8ea3d4ac314628d4a5393e292a50dea7498126bf528a54fc6606f3a59ac51a0a15ea709538a4e1e28c1f63e99255de052d2dfe933bd861e4264f2af04ca1d6ac305aa1d321df2345d2ab308ec5d1209f43e6a91a24c611d4fa6487b0c9484a4fa5d13e8fa1f3544c5dfa0998fc8c6b77a8e0640c2cd2a82947231122157f1709f8183aa14af93815e45a7a642be52a72d64613f0307f2fe3aaf8bd2de67b0a5838790faa303ec3e32935082330f3bd468921e8ba95ea14f2945c45e86ff18612b2f7ea3229c52c5d2f232ffa4a840bf97a8d264fabe261fea30793fa9427d6a1a54a2554e851199987f3fd665193e53a4c18727293154667a1194b986ff05a96d0e4a9fcfa8e89f12f37a4c44d0e4a9fc2952aa77ea844c83f9947b3c8a12954614a654aabde68b05a9fdfe285320fb1f0faaf09982bfd2627b0723a07933a4cf59783d63a8bd2d46ff02660e794152628c790f29350c8d862d428d4ac30871ed461428f6193e03bd32a3a89ec3bd46c327e468909f619334f42bd32959197e9381a6c1236197491bfd1248d6a1ff1322648cff3c9fd4a13f131164da5427e265fa3ab500f319899f5164da950a1869925c9b2fc2528f61a948e877d1ca3c758611e4fd1ca58b84da334f29aef91a8e060bf37c5c256264c4957ea3af32628ca4a8ebfc1ca7929d16a5232538792fd162fd369f04fad487a9e2605d1f5126905d7e9de919fe7551b0d42fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x101002c01080000000000000000000000, 0x84281dc210000000000000000000000) :=
  checkBlock 10 8 17 0x4f8215364a93f3b7d89f73820ddea58da2c11e4aa342292afd52c3c44d4a474dd213134aabc1747db74395063ca353e4743ee7a1cf0922cf61e4ca3ba8c3c8dd4761211798ca4caaf4a82e9ba7923a23b192fcf303106438bf37986474466468fa2e232598e96c47666fd819cc4791a1194696c6ec3c4792afd8babc232610d2fb2c9ca23f170fd2c9841fb0f3bcb2c3438dd468794aa8d42751062368346834acd46578a32368b252fb057a2d173ee5331037afd66518a3739ed2a1358e91a69464394ba469e54a11b5d11946b9428e1e8fa36899948c9338f88d4152987c944c5ba4694a4648ca52fd3290f1297e9948dafd193dc5c1471d51e663f451c5e1efb509fc212e794842ccc30e521bc61964469cc9522e6617e9fa6717465fb034d8fd0a3bf60642a2c30cee11347cd733739f67f4f8fd11a4a423b3f81c5c6f7e9cd0f21439cde3f422c3d1b8b894c3df67f508771161de8b27e6e1650e59a0c0c2fd8b8597d86161a84790d20b25d619ba6528a7e87e9a434a0c794583499479619d445d6639d3e0e7599a4c261a344584da2cdd94a55468903bc6e9a48c30e471b9ea2e45e6a135414c24ad667206135914b31134567681a2c3f89ea84ea43b0c8b88bb76ba27643ccc9da461428799c3d179ace47d91b6e9361033dc5c619034791699c3e6b2907b8b830e37234bd299e899c5e6a0a194c6c4ce6b177e80e68f45ccc8bc6ca38ad24d20f6951335994c3f889966e747e1e819464a9dc2560647d469b22e10b4d456267d84d4c2850fee73ee6608ec7eae5b81afe121f66195428d4273c740feb34687e1fd4223e8acd48ec24c3438a33f443dba40c9aa8d0f509ec266fd1337eb7693158b9a428e3e21f1f12b03379ce0fb45e06fd1670f1fc40cde26cba1037e93cd28b5f83090f7d9ec731fc6f040e6b17349dc1862e37986b350ca5129d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x101002c01020000000000000000000000, 0x84281dc290000000000000000000000) :=
  checkBlock 9 8 17 0x19c4c83fcee8d0bf99a152e4ac6c1de6d1f4dd3f53207d99a14aba342166a72a652f0f04d9df5711984c3c3ebf5324fabc276714f93626c9f84a2e133a19098d91b79a5caf08797d5e34a8d1a0e55fc7c42bfcaf4a8235de9f3fc2fd2a4651b25069469362548d3dc5d427f09481bd2a50a6dfe7f9983f532468fb135783fa849903ec94c39a9fb57119999193f5324a99c25652234958293204cc66973584899619ee1e9323a25ca111551a6a4d52e8d24cd20e77eafc35a7c87a4e5247ce70ff8ea3e23636a11cf0f3784b86346a52439a4fa4a40f70f2d84d5fe8d1f4fea126c3bcfa1431d1427d1b50e1a4508d27f1f51aa38b8e713594a7c93051b9c93b3c741fd2e4d9f41473526cd28d11a465464ac3e12142970ff4f89750c6c2352f0f618fd0bf36873c5dfa3ec3c2671943e6a8d9ca971fa3bc394d2a1164fa36872a84e71ce9747c9f46a8d32891de0d28d8b837a4c30cd2897f86d112ef142fd1254f91a61a1206946c5c7d424c34497e7f8d873c24991df330fe1131542666ff12546a12619331b4b88fc5d091fc34a34106ef33a6492a124c8949849973a7d460ff171cf090ba0f669253093f9fa9305328cd28d26a224fe03d9fcd33d49844a5d42c326a252e724dfa26b3d07b3392e8977a661e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x101002c01008000000000000000000000, 0x84281dc2b0000000000000000000000) :=
  checkBlock 8 8 15 0x84a5c84a544d5fa0c68b25cfa07d9ac8e4aa50ef4a83beae4901ecc7239aa330f3e887c649b6e88ca370344dfa99043d1f250e2779fb175087ea553e0b2e512a164953ebbcdd0959884acf6368b88d92a4594a32fd4c88b24a98c24a108fc64455467e9a4fa50d244c51faea4a2847d4c8998cb94928398c64c509328bd323ca551a750a58da26236121ba8502ab95428d4c8215ba7ea648d1e6ae12add045c6c9ac5dfaa51197290906391a2f353969a3488bc64459a509254b68d3283c9f41a62ea52149b27e2a26c1bcb29911ea52343f5e6236268791d2364a4a5192328d23a4db74fd8b89e9fa752948d4ca84f67f12a2273d23e89afc9b0819ecb272c65320fa46c3c11b3587c0e4a08e9c4c28528c4da54464fa3cd364aa361293 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x101002c01000200000000000000000000, 0x84281dc2b8000000000000000000000) :=
  checkBlock 10 8 17 0xfa8ea843e8329e48ba1e994a8254cb2f11d465868f0994ac3d42fd07d7387d1fa1f532e74a84c9f4256521f632fd50bbc1f683286629e877cf4fd27b15a48953c81fb3132a54e54c83fe4a91b9d1f206dd8483cd24e58ca343748d3e92a4247ea947530c5291f3fcfa993b8a514a4ca528c9f43f4ca9573894bf47292a991328ca354207d3c87f9f44d4ccec425063e8f20fa79528590ff369f532e7072a64ea3e9191ca9946a869a08b468ef14a5d739f41ba533a8991a51a13b87a668db94faa1439fc4691f43c1751aff264fa0ff1d1295091a4952b0f9e887c950903fcfa6ed2e3e1423ed361e7f21e97bf4ee1868d04ccd61e06346d662a11b4b7f9f423e7fa1f453a91a3fc8d1e499394faa18ca4c23e8bd16920eb09093368b24c5cafb02ea84be3cd3e1b5263a9368b0b62328d498dd2331d235424251d81b0c7204da867ac324c3e91e05727c5c8488f8ba0ae70ae4998d1a1ce8b235de26b172932f3bd0f7e96c3bcfa9a81f51e4f41445e2a82a6a634688d4d4ef9ea3a1171b3ed0f45c3d87b8b8ef8ad25fb370da292fd11f27a34369862e84881c747e83f9fb4b9aa87170fda4bccfa46c0ca8f1febb173bd868734881c5c49899a1c9329c3c30cf60faa139c2862f43439fc22e6961a3e0ff170fb1f43a6ca28879766a8e8999f68b93381c747d368126fb2e9f5cb190ea2e843e8a7d5093e45d0f1318ba1c9f73a3eef0a2bbe2e3bc7f8da061f61e07d36ccc8e8ca286e740cf33ec5d0e4a82db3387a5f3b49881a368b206fb4fbf65209b3f4d23bcec235ca2c87d3b8ef4ba841fa7d87a2e7f917465dee70a13283ab748c9f4fd2c88d369cb4d2321428d236fd11ac326e621b4396728d26a94bf4d2119278b33506394b946d3ecdc3f4ca72831cd51a07723b748d39cda874ca244161e07d498ee476e8991124c9dc2661ee74181d50e590ee69508509a439d3214c9926a6d34a251a112fb25303206224f7170f612a44c0d3e97c6c8b86d0a13d9fc9594c3c7da2e1f68f3488f44c55fa0ff1b11234c5c132833b9054a5131f087a1cd21f41f66a829a512a10834387d0b30f9e9321f447d0e69264ee1164c9a41a5427d44b9dde10e69089468fa84c7c45d1a24a838fc0c11a7344823d0f1d04398657278f71747c7f34a85369d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x101002c01000000000000000000000000, 0x84281dc2b8200000000000000000000) :=
  checkBlock 9 8 15 0x3ce362643d87f4c9d6324d82ac649b2ecf4175369a87dd641fd0b3525e331d0494d271498fe9d021e3757398fe10387ca519309191038ec4d1b04ac76062561f294592911345a1e7b8b92f25f1943c97a671d45c2563a8ba1f297d8459643fa5532fd1fa1fb0325ce250840d1e6d0419b64a09749c0c7f7d9c41751d9aa86321fa953943d8a13f84abcd2efb0e550a2cf21a41b495499e47ea841e50a1dc32a84fe4ea2c494fe998ff45811715a4ccdf69708ea3d1f3593a02351f4f8c91d8f9ac9d3682769f1d45dfb034d89aa2c4ba0c22f359989192948e9f3587a3c8ba6c12e438d9dc1f44fbfe6607d22c661e9312e2661ea109d24e1e21f195089306d329264e9424bcd51e1cb1945d3703619390999ac3d1b1f6930e2194f24e5327f04fcce063f91b8b903207197dc741fc36a6cd29d10387a268aa320a194a667f8b85088abcd1d3fccc1432949c3c3589fc3e528bc0df621e650fe954cbf57ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x200101000c01020000000000000000000000, 0x842a1dc210000000000000000000000) :=
  checkBlock 9 7 18 0xdd509125386ec653220a6d46bcc4bb0c4764e8c829a6d8cca51a9f0fe11729998495a91d0989c6528ead53e3f403ecf60650ca5fa13b8f93e6b09f2c9fd3606eca48535d2632b57983bd465fd243fa8e3f57e829ee2e136f307f4e91a5091926d129f43d865d04aa8427b272d6074794a0a21e81ca505618284f53f881a24f54aa0b4b2fc4160e5fc543bd2a82a9e2e04d9fd0f5952c2be8e93cf45aafc24e89a588e9fd7e7ec5c4dc93cf53e8f91f4dd7f03799bc4d929265de0f6ef1129fa4887a649f728264d69f0d70f061a253e509fc4494227cc3265cb3d3c9092129f21e9921e49c93c1d3e79d5c4f9dea704fc0d3649dea14eef3cd0f2667a7b4a8f31e69922e0ff1787a0622e7f21e93a9dde7b12a15ef393a32264264f6f52bdde9f51827af35a9fca712587c5c87b960b2307ea2c44cfe9f28445a8d120bf99a2c1fe3a9f11d374fea11baa74285089b225468ba2645e0a310c382946e5468f50f3250f53fc24891de4a64a252dd47613570fe4162e226dd47612459ec3d5fa6e912a74a9491dea32542fc84c0e9b1d0bf37559293131890317e892852b290bf8ac5c45d13054eadc4960e0de87272ef0b6b7265ea2342756e774642dcee8c9baa12861e4a121c992c8b76ebd5461168d11a42a5c4750a469fca10a17aa9c475362861326198d751d7aa542756e1164c96b3b0694ea851f4d89748c368994ecc51d7aa32a3ac8535128cc3e2605ad6677150f54cc941a676535eb39828e50da8ea249d2664389d849338b9cab74657eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x103000c01020000000000000000000000, 0x20000842a1dc210000000000000000000000) :=
  checkBlock 8 7 14 0x11a77618df4b050c5e967b09ab0e7a82a6c26cae2264f05f46974ff4e8276267fcec3c92a43a84fe13b98c4c9dbfd262545aa84930ee738e72f90949cfc30cee1ed42499fe4e8b0ff4582fd3e5b10e9b22d6a84882b0d0993a5c11a3f9756a8494e16a9f919fe1199d8b51093fbfe460a15aa6c8d29e3f571422d4e78fa121ed3f279a84f87f5fd2c9b8ba8c5192a1428d2544292a9b4f85fc5c50a341650a46ad4f610528e967b53846c4c4c9e484afc2129b4eca7aba5526af11d938b591884a344da6446ad53e04cad66f195f826d467e8bf5ad6e3e12b092d423ac39e92a6f1325ac7c28e2e4f58684a7c8c8d68f83f4d64da648ec5d099aafd1227c2653eb53f422484a7ce27ea5416a9b3d91a0d68d4fa8c2d4e27e88fbf5324dafd3a4fc4649b2feae22444c75197ea6413e7b4a9195fc252703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x301000c01020000000000000000000000, 0x20000a42a1dc210000000000000000000000) :=
  checkBlock 10 9 17 0x116bf9d90e6917e2dd164f85acecc34dca443c9f9d89da7c22ceeb75185acec1de764dadd7e9d10a038c8cde9b39c226713992e9f1cea34689711a9f11ac308ea2cb2e74c8790f2e728c3c8ef4d92ec304d976bab7107368f22fd2e425469f0ef6193e739355f94699448919acbf10a4484fb94f22fc5fc663b3b17e44d868491626a5b9375d5089acf42beba72c4d1b290973750a09a6d3c873a157e99498e41bd1a051c969a94a753e0de4fca4bf49897106b72641469d418ee9f21c4fa1e5fa4c25d8608d61ca53e25c17f358c9129f2dcc34e823b1338a7c5bafc8ec944b9f48987941d3ec34996e7604bc9d4689a7c51c8c4fb0c918a344d3e77893a7c935fb9c0ef4c93f296184a4b69330c41d1a8ca7e461072d9468d23afd3bdcf4b146265861329321d7e20c8930c2356a48d87071279e97e97232a34f84cb9c9f77cecd617e930b59d849a349d618fb194251f04cafe7627d871d024d3294c7c264e69fa5947234dd5c129438b73b5a9323bc8fc8c9f424b74d851add161bc92a529f1460835a9c53e1dd6f3b30c991463f4a35b93261a2c0a345ced6e61a6d3a14b92ca43bd6a87a6429725879461df3b4748795f234cb9c4d529a590915e994a4264f29b918952344d95e99046a8d0741ad6769f10f4e889ca53e3bd0f4cb0cd64f1de4a52a43c87b9c2d50f37c8d321b4b54f884a5443d867389b1870f91a64ce21426d6a7ea649f578992540a29b3e8f207d57a6c368faef4c91b2303ec65324a91ae75188ba849f05ad1c9e3988bbf4b543e6a870fd8ea129506b4c8ef618b58ea1f3d13e47c2da7e8e21e9527d6f131234d9fa5b84ca553e47dde87a8d122d50f07ec75129502d499a3c64fd4f9868b9172d4c32e861bf56f130b54d91a2256e56c8d2de1e26473a2efd2dd3e2532513591a65dea34e923119929873b39c5786d3c8ba296c34262622c4dc252b2908387844bf52a3c8fd458fd57a65267b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x101000c01020000000000000000000000, 0x20020a42a1dc210000000000000000000000) :=
  checkBlock 9 8 16 0x990af27d6b274cc2be4e99b9c3f92e57839e674d8abbc16f339d89925dcb0f09f77a0e87872a364a0fe9b27e2e1eb0f2bd3210a50ccc1747d27e66e52667a7913d94a2e3bcff27b292dd070ef578ce83a64d641c83bfc839eb250fe20eff499f51709357a667613ae70accd5ea132f59ec3cf6132af0999395e4f0f6ef45c4bbfd36951362d48b96aef9384cb9446bbd5e2627aa7413af5928f58ba5446b961f0513d2133504ebd4ff173d88bced6e3948c8f599a1e82cec0d6773d91a5ba6dfe09ac3cff3d95b4cd3e630e5879fe22e1ae124ca253e57a3408399cecc28494eb77382d415f0fa5a65ce6b04566693b9caf3d4d69f2dc2355e73894a9c285ea998f9358b83fc5ca79381332529dea44d2e1e7b0494fb1f22f273d9fe5ba6ddea30974f8f52871720a16b0550c9dde7f83964622f335083cc8deb4b1424984d512395264e99c7fa582d6533512ee59e89e912e545e0b3b87b0c2fcb79993309d5f95ee70a15aa7cc326657a4c61916b794816ec39ec9d1f0509ed4e5aabe46045b9cbf5bccdfe20a930ff998464fe9f264875a96f3b087c8d055384f6bb23474ff5aa127b0b74667616f3b829070b79dcc51d465fe8b9f828dfe15f0728d3e6196c2dd4e4ec50e93337f95e73a2c9885bafe7617f193f54617ee73f64e2327f23323579ee2e1130f2bc4cd26919867f09921f290b573c167b272462528913230c9991889266527d9ec645a9326190f0b58f9fca34484cdff15415458388ab9d298ca35cb13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x301000c01000200000000000000000000, 0x842a1dc230000000000000000000000) :=
  checkBlock 10 8 19 0x15e9b077924fa7da54790f51752a9f30c23c729e6b21b5358492a3e8e70fa31936e53cc8b34a345f89a9f58673830cfa32cd4e51b64607d619e7350424ce7b23536418fb239b84aa7c1f66a1e4da4f877a7d2b237aa6436877a648d3e89924aef4d92a0cb1912a8f9e53e1239ac3c26646ef0da8f1358ca6d863f4ef09cc3cfa4ee333573846c7c4aa7c9b0f2bf79a941df2923d8611f2fe9efd49de611e8b132952528e8da3924e3ce328ba12464256973d94a341f632efa3843e773d47450c64475424abf43ebbcba0f54acf51d11e4cc6412b3da886d396328d14d8c94d9484fa3472a6446eb2959ebbe4613e8d0f53b88e9650e7291aa11297d91623f298e9ea47612955b9d493a323f62e13efd4663a2343f62e9f3bc3bdca879491f04cc750936a7c213194a4da2531f72a7a4aa352711747a3e2bb1f9493e23d1f39c3a81e4974b36a7c958ebf48fbbe8e21cc327cb5254439948b8954f9de93a1e7b08ba6d862128d3f53e778999871787d2c13294d2d0f8ccf47986b1b53ebf16a11a3dbf62e84a320bb1945e534908ebf46343c61bbcf60cb170693eb0c9f175160fb194767a3cc45e128ea7d7e5f9a8396324d9ec49e7294a6b0f034cd50973836a6d868f084ca4993190946a7c1f67b30cd22734d07761a4f2924e993e83ea644cb0c9f7abbe4605fa2cef349eb3d03d506754f97e5ac748ba3a8c822cca5a8c652fd234955ba241597e9653e1126d6187721d6e0d2a11b4879094f90f6189f22d6e899488d2242253e5b94a438d68b7382f97e6d0835aa7de608330894c6cda9f39cc3061d3512212894fa341129f39e52ef0bf798ef61a6c21e873b93e468774aadeae11ec30449b6767da3645a3448d1e9b0958793e45adc1864b2946ea351e0597ea3c8313b94932894f8a6c8d3577d1c2648d619ce2128d3f53e0739b5128d2584251234a349b3be461443b9a436a654a6b08d252fd11b1b4f93626de71f2782d4ba528875b9321357e9f45aa6cda4ac7c2251626a7d368894696e4ac3c6e85d4496e4aa7c8c88921ee729487b0ca3a3eb794869264224fa7d932772dc9527e46ef3da7427d1a1b426a957e16e5d2128d09a975164cbf446b9443dfa22cc33c92946835a2c995f9b51217e8b1ca5f9d48d5081129f309868d12a2265b4f85bb0e1e1252d9857f3b08c9e43086d4c94abf3186ea3c9513d308849b586728fa89469ac2fe3afbab82dceb090971de8e993cc296fd7d844a2d865b861a364673c3c949e62dcea4252a9f2bcf693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x301000c01000000000000000000000000, 0x842a1dc230200000000000000000000) :=
  checkBlock 9 8 17 0x8b02929fa0e32fb38c4ca125422d061fa9520c9722d2679045a7d23246e5358476774b0da9d24d0e1298e9fa4f8fd4c9ad2a9b0e54d872c651d4982334d4fca4fd2331d89b0c15f929dc2364a8f132ef9191d07d45a741664a22d1e77a6d8602aa3cb29d2353e0234a5a59b506f308c96c979d8294b69f47de62853a23cef1caa144a6c23d323ea1e264a14e88f3bd0f44813ef3acc65092e835924276964da24dec34388cc7517094c1d1b8c88cc74a5479428b00ee6b4c93b471fa8ea951e43851df61ad168f4fb0e26b50a5358459ed268b89511d8988ea652a8b0a50a54ab9d166b09545a4dfa0e53da6c9f13e39cd7135aabc4f9361593aa7d420eaa127dca4483bceaa126c16a774d8fd45a7493438890592253a9b112112fd43d3a8b1361361dc9b7d917593da4d2a027d173343e9b2945cfd1f6618c33ed3e09fa7e6679112b545889267294ac7626b70994263a8b805d4e96d1b4fad48e86d4ea96322664ce3a8bd2c4c88e9656b1b7e87109d46d331704cad53a264d6e710a0de750379ac9e9d5aa7c4484346c4f4e92ab7458a547421d4a9f0875a93ef3132116995a93e06994bf53d1177e9f69996b1d5ba2416a8b2550e8b899bf438ad41132937a55175ba75360fb509749abf46d08b29893ccc6d9d850d756f1d0af358b71ad16e703f51d2da853e26d3284bcc09b4fbccb64ec9b929327d84d5fa611ce4bc94993ed4a09d9d9f65b5bd5d26bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x101040c01000000000000000000000000, 0x20842a1dc230000000000000000000000) :=
  checkBlock 9 8 16 0x5aade7a94a3216f3d2351950a3e1427b0a1a791f44a340b6699d8a7294fa23e974687f29e869b0b546addfe21c97a2c91ad47fa5f1f03e9ee460fe8d7f96ea17781ee3f610933c93b252b52647d44a353d123b682d65345059ac83fd4d3210eb5949f67a8bc6626a309b2fd4a1fe8d023516ff8aa6c26d1ab75188dadc14d51c6c8d5bcbc4f8954d8b70955b93f1b51c8c48d360a5a68fb1b45546ff03fa95365f84dc9d6e22f191fc9f0959eadd473b3b89b113a6a9d3d2fc0fe9f26e7a46add0a28c4183fa0c9b91adc2554e3bc4cbfd467d16e08f7fd2cb7519368d50851c8c0a353d667b2f09f518284ee44a8dfe5fc541e4fe49d7e13e7fa2d4e1128d1572dc6547132764648ca8c23542b727aa7978890bfa6cc52f133257fc3d26fb021e9e8d022ccb173f8c68926d461fc77a6d4a146ef13d97a5249e2afb14a465471325e09f51c8c25ceb2f7d89b2ddff1b0b54da364c92e1fd4a1fc3f96e4dbed473b3b8939fc25e7d8c89f4bd1aa329c1dc9f5182951a7193bec5181dc9a8d2262a11aa389bfc3f8449f54e4696e5288945c3d26c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x101800c01000000000000000000000000, 0x20846a1dc230000000000000000000000) :=
  checkBlock 9 9 15 0xa511f4a89553916b70a7278295fb1f08945932f54f87ec7c27a2ca4ad44590e41a9d6f2f09b5087724af51ea9d5283d49f2f5bc5c5aa2e29c22e7da48b27b11a5a94eb7255420593d9f45aa2e53d24234ca53a555e1127d29c3ea4a538a75b9d414e8998c5c1f52a13e793693a997ac8c4bc99c569292845d3421d3a59255420892d8f20993f94e9b09f45a269a6d0439335d9ca327d117a5a46255424ca75eaff21e1fc2466b9792a9b08d9ad36b509d87936b703dca4690698dadd1216e6b5285b964694ea8cee0b734cf42d63612f1905396e69a4c6e9b2f0b79ea550a08ba33497e8fd3ccbc45a544684da35fe24f471498dc8c45e9629e36ff3d8464ea5907b4e898ca517165fa89234955ba8d42fb08987897c5d4a0fe9b2641c4fea5117a583fa94948d2897da8cee29c21d3a8b14b22d0e1660b0f09b21cb20fa8921d1611e9d1273e9dca79188ca2e086893bd244bdfa1d53a597da8d4207952c5c4641a499a5cd62e2644f6bb050a59ac5c26e2f3391a8c29a8b20b3b8b847a8c06ba693b4b51a0a6d91c3deac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x101000c01000000000000000000000000, 0x208c6a1dc230000000000000000000000) :=
  checkBlock 9 9 18 0x12f0999790f3304d9172f99a96ff09335884cbd3626c50a541ad2b4b06b9186b8ccf473850a9d2b273f8b514e49dce6b142539ce874593302fe771999a942150650ad52e11b09578739ac1fcb29d2949913a4cafc13b094749930a5445893ca6121758621d328951bcc87850850c9d4e7b14aaf798b729c29d5ef34d91b03fa6ceefb1291e66e1cf294484e9fa1fdff1b142fb5b94a6103b9ecea4d9ea4e9f444dce509ea1ea7f1427a9ed6ea70a57e8fd17ea126c4dabce79b88ecc5ea9951812a7f29a8514e254fea18dbec284f629c3f4bf3aa86360958d84ab9c3f636a13dd2cfe3f429626832549b57bcc50821d6a53a845bbd636026d4a798d9dcfec307ec4c2be321fae72bde661d2cb616b4924ee747caf03fb9cafa5bccf60ff19276fd17f277d9153f45bcec52abc3fbd636a34f81fd4a13a953f4af5b94313a1ea9da1c3c50a342d97e9b21e5faddfe49c17eb799a333b17e03f4d2bfa59ee8e465fea109d93b9c0bf3f9ee8e20d6e53abe26a307b5196a5f852bf4dd09b295471b5b85fd35452d50a2fc1fcd243dfea327c1ec18cd27f518f24a93ea5146a389587ade761fc0bea32521fb133fafcf629cbf4fd1c5383fa327b26c995197eff0953fa9542fb0895194a2554e46c1e54a9f07ec6d0ea713197a9e11b3ed349d475fea350850a948c8ae999313fa8c0fea39aa9dce20c4187ea352b4704250747a583dd1e267f09552a9d5ef30795282da24a55188903e99512a32649b0fd32936a5226779d81fe5d8e8693ea8c4788713b87a8e6a26dfe9d2954211d369e44f9054e94ab703f9fb4b9a96e50c2de6299c6dfea37ab0d1717 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x101000c28040000000000000000000000, 0x84281d5210000000000000000000000) :=
  checkBlock 8 8 14 0xdf132262860a4b8dd0e93fa5c830feaf2cd3217427a9983c149089b4d46ec2606e93dc8c44822626b3438ea1bb191198992374acd321ba09936a250f2f07f414e21bae948533234d90509ac8d12e953bfc3f83ea4425e9fcd51248a1c424fe47512814b8891fa23c8ec4d05919124143fd131359a054e17412e7d3f89aca48144a1d424842266a552466d099a1d1210e89284ff1d4cbcc1de4da5cfa43c14f233193620f130eae9164e21dee90a2a7909f449e264da6a7db75221caef1d29b1c5324bc79ba5231e623eef43dd289cfc74891c4ce96ea6a8ec2498874a26633bcfa36b9512ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x101040c20040000000000000000000000, 0x84281dd210000000000000000000000) :=
  checkBlock 9 9 15 0x5591f7489b929270ef40a8c25ca38fa1dce3a60a28430d2ee9204414ea89ae9f48c81acf6909567d0ef26e3616eab87861956970c34b90f55c8cfae9488e914616f0f749d443dd27d509350ea4e60a558e412377a5c82a6aa39894421caa40d36519561467f4d49b98ca429c9b3d8a712eab30d664a491a6cef3a90e146c31deab236870ab918e753946b328851c6d39409f5124ccf42089b25cfa0a32cce50210798c4c871259184d9ec9794ba52206f59a2caf1fc9a9c5322ac247133a505b695441c28e470514682a06db310ab9c9d2828e994894c14a35990e7d44a341f60a9a891468749133f112b313d74c0cfe23f034d90744cef12e4951a122893a5de83cbd0e1de514a49b13643dde91109244b244a655642491c642ca442131991889c24e299051c3d199a820a34911ec999191340a25862ac81077944fa48d228910748a6428e8226e4a1470f48e6b097382464a41e424c60a59040c965f09071489421c49ec8e0677ba56e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x101000c20040000000000000000000000, 0x84681dd210000000000000000000000) :=
  checkBlock 10 8 17 0x1ec53a84b709d5b8f614e7b508651e682c1cdd4096414edda28fd50c643fcfa4e9353fd425b83e9356e94522e921e8391d93a32051bfe626d10e46e631d3f83d9c438a0443ca39abfd3a9908b04e9661ee99f89d10e0fe87a74af45a44a183813a8943cfe3a46c3a6be9743c16f2787c1c4e88f51844a2d1b10951d6d2e119a3ccc909472724f1b425bb1d6181129b9aba411e9d9a9597489d51a6409735cf4a34484849d3d91a6b1255b8c326a8d4b936e94887f0dd318fe6b1219ea4ae928d327711e23caf2764251a064613a4d89ac7d12e901ece2974e93f1129d43a121373513b21425d29904ca7483abe421328f13d8e883c863e9743a041868f93892ba44dc767e49c276332121ce96e84c8a7cce333d0af93c860e8b79c0c2ac8d4e841dce9d28c1e6a73e93b3910e2760f0927628ca77f986146a725d0e03d9fe4ea740caf24289a75e719408408fa4910ae90873fc1c13aff474f6519e66190f195082be7b271072a88ec8cf39391d27a89b76330311f91881c7de647caf8389db0c3691a6ec8e1f3505f3d902147254749ab763204d838ee8c93c8ec4c93c14e93883a4b32541451cd51a9d4c861a4624f238382862727799fc39cde409e69187d0ab8da349d82c7c204ff9e87f0fef32ac1ecff23099a1a32ff8988d27b2311b9ebfdd33f09703da74ff0739c94c3c8ca1cff9e82768187b9c266468ea7aff51891c55d3350749ee7a1134e9fc91c3d861427f4fd1f3a5e651c0d12b30b340a468aa0a5081667d4e96415e4e9ae464ba444ea867248cb3166a32bc13b2f43a5c1d546204b74e90e7ea86323fc22d2e3b9368d082a4715aca745b91b5595e21c8d95eab8a88a9d487aacaf2892e91030cfb154da85d248408dba6466190cc4236ff4581c5367f1acaa6d057ba4a3116b32c822cb25582a7a0592a9ae6a8d05951845c849fa1c46d1657a8cfe1ce590ca98a468d9b4d71d051cc58643874a34910a33bb9c3f946c3918710eee721d0246c20d0ea330dfe9d4c91911b5593223d3b232462761e8eb9c11d4ca3cab9384cb9cab4ba372f1ce11f99cbd2e2760627f2f063338feff3f636870939f50245447632c33fcea4d439d3b1d4c881c7d3307f7fc6d0e1b41ad153192f1b21c266469d55a8c4bd278aa3a8f91f476762344e92f49d867fa8c971319cc3e4705013b3136c16464d421e63559f45b84d92e559aa349d8f83fd3a458d90509d99cbd1b27a28e6b238aba512ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x101000c02040100000000000000000000, 0x84281f5210000000000000000000000) :=
  checkBlock 8 7 13 0x28c22b1951bbc9f1d2c71f608f63a6e0e0fb26e7b030ff4db1d2e16494ba51d6e95428d321d315778375d29b21d8e67041adc5fbf4be1e6fd4b85bca48ea64e98b89712ebf16e1f60e3ed2e9f376071b2524c44c9556610e5563851bbcb30ff40d7e51a2cc78e8a302fa8cf68b31cb3081a8d05a486f43c879aca47d83796e327787fc5c7dbbd46813e91b055479fee944c08b8bcd51d46cc61bd370301f66ae94d9f645a26c76ea241053cd16779bc750475fb17458dd51a04b21bc26d7eb33bc4745544e321ed6e77a05129d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x101000c02040000000000000000000000, 0x84281f5210100000000000000000000) :=
  checkBlock 10 9 18 0x23463946246a325cea8d8fe1fc454faa32962e8108d4f9364581f6524909731cdee93a89b0dd52ba4fe910e53bd1a11a6e9acbf528bf4b8439f49194ae522e0cf1591bbcdd51a2445c29632e50fe07d40c6517265ca4fbed462cc1125b3f946fb156484e952872a6c8f91bbe4e0749fe4272d1c4fc1e373b20e26a8b46d3e46c459ba8dc9c91b95361098389496d366b4683fb74e52354a0b32fe3617f1b22d461fb494e9643f4f323cfa5f8bf3f8f307d358f323dba4ba2c91b953e1ca970bf8db754627c4fafc7d1dd4a37427dbafd1de5b14a4d5babf03597e5b25c7f79acd3b19079acd074f93a51849dba4bc7444cb26ea757f09408c71f635a7c9d0749f5ca8481fcb26b4ea3c212dd2dca54f92ebf08d93a599089f5f8c71bb091fd1b13d4a646e574a6c4b8375166f1072e9fa425ba9f4d9de3f403ac9d17297e81c516409653b0713aa513e1d3352962edd5f96c3953e4d848cd69b2c891b76121bc7289b1fe5323094c1cd63fa34a508f4d646dd749dd220654bca4dd0e55985997e4b9c53a3f9bb3507b4e81df3d47a74e5358394d63fa349ab75d251c8c0bf479c53a136713fa940eb3d1fa9ecd4aa4d445dba8391a8ba2935083afcb39aa74a2b76124841c57e599173508b9ab754a4d0974797e2fd021dea523a5997e4e5236ec2446b94d63f51d0bf8dc84dd226295d246c8b5f9c4fe774c8dd091b948b8ca3a9b00fa6f949fd66458469325947a7425e1e45c9d6ea0e46c9b37897275025ba1c21e8e048cf4de5bca51d4e894b94dd2331d52c4c29440a1cfe1de6e9025b94b374588cd1421cfe26b2948d1e879f4ef295ca8480da8d47845cbf35294813f96e77d6c1fd02778db231021fde6dd4ea8c9a81367b0b6a58bcd5453e847a125525205197eb7179aa46e54681366f48e4f1b9e8a0c9d2308b116a52662f356e9dee90b7a281328b8bcd4da04ccd4a326d1b36d6c4d932b38e94a2cc8b08f12335948b3799bc8711d89a04083c9e526f45adc5b87f59a953a06b27b1d45e328109d51936a512e11f174e93608ea662e8f28d17356eafd1303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x101000c08040000000000000000000000, 0x84281f7210000000000000000000000) :=
  checkBlock 8 8 15 0x4da8450c14e92644891213305089374fae98f84cc155eab04582fcde8b50c5c8740821e3222d13173fd4a4c8116fd97a24912124264e225fb1f00c66f35c9d224cabd57132462ac898bf7fa465599c40a2d0a1fa4563244a0c44d1e14a9b7f93ebf1121ba9f17f174d9168750bec224f6225560ab74cd5191564ccf4448fb4c94f1d059a254a478b34c956fd338539c489458890a53facc2250efb059c9e0a10e7d7494a3a54e44a2d4207b2aa641ec9e1edd2559f41fd322fd431d0ab8997efd57bcc23e9b748a10749ed12b320e1acfb47835a3d7e9b8b897090a951e4b9ede63cc41cd69f2cc45dd29b1322ccf35fc748b93691b76120e9799ec91a6d5f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x101000c00040000000000000000000000, 0x84281ff210000000000000000000000) :=
  checkBlock 10 9 18 0x2bcca246ef45d4e3b9ba1fe7727a7e84c5fb2f8f8752950a8ebbd124742053ae5044a76628ebbd4208b9da0424e7b295021173344c5e26a3051a262e13f3bd24af0af48c862609d8fc3c82abc2c84388551d25128f95f1b778e772aac1fb134580d66797bbd178d8dd040c5d3a43a25464bc22e2e729570f01fe9d44c5ce540a8e7628c3f4dd448a740c5c8aa3a4747ea3b2f21e3687822efd44d2546ef4289b10f41a1d13112091c64ea5f1334d90e40a25de13b3172a8d42fb0a58983ba44811d20fd479d53e05d2c9d2914ec1c19522a510f52a7e275d28945809f2ec1d4321022e0e5990a7489048e433d3a93d0712bcee7b1caa52253ae94d88ea844a54a21efd45a3a1031d049c9b353b902a54ea128951c0c3f4458a1729bab71ca212812256e8cbfc465021fb314c92724f313f42253aa58b9cb135184ca744fc42843a7542731fa0a13dbf67f1345847502205425b11227c44ade762dd429d51c5c8984e919275133b5187f9d45510e5ba7542e57d87b46c579211ce50a74fe8ca8c26e7e3f49d106852852e265469f7986b02664a9d35827cc29d2be76711321bb1b274af40c647f3f44b83fa460e6e891047c65031d048c1cdd9d9ac2367123e7e2460e6ea753e09d4fa3c4e81366a550fd8d9bd328908193837902990aa4082a96cd69f47b74728818c9fa27424532749fd0e1ca9d0dd4d66719226fd4fc1e2e2644ca24fd0a1212813f93e2529ac5dfb07738fd073408e92121d522749c41cd028983a756e8b084a642053af339e6a0e69d5b8799fb1b3952e13a7ea647e82dcef353f53a72a254a2648d9fa57bcdbaa3045a5d421b51247445e6b071078bb7410f1d3766a37885799ce6d4c8122fd358db071094888ea2ceadd4f81ca9d749c4a12254a122245fa13345a44a14ec1c8d8a0c5c917ea3a4e8de895ba6e060af2154add0dd5181e7092d9c53e8109b3f62e4f91b0849ed464b9ba851fae77989b1366d06d2cc74aca3a52bf446e2e295e64fb76069904d60717528f3079a14b2a32950203dc5c20696f38cc741e67b3794afd3a5427f0799fd4a4e414717a4c9c28e4e9a89a9fde70920646dfe28c51a8447e6aaf14b0379a2f1940881bf440cd68d9c43fc558c88d954ff38a04818839bdce8b4ca745289d47452bf62e0a572a6dfe1fc1171d8c8459bdfb17040a2d3ae73fe262951d0529fe0e4763614a7f43c5c2744d60e51bf62e89a3ae78191b06f8194626ca310a9936c742371f40e3239d323f8de4d840d07192069b1fd4a9d26a39c9ac0d1b52a3afd79a2566bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x101000c22000040000000000000000000, 0x84281d5250000000000000000000000) :=
  checkBlock 9 8 16 0x3ce4f3513e46c26547357d9024b84b93e1ee5097a8df67f81125b3fbfe36db10e1c642225461f644d3e8d26d0f7284548aa264ea30d70f77aac09199c1cb61126b07e965023cc853e1fdca113336d9de0a19bb21389128b0899181e52723908591168982bbc2534f6e94f3d9161e51e1cd42266730593c8a2409fc8b44b6e1e1fc44d22113469fdf687a244fc1c205360f29f206420894f91e7f044cf4ff0f6dc8e06b7044ca66603cc8cf75f02c9e56f298190379882a2cb711d16f2944ebf0308b4481ee428196c9740bce4e2371949cb707990bcc484fe1125b839b697246079d048281224b64852e246b705b9488179c9cff034f88311941a2c1e5069187aa7a79829fdfe22b4713b2ad124c88ac8cf21331d4664209d9e4fe276799195c9f82c9c48666133218e89907ba69fc9f91c0cff7784ecd73513b3c88cb9626930891e67a07b819e626b7112133291fcb790849828c0d213f92f5f0dd9eadcf22973d0536127f44b96272309ac8e42ff24e9da8607b358fe49cec498ff237784ccf43fa24b772c14277053c84b96e3f9a67a07b7799c8d2dc3feaa3c846ade261ee527f44b6e1eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x105000c02000040000000000000000000, 0x84281f5250000000000000000000000) :=
  checkBlock 9 8 16 0xb716f051298da5f070a59996eff0bf16e5fbfca78d94b24698c6d4648ca50895b97f3b0992ab0998a431b878226622fd216ec3c8385fc1d56518992254a225ff33052a661e0ff0f3d85fccd317fc6d171708b12eab0a545bfe6614b192dc5b85bcc5ff1729e369f08ba2d7e1215fca5174163617f172642fe2e2353d82c6dfe2fc508f24ca3321084d04fe2dd199088d2de0a2dd1b5fc5e1eb31234c9124854a4a490c5d66166ff4bd162043fe2ea514e14f358ba0a09b7fa966655c8d4626b4b14a2ce4298cec2ce4305019e967959828d3b27a94b33584c9ad4e20440a244d51a991e4f614aa755c8e1eef2663bc3f87f4483e9e53647a9428c3ca6cbf23d4a07f5191e45a94448f246ace821fa7f2254f338b851c14045a96667fa1c5dfe20c204f6107314cd4e7f14a5bafc2254e5989ec151746820e2e7f044c14feb328e86ff8db6c253075089a8bf26e331701fcd69f908fd3687f0974f8da715f9022fc9291d3e9b4814d9e427c815191d45db68906da5e6a17e810db4bcd4fe08f3889c944fb4f7e9de995284fa941a54a83a6c36c8191a842468ba35b609f3fa354687a256e48c94c750f11787887c8dde3f4496761ee2e94a34fe07fa4cec7eca51d2667a790fe40829652fd3c9290fd9d9e44ba649e21f1712934a848c9e4993dc8408b7ea765bca60e87afd6703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x301000c02000040000000000000000000, 0xc4281f5250000000000000000000000) :=
  checkBlock 10 8 17 0x22c9194a2e1fd324fcd42271d7da049089b8cb743784dd35026d86dca4873cd2e3cc8b83790e49ca5228b83a845182da6d7e17f3503fafe9f194e47b24228e329cbcc1168f6ea44d209f83a4c278a32989da7e327f1174f8931254892e9f38afc4e4da4092107b2787293cfa409fcdd03f93ce240afe762726d2064a9b3c83ca8c0f67190a5c1166dc852e8f0e247a72bf4c8bf17e2fc338bf349fcef51a0424e513885fc9c11d5fcd6ae0dd9dafe4e7106da2757a6a34d65351d0798cc4c23b4f9db6cfe1190c33544cd68d079144d67f51a7c1cb293fa3a16d4607b374b67f6da2d12a50914fa2e0ba4f1229f5287dc8cdb2fd071b69e88b839075fa451e1de4f1b60f7377791f231175f91f0711740a953636c3edde3d8a39a5b72322f075089b24419d46147173d90e4da041f71328cfe9f084a3b4141c10e52915fa2c22d1e2531d2468d3f899c4e6e2fc2c812cb3414692212d7e7f28e2e277170285234d2cca61edb44adc1fd19799fa09f8ec64a3ca51227c94bf53211a7f3bc14a84d351a77a24fd07ea7c8e389de1092cd342cc951a72c64395de3fa6c26d6e839190691f632513f9321fd3b87809b379648128933198e8b71269f26c8cbbc16f1ba49fce51079dc3cac95924c993ebf6522349b137ac93e0f75f8ca3a7f79cf4f204653ef32ea049909dbce3283893252ef1fd36791273f9234ee1e2769b2ddde4f127ada0e0dd8bc9c8e919939e4fe2533d26452c6507878a11369e9e51923299779ee4226487a347f142b70b74fa1f070e552821e7f37cf64e07b3f9e56e8914d396ae9993d3961f1908b94840d5e331d0234f68ea24ff178981bd428b1393f8b7499e42770799a1e1426f1363fa944d8feb7aba241213cca4999e8b79dc7426d190de7f9bbcd172720c29396e120ba41d265b23a2526f939ca7f1273f926fd3c879205322528bc9c8ea4e8ba6c52c3cb711d37917529027f44d057eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x101000c02000040000000000000000000, 0x20c4281f5250000000000000000000000) :=
  checkBlock 9 8 17 0x22f3507f26dca8907f07f8aa247d5184cc643e83f96d124d91b174587977887a5c4b90245c64235468908951afc45d7e1e5de9b728339fc3f87f44a8c22dba8f25c1acfebf03ca8c8b8ba6db6a51125f84491b1926dca08744c3ddeab11a0d67f21d7e4d85fc3c4d9121196e93d7f1745844c3dde087a054abf7288b06b3f91e45afc51a6c22e1e21e671fd1a0ce8b1fd7e896dadc27b1b2dd1989822b2725d03217993313383a5c27a2c16f1b89a2e7f5f9170ba48c3cc5d053fc9dde1131513c224e20cedb99a5c7b0fa2fd02247131ed052fcdb449fe1eb30fb7e8fe0e2bf2649b136ef121878970717e88f3fc3d7e4db6c133419fca3146bf41cf29f22d4a1ba0dd45ccd274f91572afcef26d6e03dc9e524ec1ee7727779fe24620f239d9b729878059ac8fa5341e1e4bcee0a790107419ba6b22e7614db6678797e033b6e1f3b4ba656693026e42b78d97e29c43a25192fe1e0b744a330f07b5bbfc5bafd46097bf4d3070839c4d31901bd2307454812c8d27fafc225079a80e25f4090e592242f838ccc9b839a57f17458539ec156a39190f7dc543da6c8b1562ad05878269cc87518874091689778890ef448f6a3021c736ecf4898783dbbc10f316e8731ed130f51adc5b887bf49b4bafdb644cf30db4b844cdba6a0b490f38cc8636ff1238c84ce332145bbc06f4da26361e4814b820a7fd26268bc6c9d8ff8d9fa454ff99c1d16bf22e12e936d9160bfa5a4ca7ab81b7332d9a42fe668b20c7b0799ea326d87922d7e939dc3d66a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x101002c00800040000000000000000000, 0x84281d7250000000000000000000000) :=
  checkBlock 9 8 15 0xa112948aac9f0ab6e966529a422a8b43d57090819854a0e745cbcf355a243d5160b3349273b87a3e09e8325c938188f57a642051224c4cb755e3a4448449160626703798792250717131a68a0c5c8bbce4a995280af848de818dbcc3c9122254a348df1759850a4c23cf344a9447c879988ba3c8723edd8188f8eedd4187149848a949357a666a7f05288fa962e0898aa95f67f998ff050a1e66fb4b859c5c1ba9197a2ef35784088b4ba84dd0494e26e9e41b521929cae929a96069b07ab743ece2a52bcd208ebed2697508509034552130ccc0a4c6d66732bd561bb0f52c5c5094afb3c82ca1c44c458778bc6cfba49ceab21e267490879166b038b887a07357da95121359ca4c52c0c126af97c4c15f3197a823cd0394c6c7a8449fd0f5296626b3957c5c1fe6625cea45c8532fd07ea16261cc949ce1bd67130b35090a8f91f1cdcb1710afb2262262e102dd226761c48a95f3fa5e8973a2e6603bd24d67327e277153facc3f8599fe3e2ac252b350a3e739992f8489da24dd45c4e3625f09074a2dba1126ea2e260691dcff1759cec3992545d66a11124e50e252b34ce4a84c7e1e47c44e528eccc44e7f0906fad8619f91f1711747cde9b23a3f448c3d1b9493f43c4d4c237ccc349f63b8de7f8ba2c33a9606b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x301000c00800040000000000000000000, 0x842a1d7250000000000000000000000) :=
  checkBlock 9 9 16 0x1fc14b1d7d9169b0da1167126c7f5983a4da711fd4a4b859d063a930992256612274a4c0ba49cccc24cacce2295fa09338a948b035a664e08b9fccc59a8e333b8ea7c2954607f83c95662cc20e95a99bd36038d4d3b24d230709143cfd34a128945852c3df61078fa6c1e489b5accfb0693892a1dd128b8d8fd04abf67e8b28c20546a51411173f94845cfe768face3ab704dc1d420ff0706ec9d02e95980e938c950272a6c9395e8dacd4a0e68b03fa0536a5438236fda0acc2cc7da95faa34f846e52fd43c1a4737e84f1bd233310204f478ccd23b8de7f27e1fb534ee660d2913a48da24ff0712a0e6fd4584cd173f27ee58382da054a9b23e3f8771fd4aa31139c91b848998ff3b3c89b0ee37a2c7f46d1248451ccc225167f13b909461bcff2574acd6f170a5358990775b8fea551824b35379c414b254ccc33b2644488b932898c844a7c93117839bc24e4e993891d13544a94930af3794a997e9ad662131948459c9d0715383c5d36035a7d4629b134651d5ba241fa914390210948c952144c99ced6f0710728cd620e6f4c92611d7ea24815bacd16e70892654a26444a95664989324ab3284929333b126185666b11f528529326d4856699c64e222484acc93074ced2624d6653126237372373d599bc8d852b748951926993f8475133316651c5c6e87f4c89f13e8913edd5289ac5d1f599ac599298b84facca34cc6dfa3a404b9b5d24b92a94af0971fc74a4e4a8494ab30af26eb3375023a43a4e32552892accdd41d339e9bd36f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x101000c00800040000000000000000000, 0x20842a1d7250000000000000000000000) :=
  checkBlock 9 9 17 0x1170e6b73941fb299087abf42dd427a9ccaf8bc1c22c4ed13173956e0ae8114a2662048b9d9ea6b8b82062b0972add197fa8c4ed4a089309172945d6e3d41fb1f3d6da74aac44a82b707aadd16929330510a3a5427a95f1783850c841bd029b27610fa9c5d09399170d64ce2e61518812661ad033b3d516b77facc16e9f0913fd265ba2e660ff19116fd116b78b884c55ca20b17051a2e2e45c8a94b330d2a172845c5ce3190a508b4290750a3f472be2efd116048d25128b8badd5627cab13305115a0a0ae745c08b9db9d1d99a128bc642ad178ebf41bd098d8852128b845e3e73ccd0f449cd560732ca1499b9c690fdaf834ccd0f1fe7628dce8945add67130734589d881939dd464a5260d2fd24421d1622a8b55a841573f45c4c0a544aadfa098cd64e89454a55b8fe1fa9f06944adc1a51252aad0a2ac9f2b68a8232a5225026b87ade760694aadcab50a8e2e16eab26c558a55ba8c2dd56157190818a94ab7519dc26cab998e622aab27c3c94ab751a143896e13d2c94a919482fadc9b7fa4c1368998826d0e9704d4da24b734a85cafb23246cfb51851c7ce70deaf4d848aac8b9f67f11757a6c2acde4982bd1b48aae2e7dbf52a1354b9c414ae75192efd4f84dcfc1099f95d027f45c0999ac96761fa9f8da5c39e124ca8c0fee94664a4842366f409267f3f41bd029b9cabd66f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x101100c00080040000000000000000000, 0x84281d7a50000000000000000000000) :=
  checkBlock 9 8 16 0x51b9c93a1e739ec395260778790f51d35158ba4b3b08bbfd469b0285ca4acee1eab0ee1133748e2e22428caf8ba0e955593b22c0fe45cee7e892765586f2ad0f21ee745c1d671320e22e892954624c90c5d255989ec9444a8d17043eb66f948ad9be2e84accf641c1a60e25523290ee167294860e40c5c8945847c8f17059903339f91e77c8c4952194899d7cef47c2963f2591892c7c394b3a6cce2e6f048c865211e5b1666f8ba2d370303cc9caf4f9fe878458ff133fc929257f93329e4648d3394931496430f599231dc8b2624264694a767b276998849de46b37289da520489dca17290323414b392c3c263054a61e8b7781de1f2516644a2c4ce120fe7726e4b2381b2c112cb8986f08ec7c59a85131732c0de6b44b9c558cb0ab7399689899de8b9994f11544c7c16667738a710f338fbbc778a0a24a58fc5d4628c0ff3fa1c5c12317424ef1357852a3cdd1ba47c4a666dd4ed42598286474f6594c4153b599231022526992accdd50cf48f859a626ec5e761228b25f09898509ce65c950954d21051d3e7717919dc45d1a5591648d311568b3b9058f9174a4915086f2661dd568b15709739151570922d96898783a90f9fca44d8a10de9b1fe9b171093a87726c4dc95098bc8c11a40c2682206461be52103239ea2445d1224a8d4da9606db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x101000c00080040100000000000000000, 0x85281d7a50000000000000000000000) :=
  checkBlock 10 8 18 0xd68b99b2c2268b7d87d93b89a1e7aa2d571702462e539ce36050c8ccf1b43df608739ccc99a2d96ef043d16e72ae663788ecccf226ca71568b1fd2a14f1b49c45d417a9970f828ff12993a367f3f41ce663f882a8432c9eab5390f45cfc5064e0de7f22e671789acca18ab8986f06f4284b0599be2a53a363e50c5c095a0c24d6e710a122475153768e5365bec559130738ba2749429136584f4fe55d7dce8b998848de7329c3786f45842596ab1bce6910a79b8de26655c5c6f39889b74ef1bd16fd0234f7231ccb38b9fe36040c8e7b335042567a8aa44a5061468ab658de50cc47388f9ce73048cd63e6f999230429ae6659cee2e44df61176e8dd89cece745ce426b333091f39cde0ff3b1333fb2df62943baac8994d4be66e709a9a66689b2d1729252089ca5237396411556cb2069a32c0e729a7b9d319ac261edb0489bd161229b03cc8d36475973311d37a2c26acb22e5212a9b91bee7a43d4d08cbf4918b848a5652479bc27c9629433837a05fb17424f610f94a3a6f45acc21f4d22d0794b2e2648c24733266fd2462f3527a0df358fa268d88f94b2310f294919982674929db5133fd342949150481a6bf62f39474a691e0de7326e6623c504a687061509ec9b12a3b91e6f8b843c4c23d0f8b86f89a3a7b22e9b7d84ce9b1311e6f45ca42563a39c8f27c6fa6a460df1d46c50d33afc5c8b9cf3f047e8273299f665c8cfe48c22f41229e448e2e8fa366f48c25b7030e78f843e52fb7789b09f1de52919defb1de8b8192f0798494f234747390f7d9173b21e8f8791ccb24aca5b629436cba5925440e9a8a8db7aa3447cf61fa771edb6a18b90f0e787b6c7dbbd564ec1eaef3fcd71742477aaca714e07ac16770f8b845dea6177c6c17cff098d065f3b14ea18b855a1487a855777bec2ccf21f67722d3e266fb77c0c3989bc0cfb4f8284e730cccabbeca7778871568b0a51a662fb4241a50e7385998503399173387b6c4e1666da9c48884a54532894a7907f6da2e22b1311526b6e3e1e4732ba9e9860612930a26b340cdb0f6a773845e4645db653cd5ea8d0f646c3bbedde1a414cb27323e43e127d9ddb6ab208216120779aa9494c24a187b6dbaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x101000c00080040001000000000000000, 0x85281d7a50000100000000000000000) :=
  checkBlock 9 8 18 0xef65855a35666d9cc48c4be7e77b2ca572814d56935987ea2a536dc3c13d47c8cb3659266dc0c6e840e7b234a89ea333b59a8c46d1f818a55991504dd36468aa44b36d82425181a6c40e7a26c77c0e525255673acc11587c7d0329b6e666f0ab5993d26c4dcec47ddeab9194a8281c4f6db41404dc1cee77cf6066d87f59964474de9509ec8d22e59481469b4092f4a5ca20440bbc978ab91b9472956b3509a4408204f659cf6071d296332504a944a537815e9b8194c955184da1eaf1371b09150b942464683a55560dd52c842151f26cd252a8d0513b99a4e55c4c7f882a4349839371b1139d93646452a3b2128cf7035981855e87c8ca30912c9ba21e7b5083fc7d665301ce36696e94a5986e9673987a067706751872947238188fc0cde9b6dc5c26dde25412aef99a6ccb91a2629edb24c22b3d72c9d1b3f8e536c09534ca5b6dd454a5879170a53bbbc47646950fe136697292a1233b97c7b779b66ea85462324dce4cb27c4767a1367b6d94623b33245df2329606fb136558812544752b230cb8992b078189b0a28ba8cab25227c8d9967f28d0fa6a2b135988192b592cc4a5664aa8ccb087d3525659f651cbdca0d68f2544788ba8d2a7b0e2dd0b20fe87a06af47855c7d6653087c5cab5991712b294bd156e9dc20447cf69181822b17919671f51a6db709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x101000c00080140000000000000000000, 0x85281d7a50000101000000000000000) :=
  checkBlock 9 7 15 0x252ef29c77aae36252777d99620672a8cab0ab8b9297d9dc5592651c642372951956f591840a6c72aac40b2e0e20e7aa548b851bee1e5390f21efb29e7a1cca33b91b7ab6dba2344a4fe6f204102f58ca0a0ef82a349336c9594c9412a51c8d024dc5c7f87f6d95639851c7632a7599641f681485de22efb2accb72840a6c21d2aab1cacb8383ed23030a74a9ca3b83bbbc95395f6a30af488af729de1f6ef25546ab0fb7781cf259093dcacb2f9b6157211265191328df7031f681065c8491c5cfb2784d93546e5020e7a90e1f2355877a9d469510f4892a28c91bed253a829cfc51a9cfb43891abc47d4626a92c8d5e7706f578e651a6cf58bb6cf608b95f1b55a541cc4791b3dabd338b9f61297dcf4730e67787b6dba1366d9bcab11b081518ff191f83fa8c95949210e6db55c9428e362267f256520ce9555a9c908f54a8fe1367329c7723e7b1fd460f58da1e7b6dc5d6669 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x101000c00080040000000000000000000, 0x85281d7a50100101000000000000000) :=
  checkBlock 9 9 16 0x2ccfe8d11321e7a5504860e89ccc26d46146b3268ff89c6e9a9a87da266dcbdfb311073fc4d9671b45883a6c46dfe7eace2ef507d9dd960b6cb0398de9b98892a6dea51918292ff40e674d1cf050de3fe2e770ff4588fcc4de9b06f928909b673c967613f91a36ff82bd5673909b3784dc84db92865acd4e116f508b519f69b1b6599bc1b69b5291336d668d01fcef1b4cdb67db744a88d3b851acc6f29c7b4dce62e32c32cb70745436e3687b750e6911d2061f66b51a9536474a50b337c4d2138828e2f0312191b2c28e2eb37a865a7d17117898ff51acdba2368d051accb71d0dd65832e432559bd4b21460e33b59c94a70c253b2c243034da262942ca8c3fe771359c5c32e0e32dba8734c648184dc0cb34a83da5455dfe8fa1eb33ec3d5664da341de46dd39d4632c1233b96d965192ae545e5e117599974d456260e75392a5121e48d4e4ab746e90f59846d6717aa87f899ce7707b81923237173f8dd2cd46f506f81834a354673a6db709053c6cfb9e9ea11a776585390337a047f1176d95616ce736d3673156498fb3b855a54cb7a97e4645c4aaaccb090c5e0614487659568b13609345c85960eecb1bc9308f8989b23cba4392a8b81ca60e3d477028d36479cdde3d437a6c3fa9db63d4772fc8c4781bc9f214dc1c9a8cb7284d9bc45b2c45aae4222a8b8983d4b67b156a56d9c421d560ee22d4731117033d80b7176d9ec26cb6a307ac3cf651aae46057c8d564d90e0e9534836e46a70cb899ca0d2cb26c0d2759184dc5e6a0ee5b235ca7b6d9c47a8e5136a344c146a7298731bd3615e9b32deadb91844ce2cb26e0e590ab26e4626cab8390312951cc426dca136e5928511ecab9ac8c9188b81a270734a561291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x101000c00020040000000000000000000, 0x84281d7ad0000000000000000000000) :=
  checkBlock 10 9 17 0x3961e7fa4c7b1439187f24de655c244b894c0c4ed06f525d3e4988a9c43992e8d5581fc8a72cf50706d4692612eef55846964c2f5928ef1e614191c9cae349fc7a88dd05fa126fd389070e52095c28dfe6d944fe9f0be4f827e93417e9deab3e8ff14d4a53e25d2621f2324cdb559c435836e4a514f926127919ec93a4de67f849e429e3e7f89ac24539c4db878a77e9de0db22c3c3fe1ea71fe8b1fe793f91f10f4b87b3f946a746929077b6d2f3b01ae467f3bcf20fd35cf41fe46db4b9f444cb6a71d236d2e51874bfc3cea2db3fc253e46c738999c53e46a3e971b69a84ba9d1b0f3bd56890ef2e88b0d27f92838ba4db5381fcd274c9428e323fa2c3a4f6348693fa9d1a0fa3ca5c7f03cc64ef4b8349e4db3fc94234d23f87b8ca0e8b4988f8fa7310738c3c3a51a77c94224e6a755a8444d034f827e7ee928c43e1253947139191321e77c8db602db6cff1b0e936e123ec3dfe2346da5c4fce78c9d3251424b9467d9d83be1e6711384913539fc849093ca42af24251a26212790a78ca4f133be469f0fe1e44eddf2144e360a789cfc8cc861e13e7f3bd46ff08b7a899a2c43cd6a78c81de6b9994f3d28d123ca12e7139425ea11f91ccc3fcfe51a9d1d2870944b6ca207d077a34f23bcfaf59c8ef74c944861e83a263bdce43dfe8b11b899ce87a4ea7828485d3251d309227193f43fd1624ee936e1225caf539c440caf2d8af538ff45a34748f20779296c970e936e7e9394e1204495caa2f96d1612193d2c97539fde68111213e539ad0508173926e94b8e710f73a8d132ac24cff3c8ff9aa06dd04b9ad12558c8739b64f2266dc7c4ba7c6d8e940e3a29a8ec4e326ea6a6d047de6533fe6a93824cd735838accce33212466d8ff36c1a52e933b855a9c739236da0a97448579ec9339e0e535358cc3ce212f1f27c6d836dea9f47d2e7f9166d2bc728829d297559ce26a737f8691ba9aa5c8fabdb70f0f58190f7f9ca738736da8d1a1fe559cc46dfe49a2ca30793e83fdea5f41a7c8f8409e46b3a53e48d213a5561e46b27ae94982526b44c3d1b6da5c4688148d3e51843d1a53236f56dabdde99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x101000c00000040000000000000000000, 0x84281d7af0000000000000000000000) :=
  checkBlock 9 9 18 0x1ac11b0f3ca428108d4c83ca0b250f29940bbc1de12928279c532e5048e42993c921748e90f291135928f3213f502f314624a590909ecee999182651b0f41d13077469360fa99495df2372aac25e0628c40ce23b8d6999a85903ea8d21819de79077a8cb20f27f07948bbcfa0d6911e4206ef2fc84e2999183ccb26112e990a330a0c710a3419fa7d40a7c9287f3e8ef0a33e9fca7a791e0fa999e88d0fe92bbdea24a8d205360a7a4a12510793a4fa1227184aae2a1fb033bc5b11f468a7424b650c4c13357a187528414ce25094e7f1544ca35e64d83ea6c484f27f236060ff250713ca64929333f77c8c468fd8984ccd6062842864a4cbbc3ea124ca04469de470f3d89f8495de4387a37231213b93613721919faf308d8793623b4f7ec0d2e2430343c74d0427cfe4dc24a723447e6a1ec3bc3d1a51848e9a594d42c8ef0f3fa65badb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x101004c08000400000000000000000000, 0x84281d5250040000000000000000000) :=
  checkBlock 8 7 16 0x14149c0ca091f2471311e4aa4d3253879025686792d850cd6467f069458c61433591a9e2edb1178188cd1424d13351360af35a3c7f26e0689c5c44c57c5cfe2068795f350c29549a65b6bf3ec4a857a2c9b1adb6284285fa6722c0fd4aa6526af89836d12a17daac1ee1e4d8bf3f48bc66264cc8c9372310e0f2f53d9371781acc1eaff6da468191912950a5c9aa44aa1b689246995444c8205b71944936a328443e0649942913387fa8cb2c4c508a18791944dfe7a88f08c9fcd244bd62edb4588ec0ca108b2862f4909b8188b0ff7aa069b8c9428108b26e721169b4f89b12e4dc0d133f9424e489a1f2949c84f2c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x101000c08000400000000000000000000, 0x842c1d5250040000000000000000000) :=
  checkBlock 10 9 17 0x992245595e459ca129395124cd141874979c564e25349099a169315246e58cc4c116618c836aad32103619566122e3bd56e544a8c47d0f126719a833c7d253ce324d84ca4c4d51303285864d4204c3194a49957b6c45e325241868b15eab83c4c136ab9fb6e5220e4a6068f9b64a23f1748dca7905f9a4fe206bf1665597e934c92509b49a6422f393cafcca0935f8bf8c8e44b881acc36d36c33f892a1f294652679097c9526993886da2caf11957a9c08b1cca5b643a8413d5e51a6436d4e1466da4d326d2241b68b449327a8992246b28d661327728d5e850ab8c844d27291fe9213f03206f509f819ea7f25292a329336903206770cb4312381bbc22e2e87861bce5e246a140caf3f8c349c6642793ed341b70344cc67d885267037987ab0c6da26af2cc2bdb65987a94cfb5f879afcb3349fc3cd1335861bd5b6a78c85f95e7f1b68b0fb3b9ea610aa1374508b1e8aa699092b290aa1e6db2fc1fd7e3cc3f955b6699a86d936458f4850f56da9d0319508819034d98cab3cc40d8655bbc1ea4daccbf999869307d6181f5b6af2cc7ab0cc61f6bf43893c0ca12bde67f0af242f501acce51c94da9b3e87d0db3e83d4bb3349c85424aca4508ab3e822ebf6dbd4599f4da1176da06f508b23a85231666d40c64f20ab57bcd133ed1f20640de6618f353d3c485860fb21232a313655a55262ac4da54af53c8d320f6b326cdb2a2c30f5466a2a322c5f879afc4fd7f199aa147983be52a13c916143173ecc322e6a4a52a5d045c650a08b42c666a22d027d44c7445849a2d860a1a49c48911953a828a9f42be72955583cb0c53c7e3a22c508af45acc2263e5788950aacc38b857a7c99089055448d69b5f8f61368713244a1e578f5224953c9ed67170a393a260b6812a27f43e2ec3818a30fe0d70351c5c8b889a2542ab0a307f3e9e60650b0df62330314e4c88b61850a4d7e126990cea722d560f244d5e3b13024d336b5065e0a14c986930fb5fc0caf94c3c45a8e358ab07f4d91f035f89926c0fe8b3cbd4a72858600d25345a854e16c29e325fa86276908f35c0ca357c5db62430303d9166553abc3f9036194e1b6a757c6422677a48bf30e0649c25d865f9b70312a1ed16af3f926790953d9166186dabd4e2335149a642fdf645493845aacfb4942913499190fe0619ad44a35fc5e0689079559660fa859a9020658ba0622f3f5fb6c21d16b33f895499860485172f45d5edb53a85e6fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x101000c02000400000000000000000000, 0x84281dd250040000000000000000000) :=
  checkBlock 9 11 16 0x43e6a7109329ce28d2241b6891e4fa26c454f27d46a2c3ce362fc4dbfcfb729ea0f541c6c3f5070f3edb626c3f69f1b23c6e89b8dba4e500fb233c8fd36464e543d1e8db6c0f340a6cdbafafe060bf8187d729e4e90f2466067d86e9e61edb1167284fba472afe0607ec866b0314d9a88b6ec3db7291fa4ecfb22e061f5ca17f031fa1fa6e916321ba455fc3db699498474375eb1b7fb6d4e970bf3c88f26d1626cbf72822cfa793748104fbce4211e5f9374b8b87d72cecee3fc43cf2246ff40c5c9f1190da99091c84fa7999bbdea1de46a046d24443e324da92195224ca2c1dd3246846a7de66e8fd5f8774d9e40814dc5dd21e4fa11747cd447a6d1ae58181951e4d97f171213e936e536c4c8e50da991a41f62e729e69a1b69737449dba454e90e98b9e73b3fcfa79909dc22c9a309ca234653488d375d21ca970778dafd32374409940cb174d932bf0749b69a3a642729f4f303043d1e638ca9208b368ff909f44087fc846d3ea6cf217e6d07f9b4fa794cbd4fe1f6ef0dadb27c1f677978e536d034fcec22e1e0ef237787e9853e72ca41fb29819cabf014cda79394fa992452611b4d206dd1ba910469173bcedb68193e2071d21e1fe06dd455167a8dd48cd418c47a351d375039d9ea81087cd4792d87f0ce3fc0c7924d1a2eb9512a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x101000c00000400000000000000000000, 0x84281df250040000000000000000000) :=
  checkBlock 9 9 17 0x1065584d935168d24a3bdf631916085a4c6c2da2ce58b88b1de10aef7d9ca9b2cc4fb7632117137481a51a74accfe08b32a049509b255d28d0ef4d91390889c5cef2ccfb4abf490b740fd329bb2145822ceee95984869efd2347db752a7f3c9222cc47e36ef40c21cce11a6e99d023ca3620673a3e671fd2adb08d3c83c95647103a2a2a7aa3447e661159a902db46e1e25556fd30c5c0ab26984858e8db13587a367711ba4a146dbd4e726a2061e3f9294cddf037e9356ea2c87845bf5b653421e2e779b64abf443db6dd3b91d3f4dd42843c741fe2e87a3643d0e4d465a6bf606fb44a8c22dde8b820dfb178987e9e5563747e8fd8bc4db6254e904691695374f2a3079818a3468910dd3ca55160a647cfc465fb0344ca31021a5ba3c92b238bb6cfeaf1d204cc76769306b4993613f9aa7c49849cfe3b0392bcc13f94c0d1b2364660650bcc2063290a36dd9989ac0c930a132890cd60640de6fd099c666a40b7532db08ec0d3607942ccc47c0c28503439fdb646447677030369e63243c286328acfdfadb39526fb4b80ba798ec0c4d826e9a81246060798ea04ff1703cc0cd655a361131b07f4a9e62e1feb30f3036e984224950957ec6e2e14d9d9e51b09f358fe2de3717819cafb079a371d3f832c743d5371b03c9ec8dbf4fe958b88e934dd0957ea25662244db9c255fa6e824ccafd376727922f1b81a65461b72508bb6c9981a3626428e064abcc119819de2edb3fd3c1b691236285664a825bcc23cd70314f79c6db67f8b81e526b31569509a996061ec3ba84fe4a926db4cbf40359dd22db2cc958b8b30b3819032071f07b1fcc23b9670f0819ae73176dcd43c849b6cfe954cb755ebf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x101000c08000100000000000000000000, 0x84281d5250440000000000000000000) :=
  checkBlock 10 9 19 0x51a241f448dde7e99d46fb1f625cdd3f4aadb048cbacb0a791bbc3f632f34983ccc390922519a477936e93a8246919394c729dc6dbd43d52a3ea9cbe2442e8f32705d91a6c89bf40f25d266489d27d918939bde69383907043c54e939826db66948cfc44dfa671fa1971f1bc9183a4c8b0f58ba9dba087519f43e821cd25d1367d48cfc8508ccbd291871d2e85748b293e894c8c48bedde0a6619647d4d9fa791152e82ec1c2933d45cdd93c4c9abec3ec6f4bd0f9ab6cc61a444e2e53bcc89946fb13f8b93e97a1edb7e9de8b04665f1307716d463cc8c25f1945cc64db6c27c7928c9b91a5ecb3eb9512ab0ef918cb89874b2c51aade613d91a643c93289aad171137eb6c32d1548de622c74a65b67f074bcd96264146993ec8db6a72f8939faab0799ce4ecb26c81848b2e46196810cb4f9f5e67f8387f11345dfa247131d3173f94edb22c9b1136584cc0db61d30304cc8cf2cb09981b6cfe9f1221de2683aadbaaf07d9e6550ab79a07071e643d196d88cb6cff7da5c0998cb6cf3a788cc4cf3232db9989abfd293cdf68908aba489499033ee4e08131b6ca32ac36d2e2064a938c84fdf689455074d9767a0e67f1e66d8938db3f917337da5d1503c9bdb65593610e9b4c89abfcdb0796d93e51c0df645a263a1329311f8e8aea262eab044a6e2f0308ba251555bcc3ce264bc9aa642651e9786179c5d1210390a652edb09fbce26879198a887b6cf34b89f0d2ab06994a3a5d147459e66f23a2068f3ce52db1458ba2a8ecd512fb7eafc113939fca38b820a799185fc0de725498a710f499e5863a4949fe930839be2e61820f1741d0dff130e91272ea4cde24dfe5783ea054e254873fbcd1604c8fa897f820a7f3c9f527230794483ca25dec34d8349848e9ea79018e9329394f2439f4a383c9f499919e68511d999e621e5fc4d162260df23839de793ccfa4aa4c9183ea2626779e6a755855ccc48e1e839de20e79928ef3cc3cbfd1693037a65121326f10f37aacf353a1425e1e7f87fa1cfe10e18d4699146a70ef499573344824e4e7e9742ac93939fa79839f596b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x101000c00800100000000000000000000, 0x84281dd250440000000000000000000) :=
  checkBlock 9 7 17 0x1121ce20526634164e8c9360896d994fe09b729d422d2609b61b6cea4849ab6cb34c879ce485061a6ceb45409549a9363f84cb6cea4a9a52e2cc395124aa428a85bc4d67450459edca8192a44966695188cb6ce540c4a9b699081bccdb2ce4a117074c9fd5e3a4f5135619f681c9c0899aa7c8d8c379acc9a9fe798f359b6cab191b61b6fb26a40b0d129b09aa535b4483da2d66a32ecf446d66255e67d893132f30ea49b0c9581826d86ff46cf30409e49599bedb61868cc0c6d881a0516598db102551e586891338ca4e3ce06932e849a2c4a85b97c4592a7b3f89b1334da32938fe8b44c5c10a8945932b305bd34b29a902126619752e39cb759c0d460db4dbcd1340c0739fc5d1b79a2681842a05667f57c7440c4c9f6f39a986041e673561a2c113354fbed2604ac7666fb132265e70308b9ac3c798b34c91661c6db6049e268dd1c7f10a991132eaad131724c3cd1b98a54215322652e6196f031358b81ecff175b932b35182162edb2cc40cdb42a64132ab4a91312e3da646f6d9d55efd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x101000c00000100000000000000000000, 0x84281dda50440000000000000000000) :=
  checkBlock 10 10 19 0x11a93049c3cfa46b9c27c879989dc3c36ce99490743ccc3cc90a2b199ec95260dd4cccd0a21e79c9c4f90e7f06da05fa828fe21edb21e66890939387941449a1cfe09373ccdfb073ea5c0c6e787845a3425e8e873f88b07fa2d4e8d176321f43ea1c18cfa990a71f5ca8d44a8c778fd28cd21b6590a36dc647992882b9489a32db072a35196d9030f1baa34c82ccdda3ca409b3eb753e77967231254f9324088113e7d3f448522dd81966f30b377a0649c379029f1216ec0c92acde6e928c46823b3f89913879ec3cd1add45874a3487acc40d233490348e3a469ee4a3a4429ec247192fa347d2064a52387a364d67a4db7532db3f874bcc2362611ae979acce5027e7ba19967a7e9234752f8c9190b308f3f9ee96abc8c2432332a3297c4d1f79b6d4eaf0196879f9ce692f88397dd240cdb2cc1b681c7cbe5983c9d45d23513172060f289598dd08c97ceaef2ce365590f1662cc44bbd038e9ba79246599126ec6db61df1b21e475de4747b235b72345446ace4a1ea9507aca4b31b1516d83face0607522652598dc7440cdb948ef0f67f59a2afd8b9843d9124d87f4a845e1e8948e0611d3b9338cc8c4750315119a8826964953c848c8c23b298b90e367b0979dd19338f2930654d63a1d494a2f490d3357e885174ee3f51d23a611224d994b240a25de224810818ea149511d3a881c764653440e531d2451207fabc75ba796d87f9ed150ab979ff230f68ca35cafb0b3899291317aa52ef22459a2e11259ccc44cbddefd1ea1edca779193d56644a341eb0f59b763608ecc52a8c994890873d8752148d44bbc8cb95f6184690f659b94224fe979ea4bc598f68d26697bf5df1b375b6a751881254e51237783da8e071d095948254c25f34a341ee06206e965834c0c1cf038e8e9469edb67f03dc0d1b51872c8c9544d5626e7b122536328d3f47e8a3a3e428da1edd6d88198428d1a7e86f22637bf440a34f62347a9ece944dbadb3fc5d5eb70dd8d89b1198da7c8dbfd0f0db4161e4fa067fa4c485059389098465c1ce23fd3613f072530f1b6a77e9f56618c0ba593c916ef023513174082262f2f02cb750e4885d234dd44c3db60206669b8a90c51e06879ec0f3298192f2470343df6931331032e99c329192c9e63a26d1a8977adc1ec3ea25f621e633f6360ce7b0408b27b8c849cc67d23512fb77877bed2308d7fa5f1b6da9d46c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x101000c00800000000000000000000000, 0x84281d5250540000000000000000000) :=
  checkBlock 9 10 19 0x2327ec4c7e8daf30677e889b749b6dc7c11b6dbf5272687ea4dba08781bcc8dbfc2161e1ea878db6c374fd26a4c9f03cd270335883b0d161ae362330f46db689368f3045c1d560db0744de699a4d1f40d8eb318e237034d54d4487db1c814b8f30ff8da6d6610944c0c24de7311318b8f30b244b0e6a7f2cc3f9123fdea40dce9b27643d177d884c5e0604d4c661cece745c5c20513033f88ba066b2cc45e06f52241fcee599a632112ff02bc6dfe853d426a898bc0ce74dd34da12e26d664d206409b424f2136a064a9fc49e4281a4c7da3618735989034bd3c464d69f084bce6a8c8810c77fa6c63a0719a684da04ff2124598e8559a263a0f390c7c1e71b4bc0c3cd1b8fd1c7a84dbcc9f30e073503ee06973c8c740d16937e847d66f31193f556c7127358819d88cbd5864983ca373779c0dbaa3079c964211349cfdb63cc429258cb6d2e156f309b7991973c0d2183844dcf2725446d0a9b59863966f312624d670344c3ccf74f8e8b325e8bc4c59850526b373c0c226c79892e10b3f59bcc7983f8eef389849c4cf646c4a4ea49c0d2e2269359b6dfa1358bc0c40d8e123131851f6da4c1fb1363a2e79894a2efd165196d9d47e859a2f4710f599ea3fb6c3cd2645c44d272f6dbf5272ca14638f38180f26932bf5b61174d84dbcd1b44db651d04fe3cc8ec0c1fa65879e64be26db49a55baaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x101000c02000000000000000000000000, 0x84281d5a50540000000000000000000) :=
  checkBlock 7 7 14 0x1190f691bbce532a8c3fdb69711248dde879fec70dd8d81b646ef11a10289778977f8da1bb198da12db51bd41197d86d8da46a36d91b09797c3d131464ba35cacb04ba25ca2244f9f6a325cee0a790a5cef7a921242a30daef07711a36a25460fa8d4bb959663aac43d1a499fe1d30740cdb065b6e664854e0fadb1e48749c3c3b919235eaff4b8458797f86d77a4d8eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x101000c08000000000000000000000000, 0x84281d7a50540000000000000000000) :=
  checkBlock 9 9 16 0x49c424da4ac4c4a9bc254a7369fa06d3ba24976dc3cef024cdb5d38838a54829e50983885778dd21327112fd8982252671246539127d0464bf3f4262edd26db71f135368f30fb43cda6e8fadb9f81c49b49934378714b831a44da7d3c8970a2cbcf3899461131909329e9a6e9c49b6d9b51d0db0daa31e4c64d9f612136890918f70f44d073190f0a33a87928d2149c8dde7d72b2c8f8428de674260644d564d9160972ac74778ef4b9566d097439467d6582ad128cc8c0ef33c8cf68509a9be1e1f485559e608936ba5fecb5383bcdf23038a2cde4b93687087269ba1decb22c43cef65a5cdae907fc8d361fecb3bce21364d42841e46ab40c939decb3e9e47782ac8b34bbcfd4481e4fa7e9c60e055c7ccf234da5526b30cb2adde40c7f83903898919d44a64e3fc1e9e09b329564a065c9cf6f344d0309b5582ad96770ab77a6c9a09b819ec10af353946cb3288faad2b230f226d2ab38e8a309387b6ccb1bcab3cc18cf2146cb36d4e55877a4429c9e558f2cb0a3538fedb2f8a71b618d4ea31bcab24cf72307f4d8919fd9655891aac7b49c1c1e526b33e824e0eab051c5cf7032cc2544aacd1625556f31478991743cf6db7e828cf60e2ab83c8c598a324e24dfa955586f13daec8d9713196126a310749a564626e2f031194983fc7c1974747cff238184acf497c643abf6264d4958bb6dbaaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x101000c00000000000000000000000000, 0x84281dfa50540000000000000000000) :=
  checkBlock 9 9 18 0xe710f73a34475264cc2366b8ebd489778db6e9053a421edb6ec6436d2653890c65078f8e90899ab6d0539e1e224874f9c410549c75ea8c91b2629aba50544bbcda4f509121939ca1cb2149e0e539c49190f49a6624dea4d42ab6c87414e544bbcfa10f6d9543d4d638843955126d0879acfa15512e546a5c438819b6dd8c9121ce6b2250a3e891bfc3c8f53ea7c4b872a5cfa36a25de3d47fa466dc6d3529c8b06b2c87d44b951aa3003b9a61e7b81c8c43e464b9dedb0ef3d8ef4b877b6d6685358798976da04ea2cc29e4259bcc26b219194679c0c08f32c864628d563fbbe3a36c244c72323e12438a4647032070711d81a0e40881c848139647271034b86dbd5664d41dd567b0db9aa5c1258792490a4485afcf443e6a4093990bd646ef226103057784a5227712977cf5b6519231df294941df0f28e466d88148c82bbcdb22cf5ca7501e52321394a248c909e60e7f0635984dbcdb6a73e8a312351bbcb3089cc5e624b5f14719918a2bcd66db08185f1ee1f4d6d9d2091c65b6f353cd444db6518a71253ab6ca3328fa122db38966e546847de687cd44293506b4890aa31e6462467979c0c48cfe2628d206b89eb192c829d1b19091a44ca28c773f91b0f9ab6dbaaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x40001000c30000800000000000000000000, 0x1084281c4210000000000000000000000) :=
  checkBlock 8 6 14 0x518ab48827d86db22d3a1a443a368d474fd0d20d27f22d3a3ecff46888cfcff7eb6d6a1b4146e73fd6a36acc236872ad055a92e4883f9ec8d06da8b0cf32ad3adb98a240613dc85162348b0388ea8b0de8d89cac4ec8552075548e359153097c83fd6a8b116af1318289f7dc9c165163fd464b95e105f28d11f828a37f9ce9b1464c47d9fe7c9d51615e632922ca627546aa5b6ad13a0e746c3cf35993e11f36824eb53f936f34ec15b6e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x40001000c20001800000000000000000000, 0x1084281d4210000000000000000000000) :=
  checkBlock 10 8 20 0x30d470f146599871b09fbe55a1cf0f8e84591292ab4e9464379265bc3c15e8d9e831d3e5b4655af9978286b2651ce9bab5ff132261f3136194649430d1387cdd1b7f92514663cdc8ec9db6fb087b0ce7378c35b8f91f2ad3583e55a50a4c4dc72c3c967fb0ce751863be47fc749107f9f2690f93feb32d32c652508d7c9f64dc5abfce7a2822d3efb8eab5b61cf1d11d5b9cb0f749d424e1e27f232dc9fa92ff3f448be6260a391c3ce73e4186349949a2367f46830e1e7e86399ce551cf4eb1350825e9351c3c4487fa2d3e46872a2c37887c9d6e61a445a8731bcc328a241be46619ce4fc97a46c77f92f7ca34c612395c3d3f36cf91239f9f309093c8e13490898ecf4eb135686192f2f0c79e966ff226f924611328adc1d65663c8e1e7c84f9fc8b1d445b6ca30aa5ba35fead928e713f49ca391c4c16f3f28d2736b6c95851cac30eb2187599598f1397c3cfd1439792f0ad9fb1cc328c4be1e6da2caf899d6f908dadcc625ef926b1b25ac7358ad07f6193546c6c89b1db607550a4c8d08daccc7469866951bfe3218e25ca373c8c4489fc64893693b1309391846acdce123b095428c8497b956f0f74d348c82de1edd909f603961f1d23513314943e52d1f26b4685bc3d3b1918624f09979f6394a3becf9212c74f95e126e730d231f2b787ab62615a7f21e25e73c3d5a9308987b0d461195bc6c496128cc4c1d42d4e2fd8c813e7598bf45ab749d4481d5169f56bedb7290c39a9251f31963848ab4267594c63224dbafd3fe4248c45a4c4789d8f8932353eeb30c2ccdeaf01ae9697bfe5a127278495ec78992f24e9327dd2093a7d5a8b127328e9125329d26d3f53e5696ac725caf13a2b51633822d6b334b8ff06f569d32d19d8e24edd122f957a35b6f307f22ca331cc34b6260e5879341d4defd27472a3411ac38788d7fa8e6249c27ec398c3c49851e7e7f4690ac7091cfd6e6193c21ec33a83fd8e6722ce52cd1aa35082256f2f15ef328c48d8e5bbfdbae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x40001000c20000800000000000000000000, 0x1084281d4211000000000000000000000) :=
  checkBlock 10 7 17 0xdb129729b6b72ac1cb05469560ab91c2632b3087b9490acc9f8c87facdbae10ff3e8848876db0dba5b839db60eae587addd2910dd0fe8d2adb61f7350dda888d5bb6c9f618879fc8783fe1f3d8290f749b67b0fe9f1b6971232de0a48cb7749b6ab10f4b8693f9468d59a249181fc8d24a8df205b4fa2c7d9e646a5c3a8ff1fe67468daa36d827db68b25ca307d51a35ca0f33f818d1a7f28cab918a37fc4c4a5f61ee321fe7b31845a7c3cd2eab388a346b6d8e4a41aca32c837c4c6b55b1c1e7492c849c9cb744b6c2de5227f432ddf624f2f39cb784b946d90f1d687136ab24c6d818d467d1c51628cdb72a36861d68744cdb5bbe522ad22248c87b9cf324679c65662328d1f49b63820b2747de69b6d88b0e79fba41fe128da1c739e626ae787aac43851bfd238d9d21fc7b4ea342b55609faae5f0f3acf374b1c0b77dd1e6623645d1e262747d9ecb7938262fd99c6c91c4c22cf64391a113a39ec873fbee7e04eba51937557099782ddcf1b0fe09b43d2d4693c14f38f91306d468fea32328288997ca59cea343c6c2273f46b1dfedb448739fe7998c7981bcb29ac25567fb1c44c1fe633f3fc5590e9d1f5121f6ab234b7568f31e6ab6e8276929a9bb0974b6d22b51113fc7f9e6875a887c8c3f626f321ec32acb77c8f94f83a53ab772845894c65fa8e9944394615e518f5f27d2741f5f28ca1446529878af7c822dfeb54389d0e53f96e70a242ddd6f9828ff518e51cf0f3cdd2451d2828ff5183cd16e90799c516875a95e2ac1fcf670957052dc82a1e51bfd3a691ce1fe8b0b7349fd3a758829f3131fa3e60af33a55e20b0f116e748d468d598f30f3578ff3ccfeb30f37c87cabc918fd7f9fc8b59c1479ba4a30ff45a4c9f0912261be46852781268997c3cf374aad8ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x40001000c10000800000000000000000000, 0x1084281e4210000000000000000000000) :=
  checkBlock 9 8 18 0x3e4136db7ca94a9063ad65e166af31e261ceb51e67cabc25d6a9b6da345b888b1c256f33edfa75608970db61a8c46d66f321d1a08d9827b2acd21ed1b46a3a7eacc292692687fbf48d88846e3eff73b6d6a1fc2ae3ef939c2a2ff13344dfee722d6a61b6d3a3cc828a33056611aa363bfc4f98e46c44d6b0543d6611b7fad413a8dad5fea331db71f14630430d46c7879e66d8db7da4c8984bc8b46d6adb7f9e6e798a244d90509b82abde673814657d65f254bccab0ff6387cbcd5e0672ca347ca04799fe7393a7551b6e3e2dc39d525198eff04998caf938a32bd1a5bbe626028db67ca34b2146591955211f6dbfcfb27c44db67dbe48d8ff619b67c873bfc8f8db57be5027d93aa920d648886d952e72bd020818289722caf4db6c4486da3d5e88936c71fe889f6a93a87dc8cff1f7113cd1b4511244c43d5245a4c87abc4acdb43b9d031d9e882c4c31ca9898a313346d4663bfdb62a4afa8c9779c7c7987da8db64f92b10f51c4cdb2569fbec25cde97a3ef354a4c14620626db828c7071205b663c14a979a1eaf0a379a2622651d7db6e7988f303ee22c7a284461ec312e63bce5e3cd31294b7909ac1ce818b93e3cd212056a7c87ca4c49bcc49a22c354a1c49cb74f95e2bdf20af7c9e72763857a2c959f6425f22fa4d531304c6427ca2c12e6131b1c1ff318fa2249a12a93a823e309ed8e227097c9641fc752f92ea946931424425f254a3e930638990979abce740a8c18f310e246c4428c9746b9dfe28c5a9461334595553117d9f20ff4b9c54adb92ab444416a4ecfcd29b11193ab4af031caf56b6e4e5bc4c938579fc5796b271278d8ad26d4613a7f2055f1f6d966f382839d6a31d1ab312156c4e1ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x40001000c01000800000000000000000000, 0x1084281f4210000000000000000000000) :=
  checkBlock 10 8 19 0x1fa810f9a6a147c859bcd353941e71f4ebe6327d091b0e1e2149d246a97d84eacde6dd0275bb3554895c658e7c84adcb0f3bc4ae1e7f9e6c761cbc1fae787837a32ff45e361172dc3d8626c2853e3f8fd1fdce8b054c65ce0b3ac9fc8b7f82ccfe45a844ad3e45a2ee77ec6de6870930e74e84ea048724cfab330e4a0e740d048ea8270aa46385abf5e673d245067a394498269d506a92d63a083499d4b57e87f22c70bfcb7204b54ecc51213a63bfd2f11221c63a94fa112c32ccf34e863c8c534873ebe42d4faf3a492f1de3cd8eff394e196a144294a10e853e91225f0f41a4c9183e5028b79abc26687a2d2b59b9e321deb727c1f5f29331c2bc3e98d293d93e49acc7788554891cf5f2106ef3f4a92158e8db0c3f56615efd3edf23ed8ef3123236b322d3e5b81d5070f0859589f07577c8df6c76193c1fa7307d328ff42a2d6661a1d43130e159848d670f779ca2cd0921e84a046193d89b966216a1fd3a30d8e77d652904ec8d6618ec3898116fd34c9cc779be5430502de5a75102fd548b31e681252204458ff8dbbe32e7252849de2cc79abe32b53e830e2249b1c1d622ef0e16383ec443eb9dde813943bc48ddf113cdf60e759bcd117ed241cf1d3f4e13aaa4548e51cb2d0e7415de639ca0f38f91373aa63a11b8baa469384e5969d4b5268ff18e2d47540c7c4a5de59b9dfa16e8b16eb30f341a053b3107d499ce1ca75275c20f326c7c7e91b22cfa4eb9d0319448811029d093879117db1c70843bfc754e843c6e3e07fa5f1b30cfa70a262257bbc40aa5ba10e0b394a74dd3da24438f6650893188da2c4498dde0ff8c91144914899e6f94387d916633f43ccc630b1d267d08b21cb70b7549365a16e43df263cf5297e88eaccef2dd6a4a4579fe186c77e8fe089459667b21ddf4909aa1e560c67b24e46f93e811243b0c7f2cbbc7f889779f2237175bacd3a6912b7e8fa3ecdd0889ff494c5fa30d3a0897fa23496e965de4643ebe488a25ca0c395bf448d1eef3ed8e10f959f69320c98a3a890889668a2533134a3afd549d542a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x40001000c08001800000000000000000000, 0x1084281f5210000000000000000000000) :=
  checkBlock 9 7 17 0x1e72b091bcdd6af0da10f99b0c10995a4d2d97bcceb3ee3212b3ee22c33acf356884bacfb6e9ac474ff61850a25192b65248cff08910b2b50b0dc223c96942fb3acaf7989189f75a0cb3041abdd67dbcc1f6ad9692f1df2d50b0c9e256799b42be8e7f884a4d2d79c6461ab4d7130ff142fb2b4f34092628444a4c47d12753743ed128c9ba8d2b4050cae1e7fc8d863fde62466310244b0df75133824713a5bfc3fe9a59bcc2262695a4c889f210aa123407533d2cb64da24ad7fb0e5a3cc24de72b2469b1337fbee12a3091a8e2613e49a3d137598608d57bade6e90ad376ae1f6dd3e45fb28749ba8547e463e4fb1f71147d1247c235260dd41d2e3eff2326ebec23a754485166efb569d311a884988fa25192b5f3132660ea8d49a22ff2326e8911221d67aad49622fb9f849e32f908d89a86798a6a355a389ba2326ecbcad4fbfc13ef34a6321d413e752da355a6ebee5a26c1065b4f93620d266d1262825b46a2408993a4d1f368f308f899fe79cb51f0a38f9e68946c641363a09f9696c50e2f1113e933684663e5b4449346ba41272945cb6dd84846c5c478f946894bacf949c4c4692723526f3046c4cf331c8d5edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x40001000c08000800000000000000000000, 0x1084281f5211000000000000000000000) :=
  checkBlock 9 8 16 0x1df2b3ace52bc798e115ef33fd66499f61238ccac20d22fb618a58ef96b0c5992396844cbdcaab2bc9f13061a15fa08b79accab468fd08b95a3652242612572903f5d6752ad24d23cc27f139eaac15f3d89badf3050fd57870bfc1955ef3215167d8ff1230d2b33e55e7fbccfb469261f67d0fa21f230dd779c22051a4b95895a46ef13544a468d7d99c7f905958449d48d7dcb586a3093a2c46a4eeb44cef82855c8e1ee923215719495e6142fd0c3508d63fc4ade675bf6327d9087cc941fb2b194d227e657ca847d8413e91a7e87f8f3619564d3f46598a2422d5e0f9559c5c23fc96b0ceb22cab24d120fd959d6b330c7e9f27593d43198983e43cdf31957a045587fb0d268fa25b6a5022741849f323295121095187f9f2db4da047595628db6890749b72328ca54496e3e07fa8d05848929b5f2212eb36dd2810a1bacc3749f61543e4e54ba35276da246d9d624edb28d1236cfb2ac7c9b674cb475c2646918883e5d644c22e26f96d822e1265089a2cc6388c28d79a043acf332811de68b26c749f2db4694a9157ab40e982aae46599d6204e9047d568bd0db689888e950820b1fa5b6cab050badd21d3056dc8c3a54255acc1b7192850a74bccce45cff03be0b2374aac9b3ec89906137178f9fe149409a41fdf67fa24e988b6e7e13edb3a427cd67492508b9fc34bfe8641bece96dc441d29f82a8516106db0ab899fe2247f6da3527009b3ad251240b75b682875b74ad74c461204696c7b91acc1ee0a0b3959d3058bbac1faeb898eb08156cae0a23248a35d2f311a4d8849ec8987ec651379a2d020e946c24236131315af348b6d5eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x40001000c02000800000000000000000000, 0x1084281fd210000000000000000000000) :=
  checkBlock 9 8 17 0x14a7f46c77c450f2d8ef073959f70f49ab43e879c1421f2b82acc81509d297091a25de6d8ef1b47d9de4262e8110e0fa8d2da4622204225ca40a3411a672c83edca594887da1d02ef49819dff493a407595bf4224c67d33be42043190e7d2152d218234b25252d899ec235029183e90cdd259120f91e91c3866a4462f0f3dcac1ff19a5a5645e460b28d1d4b711a8144becceef50a8c0db34b75220d27cbbc82acc9f4483cc1df2f7ec65090a37d8425b6757f90e4848d8bd2502dd08343c97599463bc2ddf61a5f20e593c4e0a7f28c5bb75b64fa250a07344a8d21008728e9b198791e567dbe42064211790a324f12139a1d05878439cc3ece633bfc339fa4388b99c877d9193da0546ef055c3e2611a591239ec3d2182acd429d087a34fda687cbf4b3798f90b38792e6da342632f4a4f933bf526051bfdb69712e93126850db8d88dbfd293ccfe0db97c24ff51a365a06f469fc16e7c9fcde8543c9301f68d3fcb4b649a1c262b7328425fe750fb77a4d110ea8526877a4c85368779d43edde934451aa3009d7c944de7f1d4a39e84bceaff1fea344d2611a6388b6d1209177be44a626439b636d46fb0fe46df61b7259490f12321102db8b851cacdb46c45e1e8d9b6fb43c440ea6b0fb2da1e1e10f0f3fc3ece6408ea46bbd469356803fc4686db8b828e9b233ce27097487fa8c12377c4ca344c3c4bc4ec4c878792e10246832a048910f44a3496671df2d51cac0de871e697c4dfa22ea37fc6c2529d87843d0a734392e22431bfc1126596bbc77bf417cce8d51bed42a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x40001200c00000800000000000000000000, 0x1084281ff210000000000000000000000) :=
  checkBlock 8 10 14 0x7ec5ccf4b374850f996a3633acc3bdd2126fd3a48d508749f28f08755836aad4a6dc4448c829f31377a4ce756a440e305749f22447c8ab45966893486b04dc5cd28cb740deab1fadd6d9468942836e1325027e92b389a24ad7381a5463987328d1317098a24a3464e63dbbc948811177c9a5467495613d4091ae90818ea260ab350a7474850a8d053a47dc462e46441516890274e68946502a13a44962e8d8a33a50591c45de226854248492274a7c089a4ccdfa3f622ef6dad42269d3889d0db8e9d51744851c8c44c5dba06eca516abc3c938f9899d29f0fb8987391a1eef4983a646519d48724216713484930e6a377ca4112b3439d22631b51c5cf95082b67b234a424d0e2473d51bec43891c5d1e94c9445e1243d1ee98890f1233fa8c91b6c4f89d87c4dcea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x40001000c00000800000000000000000000, 0x1086281ff210000000000000000000000) :=
  checkBlock 10 10 17 0x73b6d02ad082c6d5a509b674a4404b99a2df643c1cf131231b39bbc3ed42e50878d90f0d210a4f449d2ef3e6268b5587f040ba505509058f9cf0f20b1b1c210f7390a71081398fe8da8632033bbcf9878338de7c934fe7b22c43c9e1faef43d16ab44c4d66166892b43a67a12737c4d2311ab339d127f0891232d39e66266e7214ad89a2db69d1ba1fd0f8990e395260dd4f893899ac0d63a96d5a6ea1d1621ee924e3a53d879ac74a3219446a4c851c2e745c4c4a62611331a0dfe8ba471b59821626891193750afd2328f8dd8b8394ca8f09132a24c6089236131759898c2427b1f7c874c26471309f96bee4e1c43288cc25064451f59a24dd8d9fc8b91315a9111384856d1df7339692746c27df7338888311b1373a2db6a9073c4c11274c8c8b878898dbbd5610e44516a90549ae362371145bbd177d891c64dd1df112131f1238ba3e7d844e7efd0a91bb193588144c2666041c7e2673a25198d9fc3be2e2250610974a4a77c5cfb88a2603fa26131373a2db6b50349ec7377834c4cfb36c3db9d1a3bc8b88982a1e8d044c4dde90882c7db6e774859c64db3a442a25ba01168732a1632811f621ee708b4183f67a6373c6d231162473d88bedde212750d2fd1f646ddf1104ec262f1f1098fa36e76da256a0c6811298da34126ef898fb6d8fd94cc42d5de6d88b7e90a0eb1b22d1a690ef7392648821dfe2627521dde8b92e369191d2442fa1425a9132a4df60fd77c4441a140fe77a0e368fb9db6890849ae4647c8fb9db6e910a06d20d0eff4a5098d9b60dbafa1422e1e21dde937db755210a1fee11d31d3da7410267275de067828ef70a756713112112e7113175480d28d41bfd66166ff72852cf7192a4dd22498854ca46920512535298cbf5df1b034d244ebe50245c9b99d2d46c3191b8b9baff3e50f54833aa47c84ecce465ac64122a9338f616a4d3747531a25de72bed42a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x800001000c20000800000000000000000000, 0x401084281c4210000000000000000000000) :=
  checkBlock 10 8 20 0x10598a4618e57d544955e8d7ca8431e4698ba41f3477ea0a18e54c8c30acc2a6baf992994598997c8166694ec140de8d24cb754be4192b3828a37c9952a1cb31063c8e968da4eb313f88bf45192313e385560eaa96dcfcfd3958e5b846aa4fd57be5433d1ca598db0dea9082a8566102e136c88c9d52b716e10598c9db6b53f87ecfc82b6c416a616f056dace362cd461535d09991cb412b119fbf4098b6e7ea92ae7a7ebe58e8924613f3f06554c8d8e25331728e505ac9db6af28c4cb1c11aaf6dc8e0a126a3037b6d52af084c8d3e55b1df2ad13f8895e27dfa13f3acf4152999fc4c3d854a7d2b0a94aa655a5a87b13ee944c9363c2646eb093568b7748152959fbac43a8d6613323464891315aa8d1b6d8232b76dcfd3109951acc0c6895192e9fab5ca15a2131b0136e543cc56adb44966a325e0a3ac51aa495054a4dd628e3a0b575cfca388a0ab37eb9c2a55e16a874848ec4dfa0c94bcacdb01932b2fd1d2eb30e60ad989edb690850bf48d2b5f20fedb12eb393abe0af30974a9132544aa75660b32252695222e96383e512a90f9899d29111346d52729fc3f81fdcb1d74cfc24ccea89ca2267f4eacd6e25c13b0538ab4e10c6af018cfeb79f89395aa43f8dd13d5489eca53a57a54a39a857a346312937aa42bd1b0528e56b31ba27e970afd84cea904a6c66f59a7eaf9e9464f54328e0af912a026696af46c14f6749462149e8574687099dbaa92cd26c79184e922ad2dc2473531849a56560e69504c4ea7f5bba4939faa451882cae629f83fcfd6e1269544ca309395c151156b94464d61427b044cf66aab2dce611a4496c204c67324d520ab82a24a11ec46bad6a394a1a57210de95072a36867ec152e1524f51acdcf0f0a99588d08d338fe84a2426cdaad067548fedd6d856a54e908c87f4caa46dad6a616c10eb5a9b9d47310995482da8c636db74050a1d055a9fcdeb38d88484f5f32d518b1b75d20a196cc41ed6639a542ccdd2ba8e560ff4312b33a8c93375b75f044a4c0eaa933a8c1c2a996c4e6216c265b67ec65bb4b070c4d2a06ea8526a97486311931a34194ce31a4d4628c1ec5b33c752d074ad4ce96c14549c313a5c8d8eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x800001000c10000800000000000000000000, 0x401084281e4210000000000000000000000) :=
  checkBlock 10 8 17 0xb77f9ce6082dc997fa1f310e73fdeac1548a91092bcc6f90c14a83e51a6b569131718248d260ff56aa4d6c789a8c089addf21131348dde9d8780be959ac8c50c1d255a893a7b13e1e4be36ef4b822295a19c40973da561e07d8ecbc254da7b82bbc2252614a449f2939381b5273f4b5de7ec4d8eab1051138e8c103bcd67b91a36af10eb53e9964a4746391d87c4cf90a343e3b0508da8cc7468fd1fa7d6091308da1dfe3be0b51097559cf0f5acf5121495198e7b20b1b0fa3f896a8c898fac13d825ddeff43e3655cf411aff6388110931a352e1322667aff51825cde8d54cac054c8e1e89c951a18e95d45092a63a11333846ade36a307fc6cfea9262c19e9943bd5621e8d2dd4643d8e3fc3be7b0f07f3dadd82894a843d3254bbc132c1878674ba5421e972bddf0514b8ba8c548e73fd054b83dbfd8e4155e087549faff51cac1deb72ae228283fa548712ea3415ff1b7aacc1372124a25690cc459c95527ec6dfe1d40ab28e629795c9d1b044cae4e7eace0a28c51abc1ed47133f42b55e04d95656a5caf09d4a95aa3b5cf40af28e5a639589d4d9573109d4d9572593c15f2f30ef5687fab5524887fcf5054d4ef5a85346c4688dbd50e9507faa45994a7d92822f1d99bfc103279ec151208d9894aff0f393c15d2b53f809b8ed451b7fcc5111059e8ff46a36494112693fc153ae9424235120f69b829f2073a1c8d96a37317fab41053fcd21a4feb5236a21ce7f9ec3fd0911d849949a7f2252a1b49aa4e9510243aa41331b7f8e784a35eab351849ab48d2444695af91273e9d20f937c9c9b48d5a2649d13650d0213a7f3dc8ca9a46f9132b377c1509146415665284dc8cb39fc5c2d44685ac14f99e9f64a74898a465ac144864e1d5520f69ccf51a2a53af956c4d5e2462b5370501eaa3549b44b5ea8d98c243e52608955a4e4e13ead255531314a3a489099c5deaa911a28d5241cb42555309988ad7cbfd8edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x800001000c08000800000000000000000000, 0x401084281f4210000000000000000000000) :=
  checkBlock 9 8 16 0x384a18677091a9506746ba47b0086573da561e28a266967ccbc255327b82bbc19d2a28c14682b04f6415265296c1392fa6496977f808994892d2d3255bbcf70f11796a12ff0ab77846c941ccca3844cbbd82953dc14235fe2128d2bd1915e1961e7fbbc43d3282a52c13da8e46b307faa41d55282b052611798aa44ab04d61059195735a4cff598991f252a84e912a2442548539acc0fae133be5433d1117e84f622fd1fa8ed0e7e45e5a1269984a2408893e463e5de939cd124c922ad55c4c2a52b359d23d43da54e994854ba6121faaf0c12dd5e260a949d8c3a527090b7134f877a4c4984cab4f624e26444264f73f74c2646022543117e82b6134391c4c2243d8cef5888ad44e129508d508ad11926c8d9fc8d1d84ba556096c4c9b279d205f39a5499ba51333aac48d2a0ad91c25d27b8bbac26f3f99898d151d37491946a916a4ce5a919c41468d99bd61228c2993f0e9569327b0c6a34689f87f0feaf389ed3723828449c442556f903e53ead294d64989f96d57270757484cc94ca2351215b314240914495a752667e2b55f3d7caa626136a94fc4cd52932ac830579d552558a92455a083a1cfc49abe26f911a24d560e28d474dd5a9ea44449c74f51eadd235530975840a8c4c9232d08d26b941cb1d4483953684ccc1d305a5a0d1398823a893fa3351425bab521206731ccc96c4d4b03aa24ce9309933a0c0cf4b11283268c6a398896ccc9342424e865b20df224c21506499469945c20e2e5b0838b8c6f56eaa5fedb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x800001000c01000800000000000000000000, 0x401084281fc210000000000000000000000) :=
  checkBlock 10 9 17 0x7f8879ff5314b25dff2b5484f5cf0f1362a656ff7283a942fd10e4bdfa0dd88a1e1eb710e252889f53510f3d8789a96f2927b110752849e4bcbdfae708cb9d3a4483d5024b4b81ea8125a5c1fc7b1fb9d322a4504fee73750eff77854b9c0953da8525a5c5c4c41294a9ec87968faa13288739c328b6959e84bdfa7fc6c1fefd2227d2c93a13d2693b314a9ed12ef89a8c3be1e24e0a4f946082cb52a6e9942dddef50e74a49e9eb05465df4b3581df4b94932951f277c1487850bbe0aaf07cc3cfe1ea2526787915dea33d828cf71703ea8cf6872643bd5e2de4e7e8b748c9309594c14fda5cf44982856e7f1de3f4ff50832c8ce720d6ea30ef5ba470f3da26260dea912eff45c0817ec14954bb9e5628f132a644c21cff0f9490f82adc1850e4b87ecae0a89bfe36b30a326e3a4d40fe6f15259a5eb289cb63609eb9e369f0acc6e52021d43574de7b1b9aacc4d5299e88da54b30895488159a5d472b15f177e8b30ff25dfa4da545185996421d32957ea860a0814bc15131461fb0595a84518959ac204933ea8dfb197cbcc27ca988877c3cf99184ea7dce2cd193e5e61530912b7a9fa50c44959292755243cf50a98cbf566e70f98cbcc23ab3287093f5ce0b3258f6fd8bd2c13efd0b34fb747d888998b559bf50f044c463a26a9d7eaa5ce1ce9f464f979cf50e236b312b3da4c3bcf64ae127c87aa3a7588c8c4761e3d612126a92cdfae726af30f62472b2ccef878525cf4326e134b1297392b10335798b307a9edfa93077bd4ea94c8c4f89354966e78892324e1f3d4a879be4285fa25450a4e46465e72b1029a90e4d44c88943aa5ceb31ea12b9499e1eef2123e65a8e93a25a8311994c45351378c9ea817e87511940bf69717518275de549c43be4a4c5fa65087a387ed25660ea933cc9d1f44fbf5f227ddf3d13e1ce79d256647444542fd4c62e03dcf622fd77a2626eb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x800001000c00000800000000000000000000, 0x401084281fd210000000000000000000000) :=
  checkBlock 9 9 16 0x2524a42534b2daa52a8286b3a4829d2b555c3c8790f54834a34dd0ce84aa4d61df4b43c43cce8294b43d3aa13da8c10f439cdde12b0f3fc87843a0dfe10fa9bbe52a95986ea841ff5398841bfdbaa90a17fa1ee50754a5ea39c19e5e2bb2f94bf4224873abfe621199791921dfe87cc40a98c99e5e20e22112a12a5fe87bd5baef25203b50c461e82882a0dfeb351c6c2527b50821e6f338671bcfe7b4483fa543fd299ec6d520b387a74224ad368895983190f0f5a9cd5649848e5a950b3131779669e917246ef969949d509d21f3372ccab9053fd672d1177e9f27fa74952d5127b04a66289778262a13dcf5671b51c4c0892b56b0589891aa51911d59a241130937906237055a8828a17c96727044c9cf6599bd234ec4c3182d67a6310954a0c4a6133129636e73f8274f53fc8c2856691c1413a67989673304ec2444c14fee73e450c54c6e2204ea865226dd34b82bbd46db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x10000021000c20000800000000000000000000, 0x8401084281c4210000000000000000000000) :=
  checkBlock 9 8 18 0x5496add0c9208648236633f90552b731d2a0b754c3d116e828e6aa90b787be40f6c34b94989a3adb13e5586dc9e268ea1ec750cf411a1b7334ddfb110e1a684eadcc74ac4e9228c5358e2d5cb13038d35b654845c4d1b43dca9d152275ca6dc7428e1efd9889f0a3548c36d80db9fd16bf2363c451d02be7f6dd264e8d9d67c88d05ad3693274dd8f13061a8c3e56e9531ebf0f9e822cfea913ec32d42a52ac70fa21d6a0a397a47431864a9532784b6dba891ca13f6da5c49c3aa8db64fa844fc9f72a758663849a347c9c445c4c0eb273fb6c1b69712e51a4cea4e8879465f25d1a43c4fd2edb28d12c301ae8e9f43e2651b1d52043aadca8909f9ed164b872d1c91cfd2f292fd47512db06b36c8b3ad6ea95ac641869d04abad1b5b946a99a884adc153094c9fa4e92f51b0db636d8ef521e2a424e9f43d131328c4fe869391a156734c9223cd529563849c54a7cc744a2c5b892cccc754c451d18e22c25c8b9793e37a2553196d85ba2c36d8e9903866313878a311713a3854a54a34984fa2c18f5398c65b68915649a1e5193f6da5dca4cc99b8409f6d96e49a2c4f8a96d926e599c4c2a44bd16b748e6625e939fc24978426a32f3952612a8b5bc3df2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x10000001000c20000800000000000000000000, 0x8401284281c4210000000000000000000000) :=
  checkBlock 10 8 17 0x56cfc6d8b309b929eadb4b88f51c24152ad998e515b250b76d952f584836d2e7f4be0a13e5484cd6a7f6d9468913f5aa5dfb1b0fd4153e1eb114156e212b70735bb9e362568d037552b72bd2b093e44c83da6446ad58e5b93f0591bac22d0e1fc5785ad264e7ca844faa5b650c12e59abc8ebae861431d7ecac36dd32726236d4325696131a5d3d8e4b92193863abdd723828971279a8af6d9920f982c8d5b310c7599d63acaf31c75c143eb6e460ad31e5695137059b8af1f2a93865f2584bcc02ddb74d44cc4988ab2468963844a4c55cc5caad8485195f2b0af59b940fe8972856b6cb357a3675d0c9184f4fe9d22cb507f4aabdb60b559a249972c9c13e9d6dade0a2dc4aabcc708b509ca579f416ea945854acdca0464824ac8cde465e7474e55e8d08d4594709f6d9268b728c324d4610997d0d1963848aa48d57ab5f31313a13aad708c67e89727566498e50fd37993311c32508d72849a358ee99986f192b527626045a4d134aaa4e50f94fe62395d21529313ab3758759673d116f989d7d6e1f4126a3af8449653a04adf2e13796e912755ae502b5ca8dcc425cf9afcad4690828d1b2b0a395a2484be626a90e54ba262dd3ab36186e955092244a9197c8a324497728a354ab40e139a5d2a4c43e4dee123449a5c9d11939ad5ca12e932333323270c4d8eab0325093aa8d1395a7e12214689235524ecc53f0a995a5dcac3045c4df2909cab797814f50a36629e90556abc9e84155a5bcc5f227428dc2ad11aaf95a5412a9ed9df24fe4a091569bc84a8d2195884a4c11a6756a1214d5e6f2aef948626a90fe1fd2a4c92b3e535449270ff253e8f944c74ad43e60a1bd2a74a5c27b2b8992aaf28d1a113afd2d3513d89b0c4c64e0d67496d1aab1213dadd3a26412a7b50a74a32d43e51aa96eacc70844aa5279ea6274849e264106f5495e9528c4aba51a0a34cabcb512aa96e84aa2651a342551aa956b1e463a49e870ab656950910ad48cc52a51a324f40aa6f24d5b2b89aa498a4a07b899bca314682a4d5a5bb944952a22dd211b3516f25465d64c5259185bc851989846aa4b522c2d49d7ec15210ab4b88d3f5521ed3a9595acdcf0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x10000001000c10000800000000000000000000, 0x8401084281e4210000000000000000000000) :=
  checkBlock 9 7 21 0x24e13d63a4f231871377c14fd1fa25ea30db93b1e2636c44e56c746dde36c3bc959ec6c2352a56a8c146892551a7e812a51d7cef92c8c9ecfd5ac77d86096a7d06da4a5a9508d2ac944f61e5196ae90fb2a85ac96124b54aad26855acc638c75a982fb44c1d47d6098e48bbc08d4dd15f6077aae1f2336d1b44c5b8779f582fb9ea5a9511313e54a551a0b395c3c137234ab049ead4fb250a91572587893b6d0f46c0953daae46c72a5de24e77c1626077c4cdb2558e5a9532508dc8c89309533d7dab493815ac79fc8d13778486473d87ba4b711036c9c1669524646c78292312597c24fd7989b1524bd4711475f63bc36d3e77a2c092c25532b47a8c3bcfa30477cad2a74912c7898166e93398231cef98891152ad2ce4b23056cf64208b77a258f1311354bec59854c862655851a54146ad61982a90f6b395d5c2ac7795663c96460c13eacc60b0cfd056aa4c76196725958c1182a93bdf71187a4c0b346c4cdb4147983be7b1316b055982d69305137116d9f64a07b45c4c82893c151363952f33bc04d8f4e34948424e7e48646ef82b6d5a0b38bc6c89b6c59bcdd2af00b3329b6ba0a389c5d5a6dcc426db659c961246dfa09acc62e90c6c1f4d63d815e60d2e7aef898579f4950af899ee56b387b9c4fd23568246a9264db4d1f61218e30d4a28caf59d3c63a25fa11317051c2646b30fa06d38aa55a152b312357c5d1b84857c5dfadb738db2bc06d5495edb2dd6655c6c8d87ec6d661b491ab424d5aa922c912462cd5226d5aaf6d98711059cfe4609395a46db5798f057783688911a955b9871709b56a12db0c336d5a0b784ab51d988a349d1b91aa40c3569fadb9f855a543eb6e128e846a8c14a8961946db8bb1df6f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x10000001000c08000800000000000000000000, 0x8401084281f4210000000000000000000000) :=
  checkBlock 10 9 19 0xad048e26c33f87da554a891de898a308ca0d1e9f091c4d1250d5ac37daa414b133883da8d120a38b936fb3bd134ab047784dbec54cf52a0fd75c5c4fd3644becef6e92344dd228ce936c46aa40f96eb6d32a58c9a426d09548b546830dfaa98c851a3451b04db05167efb6dad4235520697eb6d6a52c651227efb4940893ac8cf61faeb4fb04a94a89143dd20a19f684b6d6a8903867b2309b1cdf69f4a9865ab05ba0ef4aa24911122d85b2ac2261f2b77b0c3be471336c1df135598611a61519196d87f26c8d3bd2213edb09f6d92a51c8c9754bed5b1104492b6187caa5b68fb78f91820a99ebe513271b719978465fb2742420ac191a3d131b689889c24fd414dd60a7dd625cab182232a9358891faa55588caa5b66f08d4492a8f0895494a4a8a94191a9f7983ad1267054b0e56fd055a6e46898ab95c15de1d230cab9ec8c0e544b0e964582964f2f55c4c5583dacc294e24491ac395c461e93082aade67787c9fb1716655c15d6878ab0ab82bcc415e6db07eb6ce98b8fd82baca60a3469521b69f30e6efb0799f323939fb0515630df70f0f997896c8d313acf91f6c1938f97089792d939c27529c4e7a3bc28df66dc5d2144c5983f60a12e7d2349e4b0fd4789924cfa7d91aa361c3c182fd1d660bbe0b570dda581e7354ad2d2f11edb7e875bbcfd82a2749075548c32948b28ceb2cd1a1568b1d5ba12aa538428cc37dcf42ad163ab75fb1195846bec49e9a0c347cfc8b6ea628e841b74ab7eb6ce90ea0b57e9d5b674c441f6c348c9351c3c1b655939c21defb9692d8e87dcb54a5a80f3a4cf5f72714da4bbce10a345be4fa1f61c2a35499c24f3d7dcb51b13448186673067a7d4b42a65a8d09f4789f45dd659859aa5865593c0c39ac3cf910f61becfaa321ee90fe3cc7ea956a0c393c5c2add6f328c6196a27de651bec61be4fadb8ca844cdba2261230ca97e8548529aca388a0ac37781571d8288ca34db3f623270db6e854a0c2ad2ab37ea131775827d1739a540eaa161a8c61811632895684652ec350841856c4512c354b6df6f51460a34c9ec234a53dbbe4648c2346b37acc60811aa99196c8b59a4e261de136958484c9f430526952860b230264ceb31ecde74c5dd649c46a8ce9090c9e9641a2c8c848eae9584a264860b2b105a7898c16462a62623313484e98bbade60dd4cc2414b1922293b7686fd08288c9f448ab5f2634c8ad52c4c1ba7b9194346626eb024ef93e8fe634c9264a8a523c7ea2ca35087b5abcdb6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x10000001000c02000800000000000000000000, 0x8401084281fc210000000000000000000000) :=
  checkBlock 9 8 17 0x6f4494a7cab40ef43cb73f2955b111f6111959f6ad8794a931228282b6426dc5d1307cc15122255a6e9b7273f87da24ad374db8d9050fb3396f0f1138d90511a4f2de1eb336d4212f1fa7f6dc6cef7aa7424cd623289cb4f51314662e44626db091bee26195b62b623273f8285125993f1308997a7e4f8b327ef51f7113fa1c4fc166fd425ea929fe2edb8d93f0b6b30469accf2b2267cbec13d91ab48948c44488959bc1664f41a76262265b2271b3ed0ea187aa444493359422271910edd11393c44fe14287105449ba44e227f8d816d126d05b8990ea903fa1d1254c443e6263e44e9f30521d6608377c4d52a187b0411b59c8c285fb2b82859c15e67d828647453f41fc93549bb110929eaa9369ba4ec246e81f5fb2f8cc9db674a5c11efb969422dc1827d9aa861e112285e61272b2221eab78bc6d277dcbc3ee22237177a9fc2b6567d82b512918888d08924d23a59d5430f5488dbec2255256c440a995cbe2652c2b552469c32b3ee1e93728568969961250bd450bf43742a5ea89338a1478fe0fa44cbe4efb6d82a4cb193a45488cd1d23448891b691bec48d1248be55a7496cdd02c99ce521cca1ca591f66d25a72a455a3e44b5f71343d529306dc9d1221f235483ecfa36a258311048e0aad448892472d274dd4c91154bd40d2894e887a255212743cc7133d84450e7d1ba1ea8921edd25824ebf5711131c3d233d99c6ea742273304b444fa6ec3cc6c1958b716f1326319048e2f493751248c938cc9c3d86ed7e5693c3df60c6893749304664e91994f66ecb445d0e12744c14f69d6da85dea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x10000001000c01000800000000000000000000, 0x8401084281fe210000000000000000000000) :=
  checkBlock 10 9 18 0x1f224b090d61ba9ed2cf70f4a843e4aef4f60a41409338d5caf4a9521ee2e20a7b73c3e5612350adc1fa952dd4288c5c256461ba958b84ac5dfaef8d839c93a5abd1b095ccd4257be4778f95b848dde5bd2dcf0f057aa6570989acc2a6224990f445ba37477c440eaa98ca1e394fa2a5ba939781fddf1b43c45e3246e222d5428b11687a4e26226111284c66552c5c14b2d2dadc1cd3e3bd6e109294ca3e924a9226229b0f987897a2e560b68b2630f44936934abec3edba232f91169f4992711b95c14232fd4585993e45bf63687032c4d053f893c5c51e9e4f88b52c6dfa95508465fb3322e22e5e0fd9a9fc8b4fc6dce142f91f3051053fa120a58dcadfa9557bcc2329d6e8b33e8e71cf0f4442a61ea1050ace1e79b741cf375262e45e1214273acca987d2c2569f96677bf6362cc54b9e1f3d43877888bbcfb250da9683e506934b49d39ce2126b3246ef246f93ec641118cc5d3e4f48eb9c36a4d524250f59827e225bbedde89049cad524742de2ea922df6798750fe8c9de7d275f2a189813f319593177a240fd43ad49d59892d75de27a9d4b4fd7ca860a45c1fa7dc5e96dd44c82a273d09ebbcf6112b35ba2e03f9de7b91884b753e492a484a24b71121e23d527e9360eb3d5b8449369f2cc0fb23ab8a988cad0f3785496f091530f6ea4c1e69b4c895aa4fd26d26af04f6369f9a92559a2e45e2621ea9414828f39ebf656e70753d89f5987e9f4752a67a13315ef324e8e52a22fd088c8cce1ba9f48ce645bbc1fa7149aa6563f53d3e4a932a852aeb087a84af7c94b0dd50c3caf5982864e87a24879f2b31b48d870cf525888f9195429577895077bf5124952b112bc1f74b45a6a07d9ac3d667c8f91952aa18b813af90f9a3acc9548d427f16622d42af79852e6a7f0893fa5452e1ee52261faa157acc0959e9134b8989a93d226970f8dbbdce26a0fb237c87783ebbe467b3cd661fb0543c654aa8448cfa0dd77c8c3764621f2332accf61f49189b3fa540fb233dacde6af0255de54c3e4672b9d3244c7987c9fc8bbbcfd1faa9a3a843e94254b9c6e88d9e7175088f3bc98a32465d70f73cd40da3adde59bf5122a5420feeb44c8b9cab5284fa6ec450e04665e633ea8438497bed12e50fb4b8fb36a1e08997cad426eaa4132f93e8f93a854c4c4c952dd12f7e952a1958548758796d1295498498fb4e8eadd25a0ea8319552222650eb73c3d6606d418cb110369fb3132b9dde5aa2426dde27a492a48905b77b7622375264d40eb3187aa509225ce95046d0e65778870269ed129d5987e9f60674490efd779d5520fd329fc754aa856ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x10000001000c00000800000000000000000000, 0x8401084281ff210000000000000000000000) :=
  checkBlock 10 10 17 0xf900c63996d571b3ed5a089889a4f512a445ea74912ab0fb3d62e1de934684fc8505254db7ea85d69104b5d68d9cc25a932c90e7b7783f622891ea1fcef8d9f6876d846d0e6159811d43c6cb2612441d6593750e44922db3a88ccb422506438f71b0f53087e9850f8dacd1a1ba33a4c7c96646c7c8923499434bd5de2f9ec2c8468fb248c2599e8249ec7eacc5f3e4ca44482ba5ea7f4aa8c3edc21de9b1177da36ad3a52244c44e7a3ed1344a547d877a1ca344c647588b22eeb4a8fb70b74e93480f68951c6c0b6a38d81bdfab348e2edb1460db599471b037b6d6651c5d120deb313d6d88977c8e0a028e6b4f6da4b2320a0ab59a24a36dc6e12eb13e6d82262f2f51bedea03db6dd6f50e5929de1b651bf50544c6c2263675c3c3ac225d6db3be0a15aef87c4dce41487089c15d687aacfb0893985b3eceb43a8c1a47591875c8d133d5560b27f0ef349ed46950899a410cdeab7581d717348693dbbc3f4d27f51b6c0b70f28cd20e26f226879a4fe0ef2b9cc671fc1ce26749b66f21e146f9899d26d9ea6944843cef30a8ceb06975a1e7f46acd429d2260ad7dd74fd112dd8b87495a714f9ca1f63ee8a2327dbf4d284a2422d5a916d8fb26646e2613b277d82249d3fbed460a3449edd6db50875a7ce514622612828225d70589b6dceb50f94a83bc9a8945897bf509050cc5226ec3d13046bd47320c873684c4ea43bf452dfaf508339c968b4488d6ebbe3643c46893879ac43e7a43c87c648945c4c12388bd5de2861f1b5981fe36879ac871de226ef33a4c3d4933bd2a08cc9e5f2d7c90f21e870f53f8d2956ea2c48e22232f945d4208d98d1291c5dea11b8bcc449e5af93765e10e8b0898ba8511878750f9329426e96c1b5126ea1ddea37d81169598c3c3761f3d13d8788d3be268927e22675235171911b43df6494da0b344cf477c651a147194f5fb1109d898fd43d0e23b0f1de9544d2609d254de7f06f4aa34931139e912875987f12243d0e3ed0f3fc6d46a108cbf63627f318789ec3e26e704fc9b3d91a4e8b8da44423487598ef51c5c39d4659c6dfa27f2328c51c5e1213e9314b8ba8df6f575859a243686f44a0c1bb198b911899f6246f542484c4c4665a7abee4e14f59bf5110f5849fa3f50941b9d138d9fc7ea7e0ef8da0dea0837ea1289c6dce465f210e95117a79a441bd5ba8b045891449d4839787ec6c7e8fd296a120deb1726693becfe1b420e461fa91449d44cd1b36a1ddea30274deb37e851c6d1373806945c5c9fc6e329ebf622444438871d4fea309d07ec5d1b21a24de1b50eb37abadb6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x200000001000c20000800000000000000000000, 0x108401084281c4210000000000000000000000) :=
  checkBlock 10 8 18 0x12f3f05ab6ca63a4265d2b30ea2329959b6d2e1b72f51c24146db2a55a0e99faa44a94697b941d2895a96edb848439fc2556e08798ad5b625d573f7ec6c0e6b78d87ac8c638126a97aab4b74a9d27516a87888b712ae73a45484f926ad2dcea126c74c8a983acfd6e4c926a974c8e12eb13a5481fdb6dd5a8b50e17cab491c642b53e8713a12749aa58e0a963897c95f24d39d5a95089618712461d4a88ea6d4baa4b563ba42564a1c48c899378934baa58e24ae94656adb84bcc02a52ead7ca472f04be7e7c9cdca4fa1cc7126a306f4c81c5e66b5488b5b87cb940de892348b97a5c93a7ec728d5a4c523016e7a8ed452f2f3f421cfd6adb8c81d6b79aaa408756bad222447554946f913f5593ec70a34786ebf4ea43896aac96a8c3aa2e5e10c93044ad52eab9fb6e224d4f90dd5b9560ab9f9e6c715996aaaf93955a9528c16f355492d2869728df215b255251972cbc3784fc9d522ac45aa56e648dd0b72adba894656adb84bec9883a5532d055d7e7ead8885ba2cc718eab0c7968c73947283aa2db6e9a6a265e3ac989d72b2cc3845b8875a956899882051250986333f050b8421db6b52ad122acdb0c3549573f5980a949d7e7eb775c45fa24c0964fd5649a265ee527ec7043ad51663813d5aa6cbd1d44a62db7d90902a53ee53fb0c10ee54f8a963b6c0fea96d9262b4c74f851acca931c3f8e12a53e0ff3146512ad72d1c15f5bbacc3488930eadb27a4969a1fdc2b726ec35483f8ad8c89327d52db63cfc12270cf407554b6c872d848b6c872dc937dab516424465ca848729bdc2ab63cbdf3131f23e566639d21194cb1c7c8e9599461314a9d2a963c8d2603d5932b4bd2e950931bc8d48888a256ae512308939ad4325ea3252a215d297afacc3d444b848d4a82356b1174819d1a495c29591a261c27c8954b95a7315a6b0ad38844a331d3d5c26f97b1d560739aaa40ab48a55ca040cbce64bd233a9137093d533f0254cb3f1c2dd3955246484c4c89b85f28b04ea54e99192355acd6e07aa666aa91f2e508d54932b312f5486f08954c74b37293106f72a12a97cc4c709237c8f9728dd1ca0549c2673969a8115ac9afbe51195a8d86222ad1ea1cc0ea7322d6ee924e7e44e56a909ecd6464ad3204eba5125092a4c9cc7492a9755acc1d4ab264da2631311997ab5120b739aac9359b95cf0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x200000001000c10000800000000000000000000, 0x108401084281e4210000000000000000000000) :=
  checkBlock 10 8 16 0xc37c9fb170db051a55531784c4c548a96da5e4d8871f259a8d1209b5ba8cdb051c4ebe8b9134496eb34a91b12a22e8d599b6a3275d2ff212899520ef8dbfd17046cc5ff13448136ab79c24ef44c11344add4625db622e8d22c45a256679bfd2a16e6d2262cc63a262e8d045acd1295275d26925612f7c95b2d928ad11ea311d95b05f63bcdb31c7ec7460856bbd164bd460fa6b152db24eab63be626075468ef56c94fd24648e7a48d5af987a4c61823566a31662ccb54b98edb7f8c707f22c979fea36dad4c17d87cadcb508b6d9667cbf6264bc1128d1f5f745021d1a51acdfe23645acc54be4c1898a931c8907da2b05f73d4a8ff0a37fb0c25c753e5fedb06394689295fe7cc4c48db6639232963a0b528d1a5ba24a93e67afb56896acc1f67a56be41472b618255573d4aca359c3c5688b28651cad664d8ad618c32b42349528cfeb307d5a87d255361d47d2355a976dbfc15a756d96e55889b1d4a2547d2b5f215d9e9369560bee4a16a8baccc708d6194622c45e871b598b511b9ea3a891219e88d569869713d5a91b46acdb6ff74c448b874c8442663178d88bc25e615251c3c11b0f5192e6b0c14a843cc6954852f2b0872996e8b598a313591c9513236fd2b42253a22c448449be3647a3a634b8a925d460538ea24496228e8e92b4569d298a26369723a898759784f4b243bbe368b022d127f98898a24ad4ba8d6a08988a3b4311296a12a359bfdb6e701526d8b83f61e97c5c0ff177390e21e4bcadfea960a8e361faff43c45c9921c633f5fea309387873c3cff3bcd655c8c2631748e1e11a4ca8c43cde871323f48d51846d349954cf443ba5ff1b59897aa41b51a49b1c59846c6d52870c195a624c43fb052b25d523048bcad8ea325e14b2f63845d1ac774856c744c91a4baa44b86746912c751bfc31dfe0c1479ae1eef6180a37fa6d2ac109fa4cda11643d1149a548ea8d82a922206351c7525445fe4fb1df639c568a6b0c52bf4990b337bbe36ff026d5b5f7fa3655c450911a0ef9199d1b3f9160750e2c38dbfc3fc525ce7556c45094b82366f40a5c235fe8b9fd66a9244224549b62225c897f8919126d22e8d88da34994b8469b512ff618890c64450e3fbfd66a30638884baa4a512b0c73fafc45fe08fa68537fcc4546624de22898bb1db6f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x200000001000c08000800000000000000000000, 0x108401084281f4210000000000000000000000) :=
  checkBlock 10 7 18 0x8cc8427edb54bed130953a5320dda5cad211b6e98b81467554a54e989bfc13295989d21baa98c8e925428d1aa9304ea1361d66d749f651a269944c249082acdb310ab9ec66266e86dc742ae266d94625adb28de7197d86ea94c10a94484ca8c9536dba225d23cc4dba52136e2e1329530cdb112e989cb5fe87a1436c41d1d2f92854b6c8b2ad121072f8c8db1b6a9156232ab2a5127ccbcc1047a5646eb074a35524adb61132b3acdb4798236d3e1b6a93065ef3848256f336d524da54265866db7454ba43a53645a560dd1bc9792aa5b7091de112dba19c251c4dfe1f238586599ac7486b89aae1e9308cbae42262db1572f12627c93759862332f5584faadb67d22e1272f5591653442b948b6da36262341133f9aa3a07f31917277991e51b6c55943156f923db7137d88b2cc2a6567da8c21552db1b6e914612b96cc5b6909d317146598b34588b182a37d8c307f31926a96dc4dfe22e8b3ec1d255929f206749aacfb468fb6ed961ea10468dd0a346a24136dd4081b6e64499d1a470c66f6daa4c18b822455c651d9ab6df67780dd9aa84c17088d11798aa4a511d3a8a370a56c135956c33ee1e28c1826351bec4bd522245092ea95184ba6dd2c302b5029ba6852d0249825d469ed45124fd3552db11d2a5257d8305472b619c30f06b2564da8d860dae90236a33133946a929411b5122c6f98a25b7177fbd445d862344ac8cc3558a1a544ba8d2108d20c974db0dfe056a35f2a324a146e17fcac5681cb2f46a8439512ad7caae2608d5588ccf552156912a55af90f546a5a56824e8ca255af56ea47170e95a89b5486324cad09395d7d12046aa6bf257c88d1367aab440ad5ba23438838a25d22356a568a37a98cc304695a63389d52eff6d804fab5b7517ac9c3a6462432744d3e44c1eb27af94c93a4db6750db928285ea27d16db2564e7489f89aac11a55bd5d223c4655a46956f56d856a334589c5dd6113a3a7c1ea9b4a88b8986e89146ab4a951bfc24aff1bd5a2327a9b4dd123af88b9f87cc95fead31856a8c37456be6be1528f1fe7e3e5fe634693e48c2351224b435a9425498c2a5fea33ab6c22433b6d139f93e87aadf711 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x200000001000c02000800000000000000000000, 0x108401084281fc210000000000000000000000) :=
  checkBlock 10 8 17 0x2242266aff0b389889bfdb69d13f112ff89888c4c368a898d1245e46ff74898bfdb6a906b2ad0a25635bf5de8882850efd3a411d2dcfd52ff8d9cc598ab88860bbcb30c197aa5ea12b549de1ff2b7ca86262dc30622e522e7784665ec108997cfce545e36a93e488877bd4f92dd3a077a24b74b1664662216deb1b549cd0f0f1f21f244ab6222950a2267108da7e268936c4d889b8566265b66907ca647e8f938626718c82cc9f2d9b7134483f64281264db225ba850ef43a427f88bbfd0946db6f54e8465b71722f1311b899b611b44a349b74bfc4686dc25131667cc64e2690709bcb736e260f37ec848dc4c8712d849f2db8c859c65232244683ab94992353d96bfdd2850ff5680b73f43c4c225177fba6364d80b68931c4c1128d74c5db711013b09234fd6dc5c36e2eff43cce166870838b932e91fedb8dbd5521df0f3cc45cd24f896c763688865464d71321e8b9ea4442dc4d173ce3645d3687609fc3a5522225089f9d5ea1b436bd5114daa42a5262a418dd26e93a2a65aa109faa4a54e69a4ebd63a3a437532549d32d224258b61fa81319124ca840dea9a68e24e94a1034f29f2b0c6b34cbd6361d23a512a988b6dfe87a5c306220fd87a643f53a8d7a89d50856c4c11731cb5e64444bbf5fe0e69d26b1187cac8b91145dfe9b7c8234d67f10a50bcc2787ebd5198d88cd2e2e7c8183357ac5cf913d7c8fd60c46570f0671ce360fe974d84bc8425d023d51144a6cc60d74b0b69b8b86092f4f1ea3e5426092e7304b8c73d21f133d49625d3679a2656ff54895be52f044b06230f074c5d12132893a50a08946cad261d31788bfdca1d489a242c87ea272d54a348b8f5879fe7303d5833587a268708d749ba87860bf6320814e9830f3fdea6b049ce7177e92d1431345df222633a434b7f8142c13766af587cac9683d5826ec65fa132851524c912f5123338ff177fa6dde4bc3d51a3d65e47c24fd04b5f3197ebbc1fe2e8d8f90f54b9f2a92748ba86ca0a174932dd25e9e284469424ba047f266722364ec5c49c24f9042aa51b275eb1d0dd25cc71144bfdb6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x200000001000c01000800000000000000000000, 0x108401084281fe210000000000000000000000) :=
  checkBlock 10 8 18 0xf3077c8df71947448dd63e5f7111261f3115b9cf0f09f8484da4d110215c32d1f6b24e870a1438a4dca215df19375f67acbc3f87f5b887be52628446cb69f24d66027543171d4e6b70b78ba227ca7c1d5f254966937581529339e561c2933bcff3ec941d6fd8888b1072f498ef13d32be56e43dcf1935c4c142ff44c0faa13d45bcf43fcc7138d9fc1b4428ef1fcfa7ea84e730a2d663f48b9fcf916a13f2b45cf9508fd1fdce8b798f30e79f8fd59895d1cf31119fb9d3e77c6c23e320b6832cc286327a9fdfb170b78ba221428ca5b3f16f113bc9691152543177e845e331109d5b93ea124df31375a1c3e414b1132adc7288907f7aa6636132ff27cb78483d502ff0fe9f2de229b1424bcb71ca7c9ea9599e1e1c2ff4bcb70ff95b74a145a4df6097ac87fa2e360be45a16132b3e498a563753717798429bc1fb17509ce45c45dfae77aa6445d1e3f9e677a1c4e89ac6cfe45c9aa2e993e5fa44c7cc5cf577a7c798e73cd0e09e96cff11214e75ba2c7a85bcf6221ea9f4c90e1cc7ed2e2e27de69b09ebf4b73a8f313e9b2a4b7152dd848e72de269375849c3c3396e6b1437f84c90e49d0e1f2b045c5e1e16ea121e0f5359fc8b7fa1c50a66b20875bc3e7b1b2121ea8788843cdce70ef5bd2e2eeb0ff969fa384fd0e1aba227398440a76561f2889c273ade7a0a0cb4fd989949344c4d669504be1ef53283f5254ba5459b7409b8dcc5523f51144a2e224a94bbd5fe7984ebbc7f88cc4ddeb33cc225ca7987a9fd2f8b84e9d5170ea8bbf5df1b07545c1b49d25c4cf3449177a8ff23c879138c9faef3ea2dce3bc43e363f48cbe5e64744bc6cfb1fc1d5132d7fa8443e3643c45caf1b7f9f6f52321ff13465de798495fee51238c91935bbe36e74c83f6223fdeb0f10f778a1077a84b687bfe561195a9f4194c24ea851713119729de041a05ea88c3e2e2a444d42257357ac3dfe12f40bd41b4fe4d61ea93fc9a9522a5fee51174bdfa24a8ccd5178784c5ea44dbdfeef73c6c1f254bf454bfd421fdcef34383aaa43aa543bcb3419a44d5174488bc4cfb4a9bb11041834c6d0f45bbcb34486b1128b4ab9c0755492a6310f43912ef0ea18ca94392a5b8d8e5112ef7da856e070bfdca8907fb8656448ea950750737ebfe5621d16a1025d532b7fbcc548750732252a18ceaa97f9e61b43fdc28c9f5f22a4890b73a8faa172bed26a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x200000001000c00000800000000000000000000, 0x108401084281ff210000000000000000000000) :=
  checkBlock 10 9 19 0x3ed02ad21243d097d9d21f69f6d87c98489055a35f222eef226db255faa14248484f64a89be51736e223bd2673ab5d6910dd031bf512ef3946e91718d665b8d84665a72be40c3197c83a98d12ef7d87d9f2ef1277da2e7f6da8c0eb4dc25d27d87f9f67c96448d2a56c24e9488ab1135588b4da540da4dbacff84a26e93751916622dbae1156518ab45931147191d7177c87490eeb22ca37786f2ad66893483aa2f19117909f284875c5c8b9b7094d8fd8cb744d9561469b4a8fb6eb840e637acd560e17d9a46f096b30f937aad2a1deb322c45aadb651a250a21c27b137ea0443d173be36044bbccee121df645db6a303e5b66f758e687aac3e6267f8255faeb46c224dedb8b9c24643f4e68943c8d55acd423acdb0a38cc6c6dc4c28ddefd1121cd5648d670f11222d66ff73a7423a71408399060d28b1cd46ef23244c34c65fa84b6d12051c650244bbd211165188cbf50944b6dba3ac29626464dd3a62e7da2c375f615b1375a7ce51ba7488b24e13f319573d89a2e8922e1499bc5d12dd7e8205472f7db6e2221c21e205f689778fb72a8c1198ba049f89bac27f133edfa3bc49cfefb51b6d421d206389a2d12ef39472aaceb07f4481fe46e923689a2612db73ad40957ecb509988ff0eaef24488be5161431d45c45d2aff1174aa3323117022dce41cc4ea43bbc9689046bbdfe879fa3fcc6dd8d873c3c7f91187870cf51924e266b27e20ce7779128784ab85268b11187895225fe43d130dd35942106a122546ffa6818e1e7f2326b22d0e4862f1b59850be43a9c26b21c7787cbbcce93049bbd2a2333d0878ccb51327a4491a2448756c45f218ce121e8ea36956ea2c0d6e121e5e87881224871fee5065369096ebe4c611af937516112e11d48711216dc243a4ddea37d93d22e1424789cfc50a74444e78d93a13b191119fc4e2e43bf48992544e2273c24448349fc45c9e472be8b96c89bee220899d49f1b73a2c21dfa2bf137c95f889ce27439cfc890f9446a67f3be2eb309f08b7dbbd093a81ce26a143a4dd648c11222d1b3d2b62227543131ba011e8d74d84a73196a224bc2ce3285113118991912546c45d65348cc6c45a5f1373c244e87f2626ea8c21dd66b044a1dd6b38d822692dd1161128b75859a15bb198b80eb3d8890b1923a2cd0a890de1de6f75a8626fd06321cd625f1110e18c8921e22f94c4dd4589694243c641d65f1151bedb6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x8001000c20000800000000000000000000, 0x2108401084281c4210000000000000000000000) :=
  checkBlock 10 8 19 0x994d42256a630e963897112b559c444ad2e63be41ba55548f97291d125a1a54f9075aa63b139f83ad5272a4c395d27ca420c6694ad0c909437ca0b13458112ab8ea7444df22547cc4cc6a959adc4ea7e27431a8dca0814e9cb1359824d12e582890d0c59a7f130548a17ea04c951a0b2b7cb0c1d297374aa2a422d4654be48ca0ae55686303a512b53192ee509f9cae9a1837a2626c75580c67511d899ce7e236736e895224ad7caa4e55b84ecd451a253f25c4652e152a341512e561cbc1fcb7af8ab2dd922bd322bc5195e8d9593f051a055a8d18c20a814684aa0a51a343e92b3531abcb77c92b0feb70a395a7e06740912ad3d69ac30204a26f338b73f88d5794616e7f0ad3395e51a048ea269a630934a9d20974aa267ac9437c46560af31cc5f27511b08d9acc6af37835946f561a655226a552bc1127b4e8a918cce13a813242a626c3414633f80d69946aacc34b9050f950c4d5e51d7c4684a98c2551a9957857a35353a56a44c204ce63264285021026b4cabd1b549bc4688918cce8d8909ec2427aaa489289fd3ab7598a30e92be43270f907ca855f052084cabd2a749468d113b187533859a555e0ce953a43aa8d26a963c8c0c94aadd1907b4598c99908122dd31a35192560cf2b31b0df21324ad358d98c828216265b449d25088d4ca741ecfe51840a2446ba446a8cc609d44bf48b82ad5662b447a26810e6599bc89a461fc6b1cd66b712b89a7ec30dd0e651916ad0deb34087cab4b34688b1171348c2262674acd6e06751cacf94fd874d0fe1fd224a916468b716a329fd1222c2251a2356a59a8c2256e959a8731d24a99cb304acad12919671b3792b08198be444ad4234aa8dacc458329fd2a74addba631122ddd2428214be1fb3144a8e560a36199c8b7c9d48d8c65983755a734a9d21eac33754699548a31462048946ab4235d2b511219c7328d02146811ad1aa90b5468e928c48d2b3f4ce9f9d289146f9549d41d28146c145488d0bea9749469963bfc2dd6a2b4b74a806374cfc8b44d12485131d5d6b74ac90845cd546485d2b554850bf464a341cd2a0739fba5132aaa41527e9cd1246817d1a512ad2eb528c2a502468f616afd82a2c475121cd522360a1ac7b4c844cd44d512b755a756611d59a84ad08cace3a56a0a8911d8ca649784caccb78eaa5cae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x20001000c20000800000000000000000000, 0x2108481084281c4210000000000000000000000) :=
  checkBlock 10 9 19 0x1b67b2cc4467efd0ff5195e9923418efb9fa424fdd67e88da42ff598205d608131b6d8e7e9873f485f2a90234d2815a92731ca30a35995e654c85ac1440818c82f957a35927d0e561839aaca3638f96492202051a7f5bb6c8b0fee508b2d96e1fd1a55acd3a23645bfcf91fe235f2b70ff8e8db7e851b0cf91f22fb1d1a630fd6d846dfea361846954674b453662fd639d4459275b9860ce8d5186f1f2650ce2aa358ee15487f4fc22e7eff088a5e8e98cb72190a3ccfd4164e127829fd2f04099cde73bfe36db1111e6fda48ff0fe1fefd45b6c0ff6dd35fa8ebcd02c7031d028d8ca3a1119f8a0cc4eaff7eaa497849db67f82b956a890ff708ab5b84596eb32ad12070bfd66c71279187998df2af4c80dedb46be406f49a24af3a932c70fe378e14987ca1532b3037a2636112f92cd16090be4a35f75add5208b599f2a928d92951023ccab3845a93a699c88d11ae154873bfc2d5162058e6918e57a64e52a4a631cb527415e756d98ea913f16ac77fc8497b96322dc82abca3057d1ec613255b6e7e4fdfec79186da74e506943810cd27f3fdb68b00fe819391b0514d79a0afd6d9caaf3d808561a8dfe1feb730e7ea90f34164e08e9ee7e9398cf345b6c6d92782b942153e3ee7e1e67fbf56a728a6bfcfd13f8ea5a889d428dfee154b1d1216e9527c7eaa41faaf799264fb1dd610231d120c7409873f46ceb88bf42751b49c8d9d693a24fe1b68d07b6dc9c46a655e4fc144385a9be3651837cb5232473f22d8eff59819d6eeb3948b0e1728ce3fd663fc235c2204989d5b73f54b1c09f8c659d16be8d042a3499a2a7f199188c890cacc77ed1de62633f1bc913cc850ea0a67546aa44693206346b1e7e90c643e890bccd24acea4c5219f8a6c6511485059bbf5b6af7ca840a395a74b511b3fa4ee51b6639ca990af95b260a24c3acca9f1560c68906344aa48b4f9e6c705ac467e1169f63b6c22e32e57d8b52a4225528cb6c3781526f6dad47f44c6c1c2894a8891131b54a8c4fe46232670a96dad436ca331a3512c77f8205c2a322ceb2bc3fe62489c3210b73f8952248136c7513e3abad52728a957848b6c7f9b6a92ad1963cfdf2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x1000c20000800000000000000000000, 0x2108681084281c4210000000000000000000000) :=
  checkBlock 9 9 18 0x15212edb3960a0db5ad0ca37ec6c2d63616ae73d47c85bcfd522bc1bd5ef931ceb2388827e571b15e15ea17c93e2b457a84e963c8e0aeb0a4d343f8535428157ad5b6908275d2db04fa7463abe4f2b03fa3db6958b30509fcaf59a358e0f946b1c9f4add693c8e0af302ad6a4695a11ab5264ab2b58f3f14627c5a840ad4ad639533f044d356a56bcd1d6d9cb2746c4b844a46ad1524bb0cb608943b944fd12116f34bb6d6a186e510adb3e4ad51cbe320b56daa46d9569713f54c6ca3236153239fbac5185480893f98d6b3f27db651d7e4655b1e22fb0b39086e912ad2cd52286db2cd6a3ec908635ab6e320895696695122db0b3439436dad6221522a6571d019d36db4ae6edd25612b33c755323518a30fb518a35694274aa49f03fd0d6a51986db06b4f87505698cd630dd27f046ad66aa354c8c30d3e3f418d86e907ed35023aa8d5211973a8c262e73194b0469fe62e751ad41fe9637b0db6891461474d0fb31ad43f4d6b70fe99548a30c6518630fea343ad41027fa58dec36db747e8b6378635a8db0b691c144492318c2d8dedba6aa48288d112469bdb62850eb53f9160dd3fc8d46b38d8375d26324c6f03e553433a93f1be328eb6cf3024e8659cfe3a11295049aa5c2b30893ab76232b089126a93a4ce0fe99142e99f8670855488d5aba4ad8c8b582c8d8eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x1000c10000800000000000000000000, 0x2108401084281e4210000000000000000000000) :=
  checkBlock 10 9 18 0x36d474b256c7026566979fb9c3bdce36c132b36d830552a3739867dcd5ea21c2cde6692d2112db12a46acd460254c6973facdde7ebd412e8d08ea5cc6143749fca9519fab56db9dff1b056b1cb39189b2ddea049a5e56db09d968db7a95a0ad61be460bd493938245ea0c67b2d48156b6c935780f6ab4a95b2d2bd8f23778638db57d2c15656cb4af7cc9c1d2af6d81253a4c68157b6e4e4d9fb1b79c141fac73a861bbd3a18eef304b70a35983aaa4ef63bfd2a3bcc75682a5f6c10ea1f49560a2c49df23e4549f32b47a8c116917c87c982fd4492ac749859a8dce093bcc3cd0293b6d1af920a091a34b2f96d9ceef05aa05b60867b77891840a8d1b273bca908b4088177893cc51a3e93a0c793cc52154b6df2ad3f55f13097559825491a569860b333aa42ad12c718e2b60a7ca2e261832f7d85198254b0c4fd521532b3e583131f217d522a4f960beeae0c751c8d5e146ff27e3f58282b0c099609ad5204caa69667028e6a993dabc3e840a4c7d4ab056655c8c558b726a3050ec33f55277877a6a54c742ad2a46c8c37bfd671b18225f354fc95b05520a97fb0cab63bedea1ea2469590c6c305124682bcf6ef2a5322a457916ef898af0c14ad0c9914c22d6a1ad5e7b95acdcf0f07b106db7f83dbfcb707e9ed6adb2ae2612ac115a44d12b57d825eab91856a4c15f9296ce7a2a43236dbbc61859ba49511a61a24f52b41d5062a5869b6dbfd2e15af90ad7c98295bece7518468499d43ebe47b04798cea1225a9f426cea3dab67f236dbbc165de2467cb6d5a7ec4d5e3042b60b23095cfdb659bfc3e47cb6e864adde7e815af94492aef55c4c1f28d9281fe7edb91a260f72b3e4c10db9f95b233a895cfc0f69577c8d56fb6380f6ef3e4c67385abbd575b0ad6396a11a950af468c17e9f43f51246bd5660a997cfcc13f5872b0a9152954be7e0ad54cbdf21deb730d82fb8782adfa910fa1f50e828eac10ab8983f656ff0faab59916122fd1f43e9bd356dad42cd4655843d0eb35487d609229502c984faad11a3e846acc7fb6e869a8599569712355966b577ba43052a5481f582892a4959a91a182952a48d0fe48b6c9b122ab7784891b2b1466d9d42cd8254a1cab7ebd63711 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x1000c08000800000000000000000000, 0x2108401084281f4210000000000000000000000) :=
  checkBlock 10 11 22 0x1467561aa40c33acad52db3eca58579ecf96d8c1285862ac2bc96a85f244850a256adb3065e28c50a5a27e9313fa1a869a0856e9f32d4c84bad5e6db7f9de758a303bd474d61956286c328db6f90609ad0a5089892e7ca852d6dbcc1e6b56d8c3051d7e4e0c68f264ab9fb6cff50c8df719030527277582bdb727799fe1325084c9ed673f06dd3e964bc24b4f59d2d1a166f993bcc142c12b4fe15ea12b51a2b4c14dbac4c81ed66994a896a65d256bbe4705056aadb626cad2360a0c182956c31463a4ad82c8dde051aa5c25aacc1033f54844b756a568a90e954d0cfd3a89328e5682b6dfe0dd304d6c31639fabedb01127f5acfcad6dc8c152db419461521533f7f9467336e56060a7c4d847d8cc6db9f8ef51d7e46750f595aadf71103da36221424cc15fe20b2b0ef4c831a8d5e889ec25505509d277856a44893a622ab91823556a14441fefd518c182860c16221faa125ea9225eb2b61877a542ae221277ca8546c312a2a4459ca6351932ff7dc3c3cc3f55e88ad5024684fd1e7cb6d520a37da14932bd320db49be4465f2af03ade6465b68157ad42055e0d68349b04fa12d3950aab0fd42b6c9684bd1b3f122936d81865b33a8ceb23a889fadb3a87caccc370aa436cff8884fdfb1122ce5559e6b5054c8d0a1fa5b49897a4cc388b05120fd39a242365a21e8555accaf09344859a4dc225ab33ecdb4caa4eb07eabde61d67541526c14a8a90465f73f448ab415d60ce917cc443ade64140fa48a64de0de9198c5b46be5b6af56855cfc264c32fbfc485e62bdb62cdfe25669265250fe1b6e54bc45abe0a2ae4a61be50f08f96898a46637cbee4e30440b0c15ef3408db30d320de8955a14b58c82428f40b6cc32d42990f3fd26183233fcf90ff9fb6d8675548ff186599132b1268b2adc24d15654df61d72336d5e0c17da7e632ace188c741e6394657cc942cd3255c8b2bdf3059383e5f657982f310a215f2ab09f48df67593c1fefb3182bd028b79932a3057be65e16a57d8c8b79b6e3213f7facc89156f9709f41c2a97f895828af13f7db0c61b6cab91855bec5599c8b04651e636dabdf22329f0f341abca975888888955b619cea30dc2a92ad1206f429547f0eb3f9532d28c3fde6256ff51a2c3ade6af59a343060a3ac22caf3ebe5b64ac36d1660c9caf7984accea34fc45a7edb7f849e72eb264c11822428357bcc98bfc3fd4608357bcc9f759862a446abdb6f9a3853692ab22c22d5654b6c20c0b68d1d4c6af6d8339165b55be420b2b4993e61b065e1f28d1827c9d4eb18275c14215f275a4259aac4fd66e188bf54313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x1000c02000800000000000000000000, 0x2108401084281fc210000000000000000000000) :=
  checkBlock 10 9 17 0x1210a97c982fb060c8ddf051b62b60a7982cd129d394a98987cbcc2255260bec91c1415260be5238c8f90a0be60adb44c4d0a7f08910589acc7e89103ad25bafd225fedb4e82265f1311220db648e42489faff548305e69f394a91fa0b6a974bfce61b6598e50b389a248136d0a089265b6ff7aa743cd055990572b04223137d92d09f3a932e909d59912db7faa4ff1b0f956855cd43edf2dd16e8908795891c4c7e91a7c96f0559a841ae461ac48cd69941566f54e89ac8c26a82a26a71b113414f72b00fe9940c8dea889f6ef03f60b2b50be40439327d8c9135742b95820e5abc749294214d5b9adeb2324644822526ad25ef512321e42a139cac4c8b35095a2244fdfe97a86264443faccc1060cd4e5224b72f43c6c4e888ab5f23d5822242da4c275f260912a189872839a265f3109d5095a88be50efb54c3c0dd8da466f2ae1e112e50fd9587fc6de6132ab1ea50c6e1eb38285481eb3f3aaa450ace36ff74896bf422552514fd50cfc3f5531147450890d4cfb8ca0a20aa18887aa24909fa29efd7aa64910e996832da4102651d4befd7a912a90c654919908a94883d90b190817aa64a97ea8636ff6da5c4455a6083ac9c9a9fa21d821fe7d7dc3d42444509828f3fc1fefd508634adf688c3d021f27f0ad7c92b0f54c90e262fd95c6d2797bec358899581eb2b448b7310338fe4da9c8c3a91a22656978d9f2ff03aa851112ef511a899583d6632b3e5f60f595844bd5ff3111a9748e360ea44cacf960c3d522448912e3a489549224ea144ae267f8fb4ae1e9372882d2c1328135c3c0897faa444a1696059339941026749a5aad222c1274f713085448677a91109348be55a23a8921ef54455211311054c8e1e82bd5821327b4b4a92741eaa913a7b26cce894687aa230f3fdbb2b12f8ca467f816d13130e54c9021326554c650a8784b4b7449f31312f338992a6332743d26112dd3050f88bedde24e08d4e8f54cd2e47054440ce968931f32d778ff278cbed1b04e952f58e92d19e3207aa64fe3dd2c3f65a12263508fe468969d47f4d552978dbfdb6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x1000c01000800000000000000000000, 0x2108401084281fe210000000000000000000000) :=
  checkBlock 10 9 19 0xa911972add230a6995fa23292c3dcae713922c6e9d4874495203d49b11a9adc496468896a1eb25444fa4653ae78783a82d93d6e4bcbc225499aa220ea106755b964a68ea418a94393c972665ee77ebbc54a2282840c15114d443aa5fa4fc1469d7a87c9124c9347aa752a16f4b1ea1ea9d5195e7b70c1519146e704ca8c42adc146994a9f27b7785baa439cd651a6416e7b9fc16961f27d146a995c3e460b748deb111258e877844946f55bd349991c3e36b3050d0f358d80e6e79582ce7e77adc3f67ee743c6c548b70ef7c9ed2a4f94615244946ef07b4a93e49946f93ac8e223bc4a83e4a295779ec28d52930b38e9277c9354941673f43c7443be6a60eaef28cf991adc043d0e6b19598499d44ea1ca354b9e1e24689091a6d2744a54284954ae7216f1b43c7ecad12b312a43c3d5032344bbc07b2049a2dd264ea5646f982bac13150cd5662629f166af9587d13615ea393be6320955793e06f75a553612aaf7ecae0af30993cd0a204a98882650b1907b77c44fa21ea908588a1eef6e82161e24e228ea46a97a8f303f65672a4e5e7cc3c4be8603e9ec1f27b399d6beeb918e10a975a1f2b3e52643c1f32f87a4d239b81d5fa70a2427e4d49aa5eb114a8758a987a4cf304e8faa1938e113b279789388888cbe1ef901f6332f49850c656ee50eb8891b112226464a92f8dc450f5bbbd46fb16e054addf6ef39488be49a153110a988bbcf97e891b9d1124c87888c8ce77792f126fb729e609957a232307f42bcc2bd06937cc64fa08896dfaeb0fd3a87ea7df6222fd95aa43f56e20ab73ccfe222429fd3e39e1eb320a1c2fb0e17dadcfd968b70459d5f71b01c2fbab9356e43a8c05b3a9ee46247053f56eeb8884c52d51c15ceef0937d849bee3a0e173926a382b95121de992a41053e5d6ef43ce121ee73d82234777bad3e1311f6565910a2bceb3aaa451b85265b0a34c9525b854904798395ce42a260a54cc473b849a1c3112bdfa654a8f30934c844bad3efd2468880ea9f97a46637d888bf656a9091c3c3f6ba2652b059f9e61e7273f656b3045bee5e1530f7387da7ce7a388ccbc112fb97c3d0549b947596615295498635b9e6166b71fe0a2dc3ad0f1920a694e81652a8cd1449d2f399a5fa4443196645c6424e5e51de6fd3ebe54313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x1000c00000800000000000000000000, 0x2108401084281ff210000000000000000000000) :=
  checkBlock 10 10 18 0x41404696deb4b18e1e7faa47f89fbd4e787a7409facd429d87aac39d020d2739ed1210f44c154221e950ff9fa1e43a2d5227e07c9cc7b50accef1dee787a740694abf50a73843c9e895aa2d5604999ccaa92743e4c648c142f94ec3cff5981026173a25de7b01a566a93292743c1ff2da5bbd128b51c4c127134591122627445c4e4e0c711275190c6276272797be4ff232e51f22263213af912f33a5a4ea26266ea46ef5183398c8b043a8c837a84a98d26dd06ea2d538ebbc50b94419462b422d52872ad261469d3954208954cbe22f987bec918598894e96a8509d7c837a760aa1898fb06904d44ad6222a41a56a4ea250a1127ca164e73c4d160f69d12d0c6a19392f88bece751b6c098a8e32dd20ae71baf54e852546dd1196e95b1139d6a44cff07aa752a12aab779b72348826c23b1339aac1a5ce43a8dde1cefd1fb136d837c147784abd61eab59a740b2ab22e2609892cb27523b1109b39916e75188510589916518a4a46223bdcefd6dad512089a549e1a5b67d81eb2387aacff0737fa1f0536d669d1ca226fd6dad43fcea07d9fe633fa1e7b72821c7ba9c3c20a8d41a1e91bfd661053d9fdb6a350831a246e90e8348c7f9f6254285213bcf57fd36460e745c3d110e7989eaff10efb11a06527a2c7319cea43bbd1207a9ac671cd02ff43c22542102657a98c3bd0a4091a876ea8c918e71113182048248d34874192f25eef51a25fa6eb6c36d120827a9127f4a86ebfcfd21e7fa844761e0c6437f9b6f5a680e6a114f42bd48987c747aa1f1110687bfd0eb354c6c255f2082cb6268d9fc7cc3d66105918e78d9fdb62731104fc4dfa46be411f2344d56db07f1ce2221ef922690a46ef49ab52206937a54149829bdd27ebd410589a54b28cb9c46e0a20ae97a9f2911193e61e2628539e2621ef54382ce36fd039bbd0a73c4c4a8b37aa467c9cf0f5582ace73f11d8984aa1646ef059c6c46d03237a91373b6cf982a240d2730693fa8c87a55f243c55be411313a490f7490f7cc15660b32adf3130e93f91b24f2344cdf056da853a48c1ba818ea0a11b45a44236fd4495a10a7515387a1dba8188bbc3bd4644c46cf6a1088bbe468d89f9ec8b89a2488ba60adb5a80e69d7cc4c2333573a470f073908569553f91c441cf1b7e89123290b9cf987d34127237d88b0efaba4224a73225eb530a324d42778930a38dbbd21275eb23091c7642e7879fa24c24dd235c8cdb44c4861e7da2c484e61df2351c6e2275026eb36dbf4fb8d921073508de45be51d898a1243114744467e931462cd42399267a91622df21545aa2e235387a1d52eb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x40001000c20020040000000000000000000, 0x1084281c4210800000000000000000000) :=
  checkBlock 10 9 18 0x2664bc8c8986b1fcf648cff468c32466dc253e5ba2442526468ad61aa41fe7f34844c8ce70feff898e774946a11860f26eb0c8b5b8892a41ad171916ae97383d93e5ba247d375fa0f27b25c45adc1f5d69f838b50fa5ac6ca913f89a428b0fd3c88946a8dfe11ab511a25c7f1ecd207f34c9434ad4c38c8b574a8425c7f5a83fad4f66d87d4f96e0b7899b70f61a2409341846a24ff0f61aa47f3b12572849513918fd2644d86074a24f62a5263f6d86b1d23a6469aa348c83e9e64a9373845ba519263252333508b74a46929b6dd5b8465cf138392128c2d5b73109f51c644f8a3152db87a36dd7e85b9b6890a956c9436e26dd84ca43fc48cfe7d4f8f621eef2dd8639cb706d8f327899cf0911a26ad5d21273f87f4bcf4779ca0efae9cadb3fe1e7b1315aa7a8d06d9fe820e96dc9e12758939de7f61a7c2b4f2b7448ef3f4879de53cef739fe8b12187894c864eb52dc7f9de2523ca4e1ec350c141266d9e53e4d45d13edb2d84fc264653c1fea12e8ff899d33f4589296b1f06d9267d424f220ac3425129f20e3f51a24b2136d260933e9e5093a53f3f4b8b52127916a2d4fe7ea845aa341fc3ec84fd3ca7d5e11f4b9172b093c948b90a56930929e5269aa7dd6f323e2f9de11f6d9cc9dc1cef8d8464ba8324c1acee0a99ea85253a4cf230a92247edb08c9fa6799844954713bcfa2256ae7252395260d250c8ce792ade1e424b515a3ea4a34a12619e421e553bcfd3584c4da72c9c9ec3e0a395d210979a7c2b56a11ab5989d30f0d2ef6da24425d26e91261aa52eab079b0cf207f45c4d5213f2b3bc349473511b3f9460fa9f2ae0ee5186a944882a4cff20ac30e58391679872c15867fa266211372ccc3962709061a13134f67e778a39a845c1dca890ff45a86322a49fc2430cf254bcc44e3651bfdbae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x40001000c20001040000000000000000000, 0x1084281c4230800000000000000000000) :=
  checkBlock 9 8 15 0x11315adb2ac25d423ad1398cbc126a134c8c2349334849addbb071fe039cab0728993131fef34f84a61e9706dc3d2e7549839c9f3348490bfceb0ea374c98991a1ba771c5270f0389441ace26dca4e16e9a4252dd224ad28992469cd6e8b0ab23eb7398ab4b84fa0c8f57841855a4c8f939cc4ad5a973681165b898ad3a4dd36d5e9f24c749b61cedb89adcfe12e1cb2f49913226e73cd3ead27e26b4b2ae0e1b6e9116ad73ade660569dd3e49cacb775c240e50973ab6e1e3f9de930f20ff29729de6d8ef1e649666db459d69f568374d329044cd676559233ccf51301e48d299fc8b4491e0ef43e528b56b6d6efb10f3585ba7c8b8983ee529f2ddb616f0913384cbc2dd3e45c4e320f29f234398f2ab256e19e822c7399c1c25d2645c3c2ad0b211171303f4ea79a5cd225707709e5420a23fa2c05f3acfcf21d516b70752d84b0b784a246b3c8db20e75325169f087a84db3aa4d5ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x40001000c20000040000000000000000000, 0x1084281c4231800000000000000000000) :=
  checkBlock 10 8 20 0x142930309ee4e4db251902fbf4ff50992082c9d4269464c93a4f603fe333d28c7f349d2a115ac943ad40c2c956883a1e696e9d2b7091036a1d2e896187d57864864cf48d449ad6e0829b512c3192a3071449238c992ad0f3929fa226713844d4e2f384abe5612557965191233e8dd619e4c93a43260a0c23cb256e8cab6429f06b8782465f449ac8751874a4a7d5781b546e7026d466950851bfd1274a1c0be6921d4213d465466913d91c148744b0c5783bc149174a321f687cd50523274c8d12ab5a899b84878792adf639821cd2775a821f33739451622d86891d624c94b9c494b536c8e1ee92856e0c32cca4484f294c8c1571d4f5128c91994bec439f608739adc9f8d83c9d49309b3c94244a1d46ff11214b3ae467fd24fa11d55a256a4a410ea33ea1e7907f918598ea25870556bbc7d81ce565f091c3cbeef25c424fb51a7d1243d0908374891c9542ab0fa425d29f5792f2acc324b090e73d90e912121868727cfe41d36778739ecab3bd221f543590e78c851bbc9f7d83bd3e55d3e0b4707da12794b884a455e4843bcfa7f1f684a253e1464bbbc9b55c8c21f2948a3284a4d5a4bd2108784814e1e739f67f107849237d8ef6181ee4667368ee913cab48788ccbd23928877da8411e6d047cce5e14248bbe472507148a2e1ee95bb9426afd26d120979ddd23ec9448cab9384d8fee9495e709579861ba691570915e2347b4bcac1b5e623ef339e0a9b0919ec55c3dd22ac75087619fc1dcd2fd1fe9b6ea4407f9194689c3cee4db240a37fb9cfdb4821cab48a0a511357d8459f60a69a4861bec4d4d248bf426a6c8d648045c3e7669414fe77b0c1faa325e768d0ff468359146d3f93677a1c28dde0d67387877a8d0e0369c61e779cd2eab98895bcc84a624ac77a4ea373a530544c51891bbd563dc3dd2087becfec306d3f8ff4da1c0e2979fa3eab6ea256a10921efb3b936dd246091c264e77899de01a4feb5489dc7187ba443d16619f655830a451d0fda49a56a3ec8da1d2941494c3c4bd1f89836a52b587aac8d988536270908d2ae6613199a275d1b4915ac3dd24a45a9273fbecfd2529ac3dba895b82de1f290c3ac80d6514baac3692e873e87fb0cfb489e45586d43df606d55917271ece21f682a7c4b9237daac874a5de1deb51defb08b36c3d6e8924a1b5f60f2ff4db255adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x40001000c10000040000000000000000000, 0x1084281e4210800000000000000000000) :=
  checkBlock 9 9 17 0x475f63f656a32ac7e844cef494b51f5b84faac117133badd22f9079bee768f9ce3ec3ecd2fd558a493455c4c2adf6899dc524d23fd3655c7c136ff519fa89b9d6adb07330d6e136830ee09b34ced1f5b93546304c32acb72367dafd2f4151610ab716ec30a33f8fb30ceb9aa0c46c4d3e0fe4d099a8c9a89b0c10f3fa8c9b26a26b52ac1060d2a55aa8cbf3f91a77051bfe2e20c414ff26a8cab5ac7db73103ecf33baacc38ba261867dafd134853e05faacc389d25f2049cc4ea5918430e92896d80c387a4cb28b0bf45892a7c7503ed124d98a4a815198717051beceb1f6c327a1e64b272c90244be4fe39c0fe5b39d161263b6d96484820d25b6790af1ce579444263e3f95eeb8b8fb1ce3ba8c8b2bceb6d9f2814d840a4c3ae0e7fa7c4cd232bdd67d9871708192830d1255426267dbe56e089a7d26fb075257093ec9f4983aa4c89b9d16eb1267d91673893102499bd5edb03e5b66f424fb2687f9f6db2127dbae6e1fe7d87f9f65d13503310eb97c264a9b03f916f384a0e0eb1341c4acea1ccda7cc3d26c354ab415aeb9d9ce136f313626d5e4ecaf5bbac136b5136b72add679a2e2e2dc07f41c5dd7074f852afc22f255f96a7f15e8d02fcfe4d2b62e13e830832ca6cad5ac15b6e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x40001000c02000140000000000000000000, 0x1084281f4210800000000000000000000) :=
  checkBlock 10 7 16 0x87cbcbf98a240ff2fdf74b8d85b97eff51d241f70f439137080679dc650f0f1e69726ca35f95af90499f6ad2acb24ac1f29356bec39aac3ed0e2267b226fb5ba061e24c24ce66726cab266498931d5f64da3c55887aac9b3ecba49a1c7c895bf4ad8b9c215a5b26cfb438fb0f67dc64226673da243ed0e9b5ba0546ef1fe1fefd1e67fa6cd224f07095bf49b34b76520a389bcd0f3fe3209b98a042ae0e690814da0a70a248386ec3d079a97f298b91715a52ce145d470f146ff0b5438e145d462531904ce971751a43497e9311474982cac34a524a4ff8c85d28cff4492929305204ff56c4dde1de7d08cc3cef9a887a1cdeab037c4c872a8ff4d8439f410f33a4a4455a0b270faa377ab4498ab12637c6490bf6268b9febf7ca2c09b9fa2f2f839de7f84299c499be261deff056bbd17132368714707dced0e9744e7e77d5c44cef349c238470879a528798cfd1783892cbd137fcccb61de93049e0e8198a3a17c2acf345e0e7c974d28b12927ef38388b7fa5e420fb959bc46aacb70834d8559f65d2dd0e21c9b526568b810a799faac83a1ce71b01be26852049a05f9999cd220e4d8be6947489b84ba474e1083cf49a6943a2c4d5c27f89fa57314665e1a51d90a5dfa0812da1c43889be4ceab1cc2b489b048933a0e8b09e95d0e1c25d0d28745846a1c386262b50e8b0f98caaeca4f42050e8305bcc67f139dccc3384c656779d4e12e8973c9160ce8b13b9582299d0745cf416e76fb43a4e1ea924a0b67b7797e20af30f37ea0f3f07ebcd36bf1fe45d7e829ce362ac17e2e27f2579974a3947379fe1fe2fbcc9db84bb1313193849ca4f97e877a2409a6f4d9c2695ac141267d8987f9bc818d8ce0ce7d233251298c9fb1383afd1609382d24831fa374de26d7ef311b7992682bfd2e2769722c5b88b2ae261175596e5d5fccc06794906265f8f2069469df59276f982a4e1eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x40001000c02000040000000000000000000, 0x1084281f4210900000000000000000000) :=
  checkBlock 10 9 18 0xf914a12e51b6ce57d852bcd2345df29b0b516ae1458a309b3ca95ca12779be50f59c644583961f135981fd6a5bc4db61b6fb41e9221eab1fca37c82ad164d094c4e1eb322628df616f1387b6c3f846a95134a61e82b96622ac43d1608b89c3cfb55b940a57cc3e26b38ca2426d160fb4da1efd6d89b08f90a2c22d124db6d6e5586da5c8b59b744fa0a2adde385663ec22e7e77c4d521fef912e1ad463fa7c3e5f6799fe4265e1ff3f89aa420d7e7792989ace3248cff3844169270acc3fe0aa3a4670bbc48dde7f9f6f99e85b9fc3e67a89ccc17cb6a3035a2e2682877c14236325267b133facc6d3486dc6c3e5667f0db3687f7ca441f67f8b84fbedf20f93fa7cb322dde890fb4382e9bc20f3d359d5160825d07cbce127d9e41e4a62f9d4fea9568599846da440fead28d3e2fcad6d81048a7f599e43fdde25c7f1dea34fa2477889bbc22d1edb5b891c4c465e6ff599a5bb2d03bd5652b94266977e82fccd469f0ef43df27f8fd79accf2226b360855cac2acb24fcd426c43d56efb4b941a66a4d5b61667f72ced2d0b77d84fadcb37f95620e9b146ef2de0b4903f9bd66558b76d8ab5184f9e41fe26525deb328cfaf913e5587fa1e510ab87cee3aa90a54d96e051bfe928b2adde17e6f4f8ef2931341417682bf59804d99c9a7796cbb2f10622c22e5621f1d779bcba384d713549051de5281be7a5d5494420ab33f855cf5de69055aa61ee172cc446cb616654d361e1e68b3bcab23cf9087aacfa799e89faa52b266e53be5e2cc9393b27af999a2c7f9f239498a94b32de770f13e5b8ff3e44fa0c6f3cd667f898b711379acce55f8ef17e55a2c17cfa3fa7d47194489f09f3bd12ab3041e4db40834a2cdb47834a2c3bcff35891bbcdb51a053645c37a7c3ee92db44adc848977982fdfe3bdfb4909dc65faf340884c5cf360acdba8517e06d3bca327c7e795283e5b6c11e56609f3cafc146614fa940ff13608f2227073bdc2b38c8a336c849b45f072c3e328491343df28707f2c87c9fc45add0ebf0fe3ed137290f7c9136d82c8db291b65190ef9778939b4174b28b378458ff272dd7e910ef4f83edde753f84fc2493c1cef458598db4b0da59878871362f81ce4e6d2c9d4dea95688f07ec4d3ebf3bc26dde4fadc3bd192ca5284ab42528b8992312b3c8796d9165fca61e7facdba93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x40001000c01000040000000000000000000, 0x1084281f6210800000000000000000000) :=
  checkBlock 10 9 18 0xb77c9292527709f2d6770759c4c206121fdf2bf26216a9b34849cce5287839e9b49093a68ea814a61211f2b1f60fb529264d3fa6c755484dccc3b9365f9fca57cb6c11684a6d525a83e5525a8f95bbec0c33b4a6663ce1213f495aace2616af3049bed4af923626aff3e6763e65225de6b35fc6436d661fe8124d4613645df74d348db9488f83fbed4673966db8487f24e24e66b30d23ecdb4da4e0db9ec7dde49a8df21fe1ec7fc6d2373a3ea30775f87d9dc409c20fefb2057e9351be438889c8cf9385261de70c4c708e13ba8c7f913799cebf40ace327d0ef4f889b6c3e9c31f3bc70b9d02059a066aa0b9c99c1c4fbee9236c39dc28b3ed521dea31de70a922525d5188ba0c41bcc79b6d529f1661ddb6084c4d667d87ed25b6775f84a692db3bd6ab702d6774b424f33b82d5de8ba8c3be0a709e68bacc0b33fc6dfe82a1e20d46db8fa042a41e68b36d52519fa9fa08b51495987eced46770de8b9174156a84c7d0259042a2c45d024d166771b73d22e6dbed531d989093ec3ccfb94aa535043a0529385461469f7dbbc077a8d6aff0fae742442656f34085fade5247ce770ace328903fc7fbecd3491319aca5465f843d7efb3cc28e7f2ddf689849bed133ea8c4984ce7a5d10e7d51a2df226c225250ff449f27d22e2ea0a7fa2cf639c1365b39dff1b438fd0697d8f6895ba8dde10e9b5483e8ff43e4a5a8fc5abcc0fb2944a3225335117a4bfcf33483f936697c830cd43fbe51a1f32511b34a527cc5d6ea312e41d13948448df1b5b9e6bf0449f249a2e7b0559a843bc276a94fc4df613eb509722d0608b9fa1d36a97988909345bccfb1295b83bc6489385fe465298984fca4ff225f6ef51879bf44088cbfd09708a979848e1e933cc9f9592977c4c1199a984f64683cc7d9d9c31942502a321e227197f91b8b85ac65e6bf5989f1deff1175993e3fd46146ff49bf422d6e1e6b32dd6a21c999237dadcff22eb3a49a44c4c23a81335bd25fa3fa6c49accd32903ba1d7e0813b8f67d5193e21e7d9544cc1fe2efba49a56e8922e22e44d0a8fccc1d6461671f8b9fd6e237170ee93c7d6a1d446936ff4a5470904596e661cc6b1c4fe7e87da1f3d06f42a256e11b2b4f56624c3ed0a3fd267f04bcecd2fd4daa5b6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x40001002c00800040000000000000000000, 0x1084281f7210800000000000000000000) :=
  checkBlock 9 8 17 0x7c890be5363cc23a946f21c25cda59a6c9f3c857d345abfc5abcce711f5b94a799260933e96c9fbcd5ef903cd66931f29f3e84a56ee50b72ae4e57be61210f94d75211b424d2e57be54a7938c940ab89a4df2037a4d228b2bc24e524a5f68281268b2bcb7491493ec941f64afb43df3273883b9ce8b11f879e424b1f89a1ef95bab47f89b02dcef1ba4c5d130b52be2e7fa4612948752dd0f1ff2510e5bc5c16f2989a2f093cb742ae3e136ab25a8fadc47d6e49d432dd66818b8af2042be2e7f081579269b79841c6c57a36f302ae7f4346ce21ce7320cda39cb559c5e0a22ea524a792cc47e6692a2f2723eb787ba44a498c5c3f662ff8d87eacc0ff573f5f3139382052e2b9c445adc3a54a8996e7f9d82af417caac0735aa049f2ace220a735bc6c11b829e6b34094a082c24b539c4d6e7f0ab21eae5ba670f8f8fd22622e12525fa4be1eab149899137d837c5dbab72950a0fe24e7d5ac14fd0b55bab420cb382ba5ce89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x40001000c00800040000000000000000000, 0x10842a1f7210800000000000000000000) :=
  checkBlock 9 8 17 0x22d179daac525259493b4f807d509c517295584dabe2f070ce1fb331fa9313649abe0ee70a19f9fa22f334f88922ea17288c96e7ea2c3a53e41c84c65ca929cc4d53e225ca837388924b1712546612e516e0895bcc62e0a5449429b72bfd461125b08145adc143292d822cba679d8284e6618baac8288ca7c8b826a2516b79dbfd671b07ca7e327e9fe2848102fa85167f0dd4f9f2fd49850c856e14329464909098c9217ea7c87884a4b2f93a327e8146893bc7c932856ef9024d167d50a12e555851cace72dd1b0a340933738878af8c96c7f22d264f822dfe615bcec2253e057c968e710fe87a8526524f95bca41f3411cf0956839e4e8111ba49f2b744887a4ce72dd4305093237193895a042adcde73093c1507a38a39bd6e8b448224e649ccc9090799811d239c46f2dd0d267ea2d42ab59c4c508ab08750ca5160a1408850fd94912a155a2ce6142b7142ab518215567344c1fa7d226893b889a250aa316e1faa33e95a934f82ae268b1cc3f96ea309e945128ca144a44ee52849c64a8c92956a4c3c889a05128ca85ca09f51cec44d6e21e895582acfb191fd467707f43845cfe814d96e26a912dd561569151a8425ce2252a38980e6a13e94675938970913a88b4fc9c102a12963256c3c103193e942a39d8a343dfe937cbec8d8fb3f873c6c39e36a307383abd360e21368150c94ad142498a17e936a31255283f96d2b03ecfe4a8ca6d02af7c838c646e848677338ca5ca30978c9126e8e70838fa245ab7546fd4f9090b552bf4425027f27c26e361e509498fd11f8c8b57ec6d3e9707f4d8810b58ca24e95289ac6d3ea31253ca120fa79529421367f0c25d0fe14b354ae32b540abd66f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x40001000c00004040000000000000000000, 0x1084281f7a10800000000000000000000) :=
  checkBlock 9 8 15 0x1de4e73898399dc4a64b1377a360ef48c3c284e71b728730e244873a2473a45df1345aac3f81ba6b9eccd174961e20449902204df0f0a1379fc73a1e21e99a25568b8988bc1cff08945a2e1de13058dacc1173310f7ca4d0e24c1e5fee50509e522f99e83fa8424d16ef89bec89847cda890afa1a4659ba62e0813b88b73a2448ba56a09157a666f22c45bbdf207554cb5f60dd45c4cb30878e9414fc48aae4621c770e92a67e7c8ee73899052ad671f05ac7d2591898a041cd53251d2b589abc48dde48cb38f874912b54cc7488f1ae668b0899ebbe2692b9e1edb089c1612458458929860f2f475059084266e7dc8c28666730771e4a12e898b749b42502b38b92345c4762e102a12bd6b0525a153138ea2efb77816a6b89abcb3152e71ce2468f26eef2be2e1de895ac15b60af548875095424cda21c793b9b611e5b45a4415e798992d7dc25f2eb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x40001004c00000040000000000000000000, 0x1084281f7a14800000000000000000000) :=
  checkBlock 8 8 14 0x3ac26673099a84de9b13374a2dd67dc5c1e491a25d68992651a7c116879a821df645a3c988d224d43210892770799a4717758369ccfd212eb22e1d687838eb7da8556a91421463ba848955dd6129519568bc6c22733978a4cce2eeb7e8449351c3238da8dfe4cc448a4bae473d15625a89949ff13262a37dbbc3ac8ba12af08b9695ea9298758e6793b844e1e7d8fd3ed0a551299d894ccdfa49c27733a4a2d0f7d9a51f113428a0c5e3e94c251208198c5c26f338bbf4266a37791efb4db6c4588b119779b7259493b09d9a54298ba4db8b8235423cca42ac5ce17e92522c44d16e145dfe1476dc4c0d32d7493f6da3f173fe12b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x40001100c00000040000000000000000000, 0x10842c1f7a14800000000000000000000) :=
  checkBlock 8 8 14 0x91077b94a9508ef2771708b9cb4b3ba7b2559c3d09016b0573a25de12550aa41ce8b44bbd56112ab09377ccc8cc944ce530741448e7f0959c4c093d7cde8b83a122768b12f45c1e420b39ba853b04d98c140b39bd75499695f0906928666129aecb42666f409334ecff495995f078b88b0b39bc5d1d48c899494dd2d8ba7a15e919dca15ac15deeb113578379ddce0eee75984ee2677aac0ab8ec7d2934877cf52973ccc2272f4a6ba36ad51744850e6247c9b174f44c4e248ad60a47caf0b33b8409c537491361469b8fb9ca492d8b95eeb075a3cee20b3144c4e12db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x40001000c00000040000000000000000000, 0x10852c1f7a14800000000000000000000) :=
  checkBlock 10 10 17 0x1131520b520c4c499e4ee45e0eeb36c45d0f758529fdb60798ba1eeb46c424f2126ab54c4c4251a40b6cee22e39e42eb075d25ce94c4e0eb3109599de292eb2bdf20797c9deeb9783cc1e42097bae46e7055c8dd6f93edb69b0f22127975822dd67dbe4759f6ef395360f975ccd09087b9dd721129879f22a43fa964a84c4d67190a9558879bd665a899c3db63ac82ace0e156a928c1567722ca334be442855c749adb7d87706fa4acc23b69408fb4169210f55c7552db07dc9c854ce9203facdc3418fbe626156fb1f6146fb91899a2c75bed0b491fe3fcf945875c8df72d13621eab26d6a51c7c39946266db2acb314687c4d16105899ac34aac9b11d87a0adb5ab9dde0ab77c4c20a6f2ae26b30a382899c761edb1d621eeb3ed462271f3edde07355887aad1684c4ca359855c4c3f6670f45ca4a7afb11784c7db669082d26260fb77c4c45c966dacdd609aa311b3ad46459f6ef0eba18779a4814754620b5f3ec2063f0f89b6d6a469094a47d9055a8737587351d241751621dd6a927623edb3be262268b3ad661de6d51c7556772263990559935059a2c999ce2635aa55685988a32122268b1d709559f6a9113999161fa6f15709a4a6ab325e27b130599acd2eb99913226a5215f6f90ff8d9130e794acc42bae6612355c7d6a129a4a5b134cc2acd2156772054aa37dbbe32890ab08f93a26eb48e4a2ac43d571321c43ebaa37d851c5c1fab5495471b0ab92c4ca3830a8d238b9174bd235a926eb042bae261198dcb531123290ea42c4d2551bedde24a03b9a4ff4907fa4a25f6a309b44899c1cfb4147e9f6a3a4bac0b6b55194909b3c90e6f11951ad5d62320ce898b8d2a344c877dbbc28c92a1d05039c94a326cd317758877d9c2f94084961e839f2ab12655877ccd0e026ceb23a49a41deab34c642acd2f951bedca246f91126f077d2667171f21d6879dcef7da4c898ef253071d677be64a21f2341c4ce5e494f243bae2e27b0f0ef89badf6ab5483ca4c730f21e526ab0ab89889aacba224558fee13c9bc4ee2609b7f9f26951883c4ca394848e1e9355c940ee7f34a3a70849479408feeb9084dcc60a46c8d91b44936ef43c494ef21887cc4feeb51c5d66a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x800001000c20040040000000000000000000, 0x401084281c4210800000000000000000000) :=
  checkBlock 9 8 16 0x105136ff21c4382b4f69932492ba52ef30876488744adc21dfe375192849ec14375197e8a13fa1c20f213dabde644c91c1483a1d6e811055596e0ab51c3c5bc0ca5a1f059183f5cea3263053a5127584ca8ce92dc91c0c3a53621d46ff23a92844a8d274766273c14da40d050877ea0ae70999187f43a8caf13f43add02ef20a12981c149595f46606e94b850e0a7113d89a055e20f350a14b8a33fa050e41d05082a24a14090f91a5c8283fc2646a3738142e92b61f3f123578fe9fc1c87bbc948a12b49b91a0f035bb9421d5a749361d30904193d0e1fd5e0e27f5bc0cf61c443ab49b04155a50c9c5095ab7899ee6209b3ec944c46da5c140a6a13f85ba847d2b55e41956284ad20d470f03da6dd25081fcfb252b55e284ad26d6f039181fe0a21e067fa6c829314693613526bfd0e073738879a5323f234873fa8c8794b2ace708eccd570f20aef39873c1414e470304a6b6739390513182a067a46c3cfeb74488126494a241a4fe0f6714cabcab08913d91a527f87addbadb0db3f844cfedb48e1e81840d46571ec98b6c73a5d1a48c48cd305558279c440e4605b449a4716d9fd421cf49056c75ce7f9b68921e1fa7b25dce475b67fcec7f8ad40c57821e7b9ea24fedb899fa0fd33c3c77a8c49d42525129773c1413d3f9279ca84dd34840e7b1d415121fb218cbcd0203fd5a8c9c49e7b28c119569bb2336cf639abc83035a24ad7383bcd68955a5d32b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x800001000c20000050000000000000000000, 0x401084281c4250800000000000000000000) :=
  checkBlock 8 7 14 0x6d77952970ab358a93c8a9082a7e07470f681749b61641d29f3faa53507f819358790f95b6dba2533d41443d2e13e7f919d64244d4e2db6e94c1fc3cb753e72c1cfaaf15e40d073fe422ac971caef3e851b9cab1d651a0c7b12387a061cf0f82a5d1215edb28c43e6270cf4388af6d9472b0e19e947196eacc398eb4990e3f81e6326d38415490a0a6d10edd238369acf27f2060fe799183fc1dceeb4f8f3232812a41c4f6db0fa15323758fe9f03c9fd3e598916db742069f3f84f9fc3c9b682bbcf6c9579561de54c8d2124c3965f090f39089f24d521266b5988ccf52172c1c4f892a7ca93fa1e05997e8ef390c0c2871d81891c95de988389f498b84ef909295053d283093bc90a7ae172c152ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x800001000c20000040000000000000000000, 0x401084281c4250810000000000000000000) :=
  checkBlock 10 9 18 0xe91461471d499566d8e50e58c9c29f83a2625c25e3a70a7e06ad05f4f9b60db40c7472c1c4663afd9d88cb9c36e3b0f44c2263afd55872c6448676fd40dc2b3059c1ce60475fb3f5983cacdde9336e1e21e06b70eb57820662ef1b60cf235b953033fd3611aa906dcc61e27af381acdba11aa907b46b6c41c91a0f034090341d522470320a40c3c94b75b6b70559b67f9cc7b4681fe0a519b7493cca940879aa4f2b350821d2303414368b340ce45b85948ca41feef09b91872c8d6e79c0d227909b3a83bca28290375c7444e433140b24728599fc3fa4d6e24db60758e9fc13f418ea0606a95686dab4b307293e83578790f357a850759a342ac790f2b309f57ba67a24464c746da3b2911d4fc0c47566ff4155aef0f2156910d2794a992748949649509329acc59c1d421224096441502c91e55ab730c9436cce12183a54fd3bd2e3941469f36dcb0344d0706db267b21022546ef87821d46894a49f10ec981c74939c24d89ec0c81c3e460e6e5838939c29f394dba0c140e777a04ab2c9423fcdb10577aac1d6a3778d69f3c86da6c7f12181a0aef64c955a1d6811221930544c41ceb909227ebcd027b0fe43c2b4e24dc8cf61c5badb020a9b95c8d2a375b6ab0831e448e4ac9289271b664c965249c419fde628e0a0f393a44eb06b3c851649fe0e37479325fa9f57913082abd033d8db49a841df251fefd1fa51c16925910512e49a8443e42dd38a4a3f855a5c7f20f33709a47782860e713f882a7a4141fa7194cee0e954943bc7f4bab53e09777c3c13e7190a1e77c14fd559e47787ea84f65041df0f414fd9eaad2e3f8758a33c8fe237294b9566b0a3949fe1fc6d82ab53e89599f410792aa52a2469710f55b849b1d651a7c7384acad264bd134faa405252e6d8292b233d946438648e13083c9fd474b0ff44a47054fc0c4a5ce09b44ebb2991854d765e098a053f5582b955a4142b60ae510f95aad2f0e59181fd5aa9899462a5d620e6e9fca30929e6be94a0b2381a7c26cfa4ac9b4a87d3d9d221f4f6eb6d5e07f49a5487c4c254eae90ad9191d7482bd3f2383824d2a3855b4b415cee511d9f81d2913dc950512503ca44f695a58e574a0a7f91c0c0929fe470fa7848dd3034d898c14dd44b6d6e50c3cb6ce71b636e4e9f2a420e798792e75a4c246373f80fe794a9ec9387adc2de4a1f492aa43dadd2a22626256a92dc896daac08ea556f0339e9610394a46ad89b8493a1e5b92d4c52a3ea4a40c95c3c1fe793d9274f9267f1ce4b95640b847281ecf27f81a1eb756c156709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x800001000c10000040000000000000000000, 0x401084281e4210800000000000000000000) :=
  checkBlock 10 9 16 0xdb103498f96dabc44d3e3adb6ab0eb4f8126475fa944986b819f2af6d9fc3d83cbad56608799ec1a4f6b5294c1818f34150240c1fe7f34b047caac29ef99083dc241ecef0375abc0d6a548cc1278c1414b2b56da6c24621f236d9ed5e1d62be267b55a06498eb1298787b07b91c14918eb48626f96dabc1ed5e1227cabe0a1d6b506b3b9b72387aae7a1b640c48c155f2320aab0db8292381ad536ef1fa4cd565f96e2dc488fd3eaadf21fa3f44bc156aab2ddde414879fea327c3addeab2fdb6136a516e77aac1b71d998f975c5c1053fcfec151875bbd56991d621eab3adde4150f23a3fe0aa36dad6628909b8487fcc41ddb67c87b4dc258209340cb26f54883bac22eeb49e0e82bcc93082bcd2e1b70945dd67d087bac9792bbc20f2584849c3c87c1cf907779a5c3b89ebe50a4bbacdea95583d8ad85b6099d37030f92266f87aac338678195617e156777c9151784a8d6e9522640db67589f126f9075498fadb92a3a12a9f206f30ee4f882a7cbf81a4c7c9d640ceb8b892be44950222eeb48ca703848475130327d6aa33f8758991328789a7c359031d6db424ea2053e935484cc4c476069f1050fa9957b6c36ceb92891c147587d7cb6d5e9308bbadf216b054741ee463ea3b2587aadde24e7b184226f93be1eab5b82bceb3e96484aa4414ea37a040f93adb67d2c95209196e0621dd67d4750940c943e5526d87caa4db3783fc8c92bacf923a6f1033e64a40e0b094096a4d24616adb829fe12392d2c1f64b0581bbc45dd60b697092be50784c0c9337a5536ad16e23a09591a26779296aab77894bbc1deaf48cfa5fc942addf1d6d841bac20dd603c9d5569b2dd2b2d8385aa6c5f9371b25c918b54d94a5f91a247175ba8dfe1217988d26e2e4cabc1dc79c9cef26caaad0839bd36498f6b7036cfa9f3b81b7293ba2e7d5796e45c41840bad2ef3246b72948b9e60fa599486dc5d4ab54d80fa3b9fd276d93ea55fc960636c08951ad4ad2be0610620d46b52bdb67f04b9de060af409edb612eab4aa6c44844a8c2d4f69b81956b7091c94b581887a5c98abd5627c98abcab6dbbe0ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x800001000c01020040000000000000000000, 0x401084281f4210800000000000000000000) :=
  checkBlock 10 8 18 0x3cc779357996f1b1121d73507da4cecf9418499327d92c1c958ef3e47c9532991894c8d6e25675cd4ef73c3c949f23e4226530f08994ad6462647ea24b52327eb75e7031f2102f904dc9d26a93787e9e6593e838ca61207096e4b8496ca1041d6e3f499094953e611d60f7175b95216ef570870a2e7f399070f7030f71724c1ecceb74d9bc45d3621f233d9ce0e1939bd267da5870a24f9091964a2449e67c8184817cc1c448f9999fb03709bc3cd2610f91a043f9e670a4df27d9ea544a5ba7c90f4c9420f64fb756a0e1349ec384be93264fa0fe7d0eb8b96aa127294a4a1e73f9e8d6dd3b8475fa7f1cf0f0c2b71295a9335b91aa144c4c1177799dce3f89b1fde61fc1ad6af339d1a23419c831ddfaf339cef4c84cad5170997fbbc265ba7ca343d62e44850c756a45c8987ac960687c8dde10350c8d36670a5c762e5a8fa285367722e14926a24dd5a9fcf6263172650922e225de848fe9522e13b4cbf50941bd40fe6d5aa1212339a048d4cb753e1ff3b103509ba7a9fe7cc947cc240f713a58670ce7b26e07175ba8c206b5ae8b70ff5ac0e127c92912725d0f4c887c8d6a8bcc509448f911743d12385f26f16e3fe4b094a84ac3ca30a334be47cc5c22ad5420a38ba2428e0687c243be1e519c2997ac1481820a772dc0c9728dfe28dce1130514681c648cbe5e60f341c644d5127c87d09a893e5e68b9cefd4c84ba24dd20e7fa067cc643fe324264a7c9290b594c65278185318416d02b54b9c4a30da45c41a65127a9ba4a8957cbf53e07cbce068796c818848fa7109f389fadd95a5d2628c9486f4da2f03084a2454cde7f9487fc260b1b5bafc495d6998989176eadc1de3675926152dd4cc96121093fa54a10a19ead45b844ad525424ff1b0ef448b545d4216aa13bc9593a36a382844a341ba773f8f3414de5fc6c3bd3e3fa8dfe11b3b0b59ec14993742d4f60b79da0b1d9887d2564a077d54f72901a6727b94cd5ba4515282853758993b97e20b254cd091f4fe1bb3933a4e1edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x800001000c01000040000000000000000000, 0x401084281f4230800000000000000000000) :=
  checkBlock 10 8 17 0x10735bad051035a952db2360b57ed5dd71920a10ea975bd44ede616db61e66f0b29936dd60819e96c8188c9667a21ceeeb206db5ab74758de425b68925420a71142fd7f8277074ba7c5ac0cf907d52a4de61ba9f0f9528811093e64a6ec0d3e1f2a526673499c40f929c952607d87c954a112e721e835a9fdb6bf0949c57e07525929439852a254f621211a89899fc33898a2443a54ff0f0f9425020ef136ea061176ec25034485aa1d42730379de12206693e5420829be128b9fc6e93d828409fe1e81ad5127b6dadc4383f5f26f0bf36cd22fcdb7cc948b88bafe06f52064ed022fc45d7e40db725349257c9f54a22e870a181b6c4bcdb92c2445e0e21c1b50e958188ba0449a55b6094b6e4a7992a714f5f21743ccd287509bd521fe1b6591b66626eff7e8950f66d22efd036a257e73094a56465b37c0d6e2fc2dd7e43c9427a7d92834a1d427722e2732510eb781bbc82905424fe21dd608bd251a4d443c24a54a4fa2cc943b83d9a50e8296ea181b6d6a9b0fd3ea122d4224958dbfceb07996c84b75124acad3e14292d2ca4bf4205faf3044c649b8484cbd4a109da04f695c65faeb8b85fc4c1339ebf5e71905f9fcfd899d69507ebae2e8987e9f52aa17c894b9c9480fa8727a653397bf452c7b2d92d4951973bfc4489f91891c3cff12a44a7c2d512b73585bca42dbfe361f41f5f2349dc4a943172241dcfa1fe5f44a64f71327a0fa9987844e4af905299e9689bf62e07d1dcf71743845deafd3e53eeb7784c86d2062e4d1ba9327c8716a4762f291e6374376129f2051250a345f8bf79847656f311d95bfe664a420cfb191fef51353e89a9f5fe7ab75321dc9f5a91d13eff07cc666e9489abd4a12565a7b1350a51f902673dbae2efd0449b5fe14af31427b040a0e2e7f942873e8a50faa15aa6c4a4fa106673753241444a643d91a4da1dfe1197a91261091a0dea992d53eef0775084b4a817d6a89049696610d2b53ba84f64a43d52a5fa4f09112b58d8449b48106d44ad4954dade061ceff4a493c24f90b53bbbc949de40a6c4a6068292923b0542662892121f48b9dc9f0eeb72d8409f47f41a5416a69272b72263a494b59484a50e9b1293a90e87ade062240d325ae92b298284da1c0b2874d843bbcee6923a897f892c0d057ca841dcb64d49a8fa495de5bca61e818225fe6d252b749c8d84b75b6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x800001002c00800040000000000000000000, 0x401084281f5210800000000000000000000) :=
  checkBlock 9 8 16 0xb3849cc13e55933410509d5024cc95f2494488a0d5e7af982c4c898509cd270f0e63746ea44992253e09956942f929527030996e91216a7716a4c8f33e4ee7293d4a1f2ad29526424415667710989a0652a4d5e27c990e5418834c83eacd33558f94a49949c3d171ba132b52254a2955e1f26b2644496c734f850bcc9949c0e6a0ab59a3673252262b5505094960a09157cc42cd024980e67da0d5d5f257cc4c44c1b4e693abc3c398295f25b27e6e9cd1b4f82832582a524cbe53f49c0e4e7100fa5381a4df211344a1c21e819ad0edd5a806f359f53240c9449a54a11d237a2e07129d4d2639b755e49c419292664a49dd221c41927293e5bb0f45c1ba67af89ab750e0e979c5c5716a7d395060e94c9552703529272360677cd064f0511b82bcd0f45c49e2687a9414182d0e2679a4d667f0599ce4e578599cc40abe0a7c9fe0de89090c9491798ff081929fc9150be4b5079a52939c64a079369021e679204ff257481f34f278f940c94103211b64ae9224fa22e7993d6aa581a6c2670959892be4e72129296b058983a62f3302d512511d4509130504ac95f21134182ace4f133f839c240feaeca5ba22484ace0b138d805355c750f33015a6d9fb94dda9821dd22ad131d999cc42512394ee1e446e0b093face1e1ea569251c45aa4b05749cc4a50508ec4d0e4dcfce68909156890a84ad92a1248484a4536f929606b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x800001000c00800040000000000000000000, 0x4010842a1f5210800000000000000000000) :=
  checkBlock 10 10 17 0x83d2421eab50bf425e0e2bc28d02559f4b550a6c41d568282da7c4cbfd2e24d5e41c1f33530932ab879c44b884a5d3e3790f4981f64e7355855c5c7d3fc6f24dfa0deab3fce724d36951fedd0a57293e04aadcfd3a932ff988b76e85bc3c4ceb3074c4dd048a6684c1d0f3f4e651cac092c9ea673c1ce69f5593b4149dadc1fb05a98829c6760909be8284ca56e1066728e90a1e7e9095b9cc226830555c1c1ad6e4652e136812de0a07735a5d32ff59c6c8d8f945d1b7e8529bb213e56e087a4e4f2945c28d6f3b20a5ad534ed6e1fa5b7fc6d66082ace36732bc21f294156609356c95057cc9c215667c8849dc90a6687acd173983bbe51751adc04fb76629cbe5329083e546a1374918bbf5571305192e93374d61ac295faa300ff2540a94295f2e5378b32bc495021124b3f9ca74a9412552d04fe87839469b8b825a8c2b6521e566839f2931121fc51c15671b03e4e6812b65290724af9399bd1707336ad6a649a6d6e0b7572944ccfd95a5cb704fc5df21d424cd6996ea363e56ea30b602d60a5ba1cac4cc6ce227d170dd95a369924dfa5bacc12eb33e47ca8d025b8b70673790ea51353ea2e45dfa4b45196f2192be6a610ef92cd269b7fc0c8b9f28191b9b8b52ac5a88dcecf99aa05ba166ff08c8e9498ea52984b600fb559aa7d66ff8da5c06f55c1d2a1272b2570546d6623321245f2af099166dd308f90fa952329f132772820fadd4c8895aace5609992a3225325464dd59cd637033883a606a32cc4d4b39fcec2d451a64166a5419bc8781c6cfe3e40ee910b39abfe06dd0a19984c926af1193892a6ec0d6625424d2a53dbb0351cac266065a92a1356ec0c9f5185aa249a87d1319aa2494a6adda8a64a159c6c0894acccb38d95e13f7cabe2eab7e80833e8e279529470320a1467d5787c8f94d64aa10de1467d7c92eaf8181f2533f874a73254654b030f937abc3e49ea38ba047e92524a9ebe55e0919e9024babcfa51a54578f90933fa864a3fcfd12140abc50840c94899ec0cde207250f9928a34094255d3c24e4a4a9561ff3d28d0224b3d28d43390a59ba24fa5aacd36f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x800001002c00000040000000000000000000, 0x401084281f5a10800000000000000000000) :=
  checkBlock 9 9 15 0x226ae7f98a4257d04de073349575f1293fabd3392be409e9fdf32789a364c42ce36166a151ca415b1328e62f911398a46e99287ac8cb3044dd33f3dabe2e13d48ca41ca9127ea13dba43bd469fa36895ac140738ea628907fab87f82be6264f448aae460e68908939ab5662833d1bb35037a250e558ad0de2267355a7289a08569b428c6f4387355a25d31d998204ef31082204793bc8c20b2374a5248d296ea846e895558294fe5354a524a4eeb30ab91889a1e3a23a799486ea1d52ad92814cff232622527f21dbaa31cc0fe6b9d8349cd564c498ba4a382a528903ba44f643848ba42060a94a24e62529157ab56b0f048c14f64d9579181139ec152a2bd5a917c839a84953a4ad03aa6e462b44aa26877c9be6611d879ec9b27209b37a56528e87541456ca5eb23102a5082c85424a95a52be64a0a0cce3a94a244cd1216cf64dcfc2841dcfee92b65a2842bd469b2b64a0a374d0448947297ac8e2e3a43a4fe2bd5a4d9ec489295089156c8ca50ee48e7a7495a4f64e89894c4e3a0e69182a256b03040cccb5818a30da917a857cfc4fe0673c8dd207f829564d9c443e528bb756643c9f0f27f2bc8711b519564a43dc3c7f0f6a32be464b493894a8e07257c83fa1f1328dba7701e523238181d4f26751a6c28c37c0ce791a6239d666ebd52a22e55cfc8e89fcc626a48a0ba5314ac148da06236819bd2a51bd40ff1b2831743ca3aab751309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x800001000c00000040000000000000000000, 0x4010842a1f5a10800000000000000000000) :=
  checkBlock 10 10 17 0x7c81ecef0577952af27e2673d415097c9353a451ad5df0f08b9c279838ff425173583d92507392b96534b04c4e27b49613054ec212f93c84a9be661f2794143ca66953393d39aae1e0d70f072ca61e2860b25024a6933be6971710f94a0b0951acc1bd521fab577813eff989ba950d64a64aef03fdcb315087eaad12b54254609587ca4fd0799e8a5a0892c3c1ecfee1839fa07fa49cb07829bcff0e5879ff0959c6c919ba7c8102af359e4ee1173ba5445cf6ef3e5421dc919f23e5fe3f43fe626b3e66717082ad517358f6ef44882a4c15a449bd0921305a59ed3b21e08987ca484c14f71b21e1126f2130f3d8829be367304151a8908d9dcf245848529ac14b4145d121cd5a7b379fc374f23b88b9dd423e40f6a1a5c5c8ba0b0944a8d6606f4aacc496420ee952b5f21335092a611bc49ab5670f1092d4ee8b90f7783ba143e66645dfa1f33387a2566730ee284777ca2e43c87ad51777a8c7c88d8b8147313b97c84b74f94aabd571321e0a6ad36848e4aa142410ee529ab5f21d25312a569d41f2ad123509fcaf29c14296122537ca47053a55a3cc24f60da3d96c0794896ceef90424c29f0453b8feb5234f689122226f9022519349fe45918448ee697cc5c91ad4f68da85460a191b843c8569e6523d60a8ec9420a709c4f251c240fea1494ad3c921828a151c5c48dc21eb234764a12ae184d5c1058e9c64a07340c141cd02795681e496931fc6f4ad04255ea15a792260a484415124a8f27f708790d21433d2b4f251ca42b4f27cc164a226ad3d41c416e3a95a5a26e109f49cb648c6f52cfe22547058488d067449eaa33f446896c15fa19c3d4fe6f9088951d6c19cc23789f92a5b061509ea4a99dfa518a1112a33fd2e2e7b20a0f295225c20a330ca64a1474b06f5681bcfead494f53dc14e13fe131b59828e972921c3c8579cc877c94a3da0f5f1217c966ff0913aa524fe0a244a49b5d2578488f26751c8c0f2ad7c882946913a43e4e2ff3693f082be5264396ca340833c8d6709026723409ce7e5188d21c529b4b33395f1701e56695414e9918b31253ca0b2310928305afc9ce613391bbc246e9299b4ada469506d3c90908494646259c27907ba5a252ab33384ac5c4abe41e4a2102793a495839f2911f2fd579bc0de89778711d28936848c5b9f94a7120ea1094c1dd2913bad53703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x10000001000c20080040000000000000000000, 0x8401084281c4210800000000000000000000) :=
  checkBlock 10 8 19 0x3ac2ae7f0744c44d1a0ef99a35d644d221431d0ad8ccdc91c1cff030ef759316e9223a5660f33f20a74accdb5082a6067f244e556c3c1df318d86ec860e898e9126ef055964e6db0e959b961e112ef254396328f2cc9f818324eee93743ae0a3a4829d2ef36e1e838e90913b9eaeb41cb38196475849bae1e1dc87819b659a540773dc3d22e59298426ab34bd2a26a9575a0a6d8758eb4da550f0e587ab64a1b71b0a991badea0e63ad273f21e3face0e8983d6069a8225bb13494f56d9641b70f44d564f9d644c794986e9e4375b71341cfea90246630f56b94a61eb030876e912db1260ad41e4a7a96e060ee79225b69515a1669592b94c3091de0375b653a7c250744c255ca3d4dd05269b5f29c4db72746cfe0394f6673ba4d130893f8374fe3dd7626db87824d2a9f13d4be3287bbdd620e9f1fc871274f8fe43bacdb0eb4389f2346dc8c54c1c0a189aa68eeb3f94c1fd5a21f133b82b4b63f9e53e43c448e256d35236d83bc869120f0f0ae4ddde4f8ceeb4a9ee06fb10f41e5e6d90720e75bd46d9de8939856b6e262422328987a264f3bd660953a5d733041d2a1a5d2712421ea694a9095689ec3dd2913d848522f508f1fcef48a543490f48936e975c0c748389ecd2b32d92110f44e4259b84db093c4c7da270f6da2438847b6c950909c4952893cd249aa5ba10e91166dd1c427e260912ca0a6e9c61ee9468910ee9509528ab41dd224d8246424ac3c4dc0dd2eb087ccdde05d48d24e981a25928b107569ba12243ab48290e89044c4d3fa6a1e52521918a5abd3f43dd6e90484f643a455a2448c9c4388ee4dbadd207f3dc4c34ba5128b81834c3c484875683bc3dd29172872826ce30344c244ef0f74881a441c4a67f15e9b2b5427b116113299fd42dd089a2d0327913089c0e8e93bece73f955374415d26e964399037d9bb3587a25b6b524649e0a2cc2a49e8b48e0e13e7283c96a896d9fdf67782b5ca7903dab642449ca8b01e55ae53d8a922d12ef06b4586e9fd1a00e2dd90d2cf27f3d88c9e48c9fc8d22d26b31ba50819d16b528512142dd2b4ea1c447a841fd666ea24245caad3db6e1e13d72c3cef0f52b4ff3f08ca7e4f38a2c4d91e3d83edea710793dab4ff23056c3d164fc1c8288f6d8fe36d161fd3e0f28d54a242862621e898289f2329ea4a7f3cace06c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x10000001000c20040040000000000000000000, 0x8401084281c4290800000000000000000000) :=
  checkBlock 9 8 16 0xe274c3c449193891a8f15a8cabc929d29b02b4f683a84e92e9864c81872750c1e6a43c3dba59207d2fa1c439fc414e93da3c14643a84711464ca266a24ead64b0e068b1e6232f3414dd3d846c3d5603a6a3233d903619fc1573d3581fcd6c326a7b0d6ab91c3d121164f1032fa1e57837490ba4d3233f9ed420f374cfc4866a0d735619ce49c468e274a5ca391c3c121569bb233dabd32b3069a68ab09b559cf230fa1c50956893c3dd27b4891d0389ee1e2327181ba438a32ad4c859c4c5190efb11d8ca4f031860697dc650e08d98c3d03425473504c9c49e40d0f59936425ce257314641ae1eb361887a35572344b940dd38cce121ba92c265e7e82b9dc61bec1dd32dd2841dd563d916112dd4c4e94b8599dc8b06ecd51256a5ce327098aad12508896ebf61e12e25cdd558d27d0dd358f315b034244d4ef0f38859a84dd7e82864b034d9ed5e0774cb742ccf6187354ca2446e0a81a1e4cc948d88dd0c246f39ec9e061baa32ce1ee9236819ce07b2da243dabc284f6b393c4c1eca63b8848ee9944dba2644fd0e4f2447b44becfedb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x10000001000c20020040000000000000000000, 0x8401084281c42d0800000000000000000000) :=
  checkBlock 10 8 18 0x41cee666112eab22c1078195d1a4fbcc8790743d5615a7a9e53e21eab10344cf29f3e87ab9cf3073a54e29f84875a430744c1ae0eab40c20dd6f343d3213f0703ea5d3f0344d0f61825e1eab1de142f33da2c9f2ed64099a5c4c55c6c90c9c74bbe0a1ec3e82ec6d214b82ca35d69f04cc64f270925265e6af83812e9957c840ad3d496792f8890f52f9e4fa232e50f5759468c97d329f1de25d3e27a79475213fb0e074711946d0f348c34c91b40c265561fd870f4482ae0e6ea8481845b860ef5908ef43c7f07144a7c70887d2e12ab4a839e1240d329f51cd44fcfe21e97738af43c878fe2bd0f1fd432510f388729e49544cfe70c24f64942cbd415dde3f9f5050ff0920628c7f3e83cd2e51cc612893a53e20a46c84cce0e77a5c77854c941c66b09358e9496670f5584666683074bce42242ab4261e970797a83c9ae1eaf018506449ac771f53ea34c84193e5b21e0f70f4199c90a0a9712127b1902ca42792a4bef549606878ad13d7295b0f899fd87230c3778414e938a7c82bbd2e4144264ef32131304bc9cfa8483ca551399917073f844d0593a1249434aa4a1839fc07d9d9c4f29f20aef758349e40f24395a5c226a9838a174854b74ad3a5321163ecac4c5d2e5a0883a55133a6673b0a992825556a984889c950920f333f892cd5094cd2f23082a841df05af9e4ce232793f891a57054bb0c464a17595a232eb3a4ee071309e449d170508c9e66692aacce1352fcad234cd094bb9e1e93012e89a79f53e1273fa427ebcc0f6af929326196b0893fb0ce993bbd1b829250fe4fe4a95bcd1b848424a1939fc84932af8980fe44ccd2e1df5b1fcf6262fd112a93bd5603bb74e3353bd322a4549fca10ba338c297498fc1fe4a24a671f4a10ee1fc773ea5d2615a7912677038984ef21a5d5624b330e27f0fe7b079338fe936181edbaaf0ef448fa494ad374e61a4ee974cd7c9e9d292889a24e93b9320ef559f525265094bb9e1edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x10000001000c20008040000000000000000000, 0x8401084281c42f0800000000000000000000) :=
  checkBlock 9 7 15 0x4ba7c07ba5bbe4627cc975c144f4e95592b0c977c8ca36dc3c09b55a56430703f9fb0341d134f9ca1caab0519fe4e9f9189111343ca2ab22681a7db61ec26cf6db1d29f64d04324ee20f037990f21ea9395561baa9192912b53e142756d88d394db0959184a95b238789f9932381bbcc22069b051944dd3c8f6db03d93e778187f6d84516413eeb22c14244eb4fc0ddec93ec942a55a12572c8c3cb6cf61367938421e794a906a90e187b9426c87a5d2a3e9ea6eb6d561037aa441e506a91bae10a3758f66e84d64a5d798ad1223c9532526a54bd4dd918773d5b67f4fc240c981a0aef234ee0fead4649fba412ead374f2a97981f6470f0e93eb9487aa55613738c0c8982f9c4ad0e28d1d69781d1c206a32c8e33506ea8cb244c82bd489b74e20a39aa7af50fedd3e83cbd43c9fd5b230ef12b81ba4fa243072430344d5ac94f83f9f481bd4ad10f778fe389ec0ee569ae1e972264d41fe6b2344c89aa4a387b75b699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x10000001000c20000040000000000000000000, 0x8401084281c42f8800000000000000000000) :=
  checkBlock 9 7 18 0x20e7911649c4c970fb13703918db0db38c0d2e0fd3ccf4419172183bd4878932f83cc1cfb40c41c6dbf4f27543c43cf2934ba843f86da5c1eb096d8db1236dc0cd63c96c44cd638884cc4849c4796d9fd3e89028cbe89091a8e1e82bbcb21219a9cc2470f4fd06670891c4f29754890a0a710f27d21c3743ed1346a24d6a34f848c9787bbc3edfa1f6fd6d93604ca5e470f3f5de8912b83843cce3bc9487bed52097829f5de95025e470f77ba592ab048a548c9c2e51034bbbd0e026ce127c26569510f48912e555909116425ca06b4ba2cfb8c90377a240f399a2cb625cfe3caa53e212f30dd84c4c386121fd3f0709f83850a1c9f4582a52f2b3d6125dac82a60e9728c30d527297d030e73cd034b810e5b44c0d867f0f628e0a28e06ef077a8e0a1de72947197d84ad2121cccc38383faa41ac7f619f6458ba890fa7aa421fd4679015321839ac792550521a5e069fa38a90c33f9ec73887a6481a0a849091f61ee50f2953da5ca30e187830e1e84b849b7283ea8c9777aac105aba24b613d415125b15279c852e22546105545123a96c990a6485523e86b4ca5c3586b3e825a25862e9e4fe9f9183da0aef043d165f2eaa4122e52faac2549f95822e0e1c61e9528552dd0e243d057783ea12997293e1c42428b8388b8792584975529749845c0c4f8f330c226a29f819fc0fe77819169b07f4d8754991610f459d49f2652ea923a476422429724e81c8e0a484952a4a5893919052552f2587bbd9205496e4e9f12145890a5c1868951c8ddf05125998a904baa63b33484a34fc0c374b2112ab24c971334bb74e224c97548919ec3252691a5c1ed1655d2c5977c3db6ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x10000001000c10000040000000000000000000, 0x8401084281e4210800000000000000000000) :=
  checkBlock 10 10 18 0x2bcef030775a89357a7c1656a6090f578a7a957edb0790b3052fe0615f49073bad6a57965b69b089c0d8614982bad0f091cfe0a4ae1e9355849aac39a26165cedb0eb89c0c15d75c8e930557bbc6187ea8cab2dc0eb91c1489c3cfa8e91321efb5b982ef0ef87a0e89828d13a6bed05a4cc4ee44d073bdce81a2424e620fb449fd821e66f40d5212284c1cef03ee7a897782ecc441549dc3ed090ce36c3c8b549d6519de9355854a4ce70e789883c94304eb92a6e066f093c5e9207f2ccd5261075fa4449946474913be672581bec1d6910eb5486d48c4cee425ce17e594985f8897da443ad365fc96068b5ba5400f68b4f95f4d89c0e92109519f661c5c41c255f689266aa0953dd0e4b033f8485163cc0c1652182a2e7db6c40cde0ff072c8ea208839bd093ca55360934fc1c4265a57c5c089b0cda898ea121060e23610f4d2be2655a4882893839165906f4d9169592c0d6e00e6c387a129336cc44f892c0cfb499362067d9fd87231254ae121336d8fe87c952181a5c2269f3692a3ec988f34b9bd360734991381a1d870754899a4c498930594cabdb624df62427b61889aca93126e792c3c0879e4fb2355839a467d27a9923b256d91d0da1ee469361c14909054852e12390ccc1168989b0d05a4882cfc82a5c3ec8e4b0377ab41d7279088badd2a12a9307d49abc1655e3ac9d94cb749aadde2b411e935f9465a9fc4ed261331307d2ca4d5eef6d85bc5c16a8d22eb775a7e0e043dd6af2fcfe0b591bad36db13614b91a26eb5b89712325d270f0a3c8d133b89ec3d26eb558eb2621135596e7727dd7252655eef82845bbc2c92a9b28c112a53f88d4f8eb07b90a44894dad44d89b07f418eb92bccee20c1ddd6ef2353e14a7f0b5a6ab48ba6db6af0a55192614b3b3b8ad4584ee4aa56d852b6d36bf026e665a966b2077a2c9b569d6591163d936892a83bd253ba6c4b5d673a2420e5d4d8369dc89459469548ade06e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x10000005000c02000040000000000000000000, 0x8401084281f4210800000000000000000000) :=
  checkBlock 9 8 15 0x8b16e54c6ca30a9a48a12a51606ea84839f93c20e9ea49fc5b94259afe3651bf451a961e436d6622c9f52947338b80b2368ff23a5a8e0aef0939d9170e1a0a572126a50850c85fa4dafe662944956652cac918872fc4ca7cb32a643334b812e4193e7f21021e8e8325e7ea90fd054a2e93214149eb3054a0e7e5b92b45895aac54a94b34ba7c14afd4f84b90679265665bafe37070559f4710fabf0f2225465f96e363f43796e27e7f28450906877ec6d5215b8ba8db6fb041cd2439268b5089fd1c931c30736c1d6be28dc21253d9fdde3bd3e6dc8d5a10e9b2b4a313f6da8436957829b627d4650a256e4843be429f11d3884fc74fa6d00f6979a9c4ef369169914626adb4fa254a1fb0724a2373d1173be96fda489fc94ef369e49e83f8fd3ccf6922473d77c8490c148ca4a3f5323f84994a9b4648b9172fa0e50bf4f2bf5987ec1c48eaf211de46c448ef59a47573f8839bd4713659bf67a20e9309b2ceae7f246ef27e427913dab8895ba564982267e5f4949f83a1c09a9b3f822ce2ad4fb6d5303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x10000001000c02000140000000000000000000, 0x84010c4281f4210800000000000000000000) :=
  checkBlock 10 7 18 0x1366f21c146917c89d9f70f6ea4c21d4693aac9da0651887a4c4990ea37d899a1c48c0d36b70bf8385fc1cdd9391905fad536693848d818ef41c7788924f038295d331493764e41d362670f778488219c4d270ad607593783ccf6ad2fc1c46f568a35fc4c37546465de5fbf4242b599a363e50e08d92ce2691bd7f07226778ad4388f51c0e8e41c7c8de1218387b81a1e695aa1c8b8ef818349f41c2892b9ee1ea32660e6fd2662927395922939c41c5566f21e0e09b3394612d273e4e2691368781afe6a3bc16522871191c2ad8787c9f5dea307cab6323e5032622674939a061352191d230738afd268b04b9d407ecae4271304d28b2349e10f37aac33a0cb7083c84fd0ce7520e7da066f21a5c0fb81c1cde77a1e40c7cc3d074ba4cf222e83a073f43c8392b819fa1f683c6c2432b22e7a7d9df03a3a66879bc46d0f2d9f6b720e22e1e77a067d841ce72113d81a0efd08b2f92f0f95a4d0ea908723d4606f99ab4bf89a3627e0ef1f49e959a5822ddbb177e8bf043cad4693bbd1b82837a2ca30a60ea595ba1c3897e970734391e4594616e5b28d820b738a264f22cef3d851a3c47addba0d2dd4942a6631b1171314b53c9efb0f65b8b75183dab5176fb288722c8f28e76570569c66277a2628c9722dba116dd06e9d46fa6cc45495a5fc94449ba47c4eca11e7521c6ec4e77331f2164f97781f73549df2715f9820de9722c7354a4e1e0a945a2417e932de4e54be4c1051a3e2e45d7e11e43946b726ca93f67afb05bbe55a21c305468f1bd36136975fc9606db03f4df4983a1e40dde06f5689322c8981bbc1bcb79986749c3e2607b8387e93e073f03992f494960e8983e96c9724e9e9fae1819bc24c90a6e06ef0b72189dadc9749c3cf22433f43c9391d7e879d3d6a879bc5ac8c46adc526424ec379ec7ecacb787a4e0a02b5265b879bc257338d92b49a5db60f238c6409707a3895c1d1b43d179aa2c484fa16a7d08bad4e28b9a9b69b10f45936ab2dc41c44899a24ce278f3034d84ce570723683c0d166f081adcf21e52e093c4e867145a4d7eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x10000201000c02000040000000000000000000, 0x84010c4281f4210900000000000000000000) :=
  checkBlock 10 8 17 0x5bc3c5f8a93f8db22d464142dd7e3fc6d6a3ee1e4d11a7096e03f9e6375743d525f1c25481ece13faccb59381a516b52cca90532d9469f08b939c2549be8e1bc19d0e37aa5b643c17e912d4de8b13ea3127378d2164144b2694586da1f4d5493e06f5fa2c7b598a90916d966459bc144d2bf27df27f5bc4c4f8899fd0f54837c743786f899fd232470f598a3122fb1ec8b5bbbc4156a226e559837acc87adca9839b62a499c8c911235b8b75ac144b847c8e6611d52cfcfe22d6adb4d8a507f5296a9b0a6ad6125284fa9523350e60b372a1e7d96d263f84593e5b13645d4c24d3efb026e7f097cb9522b75f848afc4889c9e4915f9fc5f81465fce4f26d36d4a14a4ce467959872a456a9b10f415135984f9e54aef3ec9448ce1295361f261494e55987093eb70b272ad420e9f1ecb64588eb94fe0931eeae5b1ca7f779331cb3b2d61eb38989aad4a525625cf23facce55f89921ec148c12e3f8fd3ea504f4a39a9a49fb949f70ad42d4d24c84d93d3fd5c1c53efd43cf20fe1ca7f4cddee12d50f89824d3e795faccfa27cef10f3dacc22cbeb523a4766623b573f8549674d8786f28eb32dc3fc3e7a7916d4750f3bd525aa1c8788b5a83fbe4ef22d662ae6f13337837aae7b3facc59916b5a386711a72a1e7f06b2963796eae9f23c95a2d4a4cc1e552599fc8b5bc4c2d8713f88b5a81c4d28b06938acc9f9a844cfe43c7f599a51d27d6e0e53f936b352afc3e5ca304534d270cd434adc1356aa54585296c8d16e529e67917e7d1fd3ea344c645a877c84f221eb326c1cce29f359461093cd2d2199812e97250369e4f6ef3f8439229b5b823cda8794679264122f95bc4db61cc72a2ca90a9035c4dc2b3389233c9fc5b86d4585fa2cfb3f8459fcb72a61270a241166f8986dad5120da8f084c8c9e7f3c9ec7d836e66733c9c20b236adc6f44a1c8c8bf2d6128e9b6992693320e21f07458894f84ce0e8b599ac3c87dc9c7088b87c4c48bbd123d827cf2449c313296ef599fc0f2b33d9462cc46ce28b0d63c84b51a253e43883a1c45acc22d122268b3edf21c313599fc7c9074587944a7c4483c9ed6643bbcdf470e5389de1fc0f2b33f87f779bd36518ef0891e4feb33d844955094fc8c03e4ab4d489bcbf45838a253e1bc1f26b87a1c0de8938a7d52db04e4b24324a2327b5993e7f3c8426467f087cf60e7ca1d520bf83a2c9b07dbe5072ca1c36921414db389ecef48adcb606d1c9f31301b50eb73861e164fe9108709f899b671a08daa90db1b67ca0b270d6e13bd2222c39a1cdb549bc990717ca0e0b2f910e6d5b848a2d3259afd26ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x10000001000c02000040000000000000000000, 0x84030c4281f4210900000000000000000000) :=
  checkBlock 10 9 18 0x26a7e9acbf022d7f074667e0bf45c1e6611b078dc943be268d84cdf29b83845bbc28d565a94ae50bf838a587ace327d0598616d91a51db61e0e2b328cef8c8898a32fe330f3edca82887a5677b94519079aa2cb722616f373be1edb2260ff135f9de44cef87ace7a891b60db5ba1c8f2ce1e03eb6d6652c3cfb41d2e236fd14b0706d9c56a1b68952890b847b5bc3d16dd14a598bf7ca6a44c7ebed521230712777c4c3d8bf0a55fa5f33839f7194487ca2c20e6d439f2791213bcf94591b6da44465f2233073ecef0871f6e18ca12f9a38ef22677acc44cef3fa7e468910743921458f9424fea956913484f946446d0e598f30ef59bf50944cfb36cfe7911622d6651b0428cbf7c8529acbf458229f244d4a7f25c89a12a34fa25ba2dc7cacca90f905fc5df319458838b789afd05089cf4fe7b59a242fd1241d6e2ddde3e420e9b5b9565f93c439ed16226bf26c22d1e4daddb622f0959b74d32d10f5984ba0c82a1eb38382dd17073ec0b7a5d956672c3d7e4d92b054bf5f683892acca9879e47d877aa43969695acce1879171314a1170727645a570f59afe320ef51c4c4dc1c1c4e59a92b77c3c2657e0a330a7d4a1fcfd43d67193e88791713044d3b7cc3d16117130b798a7a7da4b0f72838c3db60db0505936c3c114b2f977a440be59075359b671a08daa9070c4d0707cc4db7271161c5b63e5de70c3d2221c8786d9b4b27511622db671549bc99072adcda03f1be4e711f6b77c812b484e307238fe8b4cafd5a146fb0db7c877adcdb2fd162fc8f17e9930547130872fd170707eafcad0715697e8b7c84cab4a57787d07d5fa94ad6d8bf1ed1311989d5c2327b33cac5697e0977ecacad2feaedb16e4d4ce5f8db2fd2e9192b9c89e9e49eb6dfb3b59c3dba93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x10000001004c01000040000000000000000000, 0x8401084281f6210800000000000000000000) :=
  checkBlock 8 8 15 0x8926c4daa42268f11387a365fa2d6e4db6c5b9b6b308bac889a2efb7083ad6f1736e1208b11345bedde548fd425b6b7226b334cb42ddd6077cf5d6b705bbbd12db8d84fbacb72ce2e2dc36d6e54c5df616e950a94f96eeb838798b32de366d9de7dbf427d523ad6f071465996a7d877a64b76dc3e760fd41d6e599a444ca37db8424edb7d8db3ae2709969dc1b6615184ae2709119898b75f92a13192cd4fd6dc3d664bc91c244384f9add67d92b0709f95c4c84895599f6899b70f54a4c2556e0a3779b6b78984d546ef2a4950779ed463bd6edb0690e6b72cdb65492b177e8ef05bbbd46087779841c526b3112b76dcd4126db5990ea92561e04d9a50ea92560ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x10000001000c01000140000000000000000000, 0x84010842c1f6210800000000000000000000) :=
  checkBlock 9 7 18 0x24c348448d3358186f1e6819a552871f60fafd0de3f9ee2edb4144d5fa4d92508ca26467d0ba8777821e937d88724e4a697c87f046e6b17878693f828e9ab9cee691f5de7b1f243c26eaa7ca7a5d34a1c07f899a5f293458934a89520a878610c27d26c3e4fa6921bbc1f641348ea7f0fe0fefb4961e93073c3dde7e93643c98bbc83449f2876da8c04d9a6670345845bf49b6d851c0c10f349fdf2fb0fa21e713f6067da2c2287f49e2607192cd4f987b6c9549afc475fa48d1736dde226829c444cbeefa381c60ab520a6dbf4a32b9491f22262622cb582887ad5176d9a4713f83ccba8b0d23e64a98c144966a7ca8d1a44d0341c3f854cad2a43db61fa87a0e8b1f57f331d62a52a8781a4fe54c3db60ff0f41d035fc9526b30759471d92912112872fca3a49190b534c966a11b9aa8c759bc4d946fb7787da4c3acde9b0a33ae4a495f6697c87d9fc7d88bbf50f9a9a43be2e8983f60651d25f68910f7dbe43ad1e4487d9a6920fd8ba1e699a8fb7c9ddb61dea3077a8ce68924c7f0711c8d244d0341df3251f20fedb28cf7175992a10e6f10344ca6db081c4ca6930db37acd52b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x10000001000c01000040000000000000000000, 0x84010842c1f6210900000000000000000000) :=
  checkBlock 10 9 17 0x10f95a4c4f9deeb1de24ca5548b510981c1d6e27c3f9dc35a1249c1d67131de5b81cc24e129b81adc9f0b542472b336881c25f305040d4a774190354840cb6775b92b0e61fc93349dd664ec930b5378759bd1f034db6c1098193e935989f036c3d261dc6d27cb581b6c693e54a0deb33ec0e70343db68f05b4f881934d239d0382a2c7d822cdb3343e06935bafc3b875a95263ad6e1d6770de934d82ea9407f529edf60fb4196c45aa4a4ad6074b1f2f32062346b75926b708bc75253685bbbd0f4584953f035aace2644c24c8b5b87da4c20d6a6d52c0c24df69a8b529411e5b52a4e069f073c1d034588d9b481ad53e3782073522c733349acc49506f95fc645f8bf6d82fe069b1ceef51883a6c3be0687a8c993e43e4d2b39e8e70eeef0bf5284cd0e52945470305121f133d97eb30289ed4649be41b5460a391c0c9339d66998c9f44d9030fa46a8dde1663bcb30b377b6cb77e85fd04fb2dc5fad6071b0a32dd162356a1deb727cdb7dc4e92051a65df032d44dd6b0f045ad606154e159c1e6a0b3709742dcba8b05d4f88b5bbed5203fa8c9b5a889a1eb55bb6c5f85bcd61e79a0ab303acdefd8da0e899232dc7ea0a87d2c2d61f351f63ed529abce76779884138420eb32a4ef28cf30ef5b9e6fda783adfb498b848cf63cd3ea32a48e9c2b77d9dc16e45aa5d627cef51851c3c87c4cbf3f566e709f3789eacca3a385acf6463856e21c4ed3e4cacc0834f9df4ba3a46a323a70adcda2dc1556b3d077ccdc23e96aa30993eafe6a0de45cccfb54c0e32890599c66a26c27c9338936b317e3ac75acc1ec8238b6dce07b36944414a25f9c47581ade4a0fa1f67a0a39e9fae1a4c0c206e19ea126103f5c30324d6624c2de0709929c5f2070c3cba5b07f2d81fd164d1750f37acc3091d206ef11c7f2e898c5c6f425669f21c2cdce3f470cf606989031ce6d1c44d5461b7137393d819757eb74486d17440e928b092c1cde848389bc38a2c8359a4c750e784840e0e41ca243ce25b45846c8781a2c22516b337add5295 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x10000001000c00880040000000000000000000, 0x8401084281f7210800000000000000000000) :=
  checkBlock 9 8 18 0x1213940e29137516730dd2861ea3095509161428905b379fc8b83acc1f28945a361ba9520f171424248b49be5562431b08bccd0f39aac2e8f9349ce8b59c4c24c3d612a34884b5171301a55677449ea50a8e2e0959da45ca04ad25228b10997a264991322684a54930698ba26a193a8c8c8559267750c3df2fb0f58389990f749ea4307ad4d3b3a4e20e7a99bc89a1d5a4ac1c5252a2a64310e2e9fd5af9488ad46436c249f266730c21fc2665d56c4ce973a44488439ea668da32749a512091929c438bd41338bc1eba82ba4212f948838a95d2e520e56d0737a544cd2202790ea691839f20d2432333344a2d3627a8b45cb50d222c7748bec4fba40eeb52b8fe22d3f4d1223a512a51167d87f1139ebed128c86950be5460a5c264a9110f9d81cd226d22c45ba4a1256ba1f60fe711b516912855b072120fd050b60ba711b4771fd16ad28522f94980b69f378494ae71499e40a59d9c4286366f424b67f23611725a6cde84a242325d21e519a47f425128b59c0c98859bd5fa03d6128ba1c9df673897bece72842d509a3a660de8937437accfe109738d2893e4dd45c9e263d4285eafd41484c4e360e929966690b5398771fd667ca861e212f50698b89b92ba424e6f0591b4df4d8988bbed360fd8ba451d10f8e887cf5231301652236ab4df4d4fc48ba516890cea5056a45161230f7da4a84be606db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x10000001000c00800060000000000000000000, 0x8401084281f7290800000000000000000000) :=
  checkBlock 8 8 15 0x1b66904cdf61b6f91b697819a516a10fa1074a8176567959abde60957cabc1ca713f85d0d6f33cace067da4c1eadb45df673a0e0e72e8de91106037c5cba9139c1cdd224425cee50f53e86f4487d79ace361ba06f48be4dd79a54212f979b6d5eab0933e89309338879a2f253d4fa798189d88cc5dd303728fb07dc94e23e89289fc94e31774913036d8799270303a62e6f3f822edd79ce4fa7925a1d31781a2566a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x10000041000c00800040000000000000000000, 0x8401084281f7290820000000000000000000) :=
  checkBlock 8 8 18 0x57c5e9298c1d0f1ce1eb0710750854d23077ac5c225ce4c4f512b378959be662a7498b9cc8ba0e0e6ea5422e737a8830f273739469f5583d62e1333cbd47ac5d570759c6c8d8893d51604fd251707294838a0a656613eb352bd62e1354ac1c2256b3d2371973c0c28e5a0899aaad42157077a841d268ba848d8509c692083cd4e224547498baad2a112a309894b49519dc0e707558a551bd48ca4d3e08727d1652c5c9381bec4ae360b350c6e624ac57c5dba39c930af24ce795acc2d66e8bc0c15f2b40d322bd038bbe632f30599de3608f81a25f61270f3cc2554281bee7a1431b15e09338cd459a54f950c3e6212152a7e8dc0c20767528a126567177a81fd32af075959160b357916997ac5c9983ea649357c3dbadb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x10000001000c00800040000000000000000000, 0x8401484281f7290820000000000000000000) :=
  checkBlock 10 9 20 0xb5107569078782b5328727d6b030a1998f98784fa95f69308b0ee897d8f98185364af924b030f94cbed2673a8c24ef98988b0f53ea8c934cc26a7751a66897daac40c4ca4c6f39d173c8f52067a9ce49a65162649f0e651d1c7ca1ea544acc40d1615ef322ce759903089a06433b834923035aa2cb32bdb603e64af3057278eedb8195e8352873a8f2b050c4e8eb345c6d9f610750a425b1b6a3a463644c3d4ba37c1c6dbee668b0792452a3babd5620f13056cfe1283bec212db2cde64cdf697083acde689913425b6af166579b63e4b382836e13250e7214b859ccd2112123a6422e0e7ca455b0349887cec6db7410f6da4c2d61252c0e4a2acaf22dea0932bdb70f6ea64458fb12e59b6e1e9087d11b3ee1e83a2d56a110f40d4a1430f42556045ad50f8195f2510645bd420db679a3c83a1edd4c93c41c2bb3b83c0caf4c884abe2e0349cd2a4f8a1599f7073cd091cf038d82cdb622e0e9387cac1428b8793e0534593f33030a7c8b2e8d27320e0e12aaf799170419276398c3cf56d84fccc4f957174244f8a155c6c4c6770f7d8a508352b6c8b14a9f1ea116a12be4a9381a466a0b537c0c10774c0d6a9f116242f541e76739134250343c45a128793e81a45f693046d17173790910735c0c7739d3e1425b10f74a0f0349acc27e0e20b471057c82da2d669389873034a450f39c5c43e62f97daac8186d244122e9819ceb54595e25d6643c81a5d4a3ec45c4c0feb612ef53ecd7034f899c3c3762ef526639bec22e8f135582ceaf3114a2953f7a9f30339c20b417c94a43d6684c4ca1852d26263e61287bed26db9380db332d54b032bd1b0ad818f507d5ac0d3e8b13381a0e1f281a0c5aa6497799ce25c41ce79284496e660e574a0d6b034facc22e0e2bde6878528611f5663a49936c9445c3c2933f568184ba6d52872cfc1173530c1ca1b9d673381841e1e9713587be49f39440e6687cadf6930f94588b8b8730f54ca2cda1ce1431b59a2e74c1cfb9989dcd52b1f64ae6af945e1eab8c9c40ad37c0d1651840df2a37984b93144906044a2e870343dd26ead5b611207992c0dd2b3038be51b3b87d5181c5d30359bcc45e068791343c16b1b9f84fe364b394778bc0d0644d0f59b6d4a122ad122a1074942b52b60e7cc0c4c9221126e9ac7d5a91350b6d0e10379acc598770fab37987928491113496727d139369f29981cec099d0ce2b3509220f9a1cec0fa5b2f8da41dcead81a2c28e8b9f85352d8ca274793847cd61e232a52b5ca10f9ad749781bec7d8a1294264f352a5e062123ee67470a3be5424ac9e26050cd6622850e5387b6d267f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x10000001000c00040040000000000000000000, 0x8401084281f7a10800000000000000000000) :=
  checkBlock 8 9 14 0x1034d889a427739c41e270345841cfe7715e494a581bac8388ba34459bcaf08b9de4a05b36c5ce552a3e069b749c4398eb20f03459034d9ca20e710af2cbac8388bbad0712183b9e069b7481ecef031f60e34d05d899d243c1e068b2ac394579133bba4f6db56a441a546898e91d29b08ec64fea30e94788f398fb14b0f519dc1bc0e27b4793e261138c9fd4607144e9a55415d28b819131136e9d30f12f758489fdf60df2f89a1e7709bcf61e4cca69fc1fe7b0f89838a274d415d3030ab1a4b21ec6f568246270f415d2e76da240d27115f473d8b23a4439d325091908579eceb749c5361ec87a24eb2bd460732ca4410f51964e93a8d20e66943b74879210ad8ba0a7144d220e2533f89080e34d81c85d2913b9ec44ce6379ba374d21ba611a4ee1cc9b2ca25b6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x10000021000c00000040000000000000000000, 0x8401084281f7a50800000000000000000000) :=
  checkBlock 9 10 17 0xa4cbc1bb096d9fc425f277bac225ba226328388cd2c465df2f36e5a043cbdd6ef254db50ccc127758ff199e8224a13dc9db7230999d72d478ab10f6eb6c6e875b75df2d448046d1349939bd16911167f045cbdb70f09ecbe4e8d856e5f1796bacee43c3bbac3adf26d9deab50c4c4a827df2375dead459132544aa7c1f29f56a2e4e0ad254f6e50dd152ada9844e7a226e13fd4d42f92761396ecee26ef878a913626d2a878879dc9544d42f91424ce264ee1eef75a4c6e81df353baac9b1260c27295cee1ed36793d43bd360f63a96cee425177aa452a1df2d0ef89a128784b5f29f14a5d21cf2035c9df26dcbc1ee36ef43d56771ba0beab8b8ab6dbd5121fc7a9eceb03761e8c8ff6f3bbe41ba9533926438f6113171254c6970f44c8794f51d4b8c984eeef0693f9de4d41de5998a24950ef488d2f907b21e62dd87b6d42a30894f877438449dc9f286261ea9ed1cef4a83e55a871e407cc4e1e670f27f3b875c4d52a10478f62f96c7fa0a552624f3301d4871495a4324cf28f1234ce328dbbd3608396522ad091174eb0a52ec65121228913ef956c4c4990945d0f7c8ef75834d7cef43c2455a9ebe41de8989bad0737a548d4586709ad1c9e8f1ea9f08f8bbf444838d1d421eb17379fc4480fe697ccf5424a8246b64356c3c45d1e9b04ac3df229a08691569ea89056c3e7a92be4de8b6d83e47ca12793b9367a9d69504da54599e87b8c852c651a7aa241d4ee13744a773d4661e2240d34d3d9d6919dc9577a854703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x10000001000c00000040200000000000000000, 0x8401284281f7a50800000000000000000000) :=
  checkBlock 10 9 19 0x3fa1e77acc39e1e899badb0349dcf64d9ea08f999ea5b1fd0f83824e7f3bd0f1dcb65559c0c5984ee3a7726e0a1566908f0de559a65b1724c0d32d37a1eb38382e954349bc8d8182872d90c1c2aa0b037abac8b877acc9b6e887a8c1be0eb310f41e631304796c2ce0e7a9be93034a8255670743c839de1df2112b0f55c4c0f9569fe267a883d24f54ac0ce2e109f75870c4c953d6820b383a074913570c66663ae1243c51a1ea51176d9d6f51d643db61fadb7a945ba04262f131ce5a7a9ceeb0fd3adea1d33306987a131373b6c7583bbad3346e5a1de7b2368bbadea20eeb43dceb31d2071a1a264b57c690e952acc4a95a74cccfe266ad464e98789e9ea9536dfa2274741412a69899b682d24e975c0cde0dd7eb6d1322644c1ed2a74bae5a36c36ce6eb7a9bc15cee15d33465cf0f03d5b717519661670f8d8f92970f45e26ef55a243d4e75691277877a5439dde895181667a4b5123bd26ab10577b9c7789822f3383ba411f0774821aac4d9752a13d3a4df2d449a43bcde2da1e771134ab9c07139c1d1b909de8b88bbbd46f524dd622eef09b4a90f449a43e54623749379dc4155a29b0f74b9c12aa38d87328e2ef56d844a0e9504aa24f6ad13613e1b6eb41ce28f3bdea0829751e71165d241c7b0b22e9fc0e2f52ea3d0f08d9ee0ee13bd2a236ef2424a9d30712623c7f92be41f3051c9d27b5696c4d882a3dea4144cd2775a6dd23bc04f3b966ba7cc4c82bd477ba51210f9ec4cf53bc92be451d0544e92879deeb14775a37074a847c4ce921e21e43899d27a813cef13a6a2443d5fa9873c4d213a4f7070593fbe55a6f06f749ea77a3606910449ae7a21eb310f49bac0f5349bc7f599f275c0d2a056a668dc0cde7f056ccdde81c3c2552673893a665d81bae261c440e7a9521e81ab48da06898e787a25b614a8915a1de7315a425ce135ea6f44b6c721cc44c4c0d30f3f67a1cf0f89acc16dba7a87ab755a3f43d5fae744b6c9e10f83c4cdb0ab9890f3ac70c0c8e9c2e789a244c5f20e187c4d1212646e070743a542272d379ce39db64844963a70c3c224967f81ab42ce26089359ddd66db7682a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x10001001000c00000040000000000000000000, 0x8401284281f7a50800200000000000000000) :=
  checkBlock 8 8 13 0x2bc1be270339444d5a077519560eeab36d529557913310a93e483c0dd61cf4f6d81fc933c9dc81c1d661b6af1666dbac1273f29893829b7034d8ab246e712236cab40cde770af91824d5f23758af81a6c26e0697a27074a873acc0de9b1fcf249923032ad5b250ab8989787789c5dd610754bac87946f9499b615695156a90ab89be41dcf244d2a4db6d5edd011ba7d95d6db6ea6e3ac4153651c0cab2cc157271438da2eeb6eb6cda2cc6d9fc2ccff03156a316614f919bdb681a2eeb4a875c5c1d687a589f246759b60a1366f4ac0c48cde5591b0eb81d0ca34aa62db488166e76d95757059d5d2a43811bab90cde891fc8f6dbad52f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x10000001000c00000040000080000000000000, 0x8411284281f7a50800200000000000000000) :=
  checkBlock 9 9 16 0x2547a92a7495c077c14af2341d232545c52848ab4e9369254a919475df3315e1074a952a1879de20f0f1de112a95095a4d9ca738d8112a945d42730f94aabe26ab03fc1e4e494349ec1ed2aab55c1acf6e7878448a13fc9c3bdce55c3e261214ce9e054bd4a191d3cff07023693177ebbc4aa2624a693d935abc3e360ad142749ea8d1198e9ea22f5f43e467fa596c0d2959e95a7a84f52a693381eb412dc868e484ae2b4529d24aa24790a53c86950c9422626294f229653155d24ac5cfe7b07990892a3323998486473377a6e06b3081ba66621c11f037490e6d0f543aa5120919748740d528f1fd421de791051ae461ae26143577785d2248795ee9819dc3588bc8c22e43819cf1344a7c3b8ef89a0e8783c8d33d1def541e0607f818ec41e06508ef138ba54f624444e2e3ba240ef133d64a99a5556057a562e3bbe4142fd9986b4ce46ef1259ba4e91a2e465210abbbdd26d12577a5667034d877a6c9f3a50712d838f5255521a49550838a94a13c9fc771055087c9c4f23f840ce25974a348e94a7a91d10796c4c81ba66646483c4c8eba4958ba2566eb073c9e0a12aaf878890ee2451256b9c1f2ad488feaf899ea03dcf522892b44dba41132775a46f58180af1fe9eeb9194f8dc1411f57ad8ff0305b2bcee5683596c734790e3fc3e4a15b1339c488989cd121f2549ccb3568ada25cf0f03e61f13568e94dc0e660772b6632302c9534d989cc1de73448feb303969f3191abc59826e67376e8758505d68da2692b37abf5131365682b69b133d5120ff25044d24fef591874a2492a6c4d8aaf575c0e2edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x10000001000c00000040000000000000000000, 0x8411284281f7a50800200080000000000000) :=
  checkBlock 10 10 17 0x48abc9f850a3db61e4a5a45deeb0ad778db28c97badf31302cd56a97595f070a1758ad778a5a8424dd2eb598374f28f08f998fea16dc3c72856b6c932cd521fc72a4ce91d29b28d2221e772469b05982a44a94688ea6c3ad370544cdb0912c834c653652966e90db2ce3a48ab4f24646d8aea0a5d4edd648cfc0eb48d767b070b33d89f9dca9758eb6dc3d430320e87857c3d0755815e6b7caae2607aa343d4b67fa5acc9989bccd1e57a6e0624a913a4f503d4e32d77874a8c93a3c9b819b4438a151829e9157a84efa39560e977a24d61d28d142a33f9dc20689a08f555942a906ea34893d68221e77a243b8fe26e92c0cf536a35d2b375843ccc37667314940a53fc9646af050ccdba16749375377abf51315a0fe8f7aa4a0712c93689ba5253c856c9c771ea89a2489a4a7a936eb50c0db717036d1214259bbe331b7e8224d6ef27eab0e95084a9e439cd6895187949acc9887308f39a2542569cedb8789509f39acc126959088959bae0e22459c1c59bac9b9de44c44a8c1e526b39d8ef1df1321dd71936c3bd262249f9b4952cdd6519b6465cae9818af06dc4d5e1d6ef49c3cf51057ac0c394126753a48695374d2206e5081a4e1eb30959ea32eb8e94a79010f81c14f65b478775192643c43a55073e5569110f5188c965d628c49bad074a91341c41cef037c87b1138da06a3051c8e0a87aac1ce9e232593e4ee7a8773d52aeb77889bbd0f26640cf68f03baadd6956d83d9eaa33a4878ef3c9d29325566a19281ee6edd12f8cbe513074a7c95374ab75c1c43e361f287bbc28cee83a555610e7328c8c9dc21c7755a55d605f469cc770ef449ed663749acc525166fd44db6a11f21dc51a5556083c4cee7b28dd609592c8ca36dabc7583dacc59946db2324654248badfaf508f27e6628e7727cf649423dea72a26929edb614319113335183b8f70f071398f69f59c0e2e61 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x1000c20080040000000000000000000, 0x108401084281c4210800000000000000000000) :=
  checkBlock 9 9 16 0x45cbc75a7c1fe46e51161e424e3b2f21dd6ef03fa263b1323a276eb39ca9a7613b45a25ceef8d844cfc0a9509573144855ace331d89bf445855a25b61199fc6cb30933fc8dce27c2b646e544d2f0a694cfe14991d353521cab44b6df62549783fd4e46899f6a9226b375c244fd561572f39dca59890b9c3992212156b0cb61caad2256b2f11a13c91738244e24493dc29f458fb13f4f926e7758233092d9433508cd3e6afb0e52986b598729e53e90c8c24d16143212567ee73fc1c41ce66189d9c3073751613d29a262b5867f24c1fe0e6ea2e7e0533fc9492a32e707f5089355c74465120a28b4acd56604991e7397897c252a29a7174cfc24d3b839d28b125464f223a8b4252a0a13fc75d2b37292305aa2d133d13b2cd1649a5423e462766122e3ae97783ca54a112591b740a72591a3a9dacc44dce91a3a47427b1d29ad4c39da243a4e69e87f6e86b11a7344a3c56839dfa51449256ea2c4251d89a6292aadb70f10944841e4e95232a1225c22b51915ab53240fb3bd0e4fab69a7087da1d42890509d626103414392aeb04a96dc2b38e824aad3a4254f2fb1d26dad49083a9e55ac32d88ca241d33f1f8513c850c951a4fd3474892ba50736d42569d47db84a67f048a54a28f1861d2537781d5d2b547a6e4703 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x1000c20040040000000000000000000, 0x108401084281c4290800000000000000000000) :=
  checkBlock 9 8 16 0x7dbbce523228dca77cbc1d32387a0e12374a349b72aac93a3223289729de051bbce592c3d0711e1ba7d2648f9083bd25a69fc44a3c9951c0e4616713226464264fe8972891a8ddf0f42442428d1256a327f25d0207f11e6b9ea2435ab532324ef27a1b53684cfd0f038eb0c15a99838478ad43a64c9121a6a4ae911915a509fd0e810dd478dd41c47c8586074c952f3f20e7f43a2e06f320e10992c3d1341dca27a8903a51f3d35891a049951c3dde20f3f04cba52e518893a5570f3bd66e702cd4210f494c512ef113137e892c7412f4f92a46142fb4fe3a899fe0623a91a6d3509b9292574cbc0e297a796612f033a5364d48b449fe1247447439e3aef4099246a8c48aac47512040c76624c9d27da247d5184c68281235667f0849f64a6e925748205423e9a4c93a67a0ab3ecd6561dec95680ef9ec7509289ba81127399faab2349944a5e1edb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x1000c20000040000000000000000000, 0x108401084281c42d0800000000000000000000) :=
  checkBlock 10 10 17 0x8ec8c7e84fa0e6b0726a4d60e117073f6429721e0ff034f916484db4b81e5de9ac3c1170f9a9234be43074190703ac0cef91a5e79206db4dbd407f2e9b71d45887b6d2e0ba8b25dc27987936d1a4c43cc1cdb03d4bf233cc0c4249fc7442b84b7134fa242261e7786910789b8441c95c3cba932f84867e08122cd23a93e5f0740c1164f9f8812248b6d8f30f4ba84226120fd3c97c87838895184665f091125065e0f2894fc1c20c9e11927cbe7e95c3d1354844c3dca2564fe0e89a1e7da544da5e12ea9224fd87b6c1fa892552e9f64aac3841baa94fb6ce512f4f897a46e1728a3a1c21d2e9348ddf197d844b0c4b9ba4bdf693049cfe32e54ac51849646a36188ea8c991469373bbc112a324cab8e877c8c0eaa9499571d4bb6e1e116c308b97a269f1254aa2693054cfde72b05b458e143870a2d3e55827c9393d052e186a927e4621c4c85b459fc5f022d2f55938a970a332f07f3c893205528c9c29f79c84133234f926559ce708309175909f9784da049f22e7ae18cb960e24c39d320be7549a5c3ce5a928f29f0919d5929513e49c4c09f4abce3b2b1070a983c94899793104dd34f255c9646e5848116893acb7130a3a2c1174789a7c40a1c43a8421e56c944b0c28d0208b9faa53e43b6c8783a9fc3f8709fd02a3265864246dcfc0997ac6436dea84aa4d60eac30d6993f9e53f2304dcf4db9f822e428121c90a5c9e9ba90b0cfe0e190a12814742a69690c8c47552db4653ef381ab44ac1fd5325265098788989acf5133a61f3b1197ea0689a7c4edde0979d95a3f054ced2e9387b6c3bd0f358449fd0f898976d8ef054b6d139dc3d260fe4ba053e10f4193d32c31122a44d4cf3b12edb87aae3a09908ca5e76794fc1c4fc1eb213ea12792882425f3c9ac1de5f3ca8d322333d484409214b89e9e5214fd344ba6587030811f93b3f9321d23ccf52e092cfc7e81265b62be7907f92a62db6189383d612935499c92854a566a4c5256da5d570f9180f27d83a127f20eab40cef01e6333d0fe1ea7f3bd172181840cff1d89a0ec32760818da3290a5e0e77890a26242976197e069f70824c9991cfc2641ae4692a43074ba2613b7ec9c466764cc1dd69f3bc4d4e64592606da8c8b9da04a08718e854c7535848faab33855a242251a549e42a55695055cfe3a3be46e90930fafd3a4999e9272364adb4bc3dceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x1000c10000040000000000000000000, 0x108401084281e4210800000000000000000000) :=
  checkBlock 9 9 16 0x8390f41d260674db6c9f81b0c40c34a6c9f6dafc41d3613f130594d93edb0799ff4daa83fdb69b27d4a83c860636dceb5026ce6db49aac87877c6c44c89b6c9f55889bbd6e8507d8db9dfa226ff41cf9968186ef87cecff1b677b9e3a1b677c3c55be409f5bcf5f285089c5d3e44dde45df32d98a2426d120bf499fe7f608671fc7da4c41d26819032e9bd5222e1d72d92c244fc37a45179791b5fc1c44c22e5b0909b42bec9e1273b8784bc250725a1cd0f839d685083cbce6879d69337aa556089cb662a311775a261d6f90ebaba4ce71d70392c243e64a20f1755a266f08ea1335429de21eef2fd0727d2608e9bd365fc9606fb049be6267587cbeceb13f92c0d360fb7fcc4227172cb057e2ac89cb4f911d7d9d61f669518ef3e6268539c8bc0d128b5ba5490845dd6b726ca913ec383a263cc4add61531779a543cdf295c95138488ebac13f272a83ec85de2dd020eb3154be436e622ad2e5052b0b240cf5f30f113968eb25af395840c9492cb5f30905ba7e42121a0cbcf35490f49c1fd365ba04204d64aaa5f3074987cc4c3e6263fdde7d13713f2fe2f13a0c2417f174841d645ade2f132a91720e75c4e132d043a5413eeb4abeeaa2dca1c85de061bbec28909f5bbae271d1464f89506f4d97ef34ee0e161a5c25f21e67f04a9fe3a7cadc2ddf28ea7dd63cc6f116bf01bd2a9b0f2a98eb6d214bc96061de44dd68187f5f92e08ea26264ac0d6e8b096a4b0747523819b6206b77592e9328dcead22e2b493afdb65584854677ad452afcb77f84bd5622eeb5ba560e0d23c94a9b1275694abf15ab704d9555a08b449d71341d2308951875ab434a25164dc5d6f2d0ff4d81fc9b90a957e5bc9606e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x5000c02000040000000000000000000, 0x108401084281f4210800000000000000000000) :=
  checkBlock 9 9 17 0x8b4486e9fd665192114695b04dd08b27a56a5059cb4f21666ed05322943facd52db7ec5c609ba08d9ba8d4a21c3755a52afca34092f23648e2e959e44f422e7b3f8e845a5c9fab4832791795a1d5223a19e2e792321358d957438bafd662965b166479ac8b13b45d528712b8ba3a91a8ddf0f04253255cd64a0fd4c9568b2a642156485673526a90aa6461499ac6d2304ca2d5648d2f5496721708418409c57e730839a843aaca5a08a0d24a99084dc242ace2995fa2e2f0704b9bb4f908040c3dbb3b519671915a13d9dd5d0759c85c243c8783f99d664d8ef47870c1c92aa67a7909da7c97ab89f47936839df2127611b4f43cef3588f09eef4da8c2a69e49612db918546ae51d3c4cafc8c85fc667612f3f958bfad97c2b29909925aa69e2a6bf8c9c41670f9c816679b0c3c9fb6c14281a8cf5522cca9afc870a160a8e33250892461c2204935499cf24cace7a13dabacd2390891ab546ef8e854b6d21091c649b36d5a8f09f30646a305196d4a5496636d7e146811468ea9632fd030cd484a6d7f078bc0c2a52e5991e0819cc0c5fa42b303c9be7aa98e94b87890a36810db509a4376066d891c7549569e47e9de2069b41cad3583fa6d07126a107f4dab4f21dead09b38a5db6a93a8182a3a4bf43cafc20e51bf6922931b1498dc1d532102d9bb313f9162fe36054a2d4a59d25fadb8b817d66569e4a326a2429f12eb33c8b35f9471b0929fe3a83833d6c23646750b390c94dd818565bb032a4b3879ac4188385152a0cdd3594606b59bf57e8b14a2a4b3116bf8d88b8bb6d32ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x1000c02000140000000000000000000, 0x1084010c4281f4210800000000000000000000) :=
  checkBlock 10 9 20 0x8f098c869aef0899f9de0e29156817e7e385de8bab4ce47819cb60faad45bbd471317e0a38ca568b1311071937aa5e624ef94bc19c8f4bcdb45895b054717778b308baccc122ef98c88bacd7e8b11e1828b1172b7797ea389bf42fe364b8156e19fc6d2f038a044390238a6c83278f395a5d52079559c26f44cbf59809b56a064317232e105b20e2e4d5c245cf3386561c26f22eb52ad225d0ad90a2e3e64a898f395837c4d22870d2046e926927d1d358bafd170726a1f3198b8e116f177791759844ca3a6be5179584d5531d26af91122350e9783390eef51b84305464397f1745843adc6ecd411f2b7ca5e23e2efd0e211689898b377c75b61c3351f2465354c62e3e492a26a92265facd56152790375f27799d02a3708e444e7224739022cdb4b966699e95aa992a624bd178c844d0238a2ead41c7ea6b197c93c22e8b779b644c5ba7b31375f291b2889cfc24c818eacc384878cbbc1e63adb1667c9b61e50623b3f1199ebe626166f96e867778478792a526146e140c742cd7e17f1740c66da391319c89e97c975488e8e198aa5fa20f35089cf552779fb317c8779f36b0b3b690677cd4b78c93c2b5f2919dc3c0b743c3cbf3bc17e77a24dd40a8cb30dd87844e1f3d21ea94396643c49d02bf4b9de44c17e2683c3c6ebbc912fd273b2d8a3043aa52e609671d033c3c83a5d524394659be44792e51bce5616e871e63cd0e3c9666f0b312ef328d028bafc8f0b38e92128c8f91bbd360d2a312544cef33854c1ca37ca1c43cbf23e322fc8f89840c4e0f17043d525f3741bcbab3338f923307438dd3e546e1048ab5f21366f4388f51bcd1611f2117e12f1d11ef93a84dbe51d25d0f25044a1cb64596f136dc0c4d897126795481a6431b26d135981bd2e518e6936d8973744dbe437536ef12b4990625d36a911e1de8f6088f26ca36e87eafc38aa49b4bb6cea17ea323c3bd468197e9b0b34d88941e261c48f5f94619d0328c4dafd0246a2c59839b04dd47b6e2e1126ec0c81833c0d468b24a4baa5e6ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x201004c02000040000000000000000000, 0x1084010c4281f4210900000000000000000000) :=
  checkBlock 8 8 15 0x464be5926448d323853e13f1946a2444a6c236128f04da063213989bf5febf17e232892fd462fc3cbcc3fa8d362444651e4651313119449f24ca8d16093359e41acf2bf23c0f396c669646626894f92d0f990c94890935fc4db6a502ca451e44835a7c27e32f313f0708ca2cd29b23e421194f9f414a6b8ba3e2608f609f49b14a40a254649484a6c896d8528814d60e6dc5c45dfa84bfc485259a8818c936f35fad417e89cb4aa1e68b1217ca6cef07f7ca0477a64265de934888ca7c9b2041029b3aa8c08ba6be64f131febf849190817cc843790f838425192dc1d3e21ef949c4c4251940922a370ab40ad3ca7c7f07395936e12fc1f27d908f93fe265f8feae0f987877a06426b04cbe51649835a2c35a4dc31312624e468b95a243230fef945d36792fcceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x201000c02000040000000000000000000, 0x1084010c42c1f4210900000000000000000000) :=
  checkBlock 10 8 17 0x7cc843e51d95c4c83a42b336c8e87faa412f3b52be64223a25dfea93e425dfe48d6e22d6b096da6c7f812ea5a9cd42cca58ea43274c9ca14d938b372c7472bfcf384afc246ef7fa6a2d4b3019d366d52966790a579982919a6720711fcd6bf41d3241c9087f599b651c9c20eb390a6df27d0a91c2f909dd5d52a54d8475ca670ef4dadcf95983f64e9f26e1f2a92d69e9b3bc385de22efd93ace421cb1d14af9072b850f9d8e58e852bf62eb389840822d36b78bc1c8b89720e79a6d021ad3ea51078b9cab35f845d7e8b0a35f8f29b0bf5187cbf4ef35851a04b31464f9ae7606f52a04e507f2fe76b34dd5c1e67127e22e0ee15a93b0d69f3cc1c49b8b89b79a0435a654a07f26c9f264f33b07c9bce20e34f44cef34932e15993c79860a8cbf9a8206aafd28e3b2b3ec640d73b1ff1396a1e1fe5f10e0de8b21e87338db22d6e70c4c5996e3fcb74583f04d9e4de4399cb7549323fc59a2c9b2de72ef8e8790bf459463593627b234fe764fd0f1d0818793b5b89fc4d66e110735bcc44c44ccea32cc27e2607e7f25d673b2d8e53e45a982a305bc4d662ce2ebf4587f11e385dea3022ce335204b78b9e6bf4d8e4918a4cd5f25b877acc4fe3a9ec4c4f4be3e626779ae76102bf14aef05faccceb74dd5c798389df4b9a85fcfe3b2b8ca2424a7faf93e3e4465133d41d0e23aef464f951859c642056677aa5073e642246a93e5b64844fd6683c6443dde10e670ceb354a331d070c1d3e3f9b7172429ea4a6da1e4f632213254f5524851970be626244489c2f91c2890b38e9c2384fe45aa41ad121228f7ca1c2c83be3a4393448e7ae15491f21021d534d8e8385528cc756683849612a924a1526b24489a6c9d192428cb85f31315243d1224a7d245f2db3784f91e7fcac0f9a5aa4b74396c5b85bc4d3edb07533884be50e9b0449c423a892daa53e4781ff25279e66f1d5366b08102eced3e8913b4396ef90deb32d8297234f92cff1bcb30f951966813583ac8c1e709212ff48c9192be437acd367f3c847a4448e732547472870c1d2340c6444ca3409230908f7787fc3e2623c4651f23204d6439b699045cf5de95889c9e122466b28e326da256a2cc19d666dc9d07040a263a79c641031d59a0e42484c1cb30678ea2e89458896dadd7ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x1000c02000042000000000000000000, 0x1084030c4281f4210900000000000000000000) :=
  checkBlock 8 8 16 0x17f1309b84a263957eff04ca95b70f04bbe6564d91617e979d82ce4e792fd330701867f1d3e424ea97ca5e52bbdfa8485fa5c8b839354bc5b96614ae52cedb3b4ae1f190fe518f91d43ad24997f859c9c9b83a1e17e8b26c3e62687cae327d0728709fc9f4084fd05524889177be6262a421d2270be51913d54854c4df2206333b8781ad3e70a2d231199dc3e0e14d7cc4c10e59369273bc36b85f29105f12f838717cc9cea439ca70aa4de059c76770f1330723a84932ff5fab426c9584bacdb697c95fe3e45fb6c993843fcce0ff77ab5b62dd7e8b0ff77a4226477ab48f7ca8e2609f2fcd68b8387cacc7c9fe8b24a2cd7e56b6c9c856a45f23e4b38ccee1edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x1000c02000040000000000000000000, 0x1084030c4281f4210902000000000000000000) :=
  checkBlock 10 8 18 0x2265fc1c17ee587a0e2265fc1e4a1529b7ec6424ef98389aa94b310f2fd67070a5409defd15644e4a5191343ca39e94a7ebe6327d083a1eb39e8388e189b94b33bc2fd67071461deb39ebe63289136242f936d2e36c26c83afe2e1b6714c890a6cb37093c41d7e4491e9145b743fe122cd213e60e5f84bcbd132fc30516419843ca36321ff1346c41c7fc4e2e149a09c3132fd6620f3d1fe8e9c3135489ec8df3311354f966549172cca9839f31944898bcc899138b9667cc248b8f9232891131aaa517075690705fa2e2e6dc241231741e42519b6f911b48884ab4899feb336cfe790ab7c94a7787fc4c465f33d11944cd6a34fa25ba2fc6d87996cab4591e4b0db2ce928d0b39aa42778b3549f3191de232306127fc5c9ebe51608b7fa771313d7fafd66890ef5b87fc4c13c44bfcd6b72ac5bafd1623c9b08f5f936b76d889c24265163cbfd66dd34cb40b783c5d0f394ef030bbdfa83c8443dca26d524f827e2f55599e45b83fc5d1d599060a55493c794f9c31306f5993e14a59c3cf341d02bf166294b37e9357c93d16655c1c8b9f2fda484593eab24617e974cacc8e9fa2cd32a5306767d8c85488daa60e7ccb50f0b7779525582de7f137fc741df1d7f8b787841c3c1ff1b4f96e22e7f9f25b0692d8de6b599fcab1321c2e50ce384de55aa4f92ea2e262ad4616e9f25a8eacc1169b7fa1ee55fcc4798b32a60e728394a2a53861e2dcab08799d4a5b8ab518e55fa2c1762620e8b5f8f251a7c43e963e51d8985bc757eb31c827de7090f95497e4fc1cefab85fa5af325af943e57194486dc6c49d7e6dc5c1c317a4c848991308ba04e1a4c1e4236cf941c59a2e6dd26134d4641e721838449fd3b16f0743df27fcf4558bf89a361df2f27af92ce320ef8ba0e7f9e42d92e2331759a069246c479673d22e9b41c235664f83ea953226c9727d03199dbf416f138b9fe0f28f11784a253e212ff59845c1cef0db8d8db8bbfe9208bb6cb37e9e642233212cc599e48ca8cdb7ccb5ba85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x81000c01000040000000000000000000, 0x108401084281f6210800000000000000000000) :=
  checkBlock 9 8 14 0x44a7c1fadd4956a213255bafc5b8ef8992a5fbecf30954f822d4244d1d7e89dc956f033ed7e93077d2e0627e81a96871deb73ed2a12612b257c8e177bee5e0f54963b0345d7e9b10f1431b2c9f20f99ac8dc246c234fe1fd3e891cf078988bd24e71369d884c951730c0c4b67646d33590fd4985f45c4d7eb30e77781668bd262677cb512112262fd7096e205365b08b224815bafd2a136870bf49846cac349de9b43a2c1fd6e950fe136735bacd422845992581c3c4b6561132d49607130939592581c25ba10e9b22eef1593860621dde599a41fa7799d0240d0e8903bcd287459664aa8423a9322e0620536bf7aa8c3f4a38d8a9898146ef9a9a4438b37781f66afd8b85fcb62749508a308795851cacbf49a54388870fd5fc4c77c5e924752a2348ea6d52a1988e7046a84a6a325c3facc28d26152952cca19684bacc9973cac2a6060a340c0c930b53ea1e1250a6c4ece21ceb584932bf9285fc4d171177785fc4d17968285665fc6c5fc4e62fd12b5997e2fe26819032fe1f251f695a5a2069597f4308128a6c1029ba6932a992c25badb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x20000001000c01000040000000000000000000, 0x108401884281f6210800000000000000000000) :=
  checkBlock 8 9 15 0x25444e7eb31f6bf1668184abf417e4acb68efb44c28c226ab138cc0e3a22692a55197ca7c3bc23e269f255d613f13518bf041d7e853d4e69f59c5c426926e88ebec3f5f31343d261fb1d43c23e1ef923b175091747428e2f093ecf996b6c4f93613e5fc6507498a936d420db54a6c4f5129f044a7d464d8a16dafe5a0a950c745193e4757f1981bcc2943d4e6eb24cdb4792a1192d893ad5170304aa1e36db5f822ebf37c1c43c959e9b69727e8797e93103ab8bf83a7d66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x10000000001000c01000040000000000000000000, 0x308401884281f6210800000000000000000000) :=
  checkBlock 8 9 13 0x73c6dfa89854bec5bc0e3a0deb310e89aa45f949598b754a14db98a2446d179a85ba8c2de0613e5fcd567073ee123f43ee3a89103968b716efb8eaa40fa70c8e0e89be67a45c51887a15666da241b6b78b9e7091b6116b336d6e167072129b49aa6629511781a0e1523862683a2f2d05fcd62f037e859afc950b77db6c28e46930bf36e2f031b60db5196efb41e461b7312fd078bcb612dd04a8fd20e1e5f8e145d3f035184dc5c7eb9c21f232ca4c113039d9d69f0fd818e7519175fa6566f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x8000000000001000c01000040000000000000000000, 0x100308401884281f6210800000000000000000000) :=
  checkBlock 9 10 17 0xb74ac242851a4d96f25226284f59c91284c742d53e21cb73cd3608d9da7c6f2dce159c647c9de44d663e44993e2dd7f09474fd6d879a6c9f089bf57e4fb6c8ea466dace3616e9312ab3041aa48d4f97e6b3ec7996e9b23a136a9212bf2de4a1fa54c7626db819cc09570a0de65f9f60e6a92553609f83a551b2fd662ccbf0a992c0c2d536549bb096da5c9792a40db677893206db4790336d0e226830399adba21c264d6dd4186f44aa4952953e24c499ce6f0f5779fa3751a9f599092268e8599bd527ccf4376128ea6c1ae76890ea44d664d8a143c656eeb08cbe62608c9ea9f73cd473b6cf9848f904d9acbf92c243d6b284c742253e5f9de1ba9f358a50b6e12de762dc874d9f71981a8c518a377952126f91defb2ccf306f4d8b7778976d83fadd671b7e85bafc2dd2a1f671549332509b438519d6994fbd416b3d4185aa1d365b9661ce8f16a9f3bc70a6cfb5189da7cb716ee706ea0caaf35fc660616eb33bc2fe3a4cb6c7789f08192b9e3211eb728c5aa7c464b75aafe3b031266dbec14b258cbe6261e687087798799add69f0994facc0dd41bce0659afe0e16eeb079a6d2a89aa4152eb4f96e48cf34d88f0e11bb19a5a7c7996ebf51c0cf9023e069b92840d6e873cd2a1369391f236eb6c449ba17ef53753213ea344dc27cace12231ea3edde3741ceb538bac89011eb539c0cef3e5d67dadc1c33f499ce39c44c74f94face260f573cd4285f6ef093479de20c08f8cad5ba4496d3f03518237098cbcc73acc4c859a6cfb5b93e225ce1262d53e408814dc65e7035f84d8204e6bf26c93a68eb09039c4d1b9ea245492581847adc7dafe26a1050c6dfa8187dc952d10392a632384b75b639 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x1000c01000040000000000000000000, 0x80100308401884281f6210800000000000000000000) :=
  checkBlock 9 9 15 0xef8dcb440e73250e228d0f7a94a1de814cc6428e3609face62fd899031ba44c4c2dc9f81a8e32e105ba8c878c841d66b78d8465471b41cb320e878a31c33d2fe330373821e1e26e124ac95b735089cfd5213b87c6c0bf5bc3e771359847a6ca90bf4a9124fc438a370a263217f3b385ea9f0a38790992840cec51b8632e709fc4e7a1533d26cbf4264a2d444b84bf8cade0611f031ce89126a104da54899c82253e87a2c4fbed533b0b58981be062dadd2a0bf89c0c2dca934c3d42876dc747d875a7e063ec425664256ee14a84fd532524b0f26423e0640dba448dd4cc25b7230893760e1094aa6d5227e5fcc4fb6d8dd04ba0d3e136893757f1981bcc509ea0fb7aa95060f575c65de0ef7da0c89117819ce2852645adc16e9f7584661e3fa4cb79d849917033bdceb38981371981cdc46606ef20622f374f81fb1b77b9cfb41bd40fe8d4583fadd66a121e3d5de23c23e469f3ce06dd51840d370909f8e8fd98a2445d66548518a992c3c9b44d26153253e56ea110392a6a24b0384b75b63cc27dea39de689c5c22e2eb31ce475e68b96612eb324e7608187a4df6276e745c23dce4f96e7345917102f32dd3703135819ce11d89cf5120f39cc752550881bf5096eb6d7e116b7232b3119598a1466071d027e32898488f08f44b9c40adcf308f20dba2268b44a7e060e181a1f230a12263643d16e777a8c41de60b789c75661165d116093529c6769f026d03199dadc5188c9c51650b9c28425e0f3b1029b8cbce06bf1ce0bf40c0ce7a6843e3b3d44824e1e6f10f3f4d238cec81bcd4213184c8cf36eb6eda39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x1002c00800040000000000000000000, 0x108401084281f7210800000000000000000000) :=
  checkBlock 9 9 17 0xa192c3cf5050cd52e44822d23216ec0c24ae9376063748939d5645d0f59c2406e9d4f381a125b499564742265f1346d031ea3949981c5c24d32448e55a942ff4581ba50a5e36ff43c1169314b034cc9424c972964a50bec25d4a0934ca96067da12f59a82664b0f3d49a8991264fa96426ea2e8ec0c23a973760627d66498449ba91113514948992673a2d0f55c264e710894391649850a5c38a2479b7481845dba44c0c44b9d1699113448fa50a1d6a079ba64a7a9bb0345c0fa38c94dd3a6064761e935291343d667f00faa52852e5ac75fe0e7171317daacb584821d2ea111d45dea7481fe792996a12eff74c864aa581a6c74845dba8589a361671373889042a2517137d85985294cb39dc750987847613252b474822e7a7dc4c9b8ea2474a9606b7052bd4d244c1171746d565a9a5ba07d9cd2a87126b3508b312a226ab59a842cd42f50c222eb79088bc3e72dd3c93113587a268b86ec5d1d819cf3927a3fe2681859c4e2f4944843d139ea242367152966f50f58da0693896a2c7f40e2622f0387b7532fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x1000c00800040000000000000000000, 0x1084010842a1f7210800000000000000000000) :=
  checkBlock 10 10 18 0x142e511944b9c113314f8814d8116e545d2a44cc56e6ebfc1d3173896e08b95a25fa5281eb354596f17142e58789fa54e5044adc6e74a2c464fd2dd160fd2fa2ce527d0645d3508b38a543d5fa84a329f39472adce6e783aac7f82962efd4f96e08945ade763f42ddfe3fdca8b294dd139265ff2b498e70a17e9073f4ba3781cd0a895bc5c8b9259392b0df1724d2f7e88b1471724d6e950893790711783a14e78c92f45c22516857ea7c41d12e555c4c126717f9560a38cc740e3192250a2aca37a927354f89dc1c2ad270908152a0f1909352912156895088907152c65139dc7424d3b4584fa8c424e24aa2d6e1431d12650c9536ff72bec5187daac41e2e7f04ad131b55942fd0fb96a7649a6d2a24a97052cd52b4bc64a31562ad0a499ce035cad17449bb2d39d46fd4fbcc4f840c1e327e8fe27c811fcfd35816a711129f1fea6409ad4a15af313d7996e27ce5528ad6e872a94838e952b9c0e9909c51930bce563950749c0978cbcce25b9842052e839ba529f6765b0e7939ba2447903f3ca7c3ccda97529ac132a59d96efb49873a04ff1fa9f2dc35827e2ef57e9d25ba948987ec65e6dd518a52049514a93095368fb44adc83921528729fd0e13f40c64465ca40ba4955bc5c8b8814b84399cb728c0f3252de428ea04e5529176ebfc21d4a5188ca4b0725c358b643a2e0e9929fcdea51baa34092af34d93f27e9305aa067e1faa344a7c2b51944adc46532232996e92115a99119a99fe0e1d2284ad3a4ff0743856c64f510256c1c2330740b753e3a5192b42932d3f51d4662626f2d74a24226325693b465d284c1d6f170fd4c8fd4f92d29b135b8285368727d2e24d352268bbf49b6ebfc495195b8a30ad37a6451a329f08ecee268cadd122131712550a133513b56c6450bf415a74a4489a6ade0ee745c0c558529135b9273b87824b392982dc652728d3e27f1944d6f3b8188b1fd27049e3296ba6d7031073993b20e6b81a7c899130a38ec660644c41e7703376821199d96c4ee5a0b66f8485b34a2dd2b702256e509eb0743ce62dc0749767e379548f0743d16ab8b8931268b46c525426e9091264252181a664b3508941885237174f9260934b9466b20e3d5268b4cbf424aa32b83a6770352837d5d268ba6c24a939d8850dd35a8e3624d3613b27a244ee0649a0516b77f80998bbf52583a2c2ae4e22f0711944add2745c4c45889a328ea24810a374917171274593e519fa99b5820632830729c63246413e33074f9466b22e7649c0dceb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x1000c00000140000000000000000000, 0x108401084281f7a10800000000000000000000) :=
  checkBlock 9 8 17 0x8ba468f040dd2533f96a8103a64e6f8b84762ee93f90ea907cd2c2f9f2612d87ca470308cbbe06839f2617590f0eb3c92223a75478f987c0c8e8eb899c243875c4d5aef7da4c8183eceb2f1f67921dd623238492a1df274c0dca1171f2ff298ef3e4df031de1fb1723b033e4deeb40a6c102890ff2dbe60645c4dbbce58d889be444d1244df23e61f031232f83c9024499c937088cbe48943bbdf6a30f99e81be2eeb8390f08739c1c21ef927bedca22641cde733ec226f9224a70f27e3a62eeb54aac10f133bc77a8ce74ecab1133986151ba61e10f138186f262899cc989394c4b26913151843c4cef39a05fa45c45e922ae6f54c4c89aac9b08ea2e7f23ce7037588989ca249b8b946fd074c8d3545ce70f6e808737d3493aace7131310e6abb290e81c3df2db1fe8383fc0d079d81e5270f55887a34748ab3ca4ca3309c23bc36e1e77887aadd2733fc2d8db44ca323a6eba4ff40855469fc9b8b81e61f2304b606e98bbac8ba1edb20e206e91e4db8b8ef70a6c8390f465130e70742839b6ce906dd7ce71344aacdeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x1080c00000040000000000000000000, 0x108401084281f7a10900000000000000000000) :=
  checkBlock 8 8 14 0x36c499161173b599570712645845c0ceb077a2e771359c64388a56d92610951a349322d66e911e0a3819ff2344c1c27930916b39e83860675a4c27e06879d655ace0e9525a4648cc4d1626b19759b61b71b0ef37c7407337c75b659ba69a09544ccea323c36d46b503be5b3d0b33594628d1352c64a28b9d91d1078ca7b13011e268b8187f9addea307ea12a33588ea5428ca31345acdc20e954a26213136d9cc44cb327a2d568905abfc244a28f06f4489175a0e950aae98184252a45c0d263584491d496068b6d8db5584a90975a7c9304b5525d289561bcff4a8d674a2d66ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x201000c00000040000000000000000000, 0x108401084a81f7a10900000000000000000000) :=
  checkBlock 9 9 15 0x1210932ccf289c1cdb1f229af990a120de8123db69b1260931fcb7473bd661bcef4d8126612dacc479de9b22ceb9089322c21e5d459d68eace27190f98786dbe4ff8984ee1e7fc4c1c26f59bbe3a0feb31661bdde9b14a870818b81fb47529748bad51622eeb0ba8b59c4c43c9b9d89f44cef7d916a38ca2413e6f44827d3b2daccfb3ac9b1213f91e1c28bd1cde8b838206b27c9a42cdde8b20e41e467cbec5183adde4149851c74f9385f64d9e43adde23aef4d80f3234d916e1599be7a0fb51c8c8b0799dacc48be42ce470701667933d7cde459fe9b92a5441c9ebacdb47966494ef4d88f09296d26519844dad67603be7a7375a3c1b51e1d72177a0e9b3a848676b311689048cea6d92852a2c52ad6429b7f90720eb320e9b107459b620427e7389b6d1252ceb59883d25370909fc1e8226e32e50db0de8b478eb22d120aa4fe0f4108b3f9466959847c1d372d8bba49083ae331d07da1e32e13a424a7f4a84ddcb4d7493f0940917247094e442502e907145843d364a7dbe52222ee921c4fb6c0873fbee8274a4c7482ea54425d2813facc27ce23a87cb6ce92a83acea7f43a2d523e49122420f090ff1d44844d25a5c2427b4126b8447a45f28b0919f26da049a47a6c0e67f26cb62128ea27171133bc9ae145accde1528f27c4fb6c919f221c6d8da8f12192bfc48a3aef2986d3bc48be4de9b0474de9f2d89f758779bd36b33c891a3c9f08943b6c4250245e0e475d61bd128b020e4f2e9cc8b48a6d6aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x1000c00000040000000000000000000, 0x108403084a81f7a10900000000000000000000) :=
  checkBlock 10 9 19 0x10f0f1fc4a84a96c3751e1d2b544c3db606b11d89b6d6a8920e957da2c13c87a5516ab02263283bed169b10f3fc4c5fadb4487dc8c9b22c35a252aa308b3f822d2a4483ca8c8b74c761e022f2340ba48935a8c7f21e8b7facc45811a9b8b811f41459671783bacdb3fdd27d83ed36a32ac26d2a1f71d778ad4fbac424a6db07cbace21d2eb28d2a1baa53faccf22369b083bad1ee90f21568bc243ecf31b4d89b83a5445884c5c8bbe4ef759b6425f6ad4883e55a41d2afb1174795adb052c1cff3f8a545acd521214da2c83aa44d88d59c64db01bd1f177586d6d9de3ac91c1d130fe45bfd66e927a3847c9137f8ff74acd163c8792a4246758489b8bb6d1edd2267f93f1f655a2c2a516b3839461e42cdd66f06f48a2d369506f7594622655b746f45851916fb11748badf22768b0f9489d2eb28dde044cd6ff519d63fa34ab59a24d32d08b9cdd622c3cbed3655889c74f945d6609ebe5f68b01ae9af945e26b323adb0ef399364745193e37c65666d9e41ace627a7359916519b622c1673f278b3379cd0f28e26ab448e11534ee0e385128b116eb10f9eb6c4488b43df643e0e75aac1b68945957130be13679385f210f35aad12a313d89841d165b9d9310ff0726c26e42ff8b8226630f22687a0e6f55acd2a070be52afb102255169b1f675aac22e8b2ad1242536db11e1f2fb36d1655c4c117549acdb7581ad56a93bc3e612db4488b36d36730f21fe1adf6814d8a527c84b6d12a309b84a76226f943c0d28b9ebfca244d561fe9b8bacdba8503fcff3b424b64d9c227e1253c99d670f5587903fdc2dd458f23facc1f30f59aae2612a156712b5f28ec4c479570702ae26a9979f21533f0ea9f91c25d643c1c255c1c2d956f956a2c1fe0e3755a47a7c3755a23a47632489d48775946374f987bbdf693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x40001004c01000002000000000000000000, 0x1084281c4210840000000000000000000) :=
  checkBlock 8 7 13 0x23547133fc22d5e51bccfb044a324a6570f08ca3497135195ec70fa26a235870f0619747d9bbfc2051a84c7cfb44884a343ebcd0f57b6c1e62621e87618799e4873e861a330f2265f88ca5d0f6dbfcf34290f11657903130c312eff34a1279b6c7946acc4f5666d844d12ff41c28db6798a350895c4d6733458db8484bcac9b44ca30f34db6df61238788b7faccf336c1e67f99a1efb31d0a31c1be4625309899feb3051a8516f3097c3c44bfcc622de6db06da24a1999161fd465bbed1aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x40001000c01000002000000000000000000, 0x10842c1c4210840000000000000000000) :=
  checkBlock 10 9 17 0x2941533579c1c36d4a25d668d04dc9d521b72959bf431c44cdb96aa49b0909f7c81e6453fb6cf912d7ca52e55287f09b9d883a7f339493495826e7ea4b6e52fd54bec36c89854bfca0be5b6a5268f9045bed3e57c4d2f09b7f8c721eaf21e4baccc63ab6d1b25129729021174748cdb4251f3fdf263909212db1e4f9578f91f27912edb44d66034bfe92db063a6db60c76dd0e264ed2926df670be54a1ca31df20e54598e4918479b68818f8a31e61e6814d5b7091e55e8d09b09b2e9e6b221e61cf5f2213130af319e6db24a25dca7946acc1ff49619e629af3093d65e63ee52fd3fc0e33387cd5b60a3919c36d72857bcc6d849de6db22c634a5f6045924ff3b61db44a586fd7ca96327d01f50270cac46b6ce511f44dfa234b77dd243edfa44cc33ed1ac9518648e73ce9272a5c30d2e8344d6608359c3d07087a8e266da2c44e7688843c460e8e9c2c3091d268afb54809779cd4be25c3ed2efd6d93d728fb082c4dca63b84b71f6fd3a8c34d48103aa7d86e546a8c12ea33a85067b0f0d651bec18e8389a163a30c9ac3c3fcce35a8d1f0c3459bc51897c1cff61851c75b67da5cba22c2526f99b6d1316efb1464adf66d9d5fa1c33d18ea336c5184d38586e546aa410edb30cde054c3db65fccc4f552c34b90544cbf459130a98ecec16cc7a0bcd0542836d929746ace6212b7e8e161a1221f2926a25dfe47872c4d7e813e81e6db26a0461b951a10940b6e3e5ba8c49cfa1297e91b3338821ec32ea5d0689acc1b72728dfa46844e0e8d618a4bf5f626a5d18684a34fd40aa632890c72a4899da563fc31cc20ef473e97ef992843cf95498e5d03fa1e8e7d458828fd63c4c17e43b9e561e44fa343e4fe7d17e17e839750e8b89ccc1fef948cfb2559814a9f9591d89cfc20e6f2e946c717e0f29f1fea35485fd2445c1d2b6381469795d2418e7d52947197cccde60fd4b916bf0fd11e79c4d3e27c87a8c8d95aa43f89e9753e5b84a56e7f22d0f8989749c43cb645cec87bfcf32dd7e17e5d0349fd52799168d0c20fe61319167d51be4134ea3e83fc9a6927b1d0d28d08d2d9f54614b2d07f528733ebe51d5fb95f60f2a50a37da2614a7fbf5162953ef911d3c845c4c4ac8b9ea3b0f4389743c43e76175f6f909787a267d90f51cacea44ca31d51aa909f839057f93b08b549643ecd43e8798cbe41fb0521e7a25cfa46cae1eb313d9d821d073b8ca4a08d459533795820e5e5d83875415fe2cc8290e8b0873e8ea46a8c0b73b8793ea989b1d86a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x40001000c10000002000000000000000000, 0x1084281c5210840000000000000000000) :=
  checkBlock 9 8 17 0xbf63a44136eb7ca0ea50426569759863cac1d69b7c883d2d6679084c4ceb598eb4da1edb57a3489832a7d6e116db5583cd96610f2a331d1a29451adc1f6915597edb1b6b306d45986226c32acbf83b1e6289061a7d6e166619b54a10f92abc31e1e18e57c3e4a18f0f45acc2cd2ec346ba4495b636d1a368db0db3a4da7cccc30a351220aeb0849e72b5fa0ab306d879e6db03ba964a45a12495d687be4e21d48920452a12f925a0812c99c2fa2d1f87b6c0e99dc3cf345884a05f27f081848fb3cdb603ed3f092c925f28d5187c9c42fd66f30799651adb07ca56eb08d98b6e1e3e5e60e70f2de268b1116d9f23e444e1e7cb6ca346875967131133ccf959afc0f393be50f2ab6ce23cd02242eb0715faccf303ac452f4a61edb30c94235d617e5920a91a048d59879c9df309578299f62bde661a040c6812d86f39a348989708b1ccb28fc3c89abc2bc88c264a3cd167dbae5621e811d64211384c95f26b07f3792e75844d668b1cc39e567cbac972a884bac3e4a67f1cd021f7311867336873bac7dadc2565f3e61e839f6c33aa1c39894c4d3e87847bed0f12f92c25d68f832d1661c3e42a4840c25f2a30819e88b7583aabc46846a5d9611acb33875579bc1d4a617d462628d2627565a2c1023acfe7a1966722d1398b0e1e79892be430ce64f9966d7db6d52ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x40001000c02001002000000000000000000, 0x1084281d5210840000000000000000000) :=
  checkBlock 10 8 18 0x21e52b6c28d1a36d4b593e4534fd8386da5ca37d86d9968d3f47cace1f3b07d9fcef3c8ac94a797e843dde72c4ca346ca428e1234824a5d0636d367523a468c70a37d8fb89a7c0fcf30f9d82056f2f48c41be418eef7f8ef5b9f2910b74598e32dde32d3f7f8971b70f28df71d3a82830f8e9f24d1de43cde41cfb4b8f25d4381e65a65bbc9dc1d11708c7146fb11336e3a4fe8240c3c6d8ef5b80b6ef89d05fe43c25b1377a7f4106dcfdfe87863c3e76818e9d43ee3a2dcba16c87836cbf3f4b9746d40a1c8391336c6533a1221e639ac5ba8d1a1cb0f8eca432d4623b3f3bcc722e264ec4fd8e45c4e0ee198828cea81081a2be428d4a146a5948a57ccb44c497a1d13409457c83bdf27fdc65a5d14a227073ee5240a3632890e143cf221f29518672dc9705b8790f63a1c31e1e7f84a5f72d225dea33a8811c279039cc652a30b20f99ecfc9a1963951826a5cf2757e8790f2fb43c4fcaa7e83299c9f06723a5c8948890a5ca313f879f73d8e877a8d0f5b9d418e6f7e844656fd77834a2e0e0c79da244bcac25f3b9e91183a2e1e27f0f41df6870de0979fcf60e08745a7f31878f977b84ba0ce4a43797467639171301d5970f0b2ef31cce45a8d1aa12be4cc41b1e5e2429584fa0d8f2f839dee92262232b44c89cf5196d9f6197073ec90846cfdb70f3987fa6c1d626cb3ec2ce268d3f897c1ca31f6ef0cb8ca4b0f08d938b605b7ca5e839ff334583edde652846d212f9518811d47f1428707f9490ee587c4c362244451a4487f3b21e0f94fc4c08b2c99e570f0fb2188b2cbbd4605939a441166f87a25b72913328e2683840a2e1e0da7ca4489378ef11240c3cfb50a1eda03e4cacb899f67f24e7f8ff3e43fa36268b1121973f0d68990eb3a5c3d6ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x40001000c08001002000000000000000000, 0x1084281d7210840000000000000000000) :=
  checkBlock 8 7 14 0x1c2811c2750439b691a94e2384eb2d12332d13509d20cb77be479a5f07969741d7131ac41b6ce24c5d26d038ca5b647e4644e0edd0db3284b597131acdb089b6cce96a0e7a75875c1c4b5ff1348dba41cff36c1feb33a4d64bce944d966da347fc46661d2750535970f749b471048e1ee936caa8d256919b675b7498a2636dfe1e68744cdb3a6da046accaa6b2ac98b6d072d0e26e91a174dd0592ea3566af929bc2524d46a5a1e6287116da272d0eb3588348cab8990e6da226d928db28c4be4b1348c899fe92cb4494de8d8c836e3e419564acab91c4c1133bcbd23444da256758e85d23c2e91e419bd1aeb11a2572f1fc4f91395994ea25b2b2320dacb75cbd2792bcdd210eff0e1659b71312f83a26eb051d0dfe0ab91ba48736dd751041cbcdb1c255c8e2610e55cbd2936dd60cb9798ce17fc95bb09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x40001000c00001002000000000000000000, 0x1084281df210840000000000000000000) :=
  checkBlock 10 9 18 0x3bd570f1570910f0e2af375560e6ab28e1206e99dde0779fc3cf955a246e9c2439371ba3fa6f3f39dfe1ff3f39dde37456bfcab3e4375fe214dd90cec3bd56e787acd1713088c860e1e491c4438abdf226f351ba73a7c87bbc438466433b39e1e43ddeb3087996427784898df2739baad458236325260f3506d226ad92be612eb20e7fa261ba794f8a1253139387fbe44a4ceef0ef8990ead45843b748922c08b99a1dfef90b645a22ef3961e22c2ad1e87077478ad4fa2287be4998a3a2e269190eef75813e5f9b994ab09698e3add0919ebe425a652f9290daab4890eef246205fe8787fc8dca0892e91a32d851977a8546fb050a45f20eb2336e1e12925f0739cdb3cd2e72ccc41d1a4bce714d4a666db4b81cf292ec4c3289ed3512468ea92b6cce25692b6c8cca5cb0f3791f0977cbac0e5939fceb32c4c0ca4bbae5e225ce7fa8e1218c3fe1e234a112284be4e53f9d7130637fa1e4f89bca5de72a8c1fea311a3a8da448891d4e30f3393e1d473224448ea714bb6df610f2f9bc43e862330f1fe26939de7113b3cce225f0f3cd227fc844860e93921799fe2332f3fe1e489ac245f20be653743aa5ca5a666f879fedb28c9d887ca41f27f48cdc122f3ac933949f2711f26b8983ba44a15187f9bc9dc3c27df60652fcec4dcde6eca61e71224a3046ced29879de916ddb424b0f4665e7989bc4d0f7c84f98e423cc849e6f93588797d4677bad1612e7943c879fc839ca778e1918ef6d83cc9533266e72961e64a1cb292ae66db0f2729fe7f878e71c2ef02ae7b6391855a53336dc3cf34b877ca487b9c8fbcdd66f1b624f19374ad3a4fe3cdd67fc2441e8e739fe1fcff799c20fe65107a3ca4e70fe7fb843f9fef38993b3fcf335843dbb293cce10879fe656e83797542693c9d28b5980f33f8fc8c838a5c8e1e7f1073fa1e77bac225561cee93f9ba1f2797595b09072cecee21ef9394fe252f93bdd6fb02eca4e21dc709a438912911192b5f277887b75c26b3a4ca1ac94b741f313948eaad3a51a0ef38967190eae913e4f61e758e17ea24878879dcfb9482acfdfedd3ca2d6ecb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x40001000c00004002000000000000000000, 0x1084281d5211840000000000000000000) :=
  checkBlock 9 8 16 0x3e4077cb6668b7d9130fb3fa1ef91f626df274882c4d0f45bbdd691040ba474bbc45838a2d22f975abc7f8fb36c1edb6739396e0ef293f883a5f133fcfb252b70f9424a3c16261565bbe5f72708ccecff8985bbfd297d89da5f196dc3d160a4a24e3070f9a1a66f324a0f392a84917c812938be64f473fdcafb03ce52714892f08b99bfc99bcc4751938bed12db4b87dbe52108192a1210944a7de608192be4a3b95f7190fb849161ec8b1cafb3cd427f5181d33b839ce1ec848c245ace26464184bab37981d2612e8829ecf3399f487a2db68103887c9c4bb276d9e69157afc82816f2f8cc3cef4087f8b787c949482ea2d1a05d939fe87a2cff13089a2d0f82895c3cfb43bbd2217e6e9fc8d1b6912841fe8b7ca1e3e4a1c3df6ef040be61e3e4fe6d8fb11248b94db4687ca241428b2c8da292674893f29088a0494a44a187a1ddf6d03fdb659122e54688b36c3ea3411a7b2c8da1950e3ba44328489ecb243d16a177c1546c3129878ef1b4871840b267394928d5192f36c43cf94586da7df684c643e5d61cb27828f90e593c3cfb6d9c40db2a9f6921543ecaa7d7c9ca8d1296d9ca22c459f4eb7c8f9828db7dbbd2e07f8ca1c1de7d7c8f94a6421de4908b838f37c9deb33950e82a5c0ce6130cb29083e98dca7c88d0e53e4be1def93f9f516a3508eb12f44a5210e55a247dca546ef0675591a12977c3cfb4bb6d0906d9dd2e458fe2ac871293390f45a8dde4d96e25e87adc4bd2331bbdd6f907f4bd1f1f30fa18a4cecab39d2912987a3e6b12987b6e4e2530f21dde4a47ca1d095bb9522cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x40001000c00000002000000000000000000, 0x1084281d5215840000000000000000000) :=
  checkBlock 10 9 18 0x38bcd130fd44c3c25e8937626ef06e9c421e7e7d1f87983eba60f2f3788d1cae92273187ccc11997b2e1e79897bcc91bbdf241cf93bdd66ec9477a1e1cf0f3bc376523e4f239c1f4fe8f9cf073bd0e74ccc444f93487f11983bcc79b84f22328711983bce421cf0f74c944f83ec6407943cee7afd879fec34b83e626cb3ace90385f24d1f27d43c943fc7fa1e7e7483e642873a64a4ad869711346889c1d8665841587071fa82bcc9d9870f11379a0aff15670a0aef2e8839fc9dc3cef1dec307f83bcdd209b994fe465df132569dc3c3cccb92bfd0e8b63acc3e4ef7580ee4fcf49b7c9deeb928898469dc9f7cbadf6618929dc61bf4758ff7d9865d2349090f61a661238c85f19d123c98c4b626919ddf6ef07f9df237db9546b709f7d883883ccdc282acc8384660f3343d058989f7d9f51624b0709da573f92bcc0f6f945919599051332fa7c92ace0e7fb0c9f8910fb190ba899a83fcc6799164d13e409167d7c89a95443d277c9fe7d72bed2e1277d9e61f43bb0cf325afb3c89bc3c1f503133ed16f904d9288b1031918c40916e13e87f98cb77db9546092d7d17071f21f25d70a5e22497be5fa0fa1bd668b10744aae660ff41d16b3028e767d7282767d2eacd1655be64b130715587d09d957137ccfc749f32d92bcd8ebf0fa2327d06dbf516268a34b48b8ca249288ca4a6f25eef4585d03bbbcfa8b43a85560af7cc9441e671903fe666f1497e93b8ca2e268904b5f2eb439193f4ef21e7f8ff77c4c0bb258c877974e13ea1d16a15981e54628dca0e93ea5db65981e73f94a84394fb1963ccc41d5e146f92cc143199f95ec7898e11c2af1fc9128c3855e51be41c63209db867f137cb1de610f3ccfa7907cc7cf2af31db72507f4752e4648951bed7e028d3e6da43193e942790a38ca2451883a5c1070f3ed2e17e87be547193e88d21e1470f41d8e45c651248831e0e7da5d433b3a43e42352e146f9396327d3a4f21471d18e0f9b69f48d51c64e944827e0e639f69750ca586a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x801001000c01000002000000000000000000, 0x401084281c4210840000000000000000000) :=
  checkBlock 9 8 15 0x1b683a242245fa6d662cc164eac728d5224b035ba54133258189792588946a975bd436cfe1b675252995782529b0dba3afd2b2546444a535d599f436cea089db553291d631d2b949b6950db2cd130598a322bc82acc06db2c160675a6c36d5e519f5070ff8382de0675ca5369592a341c23e60b254692954843d049941470c651213282accc7051a249982c0c81aa5ea36c184ea4c5128d0f93f851c0e0a9487a9fd32af129324da24f054a4fe12726a65294d8949130546acc26d321239592b7fc0cdb3aa52a90b38990521c16489519ec82a6e06b74acb41d55216e54c0cdb1329b1b6bf4a83e9d45b85b9b5666d82fd6e6d9476d5150254a26331d094cac63c4d6628c448a33ad1c1d54723125549665fbfe060c797c644ae524a65e2664a4ae1ea97581d55e7125a21e3b19234578fe0b68951828d13298791a92aa5b6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x801001000c00000002000000000000000000, 0x401084281c5210840000000000000000000) :=
  checkBlock 10 8 17 0x73c14448fa8c9ba12a6d09b4a9f470b76c61d41f292cb47e6d129939f4748e1899d63adb6dd3884abac75a6c4952a7c927394fa07f3aa55ba71578eb3fc70a541de4a6ec4c51e4b0559b1c898465ff2b04acadfec759855c4d031667c8b33e943465badb57855c4d46bf1198e929384fe6e92e758dd06ec8e1eb3095369f23889559c0c3e61e1f30f28cdd2be26ab1563e4e5878e9254fe6eb2d6e1b48d0ff3688941c899b73196a551d0cb98a0e1470313665a64ab91891b2c88bae3a46ba42235d75a06f507fa559613255aa35d7592d02ad326d3ba5491b76261972319697091a64da46bacdd74820dff3113388bacdd6dc9444e528e8cb44c95ba64627f1d4c494a4add445b70f097cb513928a3c4c46aac25aa344b2c252a344b6dbaf963aa48989484abe4b354b945992905f40abcf6245368d819561fc1fe9795accab25228dfe35c0d7e04a4de638990ee5072c3c3e6527f123879bceb898379cc2ccde7f9ce6e9fceb4aaa436895bae5e12395c3e0a970466563e5ca65409223ac0ea879165625a7521f2927df26509f759ce9754a8d96ad08d2564a51aa931eba16ea931c1526d5596e759691d1298eaa49107ca6d5e59a343ae3a4684daccab0ab4dc748d6389b41c26d66264a375c7448e0e8d54a544b87cb1d224a8bf17e82b1d6649c4084da058e26df29136c7c8756da268d579f64a0b33f96e2632f0953ac8d5231c20a6d9d522af2cc953ed74918b373851a54db264a905b9b6960f6a34ac8c5f96e598a34ac160675cb41372b578750a94a9472981831e52955981add7110a9579d5b68d7a839d9632e0a5facceb04f9b60b0310e4b60a5fbe4255d620a9709546c8e060be3fa46659d5f2a303abadf248c7ca4648e0a81129898813e60a9f81894c4c1fe0687c1566af07f9192507f4cc8d2927e061474b2572f39c18cea4cc8c9f7583e4b6919d6261d71312339cfe75a5425cea495f2a365aa55ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x800001000c01000012000000000000000000, 0x411084281c4210840000000000000000000) :=
  checkBlock 9 8 15 0x829edb67f03e9e5b64db1c6d8a12560609a1352a7736dd61f27f40d7e1e4206bf324da1fabf30a551909517e9b8183ca6cfd1fdd60ff2d6da858ea50671072cbac95b6d2a12f759fe4d21c3ae0e03f47e673c8de6b81a5536a90dd5f86b123819d6c73941fe1e4f6064de326eb6cfa0f57ec0ceb36c4ade61faf34d881a6d079292b0fd43e57037a9e487a064a60e1fb0343deadd06d984fe40cdb37afd2aaf05f1bb033e8759f43bb947f83e9dc64c14ff4a84ac3d051f542db3f85fbcc1d5293e89550be4c712a284959ea326e8bf1ec4a92e5fcade625add3d5197fc0dfa03acf61e1d606c9256294ee4adea7954a8c0fd879e49a1e5d65f837c14db44cbf4481ad527936cbf1e6226bf63b85ba10f549364d02fd2e6b8e9368905f819fe87b750a508f51395798f3d1131908c9b512fd1b60bf929b58e428919e4db272bf57a6c1ba89afcda2252ee13e87595ef30576386f5787b20e81b243d9bcce9b06d43833c7433a0c20eaf269bd0a136670671ac9aaf3caa4999fa1fa7957844d7e6d1066763b852ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x800001000c08000012000000000000000000, 0x411084281c5210840000000000000000000) :=
  checkBlock 9 8 17 0xa54d9470303fe5a797c87f1193b8fe7d07cc96068ccb41f2819e4e28c9033fb754adb20643cff3adb6464194f26db743884f4ae656e86ec3d19749b6836583fcf3030db81c6424a7936ba5361319eb2c12c9a41c1c24b92a3b233c9926d12381881cb5b6a51fa83bac388da197073fe764752987b752aa90519ee06206471bb0f6d9d619481bac36e1e2472b81b75074a81027991c0ceb4d8f91bb0343d075fabc0afaece4abcc42548998c74e105fabc793e85f95e7d0fa899e9210a344cc5fa1b6672fc5fabdbaf98984c5c32513d709faf9091a6c919de4a07d36c94a17c95e32d2eef36e0a4c42aa2494912a5122f90a13a4f2074bbe3b434a83baa457bbc8951c8c7c877368773eb6c1f42aa24793e4aecb878369ba6703768267ae8c995cb43752a9a86ecae5ae90f93e92a968749c41f2e13e943250a5549c24da547e79039cb52a0a63890cf21e52ecb25e4d43c9f49ab75d24abac1d69b33abcbf83aac4c4e1369053bc20b2326cb4e10ab3aca63860e1de57659f483a1f191072b8ee0e17792cce0269565a5765877c74fd52883cac77aac7fb2c899dc3ba5cfaa1246232af819c27e8658cb8c9c2659e865cf626dd3c875c4c375d70306789913659d73b12b4b996ff43819289989ba4ad56729b44159620acb32891bfe0e79089b9487b24dd368729950a87206af070c4c964d9d64ac9b41c83b855609ebbcf60f33d4dc0d1343c2bd3670953079199d2a1ec13b70a54af07374258fd3dbfc55c4ca1c0d7eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x800001000c00000012000000000000000000, 0x411084281cd210840000000000000000000) :=
  checkBlock 9 8 16 0xf943ce6e5072ca61e3bcfe75aa421c72c14da9724e4cd3b2772139c91b944f5428c9ba790e1568fa0e53e9be421423e9bcf24f4379d671266e143c1c2433b3582b5ca711129e8fa56bbe1f054bacca320a07775c0c41cfecb25d5227f2307d48bac27a7915a3bba42b59697c14fd77a5c1b73d4761e8982466787a55527ea8d560fd94c3ca589ebd41b4d63d556952b61f231038e9ea21c77569faeb0f5958cb839fa1cf333f43bdea1e4fa2a55b0f9ea0610379ab6422b44864b27056b2cda90a06ef3f60a9759874c9c27b0f9192b819d6ef36c6d83cc8e062a60e75a6c2948193d1e646759f64a13d4161f233acdb7aacc3bc9b4082aacc25ceb3aaa4d620675bbdd20c30512152c0c828b3779530f3adb6ad57b243d92b1ee0a13952bcc0eedd232ad285e72b8183fde66b14205556a24e20971921e4c5fb396ecad6613189a947ecac37626f90295bb3531874d6cdd9592e3f86ecadfe11d7ecac4adfaff3cc0d4613f839baf3097bf55626c3d84abf49b82a273f28c3f60a839472b79be42555a1c6267e9072562560a89d1483a0b210f24ac9b9ebf5e687acc7487ecf52a2cdba037a567ab34dc0c7ca7e598b31661579e9f448ab5f32789a322767f879271e63fa947ca6add81b6d5ebf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x4800001000c00000002004000000000000000, 0x411084281c4210850000000000000000000) :=
  checkBlock 9 8 17 0x1d6f31e72121c87c143be527c881394f95193f0ef75946f9123949137cb9522ad1030fea37ca0e59820af99dbcd2e0e14fa06f310393a8c2527cc4d030953e4c2db3cabd4a27b130917294657ca4244e2105899b73d9389770be55abf1076e9d61233f7c889be5073c87cc141fe493fa1c95081a0a531c9968390344d0541cca13743246cb3d5fe795983fe065583964e3fc4d036dbe49703fcb67989acd7e07ca1c41e7ebf3fa8455a927082fc7e951ff210ef38626f9308ab1562adc26dafc5997f0f26cf507f6da470341e527952b1c91881afc1853ead06156acd2e25c8187f6d9e420a83c8cf220f3548aac89a0604d9fe0e299e646b363848dd73d02dc8c77bacf327af9a09e431cef40dd6e9079d0431a7679bac8edb053758759e73d41df241cf31d27b40822683c8d5681be47b20e81bad8e129414c30310740e5231bad3e9102feba719487b053319e6f930a942a89f6d80fe9f1eca4e2408921034fb6c599d721204c2ad57b2412aaf0eb9eca51a7093627a8d0a336d8e1ac9b10394b6d2aaf089b84f26d8c743c3867b1340cdb4aacc1fcf99487cc4d034aa96821b6eb1296d9d70f25217f277c9c3130b34a8f9518a528db7033d85198e70c4c4dc0c2fdba0eb037cb6dfec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x4800001000c00000002000000000000000000, 0x411084281c4210850004000000000000000) :=
  checkBlock 10 9 17 0x22681a8c0f981a455ead019d66ab8795e5182bdf2ab898569b494be4b381aa440c375d2af38903206a32ccdb0dd599b6af3c851b752948827f3b79a5c4ba8d4220491081a5ce240d2329081a5d424095e0ef1340d22f956afc070c1de665598dd21e43d07509fc123878e1839e4db50acd522cc3ae7236d42949f2a3051c3dde242ef1c3133fdf2910eb0eb91c4c977c891c4d2128c1d4cedb87aa55acb22640d221665f9b47fa52f525270b74f21d2791ba910559e61e839d632dfeb30ff8195643c44cfef94c5b6bf5087aa44db44c653a4102551f2e132832922a12ecf42ae463e60689cb4154791d4e132897749033adeb1d0a11967a0816da533d879ea08141b6d23818a140c50b2e0edd54b1c0eebf3884a4f31d25a26cb38ebd552079c0d07389345495d0653caa5eb1d3a54a03cc8d52b328c27dd225eeb1ed361c487b6d66af4692f414a8a5aa306dbacea3d889a7c4fbbcb30f359afc26f5d87b6ce2af075b6dea262f98984a566db48ceb878871e6eb25d233e606a956b24a080c7819ee526d2531d52857c4cb31f3050ea82b6d1a40c21dd6a92cdea0af2a6262073d36d6683a35ba474dd0db3f9ec1fdb6ff026e07298ea943e60a0ea7f6d87551a3542c10ab3c8f912a38890bd5ba7959881838c0df270cb4384f212e799481293cb1ce34303cace26e17cb757e49c7cc841de2adf3130f70351adc4ed2e5183da8c9796afc939079a9de0ab529e42347f9ea272905d9e91af959849df31336d7ec7508af1fe70afc2ace187b2c57857c0c81b94db5f8415de6da84e565ca55a0eb36d0f0f0bf2dce189bfd03059c1d1a17e6d4f43ae0e8d0e53ba0e5f9e52a27b1d3749a92a8d50ca42066d529c211aa520ee14a89ccb42cca683a0a8d50be5821c47a87aabe3aa53041eae9578205ea791eadb44d6665a342fe0677a4211adb27c812954613e599fc6d9d4415ea812763bdd620443d02b31d4a56d98c1ed3e59a5d5ead64984568b30ad59bcd0336d5e3cc0fe8d50887b74953ae7a1e475a560ea90ef87859c1d1307f728e56dc3d52153072430f4152ead658598b30f703166cb56a5c1eb3d26a3a65820695969ea4d4744aa34cb59840de66dacc36d1a9f08d4ba1ecb56aa41ac445d69b2cd523d481c754a089acce279206e909abae063cd66db4692e166f327c358f70307c9d487a366218d66db56abd920e1a59e441d5e954141eeae999290a13acf44a4d69509b94c1646136bf7fc0c978f94f91110794b9d662972981bac59875a6cbf1034d97eaf4a887a067fa54dd5482a9d446acc9b073818febf50b6d826f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x200800001000c00000002000000000000000000, 0x40411084281c4210850000000000000000000) :=
  checkBlock 10 9 17 0xad5b874b6d7ee53244f47ec867616690c1d0f3bd5a07944acc74ab592089464e3070a5958ad285e70306b95acd7e971b6778db13e12346cb606ad6483bd431340d6e1ff1314a0dd4bcac509e5e7035fa8c8187313b6ea95b62240dd8999d079da5675a941e483bac7f12e3e4fecb3fe7611d32ced0ea15982867b1308c9d2714683cb2e7a25e749c5216ec1cbf08ea2495528570832ba34bf21d1d50c3d56c712a1fa0734fcade61139e9cc7f6dafd420f336e32710fe07f799e48d4f90e10f1d63a841c2f53c9f295528958475e6fd2dc8d8198e10246c65b68906e9fdb646a8431e2610496be4f53a89e9b65fc0de6955185fa5420e714f86da3479508e4222899e9277a9bb411073f98eff0719592b36ceb5085ba0c7f2fd2a870bf4b84ba24dd468ff40c2dc967918e8912381be52ae159b043f50e04acf4cf0f222143074bb84eb5490f256779b612ae7709e6a90a913d39caa9f0e743a42b383a1e97568890cb27d5a3ac2250ead59a5c32e1e21e7cd94cb5982cdb71140c9f7a86dacc9b0ef36ceacb56aa59241ca55f81d53e4ac0c0f339c76067fb6c04abe536e12fe0617e9f0f930a55e6a504b9ac793a9e627aa110350bcdb60cf031b6eb27ae11b6f34daa411d3892b2b7393627aa90957f9fceb6d9033e495046c0c97acbfce770acd826f2423f50e0fee5059c4512445f29711a77a8d5a03a5126d56843ab566976493d0a18ca423252f07196294e98ea330f1234a895123839e443d5687095919fd4a7f93b32cab10f559fe8709583a267f9fc9090e9750acd8e2b4205e62b4d703256b303753e4aa94f2a311d5587fc0c89aac9fb6d421566ec7483cfc41e5e7f8899ba898e9e54ac703fd8e51a8512839661ac475fe83b1d4ae55f881a542562244632db0f58ea327088cc0cdb0f58ea32c730a943e5e62328d043cd656fd8184650e473fc8d6da8c8393631dfe4b863a6c4a9fc2fd2a25c7f50a326123289a250e03cc0d2a4496c0ff073fd36c71129770acd827d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x800001000c00000002000000000000000000, 0x2040411084281c4210850000000000000000000) :=
  checkBlock 9 9 17 0x21e1e5d689374166a9091ca5222632938552e587ab46d91340c7987cb6d22ad57afc0f2b329421d663a60665ab52e36c3cc3ccb40c36ce232c7cc0d1396ab55213ef51666d827dd69b749f28d244a9043e57295982353f293e6061f28d6d8749b70344de6ad57b2436e0640d360674d93d548a9879748d59826de67f1f23cd2b83a22af04dace7b0306da349192b225b73d59c3d2a09f75c0c43e56819d6b37a82a5d7073fc1d6a92263b036eb043883f9e54611d87b6c89a0655889c9db67957812b1d4a4f2f5374375463ca258e36ce103e5b6e54883e606db2ccf3579c40e2813e55f13059a7e894b92220a971f294a45cacb568f51563bc5460675a7d5a1212a8c2ad59a5c36dea2141d323879d6899f2794fd5627a951038ebd566c7123598529add68197e4449f6d875c4443db6243294fa95d23e52327c1d329a2a3a55222949c481040db69f1296dc744f9de6dc44b211177d16426156abd92206f54a40f2db4a90302530343c925f4a98f3d102dd469eaa306dcecf90a381a1e83ca44ae0e81bcd2a7aabc4b9d687a264a463843cb7293cd5e214794d9073cd0f3f87970cf52a3ad3d27248d9244c74e17a8616eacd827d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x1100c10000002000000000000000000, 0x8401084281c4210840000000000000000000) :=
  checkBlock 8 8 14 0x135116ef09b46adca508b1e606071368fa795f80faeb4c9dc8b558ef23a87a2488a1e8d59822cfa2cc939de614cc842656649de66d56a5c3ae224ae0a0ad90c9c8d2de1e08b2270f44adc264a536afc0f67f618f529516ad81a8c1de2aa6411375bbe0a1367983a1e7d55887bbc6f2fc136799684cbbc7f36a541d6f588a262561e8d59b1c1de7d2571181a0a07b779f48d87813e6f1f69b13020f274f9e4fa46a944b6262070720e613eab682043ebaef4d5d64b83d53e71529f51d09b88a1e8d9291314a7d21ead14a1de6156d9410793954fa3bc3be1edb569cd32af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x5000c10000002000000000000000000, 0x8401085281c4210840000000000000000000) :=
  checkBlock 8 8 13 0x48c2cdd657815eeb9fc8e4aef30c1673f9282cdb7337585167b3f0a563b0d27778959b6146ad54ccc5bbadf71109528c4dc4acfd5295bae4608d9a9b6a314613f3f569d6a97dc245b8a35695e12b3f0959ccdc2551a164a92555a0a948a34549464bab66f25057c14a32fc57952dba1848d5aa3137052fe6f27848ad077ab6569f9b428eb363a544a95a4b892b6d3ea98ec0c4f8bf10356a7cab17e17f275691ab34b84d4fb25127919fa415d65facd0357875cbc27b25425d6999fa7927e1f6ad39a1c379279ea5a56a5552277032ac8493d4be4aeb0a59784d966a9294f282b0d8f07 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x1000c10000002000000000000000000, 0x84010c5281c4210840000000000000000000) :=
  checkBlock 10 9 18 0x13ea9294ca1670f075abcf25b9df2f0c15b9495794b1346877a5c7907975884cd483ced4963a443c877a5d32b31d62473d415de2067b08a9abad8e10735bad0544d3e17e17ec72ce7a6d914594c9821d6ef31c2265b9184fbbdd6839e51aaf0e22fc1b6ef3cd751d22a94fb2501e52eb3468a31465b9d418e7922c8a7d48823693454744d1f5823bc8ec145992e1571363c1c18f1d2a98236c3ee6a20a9977916ab2dc09a9722d3260accdb0f98a2413193b6d2b8786d257311f6a52067f5f91a3ec4497f034856e1c46d89c9f4b6791326d099368959cd233e8eb4d81335775c15deab07d458ce19c849324d107389367d10979a0e3da34f222289ccc8786f22d1a8ecc4ef36acca36388789583acef0f4c9c613310fb88a0e095a2cfba2c3d071662ce5683c26622948486f59cac2ccc7aec1e4a8d052d060f2d0e79888b21eb365c7424eef8992313f7d832add16eb23a4688d45ace1e13f7da5b5913f7d9333183cf5523ec36e8b110fba2c4c16f358490f08b3ecdb135741527784cd51a828fb43e3b311233c8fe48c7f59899cac4adf673c2414b5d3bc0d0f03ae5f2baec1d134687d07d9e47f4f9c63b2509b4c9f65b8fb107639f6a92dcea1f72b08d37932b32dc3acde4c843d472b7daa4f243c3fc8cfb3d60a544153e0872fe7ef30bf7988297e719595621d05485970710936a430f5990f6d92713f95c144ee8693afcdb81812130b6e7b0f24b057792140cf342410930c96067f08b27c92c0cb28d51823547130929ee260619fc14bf28c51a951612582a42411aca34fc0c574e2243051acbf3e91a090d268292c4caa27b41125388fabf1acc2b30ef92827cf6593e882d5c92c3ce248477c3d054cb6d5e113146cb95849ce36d6dc3c4c913618a3496062544fa8e13230a391836ccf0f25709989b432d2a07db2cf39fa54fe13f138195e24b2b227092649092b87b0c35b2cbe2129f10f95a5ac33ecdb072067981d657095190e0cb879bcf36da5c116ef2be2626245a4a5936e1e88887a1d2110979a1e196069536c8e1dc7f9186f3bc849fc255163f8ef0f65acd52ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x1004c01000002000000000000000000, 0x8401084281d4210840000000000000000000) :=
  checkBlock 8 9 15 0x2fe672b1259598f0944409f51b8427cafabaa43848bad97e0955fb865675b1c225525fb6e13130385129f8882567f0954892aa444c45136dbec514a2b85353f5465f87086d0da3ecd4445124688d50cad86a36381126d1f44c9fe6a12b36a26322549907da5676897ea8c256951f532af6d812edb9aa846d2327ea644ae66955984f646b313184887929259abacfb05d9e8232a3999f65d44b6c0eefb50a1206d5196709266ae1452ebee772b54c3c2121d7092652b2b13521295265d6c75796e089a2d1af30ba08b9da367a257499792a2bc97b1e26eb04ba7e5687bed5307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x1000c01000102000000000000000000, 0x84010842c1d4210840000000000000000000) :=
  checkBlock 10 9 19 0x8293393bac82bcc045a7d52db24ef98cbec26ef936cf37589f938eb08d7ca3c459869f0f98ca4ebf63c4c89854cc47ec65b623adb44d239288d618175f2431bdf70f13108d819b72544ebe2068d5b9fa4943f606bf1fadb9a91d0a336e1e31e2731088cdd1322289a1edb7d90f13f133f443d468d61cf40de4d9e881a8d1b2554844df65d044e8afb9e8a34164a8d294154a58cbf5f244c3f663334649e8771e55243df28cbec7c83ecba7707dcb5f3196d8fd0f299494819f2fb5fa9422d8e0f945ace0a1527f51a36da3920689903263072fc2366a89c667644c89c1c7ec65d66d903107798bf81a6c98a0eeb36cde17f133e887a0e6f0db8784dd74a9256071d040d8e4aa8e7a8396640cde41d19759368d1467d92828d7ef30875fc0c465e691a26c70973eacc63a069b0a38183b9e58e5992aeb24a03fafd8f27899fadb4c87c889ace1e089339473d0fd7cc660643c9f31e0e5b082c0cce54a6c1533d87854b1e264db6d875709b044d873150d253a8eb13f8891187becbaa99e883883c457e0ab254f61f350639ce0e9b24a146fb06ddae6b0fa289f97f0317ef943e9b193e89b24afb44cae92a28c9fb0cfb2552554c0e3a5744953e459e624b1963987130bb0516605d639bc8b549f24fa544a8f32f98e0953e97cc78793511339b1d1ea3468bf0fa4acf45f84f9e52a54bec52d522544a952db2ce6261c3d1d16636df63cc5fbed123c9864ccc33ad0f7c86ddb553197ecac0de4fc4606898fd21e89b6c8b2cc1e4fe954c8f91f2465d7131055988ece5b70f09b1367d28c8dae84dc748d82c0e4a0599beae7e94647c0c235461e5661f3193f5b70f6184bafc46a5413eb7899460f2b728d2b030bf3891a5b8b7878594ee4129632f904fa5ce23f9360fda4c9d130459c47fa5c3d7e12a7f51b6df67b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x1000c01000006000000000000000000, 0x84010842c1d4210940000000000000000000) :=
  checkBlock 9 10 17 0x14125afb2bc5745fbf6562062a4de0d7374dbf5f7111ca20e72d742fe072d458b728c70a2497a4ebf7dc4c207077090f07f24887c8ce13cc4c8388d05d46b1e06879faaf020eaf46c4d0f24811a4957c8cf2b33e81fab328e57031035b8bf7095313093afc3facc2fcbaaf0f2e12a48989a3b414581f4ff1343c26d667ea25322063f4b787a8c9b103519d68796ea92222069f2a56e4450343d47377dcf40a0bf6571d4c857a65274ce0e7d86d98e31c99cae0e8b0a941a6449dcafb8993d07ecee5691acc1126f5492b7eb6c4ad1a36dfb332562cdfa36a3a990bf95bee1e041aa62745043d465995f4530863c4c3ad6f35aea3613311133d90304184aa42a612e19587dc45094d895c0c425c281c4d7e0a97598ce118e48e067586b5982db1d532b838bf26c257235993609b919b54a7101c57f0317f079a8919f711247074d818ea5839e5c35d3e863c4d1141459cc44ae1287a065150989a0a712260a37dc450540c42503af95313958b74d8386265b10344ceb529135784f9c5672b83d751a0f989a0e2dc9b41cd7450b3838c789b842570743c18e79458c313a2859c1c63c4dc28d2063e50331e2687840e0e9b2647f0eba3a355e10341d5e878ff23385667d4167a2dc70c3c6dbec2deba2bc1e56e9f38c0e3b25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x1000c01000002000000000000000000, 0x84010842c1d4210944000000000000000000) :=
  checkBlock 9 9 16 0x1666d031e266da3c839e481935839074da0c8791363841d369f81afcdaa51ca0af95c1d0f97830d4a385672b18e30d665b95f078984d9095995f5d0d284be60a8d0ee227030c2eb4f9ca45897578e1041cf32d95e614fc4d6606d9fe5abf31c5f8fd7c9ca6f10f36a3b250a69fb2ba48fd2ca6d6d836edb2d7c889cb5cafb07963a263f5b61f2fd1ca8d4fb0d4a10ec33cceb13b61917133ec30dfa2945d8789b7db6c1f692c0e3a4747dcbc871f687b6dfb2b54c641cf0389843cd73d44d660e163a071343c7c8af4591363cad461669b4c84db0ca5c8c1c307aebe4a08e183a1e2474b44cbf81b1cdb528af44c1e457a2cfd7c9caa312351828df2632cce557a64878248f36d7ea6a8e815ea381d36462066d709caa515e31caf51887be4e50af89c8c535f6e1528579aca32fd327b8c9f410f2dbedfa15d81afc40e22fd3e8186754fc4d1a04fc0e26e17284da6b035b8bf39446a0c4fc4d664744dcbe8788ed04ea8b22605ba598e4d87a0e08335c1d0f081c3e9627d8f1346b0c1d6798990344c21f1d38607414acb640d1143cfd9bbed5249c9ec3d1d3ed0544c4761ee113587bf4a4a6a369ca8d1d6b720e424829b6974fa2609b639b4975f83f4de993961eb302369b278484b97c36ce2b32dc378eb849f67720e1e0db0918f0f084cad3e63bac212c74f8c387a0c27e5606d87a8c4fb1d86729f68d89aa6621b69706d5facc2fd1336eda8e8b30a9879e6db7e81b65f51a2c9911b35166e51c85f9b73515272c74a49033cd7e1530f6dbf657331273ae921ed6e54bec5b840e571d4b55205b89b9489accfa21ec71469f12eb339431e1e959f6a946b0e3289 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x1000c08001002000000000000000000, 0x8401084281d5210840000000000000000000) :=
  checkBlock 9 10 17 0x1074d9139193e6d13d83a22f54740f33d2e922a102bcf32b83a1edd0ea4690f0f296b2c89a1eef206384912ea5a7e9d41e61e0f24189a367a2264f5669194b030fd4c51259c3c526560ce57974fd5591310f98cad2365c1d2a1c48922644d23659d7073f5ba3d48cc744be0e12f6ea32cb40e1e11997d8d2d89a34aea5a7ac46662341d4ba2cd1aa11b47119632e0e87b744a888a7b0f5590f1669565887b74f96d99c6e8e21b4dd4388e9b48d4a86ec3d116dd4448c9ec1d662559681843d5665c8e266d85090791aad030f937542db095839decba980baa17cc4c77c0c998a597c1dd6790d61ba711c2799e56607952cacf50b395a5f074aabe4a6f04fa0c6fa686b28d1a6583b9bc2ad12838599be5675a352a136989b444e0e4d8db05d888de6d2cc0826d2ccb28d95a564a0cb97c1ca384bc9db7037a897c1c4cd966d92b928ab36c235129f4bcaf7cc4c958a2cac899472365865cadb70f6ec2412ba59e4db92820cb2b3026cb30941cda109659663b250ab12337c250f36a3a0a56dc3dfb314a86d9cd132cc1de7126cf32308736ce2a5077898919c60e7e83ccec3cb2c5987a55ba9909f4d90613efd8c83c890bbd670312b9793e0714fa6cb33cc1dea0ef89a1f3d04ac4d9e5de4fcf60684a1f1d06f26a9428e1e89826d36128e877c75ea6d14643c9f899de4180ea9f51c4c0559e99ca381a1eef35a351244c2dc1cef077c760636e2687a241c61e83a5c51a3542c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x1000c08000402000000000000000000, 0x8401084281d5211840000000000000000000) :=
  checkBlock 9 9 17 0xdd7cc4cf3024543214960e89a32eb23224b2383825dd695c1d11122263079392b8cc4e5e6f1258884488945d14dd89bbc46895a54a39286d1074a9128d1de8ccee26045bf5133144d2524b196dc3c4c8107a48c657250fd90bd51914641d193ca64fa1163bc21e4baea351d929ba79077b74fd87a069908b0ab46c94fd374f20c2711fd330701acdb81d04f2f54aabc1259bc66064648cc9495b761e07aa334737c0c376570f3bd0e079a0bd52512581881c95df110339ee570f15e506467990f2bc1e64a7aa36562635d4ceb3074a87e9e443e567787f3be92a10a10953be827981a0ef513388b76420eb99c650709dc660f0f127464f2af067458ab8cbbe26b3012afd4ccc425c57bf532dd4640e26d2bd323cc95b603e8db25709367e9e4af8387cd044ce0eab1256eb6c4cd4298c9c6d89dc1e4a3768e98c6451c494fb3b1073e64a8caacf272b86262bc9f85b64a8c9f4c3073f5e609298cf26b020f2535925ae9278e9e4fa20f254b496c65333b095c96321333b15e6183bcc282f53e9328c88cc3e4adb81afc95844cad23889f208b999b6dd11b3124a36cfd5092f0db7e91a77cec4593544967116ecac3e46eacc6da848e37422d47353e4e544c661e2441126b26c8ba987e9c427d367eb7642798389b88c9c61e1ea71909de7909f3bcfa11aef44a8c4ddea8784fbf47b43e32db8188f1fc22cdb50c9c28add7c9ca978891baf93961f192761f4a113b87a251608b50a770f95bbe26c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x1000c08000002000000000000000000, 0x8401084281d5211c40000000000000000000) :=
  checkBlock 9 9 17 0x7cc6431c0cfd12b7e8c6f323249d198992704d9cd2acb0faeb83849e4675c1d0936c262fd49de68c8449c519898792543ba4f2d32e0f2f37898931939ba3e6331308ccb47d38931465faf35f84aa4a8c9b4fd27a7481ddfb313a5196da273b131938e28cb2e1e1e44fcfa136eb4ad2a74c14fd46428e469d8a3074a8cfb2365c3ddeab11310f6da3c7ca6dba0ef51848be4f21f3395fc941ece6e90f21b66351b74fa1166f07d38aacfd1239595683bac1fc9b849de7e8184e2ab3ae0edd4aabc3a60683819ce27921c91ba61e21d050893792ee97792521edd3a441d3655a257e087c951342672bf08932d0e972bc318a679903206ef4fd0f2be4637596793e8919126d21edd0fa226626ebf42064b3c8819b57e9b03cced160da69448819e536ef4aacc8991911933c1d113ce661230744e4a3f41e646929d7070fd799254ce0e20efd465126ecbcde4cc9292f99b2cfd065bf67a0f29183a32f90e1998db41843ccc99898468fb330f26f65a261e25f1307d7c8e9449fa6ea649188b89a1f257793325675c0c65875a65564588b61c1c83841e267d2550399881a26839f495928458aa8d749fc5587e9165d33a5612e89cec469fb2b8383f4de9daad230de9722d970f0494f25d338f503ea2d131332c22cce65c147240c1e63313256ae2065d26b191869b74bbd661fadb1fa3ec1c51a0f130349e60e20ef340d2e44825e5739089ace727c9e4893e822dfab34aa642268c9d2633861e7989792d81a22db3cd2e43d035984b874cd6ba7d1d32d83ccc4d956070a54fb5d4165641c16cab36cfa2e83ea45171340df24bc9d9b70320e82bcd2e0f24d04b95d70936799e9744ad2e20f2b45883d5d2b3ccf27d59c957ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x1000c02001002000000000000000000, 0x8401084281dd210840000000000000000000) :=
  checkBlock 10 8 18 0x4fc1c44e46b326c4ae1e4b84dd2cdb81d342069b4fc743584bb2e562267f25d2b4754a1f67f1f632e1e830fe9b12e44c41d370399836d37033ecfe51cb41b6b365887a5ca57d8b381c74116b3359468d206398cb45852a7c4fd2efb1fd0343c2ce7aef3c865c9c1667f93916ef14b659670f40db651bf4cb1903c86577a8e065361e0a38186f87c74e10de1b6672d81e606ef518515161551d72c4e1e75268970969acb60f29696e270322609f3c8cf1381a8d0f46897c1c0ca6d0e54f9de8d51c4d1d036df2037caceb1372cf49a1f6713bc20e6aa6be513038c9db6959f709474da14633b951b0f9880eaa3989949f8ca519df2d0cb6d94a599de0e587a4e657d833c4ca305b16f0f3c899c3c9f6d9466581c744b852996067d83bcb6fb51a1e8d8ca249992f089439b64ae133f7d84ad0e9722246cce0e28b3d36c475b73f036b6ca32fa7c47546ef03ca94fe0529e4ca7f24243bbcce0ce6f83a6c19dde38490bbc993c90eb381bd451822cdedb28c798783e516db1e43e48977a8e5a24efb09f3c89f6d947030f289c3e3a13efb41d0f3bc25e1e3e5dea30ef889198189a8def987b6dfa20e9705b37c0ca306f7cc3c25e0e898489466581cb4519132262d9470343d121470343d2f1d20e0fb839bcef8194621edb19c7ca8cbe4fc1bccf030f30743d2efd3a819cea0e6ef0ef3999d12a346a8406f70c0cce40c59cb440c9f7cc24fe1f69f0e5999277c89f13e90a5f2783a2c235c23851620e7509394e2689242732268b4fc0c196913384697c894596e11a5f2ccb77282dc4d1132e121c28b37c3cd605f2c912751f21acda44a443bd0745889be4958459c4895991383d7c59bbe06107389228b0b3458cf2b1127cbee1e6f13f83a2608b59a0e6f166ef818730ea67111244e28b87a850e037c4df3270989c5220e52fcc416d0e33a2443accb227a730da44cf944889a25668899667067448e6e50ce65a2cdf0f13e0eb4d0e6a12228981d4cf1327e4e2461e6f4484fc4d25465f3036d8cb065c4e566dc3c1fd1a165132130f3ac8c3bd22245091b731329b487a2644c1b4be9f818969b475778731d4424ea9f089cae5e7799d1a19c2c9d47750a243bd223bcea3bd4209f459cb1342436c3cef32be546ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x1000c02000002000000000000000000, 0x8401084281dd211840000000000000000000) :=
  checkBlock 9 9 17 0x1d26d0fa1f512a527cb7032e8ef906f999de4cd7e892662621c384de0dee97797e89264b78185bcc44ee262de628cbe40f6bf414e2709de65a24399969987ab42254a1d2ef0ee3e4384de0de8913d7cb857f273bd17130db9387da1ce93f82262674c9d7e09e96e4652ba5df03082cc4234e222cde1c5b65fc4ccb9385fa2c5fc94fb32d6e29b130bf3dc95c2225df0f56a4495916116870fd95916bf819072327e9bb2b0f2cb0449b4fd374ce20d96db8780decb3ea7c4388b3787d4fc0c20e8b438876d8f2256871e43cb2c1bd96db3ec3c3863a10f30cd5fa1f69f40c87a06db3a859c3d0307ecae1e838709ddf643074d74e23d5fa49523353eafd421199fafc1d28b908908656e9e4e94fc1cdb125369314951904197e792848add6dc3c03f9b6464fd7dd26d8389d287c84db509190db3b85b36d3e7141c7f5fc0d4a970fb0fa7f3f5f206d3e9fcfd2260612744df2bf048cee7ad6e0687848cef037d91aef07085f87a4e7d7c88981a2cdb5083ec81a4eef1f9dc3b865459b67f0ef7a8fd26e7abbc374ef1f9fcca9f2323f6066e9ca24efb40d3ebf1b61fc374a67736cf2465ca2267713936c0d7e99244728e53e90f6e8793951a0612fa2c24e8b3ea7c0c2773e9e43966a8d10f458f23b93edd77a254a08aef20687844d17033942af1336a7dc210f82a2cdb0da671f68712722cda9f7796c819f2728fb1ba49e26849f6f90dae570afc0eb09394b28d11649443dca0db1343df2bf40dc20593696c87a1c8d1ddde910bf7087d891234b26e99d2d7783eddf2d6d85fc4c3e8f97091b0f08d2c82c9dc6119d1219489a1e917c89bc3dbaef45a855aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x1000c20000002000000000000000000, 0x8401084281df210840000000000000000000) :=
  checkBlock 10 9 20 0x4ac3c3ae0a3be1e848154d70f4163a0f30f6e8f512587bbc713e895c841be1edb3a479c94379de26695b9e1e8b10799a4a1bc349c28b2e8871863a10743a2dfa6524e49e0a0fd9e9e5050dd99a4adb8789f24a7f21c3ae7a6f839f54246a5c7590744cde09584bcc267477ca131308d286260d265234f21d66f4ac1cfe24f117781bb2324adb418f26f0776ec241ca6f426462666f425b67f123928dd4c8dd90a664cc394de849ba656da5c3753292a12eb050c44ba2849546a3a6e9fa1314f4baa120e95465ce8b87aa47d892c45de1fd3e20eeb091b767a97c3d132621d72f2560e3adea0eb6e9e51329c247790720f271f30f3f89511af93bdd6fb03bce7193283f93e716e9120b33499446b7444a7c87bbcd6077779952a2cc1fae19ea24712543f89f839f6484f987b74f28b54adc5b91321cfe1213387b5b974db878f90898ca26fb39cef133738e7778779edf7272321132f0e1899adce6d884a660a1f2e12356f0f4584cdb66e9bcfb0224df2b8992a6ddb41aca684adc17d327d8224de678796e7321e212b710f84a5a5987c9c4b372976261bc37acc4267e598b787b752a7f048cee0e799f6445b64a8f30489bd126ebec4665e4ac1c0716da7c6e3385f3f87f5bc4e660fe77acc8906b4849523c1e4e3e4257074c5192fcbcb33745065613d83cae2625e6f44966e711244c8ccbdf2909ac95072cbcde048cc492399bd120652a8ef489bdf2266731c46f3edbadb1216e9661baf9484d64aade1e8b54848bec41d668748488b6c77877a32f908b8c884be5f6739e677aa65e0f938953079080f5979bd521f32f4fe32fb6dccd050fb6da0a36d05485e61f6e584c9c27b2b54a321167190ada3744ce5e1533b6ea12f9246e53583bd32f91094cb960a1df213e4e5256257197ca4272875133889f667092c46668b256e5549bc3ec7da2d52dd6dc3d2e1121ba65849371572f4241168d54a7df31312e93854b6d3e3f8549fd374bc97c25197cbec2860a88bbc385f21f3095591a08d4acac3bbbcc2415ca0597799c3e47c9fcdb2fa2d420eee536cf90b272bbd221cafb12f7c9cb0907f2f9128b54c3d46ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x1000c00800002000000000000000000, 0x8401084281ff210840000000000000000000) :=
  checkBlock 10 10 18 0x7b0b787a4efb12743e5e748f6891d224e1cc29a2dc23fc4c36e6614baa9c61e84bec36dce1b7133ee4e24af95bc0d5a9104266a876d925838464da3e9c60608e0da713f4d70336de626a7ec1c929259591699848a1e6adb09a9c4a650c494990711f4b68b30cd6764944667f356dc0c081cfe93194fa1e49d0f052687278c87ed4e1edb40c8622cfd3d438a563d97427ce27e9f421edb40c9f9fa466afb0fd9583ec960e12d8cbecfd9983fa329924a5b07d929193f5332b1199bb6e06f35084b63241c8c9eb2d3966b3b092be60e142611d28ca641fe7e83c9606f30232929dea69990c1ecc23bb74e587890d0c0e5749c47e233434ccd44666ef381b6c7c93e0dbaec94f54666a798f51b67ca063dc665a3cc79b6cf909f9fc0cf223b1972bed4a213070f939632db0e58c88624293d0db684c0c3963270848be50311248b94863e4e524f2f84bec6d92b36cfb9f919232db8188cc0d07232fb96895c9612f356a5c12587a55c21ba8b9082770f12584a45c28cab5ca51c4f53256a13270dd52852b747d4c95b1901baa53cd2e4a284376770f49d1684b84b77c8e13f44255a9f2328483b8a1709e626f9799191255284ee1f314acac0917096f134268e17ca68a4d1d17134264e13545cecb787be4386269784651244d4b479983851952cecb787b95f62b422e7a8c9055092a04f9250945c9d5a631427392afd2dc143359d8509328498de69703ecf5199d82ddf65d3f47d20a8b5088ca249156be431839513350973c9fe762327979a9606a309189a1e0f2db81889b740fe7d3ca5441dc228f1343d03061a2bccf2b30a39fd193cb6e4a12124a2c07b599860ef31074581f31393975b620e8b3f9c2915681f626f91fab3097c3d16db1160ad9dcadf26d8ad1f52e59c0c20e9579841d2b455991312a9ac3db623a951f27d07f4a9f2ad81c940a395a55e620ef381887b747d6d8879e5670902ce77197c89fbe43cacde63a4953d48c9d32d1eafd127489ea52ab6064244268609156be50993c4c7e8f33a95a245f20fe3c98d4b031f2071a0c9d5a052cd4e259984791fdba0a59bb75fb0f6dd940f2dd1fcad6d925799ce2b44266e59c9452bd60605956c9cdd89ce532af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x1000c00000002000000000000000000, 0x8401084281ffa10840000000000000000000) :=
  checkBlock 9 10 15 0x4f9d32d07c9dc9f46c9413e792c87ea5a59778794b5f2fb12a7791307b3cc0c476327abbe4a12b470eb9ec3c11a7f8c88d3761ef90893a92a0b3192247730bbdf6a310e1de9581822d0e22dd30310387bed220749ec39cfe174f68b48c0d5ead020d5eab9e94609157a1eab89887954ad0b377a7e83cee060f2650779e4cadd21e1ba799eacc41d1e97a1e08e954ca7921e7e6ea85d609f51c4ce713f92c0c838254db0f2be26ab087cc6262cdea4bd1383836a2428d1af5107a0b74a6eb8487f07c99e1e3fd4c7a8e59784acd4e58798c93879518b63e5d69f0957aa0e2253d3d4aa03c96d433d0e289464f5a3844a555b030773c90e0e1a9d2c89bbc3e5ba7f27a5b878106799ec1c9e8849fe2643be60621c44d0f9e889a3d0f819ba37489779e43d5126ec25d62070f1f2849ba9f12220687cf66e439baef0773fa1e81a8546537d881abc9e92d7da06f910f51889d0d077db743c8e22e8ee12c1c48e3b85d34bbc7f09acc4ba1c64aaf32bac0873fd7ce709f32be4862542465e52cca46be43bc8738b75f6ad13d9a84a9bb3d758ad8182ebe4ad376261ac38a26650a3328ba794f888a1efb0a39e9ea1c33d464f3030dd99867818b5cce1f1377a2441cba708dd43843ab420665234e7a6a0f130d62e92a3f90eeb8789d93b75c3ca08e13c8d23390f0377acd16a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x40001000c10000000100000000000000000, 0x1084281c4210842000000000000000000) :=
  checkBlock 10 7 19 0x2fcdb082104a507cc9e56c33ca8c6d893c4d1636d136185f9fc4ce2651c9cdac703f96f05a2ad4348873e421c82796581f27946e666130d466381869ba4aac32d3e21546b71133ed3e28c525d6f95b91332c44e3644516db08b3abe556fd4881866940834bcd360c383a5d0689acc4d62213e79cad1621e88cad860f33482ed1430d365988a3ac70a49a67643e228eb6df6a36084091a20440a35b6a30fe11a5988a3ec729228d1a22c45a8d667c9e55a011b9a9ee3e95a8c51a6cd24d0694b887a8c9760a368d3f51d09b468f35683cd2e4d9a479cfc79b050e2ae26c711b2230f3fc8d9827f20a9b25cd243c398ce9b145205828da8d1a8e96d0f3a4a4421ea326e220fe9b48bed137e820a351d56b6d6b3d16a2b441ad51b0c33ee768fb04e751879ab418d461466197f0f4163a28d5b3b0a382cb4e745845dd73344cc322e0b71b7f865c6df6a307f619f63fcfb51b053e0dead041c6dfe8288545a8c9381fcde71838bf7f89ec6d3e1073d4152e2924762e5d23546c10e28989750d5611b3b6188728d1373a2e09ba5a1c46c4e0e2273f7f91d0da13546ad82ad56603ccaa7145ab4c315aa307daacda910ff4d90f21ec34b861c3cfb11f4dc74102c3349ce8d51b0421efb9a9354d92e39ccb0caa32acda0c39ac3cff1f60cb879fe8f98ce73fa8ca526e3a2cc187359d9ce9728c30546fb26c39d2e4d839d971b30546ff468810de710ce8da355ab56d81f6db9aad451cb4a5052c3cb59da3e2d4a53f88304d16a839dbed371d0ff6d8db244fb49d565993e519b404d40bed2d34a3e12ec35993e5287fb6d134f4438ee8999c286ff6d9661b71f4db056a8d186156b58f829516550fe3891ab53bab58f31036c5d6e116ad10743d1ab34b82b51661cac2355a59986db036d45310ad6d97c296a31139e1e262ad20e0b1751830caab32ac47e2e61a2223e88c5c83b0cbe30e26ad6389aa8d312ac41d2ec726adb06f2367f1cf0f5991632c93c3d116d87f0871a6a2db46c8b2dd466d2221470f6d98e8d262187073cc28e4edb22cbe16e6d89ab56ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x40001004c01000000100000000000000000, 0x1084281d4210842000000000000000000) :=
  checkBlock 8 7 16 0x17e8b0fd45bbc13734bf516db1f66da263bd169f18623281232ff3ec2670f318fe8d8949fdf6c36d9e677826ac3639166b2fca48651f449c9e0fb499b9a4878890adb4dad461863b0cf343887bbd6ea10c3799093ed1147e562521f72950a3f450fb919112221d63f417f888c3d867d0c388b85de283091234b5fe1fb114fbec1c311879fec363861c64fb093c247d7d81f652fd48dde7fd242d43ccfa5abfd0926c7c2530f10f61bbc25c9a50cfe4f1ff1f3e8fb84a3b116da8c25c89b1d3e5ba2e10a8322eb74584b9168379823b3d7da7c874d84f96e5d18f092341dd3e4696efb51884adcc728c22de622e7f1170f5ba15b6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x40001000c01000000100000000000000000, 0x10842c1d4210842000000000000000000) :=
  checkBlock 10 8 17 0x14518659863ad430dfeb3898ef08d18e7da6c8c8badc45d4d4d65a46889d34faff07d8b9fe0fa8763916fd519a489a5a16e5d1468d051b0d8e779f5f61de87152a30753e96ebf7eca422e7d7d85bd147d7e87d9ec5147d2ebf57f1103f4fadba0873a8c9f70891bbc77a7c36e1e21e7d385de7da8ca188889b6d2b0ef5a851bbe831f1c2e71363bc23edb77a8c9b3e859c1dc311408810c382b85ca25c2356a12731d033b51d3559bcca0824f4177a8c1273ed05dedb7389ab1c998519f56a81505e6fd0a33e8a307d51936ef394d21dea3a082056a27cbf51b1c349275197e4fb6de6fb23608751c6dde25618e4fcce7643b0e0e123a2b1c4cd36266a32d49f9bb6c26d6a46c63c8d46ef7dc469222323256e70a0c3d1199b6c36e5e2de3a20ee770a2c50a2209dd16671183a3a70b0c03bebb2388d268afb54cf472870a8c9b40828c28d6e4db6e760ef4bacc77a8dce81186e52e913016e8b2eb9e82db142c3070c4cbb073ed5216ea91ca041c5e834905bc5e8270aa4eaa34145253e22ea0d25665089e9c2871c23cc13eff2db0cb3a0c4d5222f0922e11b8b9664da0d2445dfe1ce849d68245dc2a922e349c2e5519765a5745b8a16182dd163aa2ee76d8186812edb45b861db50236e824d7f8083a89d5464d4f4db7daa63a25c27e26505466dd241adf625a73c2450bed4610e51d1cff10e77285866daa436d3e4150f618831b6b31b64b5fe87b0d52508db11796a52fb1c2204d226b0d46e54681f74363b6c7da6c1b6454b90246accb72261bc37a5d667d9169f16e1473abcdf64a56a0ca8b21e7f9297db6c41863d25f626b295a9de765263e149a0a6a4d652ef2cc9485b0ca419a5162924d11ba4bbd6adb73a8c5a8bf0755f9474916b3594a8427a5d4392f7988312eb327db62cc3bd4608dca4ca3aa7c39addb659b9ca145851a7ca1081a4942f336df6a97ecc42d51a1468d729fa11ab30db5196afb4b413ebfa38fb5b8a3146fb2d5b6fd0e71cedb284c387a5b35061db51a2ccdb0a139e628b0509d68afb7ea5aa93965210e6db0c6d8a6becff519667d0db4687da6c2408997552c32a889a8cb33ecec152f32ccdb998519f4fd5aa131f01fb4999b6d5208b2ecf48d1f566277330db9e8ef9a9f49a93546c2546e74089f0f35f9ca11a713bd36738e54facc968212ff969766a779ca1f47fbbce573a8dc319 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x40001000c08040000100000000000000000, 0x1084281d5210842000000000000000000) :=
  checkBlock 9 8 17 0xb388cec88b0c95bcc3ac41bee7644421f119dbed8620dfe4ade6871e6102eb142f3439972f0ff7d9e6bf03755626d873583a460d33d2b4dd88ba450dfe918bf3fd0f32df607fa1e3265cede63ecff0349367a6ec451f32d3610e611dd4adb03ed86ad478ef0eb598fb61a1cbf5083cd7eb330cdb5282634b6dbfc6dc8c75a46b312b839111fedb1adf6c34d99c6183f6767f32d6611a26cc332cff4b0a5445563ed3644597331f62ae261fde61113fa26fb6196d0e26c3ccb64dacd7e0ab46a1c7d9fe1117d94c43b0cfe9b09b12f87885445f67f98e664442b5e661becb6976d83d9570f097558f630e230774847b0ccb1fe798f3979f61f6c32ce268722e79afc119979e73b3484b9344bab44ad1f9d9fedd8886e8fb2670f4baad96db15626d862ae46a39b6156ef1870788ba4862ccc31116196630d360fea1445f62233b3fd968709b2358632e46276c34accb88ba41f73b438a179afc1f6a92950e27699bfc21cfe4cc7f4293721c61b7622fb4db6ccf3f081798770faa526d861ec3dbed135f91744c3f97efb0c34b90f559361a47ec654b3b21e1ecab7dc44cb6d80d2a1619573536ccb1865585598707348dd48c45d28b02fdf6976d82065eeb44c22eeb74c8cff038a355604d98a351d4db6e3e2a41d72fb09d2ad4741867f478759863edb74349d2e1c55610edb0fb30d0e55894d0db66d4db762236c1b6f33ed2e106ff4da1c44c7193a6a5482b5e72f3a52e4daad9709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x40001000c20040000100000000000000000, 0x1084281dd210842000000000000000000) :=
  checkBlock 9 8 18 0xc32ac23a9da467f318ea55adc6e81fcc69891ab72ae1e79ba47e88b0daab6e91a2631b0fb8da12ab5190974cd44795623442626ab3ad461570f425d32b0459fc93c149e4d5d21d2711e67f01ff1b9a9fc9a7ea84ad0fe7fa12a34395243c7fa1ea12b4359d279aa5861f43f657052a4e955888a5d0f055c168e88843a8dfe91c6d1ab3073c6d1a619231cf1b558973ac998a126dff1b43a5e0da6910f31952ab2460fb2373887c8d11246ff6199c09398e7b235589acf5317387f0ce877fc6c7fa2d4639ca6848aa56e2a5572374897aac0daa3a5c8c4dbac30e563fc4f61e93b0c75ade46670509470f49d8675a2e0aef077965861fa02de670f21cfc6ec2522735584c6367f08d8791309133c3cfb424feb701339fc6dfa9139aac2633d2b4de0af0f3bc6f0288eaad4f61ec303acc4ef7ea456e8b5487399c3fd86439fc0feff61a2d3604c5fb3f39a471b25e0876ebf455ba67ef30ab039aa4715591a4397c49d86439fe7efb0999cc837d9ce15643cfc8b055cc66a88a3b1b7ebbc152733385982367e670de8b54ccc2367e7f61813538cce7e1de695990d570f4b8754a43fa1e632a42faac1a473a361e0c6693fc43e668d21dde08fcedfe779f66d26a12382bbcff43cdac32a48fa1e43d527f8da8da899c19dfe2326987a2c8f83f93543956ef7e8a9277314641b535989ba8ca1cc37fc6c4763e25ec37fc2546db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x40001000c00040000100000000000000000, 0x1084281fd210842000000000000000000) :=
  checkBlock 10 9 19 0x39bac23662a314623a56cc456ba4dd759f68b0429ad06899130d71b08589a2d5623e1ba8b7fc6c438fd42a2250887102a16ebec3ee6274c5d461c443e76871fa22d0951a1474c44e712f222e999a464bd0f51c5dd6a91172262850f1b0c69b2228b7d82a4d71b0e789a368b55874c3c21e91cf6b6fb12323a6ea849ec4488a95f66704c4da8eb9e2688a2ca59ce284e79986d8f91723a9e9ba851baa113d8e94b117d8526b669149a0a6b3111742a948b08f9a4772865e10e837f94927b4d73a2e67475fb1b519050a37dc8c156fd8d837646fb1fb05a4a147d8dd19d1b4c51d518e6a127a749439792f1473d2929e99d1b91c45d6ef07791f849cc262731ce8b7ea45561fc731f61f68b2455a1230f74c44222917e91d6ea328511a2128d55849d1b9885377ccc1df3387c4d16e75488fb9c374e93be2e7da2c77897ba53d889ceeb4d80a92699e1e8d0329a67622dce52632fd5288ea6239e3f0522e55ddefb1354748a408e91351936841475bb0f22e2333713d74c44dd1dce787923034cdeb7114cc4c61ee7778fb1199bc3c938fb9d9dc234fd9e9bb1121f1f11f43e62748369fb4b77b9ea267077444e73f845d337dd24e77787e9358c8fe8311934cdcdd0e934c440a73377b9e1e8b0465de837ec6c24edd7d8dd979338f9cf0951b6c4c5ce142444524c6a10bea33d8ad5ba2df6146ad375e61fa4b0f3339167d08b7e87fc6d093983fe26593ea8c7f8a1268e29b1118d87fc452e56942870f33688cc7c426267d5186750828cff31c4c7156a041fc40c64fa3fce73cd197ea95662dc1318b9f67393842c5d169b0ff0b3a8c3d1b0ff6ea062242a5c05b40c64fa0b373cc4857ea95b6bf11a26dba74852a330f598a31194f4fefb44c6e9354f4dd8cc3db61471311b89c1c4a53d5497e22723778bf0fa48c534ce7d779ba84a8ca56dbec0d3237796612b48c9aef46db70505fc5db611e8b25e0e07f54a8c970a33fb6df73b3b813b54946633d13605198cd2fb44db616428df645d25de0d65184d61f3b6d9a63227705749f49a832aa46d98c7474874a6c1d56ea37784661e7fa5c475095ba8db6dd4283ea044693f7da3628ddf4911aa901b55337b082a51707a484f60b2b3ec22d521b546db77ab4426869b8b722e55aa40da8b99a0e0e48d2b77ba426c4dba51621e51cf4e9778879fe3ecfe93a5c43cfb8ea8c7f8ef518871fe9728cda26eff45a6db6dd888bf1bab721e3fd7e829d2295368b099c3cff44c44dff1b31820a699e93536b308ba2a6206789a04519d55aa9043bee1e7492b3ec4d9177d87dd6ea26751821e6740a8c2b4df0545bbd42c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x40001000c02005000100000000000000000, 0x1084281d5250842000000000000000000) :=
  checkBlock 8 8 17 0x21c63a7c526526f0de3f9f27d93e3eddf470ef519133ed3f23045de709a4a3a29309237073ec1bde61317da8c8b31e77130fb2465aefa3846d465b2ce460f259c6cc728dfe771de4ec1be67073fcfb3be7a4f49ebec43a7aef525b602da2cbf0774c447f82bc3cfb1cc43cf33ecb6c74382f96d3e1dc0be81319671310702dc4cc679ccd3e7909183ba51622e639f645c3d2f1f645bfc408ea43bbd46a10ee07928934f3378a104461f3d10f7fc4cfe8d36d660fb9d9e416ce524c4cef3e416e263e4d649d113fc174b637a23330ba7f3c8ff6da2d3e1423fe628499c3e6264c5f62136d3ca7c141879fe675468a4a4ff98a3546cb050c6c6b43877a1ce64f806b9b9e5969f1fe7d8e988889cfd968d3f8949bc244de770752e8916d83be674b0ba7f0db3be8b0f3cb2d16b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x40001000c02001000100000000000000000, 0x1084281d5254842000000000000000000) :=
  checkBlock 10 8 19 0x174246c78994551a3491041ade522dc5bcbd356593f050c5df63cdfea313f9d83be668b27ef37fc4ce1968849fe77d2c799ff1318e0b38d96e7f08724b1e26979dc4cd0e2de261c27551a841d5b625c4d4db879fea3338fb3fcdb8da5a2535d252fb72b2d1a2ac3962697cec4fe2643946a136c728729d4b76da5e51b2c79865d2d460a13ad5c45cb4cb0cba0bce266dbfc3f850cd4ef5192d106e5147abbbe26544e56dbee3b3104cceb09212871299994b130824bc295deff28a52a30ab25f3b28c8b2dd4a28ef30ef52cbca219677d2df25d968a507f7f94a7994418f0752ca43fdde418ef9785b9667f109a38fec7899dc226fb6391b51889c1e66a11b629aff4bcf328a8a21f134bca33ee52cb46c643fd0f0a31e5de6dd049aa573b42855a8c44e1e7d83fa7c319bd0a3ab6d968888114331021f4d37b6d9640a231d3842868a26c8b708ef1f6c743cb743843d2e5b6d87fdc4fb1ff311deb7385467508ea2c22d6e7511d37aacf204769a5787a2db61b677add4685268459343f92e639dc2ad364f91685063bed0e43c87b1c8b3fe26a107f4d8fb4b9164f956cb111a48ff989c23fc245f71112270a866e1fe911fe989dcf91f248a84e18980a3989d5fe1e5f32d1f3117787f848be523519c2246ff4d99c87a5c1ff310ff458d6913a9070795192efb9da7c0ef074ba1eab658d46586f18e9f5088ccb5117793b043be66a91a841e556cb257118793b09f99c460e2926f26227f138ea22637fdb45184883e4c713379fc8b0db3bcf932a8d0a43c0fb3398e6aa35081f2634891b378f2709fc0ff218a2654890770a2d96b72e865a230f3fc43d27979f67f855c8e23450cb839417fa6b31089ced421bd9688b851b3d0a8d0c65a5a5348d2064713089d1c65a5b2b45ca240bce12088aac8b2de6a6f063aac9acb62e5b6225b97c31c4b46d8891b3346cbe378639b53e830c7a684fd8e9f79c4e0ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x40001000c08001000100000000000000000, 0x1084281d7250842000000000000000000) :=
  checkBlock 9 7 17 0x36d961968f33d04113799ad662270724ef355841d232f0ff132461e70746a233365cb4a4a3e6e898bce5e4acf3518546470f046cb5e64c5d707748dd1d31147db717052a3d1a1fd0e07fa19e6871561d50e0dd4098c8733a8c4f88ecf622988ab27d96dba883cd969f2ac44d5644e663fa1c14c834f94a28b3d8885320c1ba5f4b8834faac8d65b6e7e1ff3307fa1888cf66679a1c3cc0d74b7fa7691b2d3e4fcef55c4c3cd3b7fa2e32c44dff3115643b763a08aab4dc9a8a199a1d2252a8e5afb24615723898e9113989d2753e5e614779a467fa8df61feb309face56f308751bec4fde67d92f89aaceb3b8468919dcc61372f27cab4748bc8dd2eb2cca309f758753e5571306e935469391adb8f92f046d45b64cc8ea0c7175ba54988891c4c5687f1ad2ef31d3111e6474dd6dbec48e266d9237fa8c4be328993136a3a2670744c4fdf6db6eaad9709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x40001000c00001000100000000000000000, 0x1084281df250842000000000000000000) :=
  checkBlock 10 8 19 0x4ccdb3cc6dbec6da8c0e589ca66612f968f3334b86f0eb3cd2f2f091be4ff13073ca4ba3aa8e120f9799e41e6539f9f313226eb25cdb109729de6da8df61c441c83cbe8e4be223edb64bce71f27d9d7471f6ff0fb2db6e2644c263277db6cff79954a345a7c1e731236e1070be5de1d297739b73312336e66ab22cde84acc0793fc4db6558b30b3429ce658245b6832ad132ce7a6ebf6360cb569e41069133b6e1e37483889966fd9e9bb1b1e5d6085529ac1d542ab11b839f2878e92d6919c27f2ad660f30f77b2c1ce7f08746c3cf2196ef39e36db049db6fda493d7c84f50b13778e70a139ccb25832d23419ebf5118dbae662843f4a38d9d2b31078da1eab10720f3b29897b750a1de83aac21ddeb3262a33a54213574c1e22eb074c461edb8b86da440e746c4d5615733658916d86d8ad489be36732362b49f9f31313373ba59611b11214438dd4286f65c4c11b1f9992347d96418949b48d89b9db67f0f989913559198d84ce3ee923e0db1b41b9db66ea8c4c62e1136db750a13583ba62211951cd423662db2b5ce1d3353e596eb8481d74f77cf44766a779096dba414afd5988ca95462767e94687a12ab10f9d8ffa49f2b38988bacc2b4e9889bb0f0e938a2643d66ab759dc55859a7a794bdfa0ae830ca13d4aef37546096cbd1d43d573f133a4bbcf98993b44488cbcb326e8794aa344dd62131723a5289e9ae1f3b445b68510627c84c6419dfaef518ff1462ce1e55bbe260fd2cd47357591d1de418fe27b2f1fd278989fcc44767aef4648e95a9394d2167b1399c3c133399348dcde6211d99c3ddefd6db9c3fd0609ecbe0ee706b839f26da7c8f3be6626ae73e4ef758630e931a266d95c569ba6b06b2887920ceb33878650f2e12b42b98c7789eccc1dee71be66fd6d9d4e63a42373344ccb3d1f206f3acc5136dbf437ab522cb4583e59733052cb6326ea0c8706e9ae3a488236222ad97457c8830cb99a2d0f26691a22eb77cf443c9eaaeae2ad2965887079a3bac3fe928b77c4c1bc833f847666fd43d1601be6e8b9ecce2213f2713e0ef9e95b3348a2c1e4fe1317e95a9145c3d96db07e9d68a488ab3748b29477a1cee23717117419571d3f43e65b191113e68a1b677d5d118e883489573d09f20a12dd4283bdfa6e9e46e91b5112977a2f31089cc5de8bc7419cba9150a8df6b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x40001000c08004000100000000000000000, 0x1084281d5251842000000000000000000) :=
  checkBlock 9 7 17 0xb31fce53e43e52e4f8da6f09797e74bce1277838bccc328df7470a37ca3a227413e6132322e3edf20fb899fdca51a94919ca1568d28e2e3ae121b70f0efa8be42cdd66dc5c11b1355855a5c9f44dd651c24b71f0ab75852acd7e3fcfb6d8c31f661a1c3751775ba4bf3f8c307d9fd8655075986e928cdb2f86db94e2151979d3096e9851a1173a61eb31d2c308b9875187b6c6d9d2eb938759872f12d7d986a33a5df1123a7c8db988a31fec3040a8de675c2507a4843bac47e82db20e2fe12f328c7fa0ec32f830d4a5b0b33f9568d1f6459b655837a3c4251aab28cb6212ab30cf359c9c408ab22ca31ff2d7d82cd1a7f2aca361c662624443d568b1d64596625d57091b60e6ab22e2675bece20fb6da3c36cab93c4c8ca8c16e0e21df67fb0dba0a33e845be626ab116eb11355a462467f90f2d51bec14b2948e2622dfe2228728df6c3779dc11aa33a56621c2768133a5aa36184c4c6810fa30a3410eef48946c37d843a3c8b87d43acc9f758e9445071117490e8d074bbcde43a4421911729f2a3558489742e8bf174fa3fa7c268aa3e911164baab0917ca940c38e94a630be898fef324a0516a128e3e5e6889fe3cc41e663fde69f08cc1e6691923799deab97879be5113bc44666fb166ff4380871bce3434891aab22c4bcf32e8395f67f918394f92abed098ca7e26213190e53e8c28d0ff438e5246fb55bbd460ce8d49c8c846556e5879e73310f93a328b1fe246f94693e1b53f3964e1b498b94f98cbedb6cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x40001000c00004000100000000000000000, 0x1084281dd251842000000000000000000) :=
  checkBlock 9 8 17 0x13f473fc73899b9d3edb2cc7d966899b6424fb1f6db43e32ab20a3fcef43e220ff273bb0c0fba390993c4c263193bca3334fb2c292ef0dadb084d2465a2cf250be56e36c3edb644d57271fc3bce6cb032e6687a2e260fe0fe8b3bc4d1110f45b2e4e2ac65c3c414b665a2ddec372a4459879b6c174c2b34f844567491f6ef246e509e1d67d4f809f59c7cf22469f2cde67d46a322addef91e63ac8fa35197c846612ab27c439c48d72891ccddf2f027dd74959855c3df21073f9f50972837c8d4139ddf05082d24f9a08464db0f045cf5de8cbe6661bc938779b6667309f7cbcdf6db65a5c1f3133ed4a1e70912f87a94ff3e63207dc5cf28b0e98b889b95ce811e67d9cea53f8bf27c7cbbc524c63f87f98e261232d36cff779dc465f2468f91164b5f3490fb193a5dea10ef7c831c24ff079a69fc918958ff497cbbcee093cae1e7fcdc87843e56436dbbce988848be48d11d408817f9228882ea45f2ef50db4889113f9b644488b94db46888cad1303d9dd27286466d84f66f2b48e235b2227f77c158611195a469f1867db6c0db95b96631907f98df2728ff0eb7da32f93953e2cc246eb7c9ca9f39d2e509fc079a49f56608d9663e7d1fec33edb60872227dd44f27d7c889d244ae1ec33edca8d075c8d410aba0be4e7236ff08fa467f9e491a090572cf4fa05f3c9f51608775964e53e448c55a45f33d465f648c91bfc245f245cf5191ca7f891bfd3e43d5643db49584de56db44493c8eb624f230be8d43cff0561bbd96a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x40001000c00000000100000000000000000, 0x1084281d5255842000000000000000000) :=
  checkBlock 10 9 19 0xc6f91f608f2198d479682e964f20ee93a1f2b45bbc41e5a115222b73d458f91de28f3372bec7090f1492b96d1648976261c29143877a4688c3c37813f3b26c8dad85b6eb0e6a889cb077487d049e8e91bbdf67ccb4175311192fb0e1e1f27d0ba7777a2c1d3234461e43c91bbc8d7db9546c70fe4cdce798fd070a1e0e7c9fa7d07f839fb053a53e03ecee3e779fe87519161c33343c87a1cadc1483ba58622e7f10f3fe667990f61cf4a38a3aacff998ab0ef709e68b3fd87130873ccfa0674096e2e45a8c379079a837aadca408ef10b2d0de77a2cba1ca6130d1ae963acc252fb778fb09f7dcf5f2226f97e83fe365d113618917d83ed2263968eb7e91af901dd1f55c8d3308aeb8b898c5cf9048974cf5b1bb33042cd5fa2271d6e9dc3ba05f601de9643899ed3315b31889b74eefb61bbc8d898c6c4c4fe10e3390ddeeb8bacd46b70e58d84d6570f61840bec40b0c8b03fe367d439e620e9b0ba8161acc3987d9f461ba5161f43fa1f170fa812dd66a30a399a2e2ac55ccd662044cdfe559f51d7db940fb075590e1d3174cde63e4222fda288710245d34fd3ed25f6c726839a2c72a8c638a38b9f282bcc1fac75596e28a4d11788bf41fac7559e6519f4b7a4bec0c65d9a8fb43df20793ebe546c32f831ccc4887f9028b3e9faf907b20516574205c2146ff998ff3e5f73d3eb945589f28eab9984f4ba3fcf94a4fb191fcfd7db1e26bf1137e839d16ef02cd0a48a2d0673bfc0fda4a2c8177c4c4593b06545b9dfa8bb6c26b1d26bec7e9f210afd4b4f94583fe5a4688d6d935f71911ae95181e69f95847636ff8b9d244c798fda4a6ab3394f91e6e93e9197da8d7e25a26b0f8c9d28b0f3a4917728770a28510ab78e91a0f90f93c9dc07fa4cddfe85b69f49aa349a889bfdde7283c995f32d8c9d2a361875acc1bd0a4587c9ff33598489a422d66ef23587130899e685558ab0f33f9f566bf149087ced461f73b47d02146fb1feb30ff519b6c372c749a0db619476d46829313599b68b3edfb310ab26891acdde48dca1e6a345855a2c51a34728f37ccb66629b1328c9987b79a26bf3adf6043d4689cecc210f2ae7650a2cf93950a7d034becfe8d1de13f395f67f89826a15472d61c658ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x40001000c10004000000000000000000000, 0x1084281c4210842100000000000000000) :=
  checkBlock 9 9 15 0x18d16cb26d233cc3cca2cf64ac310f619f68711b47de612779c94b710598ad60e1bc09b339eaa48d8cb45a8dfe18484a7c871364fabcc322c21d162127961aa4888989c60a4685974ad67eb3088bfd8624aff41c2cd2e136b59fc7c2ce0eaf7984ee2325059ade1e79a2dd620e3fcf392a7a7965c84445864f93626c84c451f59826e0ef30e946a421d2f34d90512530bad3eb3578a51e675b9c5f0e7759e6af079528da9f08b21cf20e988a128f9651ab31097389f24ae71dc73935d642443d09759e6af1dd66815190708325075c464a4766321096a363cd1b3ae13312691f4464aa354c5c3ad5e16697136af0f34b95ecb37a12091aa597597d8bf15e32c20aa4889e5463cd7f0915e146eb3cc6f3ecc322c75abcf2a592be423f237f846c44bf7d84b9c4a90e9468a54592e770309ec20b2741cf6812a4a54791aaf798e94142cd0f1704b9c65a57bcc829d22432557a126110e4f8a579a2dd6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x40001000c20004000000000000000000000, 0x1084281d4210842100000000000000000) :=
  checkBlock 9 9 16 0x30c24ee789824e6b9bc4d869f43c0b77cc4cef0de4ed233eacc3ea42459f247cde232f942646f34fabc1373e98d661047d7c9091234dbbc8d3958673830df31347cef07d72b9cfb14b7c91b77966ff4388723321091baea2f93941848b30eb2a288b328ee11b31bfd29247051867fa46f93ebbd3ea3099bcd23368414dae77781be467b21dca4143ade687598e73bc3e4d6f30f979a42828ba43acc32804394c8dde5d3e8c2a34fa5c839e67f890ca48730dde0f345c4c3ccff909ec0deff3ecef2ca1d8e1099f98e779f67b044e1e8b3db0c2530f3ecf2b739c3ed6e877284b837a6c8b3d887a2d861e67fa2cc343d0c4864661bbc396523b890d0d231d713318eb43addf291010e8d59b1caf378226c746a1ca3458b35a82d58f05107416929f851c95de594865207fa1cab49246e5486322bc971fe91882a5d3e51bbc09b4f96e43d667621e2213e7d82b95213c83cbec15f133fe325b844d5f25087899fec7378977d83ccf29f01bcb28d63a1d165503191679234f60eb9298d6e0c68b3bc31add0e910a311628cf287396861054fc8c21d8eff779f5f2a10f35987f82dcfe2677946433a83fdde1feef519d5361ad220de3e4f23ac4c1670f13731bfcf2c307cc4cde276634a4484c6949293793f5ac4cba915b84dcca424f33fcf24328e9d893a0e5d79abc908f27386f486461bde614cfb51a5c116712e837bcd231e646dfe84b0cf29b4f8619666316e2dd66799864ec4f98c3fcc6b316e18d66c39e9e416e5f7f9ba374af798af638c37287d91759142917c887c8cff12557bcce506f57a2c236637f9e6b507fcfe1e79b0d6713072a7df65a9ce458ef61a8d1aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x40001000c00004000000000000000000000, 0x1084281f4210842100000000000000000) :=
  checkBlock 9 10 17 0x88be4e5043c45f33344c888899cc637c840c5c89a7d5e0e988c25522229dc3d0724e87be47c83ecb674aa62273ccc11aaf7cc4d16eb087bac9286b22f1b394de7580d713a59d64d84a343ca2d52b3021d232d285ca040c5e36e73ed46092d2d1e7b117519224bbe5e616a4ba1cb712ef359afc0638bafc13ea14397f3307c9439da850e3e5ff130496764fccd0e9b7d850bfc3bd43053a42be464588b7fc4d66266fb048ba6127dc8c3e64223f097488288f749ee463a414af950a228759c5c45e0e3da7dd62a45991a245167704651e4f9194256a8124a3a46f5aa46468715fa44f62a56644c44d1e1f321489744691317d02e945abc82a5a3e42c8ff8c87dc4c9f7ca1c44cde40ba51620a74a3487081748ff4394a8b59a85e6c70a51de4a5f67ca44c77292908b89966f345c9f9de63bec848245f6419ea32f9548a52dc52a8c848394f9479ba6b0f33c9ba9b51852a3c9b63a041e54a116a5779f231dba911e628c2cde67fa05363fd1a22cbe0b6b30a39fe5b90cea1feb346a2ca327c9189851a6c48becf977aa4ee17f09092becef63946f90bf9284162e3edde7c8e545cef438ef6d48546793a43961e7d8fb5f843b1ce9485ba1f29b18efb22dde9103ed233d9289ebedde74aa622c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x40001000c00000100000000000000000000, 0x1084281c4214842100000000000000000) :=
  checkBlock 10 9 20 0x549e47c80dd7fcd56aa93963607734d2411b348ca40cd49a469baa911af91233a822aa4f94287b46b95f6a3083cce2e7c845d5ef90a3c4d5e9f3d839a4642be42a51a2a50b1751bac1f2619283ad0e652362e0f274c3c41cdf1b1174291aeb54acc11af34f887758fb4d822f0591889c1d3eeb10775846a2e0a44c7583ea7c8d45c1dd2f35794a034a6d0e41bec57874a7c74a1ca545bcd6a3bc3e441d02e9295d7171134164645bfc2d50a45dd623ae94581a5170522e1a516e94694af303ccff32c4d174587cc7c3a4ca22d3679c5c7375a1d66c70fd8b82950f3b2dd6606396a879dacce789844d8e5aa2c7298e0c7439026345872916889027b51c5cb77d8102af3d88151be4c710a1d285578e15a8c74383864a4d4083dabcc752acde6bf13111611a8b7faa445c8b1f5fee50a4b9e6a234dd08d8b9172d1ddfeef054a35ce91891c3c92bfdca1ec8b7c96b135187d136a341416ebf0b75fc5e0e1bc8c9f4b504dc951991a8dfe82c6c5a89296a394f90e41c3e8f91f3191dd0746c94b57f8235f3255bc4d662dca527c0468eaa9294a68da0c7b4f90f5bc4c14a9b8bafc0a93e4826352cdd7f8234c6e522c8887cc9e461d48ca349b375feef3d88d11ae53e56ea37d898a8c3766a3ca7c3fd0e3f428cd28d1f516525290fa6e9a56a4c5078bacc2cd6a4a60a2322d6268b4397ec7042b750e11a8b8981a5168d51aa41667d45e3e1132fcfa46a94a37d82ccfb1f12351bee7a08ba39f427cf243ccc27cf2235465fbee32f979b041ba46c4ce94f8232e53bcf72508998df23a51620f133a58ef3091a0cf33c9d22227d1e6e9458f91f2444f93e8f36e9e4e992a7d5e1e68b097838c77988cb1dfe871ba11b8290f290949948a379e4fa0f93c9f55e9f07cabce5828799fec7439053cdd208b8da1eff51a3566082bfc9e8b0c71e6b33387da0f113743ee86ff45831cfb0574a1ca95a8fb1137c8f957a669f15ee52cc46e263c9d21d474a34dd9286e9e5f6a904c4dd31cfe2674ad56ecb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x40001004c00000000000000000000000000, 0x1084281c4214942100000000000000000) :=
  checkBlock 9 8 16 0x44ce92dbccdb1b67f845bf5e6b3089c1e8e6d826cba8b1bde69f0a345df646929117176d91713348e92eb119849f687846613230c694c4d5edb4788506f3ca360dba4c5d2984a340838dbfe5a8b5989fc4c0db89abd161f69f2269090f6da2cca1667946ca444d3e45b8596b70384da2bd0a834f91e4384db6c59a1c6d84b50afb4d87dd1cdb65a7ca60af246cb36d3e8310946accdec70f34d8db4f836e2279a1d0a27cc313634a15c2166c33cc8d8f35fb6c2ca129f1f60b38da163236e12a3408db0f34793eaf3ec0eecb4b844642c34d9a4197132fd8e17eaf27c9b205b7091966184dc5c57c3db679ba5220874dbec4dacc21d36db08bbec45d0adb41adc2272947b2d52b50db10e6d9a5090c3425029b5995e0db59964b74f861c6c439e6db0db5b879b6c6b1e5669f102206224d55ea346826cd2c31116d8db5f8774453e4784f9dd46812bc619e6778329a5196d8598756d9653e47936855a838a2c1dc79abce29f20426cde1dcaf45acc36ce21e6794d812387abd1e4fb6ca32cd6e4099422e4656e8f6d9e659859b6c874da1422df605bc7d065b21db65188bb6c8d88fc250f6d9e65323643c9ec7c79abdb66f1e63cd5e8b59a3552c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x40001100c00000000000000000000000000, 0x10842c1c4214942100000000000000000) :=
  checkBlock 9 8 15 0x43d46af091a5d172be1e1d69f83acc1176d997430db82bcd5e910f3459b609dbae2e459b70f08391aeb8b9b679abd66226eb3948328c22c495d71151acc2bdd7075b84b95edb3cd7e61a947988ebcd3e1b70f5982cd96e51961cb2336e232509dacdd66dc5c65a2223acb22eb337a2c4ec22c8d59c44af75c1c1339fb9d965982350635020d1b2373c65b68392322e91c44af246cb75c256e02365a6b08d57bac9b8bc1c2228f40922438b326c4da1c4d91365a7ca6468f3117468b388bacdb226cb37c258e10a888b3899366588ba0c9b02cd1a4fcfd067709b3aa1426a9f93b2de70961aa41075fa94da1e6db1336d8cb79a6c0a2f336d5e9f294fa0db6398665a5c79a0e9b047bccf64fabc82820a8b79abc22e0ac34f9f457857b6c88b0cfa43d968d488122cb87cf479865c3d07339078d8e711361b2e126d0b74191e41e3630c88b2d1614d89a0e79a0c2151161ace128d54826c79820d5ef36393e26db6912ecf41b70f1e707529b41661e2bc2955eb383a3592b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x40001000c00000000000000000000000000, 0x10852c1c4214942100000000000000000) :=
  checkBlock 10 9 18 0x6d9dce75f96e5aa94888ee0ee8336cb35baa4da17eaf05f966792e845e934b36d92368af31cdb3047d9e6bf7ca948ba460a55998ec9798f310eb389845d6e5d1f63ed8e579662127f90988974a564a6db6a99685183bb6d2104dbbcdb484d27ca8d865995e7931c5f8196af63c4cbf4852234ad43e67a438445ca9ed2410f3d3488b57be5460b30db61a6ca334a13494a56a0717dd743c851a6dde3fc696d98f4910e1469b146bf7d826e774b6191f252470ef4dc8db6f952b04fb250f311a7eaccdb40822ceeb31d66dabd6e0777ca5c36caa3e5fa81618db0f30f37db6d2ebf2cc1f32d929f6c73889713618cdb5189b7288da5c3be9a2273b90a8ceec32bc0f2f339d7ee13e857a94a31fa236694b8f34f946294e2b32fc0c34db1ca33e86d4085fa26c70ff5982fe77357995f4d38b856a226fb10f92b6c396367c87296c96be5f64fc2d6630f46db68324a11334ca5168f90ab316626ceb4f84fbec9b7f87ec85e610a9f11396a3caf24a9b6db1c1fe79c4d1a4d94624626c22d665d7ccf41b70f41a346d9f2fd9d86da5c08528a7e26236ff6da344edf67991b7f9b69b0f37f8ff46ace5ac308d26c3cd5e5ba2c27d8efb2d47989f09acee7ab77d93f5a818cbe44cdb395668d2158641ac81d5160973c8fc7fa8c22e1e5d61cf40f2831f313459270f251ca586fd16644ca336d167d90f6187c8df3d061d867e72c4c51ec2db92a34d20db7f8c39acb612cb16e18e9f2061210ac732d6a42432d3e2cd0e3fc44d3f091363cd3e3790efb6db1c65a265990e24efb425b6b796836c32dfe196ff6dad67e57b1dfa71548af246276c37c902a92d46d86f0ff98add5252cb430cfb4f8c34d8ef0819dacd522056a15e59a147788559aa65a5d0f95287fa52791cedb31c73bbcf954bf4394f95b8f93954652851a267c9f6b7294428412db6d5230c7da8c2134d518a69455252b6d1e0c39db6c872121acdb409ca7ca7c4d612a3061ca5de10f31d65b61864172aa5668d01b733458f34f90ea9136495b60db4daa452652e57da965a1e643a266d8f37daa452ad5fa71036cee8d4b8595a95e36c26adb73839cf30f729f28d21d4603ba8cf3491fa25c47dcea330cf239e6adb31c39c919e4e1b6b943b879abd160ee63bccdb30dfa0fb3cdb5caf9529f58319 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x1000c08040000000000000000000000, 0x401084281c4210842000000000000000000) :=
  checkBlock 8 9 14 0x11d2570997bad0343a5c1d4f643860afce97f9170833dba4111a1cbdfa81a1dd640c2363284bfc106ff989d68765a6c07ececff1732e262b415a7195a26ff18d7e14b4b197130f70f019dd6fda58eb3f627170cba89ca26d7e89bfd0eb3063879fa14afd979230e24d95307748325d32944426a8d1c8dd8894a64bf44bd116589a94a64bf50e48c445524d6530774d44aa1473bbf489889c445991d89a22a5325fa870a9918831071783a26e99f86e856d0c3bba64606d899d2ad88d151d84aac11387a068498d3227e63508a198d1340d4a30418d0edd41820d0f4547474865c75099887160bfc10ea1608eb034d821c7120d139fa46531139f85741b2c4d838d54a96e91a8ec2556db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x1000c08000010000000000000000000, 0x401084281c4250842000000000000000000) :=
  checkBlock 8 11 14 0x48c8ba13193fcc907d919fedd064c8cf6285fe9b081cdcfa07d9ec0cff4d91adb44c14a4dd466314a51bfc9f4d81fd36a1375b6bf1b639810ea13f92e9f65ab45f841e620e6ef0e70711d3291b039ec8c0c146cf446c3c4761e8c9f2ef91a8cbf3d8419cc1a65a72a8c9704aa14573dafd137f8519eceb08cbf43dc0e968997f1732c146cb4192e89bfd0eb313f89898c4c51a9535325fa246a3246e92fc38b6c5f84a5d2db44ce64192e550529dc83428226cb6d92a5f15ce64bcfe1e25323294c921442842cb5922544d50b2d91ba4bf8391306e9cce1899195182352a6174c8c464716eb6e12ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x1000c08000000000000000000000000, 0x401084281c4250852000000000000000000) :=
  checkBlock 10 9 20 0x6381a7c12a52a1dfeb304aacd0eeb10356b2c1cd42040dd679569ad3e1034699c3751a8c9e443b0546db1118981d3230e2dbb69068994d430256228d3ca8c2350611139b6d5acb8782555a64c44a5074cee233f3e40839e96495889f27983aac559d66d883aadd207955967071821673d7cc0c26a9b819d6fda480f6a54393e50b6ceb1d2ab6e90f1fe55acc91923839b60ff033fe3aad658a509759883b754a147230e977a2648d96ab36c48d97070794f9666dc0cf93d55a10eb33758329166206bf6e848c5194aab32ddf0f1274f9b7033fd5a226b360c76821fe41d573d36c146db0a5a0aae1e0cb56a7c56992db81877a8c599de9b09b5fb6dff1d1238196613d91c1d5640c48cf981ab4ab305b719999f474a5a0ad8cd2c3da2226c7b7f89b1ed0ebf5984c552ff043b04bf50bf44c4f9549ac28d3f318a93f4d6b3111294c92cdfaab8989f21c1925f9e44b51a1e5529fad9ac0be614687aa32fd235827b10e03e4f2613fa9446852bf4953e696a33dacc3a4a3549660f6b30409ed82a33a441ca3a9afcfa9b8183f622a91ea445fa8e9ba0c303569829f0ce1297ebd5191fb132351143acc3f4f6142fd899d21f23d5fa4f0c97cccd139783a4c29f13e2b65e4a9351eb11325d3332ce0eab7582b556eb3745484892a50a1c9b5f88323ac1294ad51bfd1314a5495a4748ea32ad040c663ac151c0db7172324d97e26c8d6da2643d66102a30e936a6c25b0374bfc4d80a7513e52f2f7596689a1c03a4da469049135c0d460e941c45d64441f26d51cb428dfe75c748984b97481519fedd65a7c43cba20c89a8e4625e20f2d749743d65e6d07ccbcdadd29aac091cc5465b44497a22f5a289f21c28d0665a0455865d6d4632ca6e98e893aac18d0221f2b43956a36e91adb54917102054a534711a81ad9f26b48d3e7f90e0918bf5b3e62e7fa35193dc0c9181ed2b175fa26b31114f966eb11943854c8c81152445d72f01d65e5b54c4d3e7fb2c235d60dd94c4d0712fa1a26eb2e83bcb42832f44e8a8d466460eba2cbd132541b627272268d88aad5b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x1000c01020000000000000000000000, 0x401084281cc210842000000000000000000) :=
  checkBlock 10 9 18 0xdb4468b1726640d323bdb652408da09f4b5a4ca5e73d05fbcce7a08959488dc4dfe1fe9b848739cc1cf2795a5c3cd367791aa3828f339c8120aff7ecc440cff968bf7e86da34fd388a2c5c8b894cf4bf81bccdb418e73fcdb77c64549de1d6871ee5a7e82a4fd8bbad05739037fbd41d6fd206e18b923282132958ea6b0325675c441f5c264870b9e22fd028c9a24a55325a9cb059e879a2f2d028e2f336dbfc2d64611b3d475b70512a2d66a8ea0a2668dafdfefd98836e2333087368bf21d2e3cc79bf546b50811113ea8cbf7ea3a6dc5c728e541903215de998c8e10255d68799b9c7d3fd051de0c983cb4fd4a840bac23ac97ed2d4682c5deb512627aa0a1fe77c64fa051ad60b3120e7fc651a1f47384cd2e6112e99418994ac1d1304aa35461028d5ac167a147110a34c84dcc56b058e87791164994ff0ef9e89493546899f49984fc647a8838ca8dd7170873f873a1d2e40843c443ea04ff32546b5064a1dd61c33d4b8972349b20aff1eac951a65fb3b23a16b299a846cf4f564851a34952a622083ca67a8d09746a643f9de265ea7b9184cbd41328d4a851d2ddf3d10577c4c4f52e4c9313d52b2b0954393d9594612b3d9abadce414135779f54620cef4cc642829598c7421cc20f67f234875181f4ceef2353254cf5b70f2366d91b22edb44cfe21c4f5b66f4243f4df03046c24f67f8369fa469eb11439fd2a4cc2361237c6c30b6d3e12337a2f4b2fc4246f828f21bd7e6d9cd360956dc3cfd11b36e1e870194cf4b3d833c8d366dc5c20a8bafcda8e896c5c874151b0951adc27b113f69236c7fadc88a7c1cb137f8fa0e6db26d7e879987fc4cdb08ed2d3623a476534b44d057ec0c226ef1fcfda58549744d9f50e226819ec9b36d6e1de871b67f2a51aa312b438444ca875187e996266dbae2e0e53493440d113ea0a8ea6c3787d88872fd2321dee53e9357ea1d6a4c43fcfa1f5fa0fd989649b371357e8759cd1a6da0c4f51a7ec4c09ea3468fa7a882d75357ebbd32a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x1000c01000000000000000000000000, 0x401084281cc230842000000000000000000) :=
  checkBlock 10 9 17 0xeb1bc3a9e637437652eb23a7584b6c07f6ea1db681889b6d424b93ebf10a103339bd063981ba455a9ec2d606735086ea0b094fadc1324d6d93e1428727c3ccba3688b9e65d509026f425520ff81bbc1f542e51e6425d61ec87818266073d474b220687234dadb5a84cdb60f220af537d2cbf36cda070cf4fd999ea369bd2a0db052fc8136ce7035ba6c10246c3db60fd3d53f1b257030ef73b6d0e3f47ea7cdb11d959b703798949ec87099a05fa36bcc1cf33879fee50dd948a0c6dce7f846ceb88d050eef0a09fe5249e3246529819197f8438dd3f91a77c3e22db3e9494c481bd42934b899d639454a32f581cb412aff6d826f316da26ff999d60a9a3ca4184b7192542dd9220632f581c74088c4dff33a4a327a89f56c2565a9aa527b0813ea6e06152a1032b26a2f51ea7d1de23b5140a5a3bc9dd16231975bf62e20aff10e153294fbac3d812b2d469535f465d68ec5c40905469364650e11996a347a9baa94f88d2fd057f833cb496afd1d2328d5bc0c1295496c8da28818e80db3943d542a50e5b93f296eb6e124245fbfc2627b829fe3bbcc46dfe23411c972f9bafd959ce9f07ebce660818c937091ea8cbf5d71727a8c9fee512f9a897505fe8787e9f44b60a415fa7f8439b47fa551b31284dd89827e5e3d62efd43dd6ef1de8c8ff0673d9f49f233099b9133bc79b7420b517ebfc81439920ef3b896c662e7b1de9f3f43bd4282bfdeb031de5160a8c992819093689ea844a535879ff19424fa41484a0ae74681b68b2912943c25badb4c9130778cbac3751d8c9350873dadd23324ee0fa8ec648d2dd030320a132fd8d911236e723689bfd0e088bf519414ea6b0da9b5bbbc1dee787a0a2344c60aef8988cc5cff81b940bf198e83a97cfa21c43addba1ca8d1320ef989660a88cf48889984b749a10f729344d83f97d0e7d105989b42dd1b87a12dd9489ea0a4d13d829feef73b6d6aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x1000c00800000000000000000000000, 0x401084281cd210842000000000000000000) :=
  checkBlock 9 9 18 0x27d4256b6c2b5e60d71b0d70f2662125b1ae369f40c13e613189b4393204acac97438187e9ac414e24aa7e36ff105257030ffab86b7ec6d32f359a5c798fd26af344d3e1ff2b598fd06ecd656f32de061f24b5fa56c4c2ae2626c4abf5e7331fa1fa8335937038b839a6c6344c33a2e7b2ac1ec55c4cc63fab4dd026e07178c8810ff81b94b32687f8988ca3b034d4f96ea94fa39c40cc655c643da367f848ff03fdfa09b7ec6d0579cc52b2b44c09b7fbce67171360e9adcb51b7993e7fc0c0a596bfd09818295fa6789be41e67f936568983ccfb554c446cfaff32442a95fa2048da073725a79834a14f61b4ce954dacc3ce563cdf206735a36f307d295faff81b7532a30b70fe39e26e53cd464d840c6c18dfe1ba8179a8cb7041ba56e7f850a947572a6e0613239472a3620a635193269154f639cf33fd373d087cd63282aba4144d882a8c88a6cf73d2949a1ec1e6a53fa86267d0409331938840e32f34193d89c740fef38d90f1e71b5087999cff518ff13d28a6c46e52a14388ebcce712e51bfd3240c8dbfce73cd1952bf47f8ff1e6810ff398fa7b50873c44ff07f89a05461fe9712e874cab56607739adc3744167a56acc2b4dd8ca1cce20c8789ac3d0edd1b4fe99079c0cc60f7133f820a4d899fd6e089c3cc673034934f67f59a8419c7f1193faccfa1338c820c8a7f94c3c43a1f036ea945988ec25053f9fe1d4a10879ebccb781a6db6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x1000c00080000000000000000000000, 0x401084281cda10842000000000000000000) :=
  checkBlock 9 9 18 0x55c4d666dc9c3a6462b48d6d81b6b394cf6370f13d1671302467b29474e1020cf4c6ad3fa54e96589eca491c751b6dc0c214d63e4b355a06103969fc4f9d4978ad1073f4feb33bc969f3039e83face22e12ad96088accce50488ba4fe55c3c7ca3b032231b6dccc44cd60fe46c0db655c5c24e8da1e6ba58872268d55a060e94aa0c9f06f4a848d294acb4819f212a633c9c2ad1297cb762623b3f749fd962349108d879228719612381d151a3d5ba8e9cc43d236ea3a4188306ed068a8d244a61318ba3459c74f5046c5e661d33387a36dd244de7f6dc242132301567b0f43a271b087469110dd4c65e9abf636ef45d560fe0ce3fc3dd33f1ac0c6ff43891ba5058782a4d71b3a50539bbd964f436ba446e0a10f1d9fa0e0829155aa11d2a93fb2e0643c10e8d87aa408d37676714190ea526c82884c1436a6cad244a938846e269a9de99c3c50854a44a18790577cfcdd439cc1350e22234914870889167e2ac7421e5288b754248821e3294b748d23b03529fdb6b511b599de3a51b6d825b1335bbcab23adb08eb6e6e1fa6577c6444cff319b6dd5282adf33d648414ceef01ad4a7f968778fe7b2ad423fdd31336c0fd969ae26559b7330ee0ceb33f87a9672320d4a20d361842328da2a3a796dc0e2e11742c4c45e26ab46d0312a13126d151a2ce3a0e7336eb6e121ec4262621eab8daa4294445fa82c4cd64d8ff1ff110a58ca7a98a6afd8dbbc8e8a58dc0c262834663a9e894a1c77902a56e84d222874dcce2533112952b763623b4b43c8e826a351d9899d1b82a0610e73a34444e64a50edd84b6d6aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x1000c10000000000000000000000000, 0x401084281cda90842000000000000000000) :=
  checkBlock 9 11 15 0x8d83a7c27e0f2f40c12d819fe9f050ff3ce06222676d81d6f574a0b510f56d86d9648130a362ea31d21eaef1b4f93f4de043cc71b6d9f26f1de9f3e83a53f88cd62e12263266f312f99a4648dd69f20e7e85698cfd9ea0af907598e869180c6eb9ed0d2387874c3c4fe47054cbbd2e26a993e4db45c132eb4fbf546ab0ef3189abf5113e51a4accb0f2eb46c3fd2a32c65aad1b87855cc5f33337843a3410f65c45f279214fa065a34ad3f4c26b4c86d1021e655c9c7aa62ef369fa9982846e227e9f20e721dfa4d7aa3436cc63fab47e8614381f34b96a34fd4f8ce15a7ad2c4692adb3fc5c2950a49cda25b3125af54684a506f57e9369951acc44ceb338e914aa326e060fd40a1c40b9c1d6fd12f0565a069b046cc73d065c3e47053f52e20c7ec4ce975aadde1fe829fd03089c3dd6ab2624c4da07f36cc63a5684f63a5691b0f45c4f4d28ec44134fe4dc14ce4c4a58da8db6146690814b9f421d3624679c14cb4b9333f0fa1027d7e834935460db82bbd364c99c0ff77a6c7995643a5cfb1b09aa7b0f4165222edb051b2ea277c3d134163b3107d9ea0613d87d1622077cfd0e9928e3a40c48cce087389deab9fa5d1b09aa382ab566b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x1000c00040000000000000000000000, 0x401084281dda90842000000000000000000) :=
  checkBlock 9 10 16 0x2a43951ae90ef81c143a55282902f3039c3e0a098a04e7054bdca74952e70fd409d20739567afd40dde41c739df1b40dca870757492740c1ceff0cf0546ba43adfa819fe877790506f8192f2308d9be0ae7728426667f0ea1fc8750c0db654a6c8d88d95e562643fc260623731778368e94698c109569fca94091ae50ff7e8ff4c43fe62fd40a0a265053f89e8757e93282a052eef7383fc240fd8dbfd0598bbc4155ae543887c6423a6d20aa498a4626305475ceef1ba229fc21e5f7288dbfc73c441025198834cc4b69bc14ce8d0ef2288dcf48d374e5424fe9ba6426c8d7394b26b1b7fa121098198dba876da8c46c87ba5133992b51843c9e6b4ac2362284ba52e0889cd533d236a31115190efd21e5192f057788d91d152dd849e60a988a6a8e97c9fc4e1e73123878ef43a8db6ab10f898889fdb61b5561de1dead6d91a733ac0931b39a06874c84c9bc46e0e0739551b358791146dfaab1111fc818386f444817ea06870395ceef87a3693894c6c814687d7e840a470f98839dca8d20687149389deab56c152e15a8103be3a568ef828657e99d094091ae704ad5a3e98e1e8289198c0fb4b73c15de18cfe21e6346932db08175875c45ce425fe1df05236ff6da1d4625249c7f8293c1fdcadb0c677818dcea3415fa6d8799fe7f1b6731de7d56a042b60a6d9469904d652693f8558e86d9fe889fc81222ef3e8550f67f9fc819feef5693511d2a8256413199cfa817ea1d42b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x1000c00000000000000000000000000, 0x401084281ddad0842000000000000000000) :=
  checkBlock 9 11 18 0xe53e44ce46515e7031ce91c3c1f28d0f346c0c92870f9469c2779ca1de6d23663050709033f50e93d3cfa9981953e7f276fd39d0f06fa2a660aa125439d0e1b68d1ce873e9190fa9f07fc765a72a32ef20620adb3fe3672a3532a3046c5d2da555607f70cf436e37314681cb2346a26e11b6222798790f4baae661571d4b612a90236ff1e6828d0f39984768272d5c0f3419e8f9899fe060c72f40c39d232d90337c4e129f5481cf114aa34254ba88a7c598ab8791b02452af93fcb454c7606236b3131598f2f90f2a913e7382a60f2d47511a0846c0de695999bc4a60688903445f2040e366b24ca51110f88be566729f40fe9f94848caab37c89f21ee772881acc7f1bd0e990a927dd611a8c9c307212eb7c9ca77cbca48da728384f981840e5a495981fcf30343d2a6fa084b606f946c1867a94b95321570f27ce704cc0e46739fc48e0687b8613054b82571187a34ef0db339114f87facd03252889f29f39403592ea27cc0d3e73a5ca13f8f939436e8a7c9cb110207493c9cb45a7c151a15d4a488be67b41779f44be32082c464e9f3c8f95587cbfc0fb23599ca7c8416470339d2e9f204fe03ac4cd61d4f2247294bd2e9f54c2546ad (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x1000c00000000000000000000000000, 0x84281c4200000000000000000000000) :=
  (branch 88 (branch 101 (branch 99 (branch 86 block0 (branch 142 block1 (branch 62 (branch 112 block2 block3) (branch 150 block4 block5)))) (branch 90 (branch 109 block6 block7) (branch 87 (branch 110 block8 (branch 117 block9 (branch 131 block10 block11))) (branch 81 (branch 89 block12 (branch 109 block13 (branch 119 block14 block15))) (branch 84 (branch 117 block16 (branch 129 block17 block18)) (branch 78 (branch 117 block19 (branch 129 block20 block21)) block22)))))) (branch 100 (branch 116 (branch 91 block23 (branch 119 block24 block25)) (branch 122 (branch 86 block26 (branch 62 block27 block28)) (branch 86 block29 (branch 128 block30 (branch 74 block31 block32))))) (branch 99 (branch 86 block33 (branch 142 (branch 112 block34 (branch 119 block35 (branch 84 block36 (branch 63 block37 block38)))) (branch 62 (branch 158 (branch 112 block39 block40) (branch 166 block41 block42)) (branch 150 (branch 54 block43 (branch 46 block44 block45)) (branch 54 block46 (branch 158 (branch 46 block47 block48) block49)))))) (branch 96 (branch 110 (branch 109 block50 (branch 89 block51 block52)) (branch 122 (branch 89 block53 block54) (branch 128 (branch 78 block55 (branch 142 block56 block57)) (branch 74 block58 (branch 68 block59 (branch 140 block60 block61)))))) (branch 95 (branch 87 block62 (branch 75 block63 (branch 90 block64 block65))) (branch 81 (branch 83 block66 (branch 90 block67 block68)) (branch 117 block69 (branch 109 block70 (branch 89 block71 block72))))))))) (branch 128 (branch 100 (branch 96 (branch 74 block73 (branch 154 block74 block75)) (branch 90 (branch 99 block76 (branch 119 block77 block78)) (branch 78 (branch 91 block79 block80) (branch 99 block81 (branch 87 block82 (branch 81 block83 block84)))))) (branch 96 (branch 99 (branch 109 block85 block86) (branch 109 (branch 91 block87 (branch 89 block88 (branch 87 block89 (branch 81 block90 block91)))) (branch 89 (branch 141 block92 (branch 121 block93 (branch 129 block94 block95))) (branch 129 (branch 81 block96 block97) (branch 114 block98 (branch 119 block99 block100)))))) (branch 90 (branch 101 (branch 99 block101 (branch 114 block102 block103)) (branch 97 (branch 80 block104 block105) (branch 99 block106 block107))) (branch 78 (branch 97 (branch 101 block108 (branch 122 block109 (branch 129 block110 block111))) (branch 95 (branch 109 block112 (branch 129 block113 block114)) (branch 91 (branch 116 block115 (branch 68 block116 (branch 60 block117 (branch 80 block118 block119)))) (branch 89 block120 block121)))) (branch 82 (branch 99 (branch 110 block122 block123) (branch 97 block124 block125)) (branch 80 (branch 99 block126 (branch 95 block127 block128)) (branch 95 block129 (branch 97 block130 (branch 99 block131 block132))))))))) (branch 83 (branch 138 (branch 101 (branch 100 block133 (branch 84 block134 block135)) (branch 100 block136 (branch 96 block137 (branch 99 (branch 84 block138 block139) (branch 97 block140 (branch 117 block141 block142)))))) (branch 143 (branch 101 block143 (branch 100 block144 (branch 99 block145 (branch 96 block146 block147)))) (branch 148 (branch 101 (branch 125 block148 block149) (branch 100 block150 (branch 99 block151 (branch 97 block152 (branch 96 block153 block154))))) (branch 153 (branch 101 block155 (branch 100 block156 (branch 99 block157 (branch 97 block158 (branch 96 block159 block160))))) (branch 101 (branch 135 block161 (branch 137 block162 block163)) (branch 100 block164 (branch 99 block165 (branch 97 block166 (branch 96 block167 block168))))))))) (branch 78 (branch 138 (branch 101 (branch 89 block169 (branch 84 block170 block171)) (branch 100 block172 (branch 97 (branch 80 block173 block174) (branch 96 block175 (branch 95 (branch 109 block176 block177) (branch 86 block178 (branch 110 block179 (branch 116 block180 block181)))))))) (branch 143 (branch 101 (branch 90 block182 (branch 76 block183 block184)) (branch 100 block185 (branch 96 (branch 89 block186 block187) (branch 95 (branch 109 block188 block189) (branch 109 block190 block191))))) (branch 148 (branch 101 (branch 91 block192 (branch 90 block193 (branch 89 block194 (branch 87 block195 block196)))) (branch 100 block197 (branch 97 (branch 122 block198 (branch 80 block199 (branch 129 block200 block201))) (branch 96 (branch 110 block202 (branch 80 block203 block204)) (branch 95 (branch 91 block205 (branch 77 block206 (branch 126 block207 block208))) (branch 90 block209 (branch 125 block210 (branch 69 block211 (branch 132 block212 (branch 55 block213 block214)))))))))) (branch 101 (branch 91 block215 (branch 90 block216 block217)) (branch 100 block218 (branch 97 (branch 122 block219 (branch 80 block220 (branch 129 (branch 110 block221 block222) (branch 73 block223 block224)))) (branch 96 (branch 127 block225 (branch 149 block226 (branch 160 block227 (branch 171 block228 block229)))) (branch 95 (branch 109 block230 block231) (branch 80 block232 (branch 115 block233 (branch 129 block234 block235))))))))))) (branch 73 (branch 138 (branch 96 (branch 110 block236 block237) (branch 100 block238 (branch 84 (branch 97 block239 (branch 99 block240 block241)) (branch 86 block242 block243)))) (branch 143 (branch 132 (branch 96 block244 block245) (branch 76 (branch 96 block246 (branch 99 block247 block248)) (branch 146 (branch 62 block249 block250) (branch 153 block251 block252)))) (branch 100 (branch 116 block253 (branch 122 block254 block255)) (branch 96 (branch 110 block256 (branch 80 block257 (branch 74 block258 block259))) (branch 99 (branch 84 block260 (branch 82 block261 block262)) (branch 97 (branch 84 block263 block264) (branch 101 block265 (branch 95 block266 block267)))))))) (branch 138 (branch 68 (branch 100 block268 (branch 96 (branch 110 block269 block270) (branch 90 (branch 99 block271 (branch 101 block272 block273)) (branch 84 (branch 97 (branch 86 block274 block275) (branch 99 block276 block277)) (branch 86 (branch 99 block278 block279) block280))))) (branch 86 (branch 100 block281 (branch 101 block282 block283)) (branch 80 block284 (branch 110 block285 (branch 116 block286 block287))))) (branch 99 (branch 90 block288 (branch 76 block289 block290)) (branch 96 (branch 89 block291 block292) (branch 95 block293 (branch 91 block294 (branch 100 block295 (branch 90 block296 block297))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = true) (h93 : c 93 = false)
    (h98 : c 98 = false) (h103 : c 103 = false) (h123 : c 123 = false) : Goal 209 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 209, (0x1000c00000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 106 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h106
    · exact h107
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 209, (0x84281c4200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h98
    · exact h102
    · exact h103
    · exact h104
    · exact h111
    · exact h113
    · exact h118
    · exact h123

end OMA.APcase106

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcase106

def c (i : ℕ) : Bool := (0x44046080084018020211000c0202004010a0b0010401800802 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = true ∧
    c 93 = false ∧ c 98 = false ∧ c 103 = false ∧ c 123 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 208 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 208 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 208) (d : Fin 104),
      0 < d.val → a.val + 2*d.val < 208 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 208) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 208 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightcase106

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9.H3 := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103 h123 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcase106.forced c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103 h123
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
